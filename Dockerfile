# The distribution to build on (24.04, or 22.04 for releases).
ARG UBUNTU=24.04

FROM ubuntu:${UBUNTU} AS environment

ENV DEBIAN_FRONTEND=noninteractive
ENV CARGO_REGISTRIES_CRATES_IO_PROTOCOL=sparse

RUN apt-get update && apt-get install -y software-properties-common curl wget build-essential git ca-certificates gnupg libclang-dev

# LLVM 22 is not in Ubuntu's repositories; pull it from apt.llvm.org.
RUN . /etc/os-release && mkdir -p /etc/apt/keyrings && \
    (wget -qO- https://apt.llvm.org/llvm-snapshot.gpg.key | gpg --dearmor -o /etc/apt/keyrings/llvm.gpg) && \
    (echo "deb [signed-by=/etc/apt/keyrings/llvm.gpg] http://apt.llvm.org/${VERSION_CODENAME}/ llvm-toolchain-${VERSION_CODENAME}-22 main" | tee /etc/apt/sources.list.d/llvm.list) && \
    apt-get update && \
    apt-get install -y llvm-22-dev lldb-22

# Rust is only required for the Tree-sitter CLI, as npm's program requires a newer
# glibc than that of Ubuntu 22.04, and for alumina-boot.
RUN curl --proto '=https' --tlsv1.2 -sSf https://sh.rustup.rs | sh -s -- -y
ENV PATH="/root/.cargo/bin:${PATH}"

RUN mkdir -p /etc/apt/keyrings && \
    (curl -fsSL https://deb.nodesource.com/gpgkey/nodesource-repo.gpg.key | gpg --dearmor -o /etc/apt/keyrings/nodesource.gpg) && \
    (echo "deb [signed-by=/etc/apt/keyrings/nodesource.gpg] https://deb.nodesource.com/node_22.x nodistro main" | tee /etc/apt/sources.list.d/nodesource.list) && \
    apt-get update && \
    apt-get install -y nodejs

RUN cargo install tree-sitter-cli@0.26.5

WORKDIR /alumina/deps
RUN curl -fsSL https://github.com/tree-sitter/tree-sitter/archive/refs/tags/v0.26.5.tar.gz | tar -xz
RUN cd tree-sitter-* && make -j8 && make install && ldconfig

# A release archive for Linux (see `make dist`), which needs the glibc of the
# distribution it is built on or a newer one:
#
#   docker build --build-arg UBUNTU=22.04 --target dist --output build/dist .
FROM environment AS dist-builder

RUN apt-get install -y libzstd-dev zlib1g-dev
WORKDIR /alumina
ADD . .
RUN make -j4 dist

FROM scratch AS dist
COPY --from=dist-builder /alumina/build/dist/*.tar.gz* /

# A release archive for distributions with musl instead of glibc:
#
#   docker build --target dist-musl --output build/dist .
FROM alpine:latest AS dist-musl-builder

RUN apk add --no-cache gcc g++ musl-dev make bash coreutils curl git nodejs python3 clang-libclang \
    llvm22-dev llvm22-static zstd-dev zstd-static zlib-dev zlib-static
RUN curl --proto '=https' --tlsv1.2 -sSf https://sh.rustup.rs | sh -s -- -y
ENV PATH="/root/.cargo/bin:${PATH}"
ENV LLVM_CONFIG=/usr/lib/llvm22/bin/llvm-config

# (npm's program is for glibc.)
RUN RUSTFLAGS=-Ctarget-feature=-crt-static cargo install tree-sitter-cli@0.26.5
WORKDIR /alumina/deps
RUN curl -fsSL https://github.com/tree-sitter/tree-sitter/archive/refs/tags/v0.26.5.tar.gz | tar -xz
RUN cd tree-sitter-* && make -j8 && make install

WORKDIR /alumina
ADD . .
RUN make -j4 dist

FROM scratch AS dist-musl
COPY --from=dist-musl-builder /alumina/build/dist/*.tar.gz* /

FROM environment AS builder

WORKDIR /alumina
ADD . .

# aluminac, optimized, with its sysroot and lldb formatters, installed into
# /alumina/dist. LLVM and libc are linked dynamically; tree-sitter (built
# above, a version distributions do not have) statically.
RUN make RELEASE=1 TREE_SITTER_LIBS=/usr/local/lib/libtree-sitter.a aluminac && \
    make RELEASE=1 PREFIX=/usr DESTDIR=/alumina/dist install

# aluminac: `docker build --target aluminac .`
FROM ubuntu:24.04 AS aluminac

ENV DEBIAN_FRONTEND=noninteractive

# LLVM 22's shared library (from apt.llvm.org: it is not in Ubuntu 24.04's
# repositories) and a C toolchain, which aluminac links programs with (`cc`).
RUN apt-get update && \
    apt-get install -y --no-install-recommends ca-certificates wget gnupg gcc libc6-dev && \
    mkdir -p /etc/apt/keyrings && \
    (wget -qO- https://apt.llvm.org/llvm-snapshot.gpg.key | gpg --dearmor -o /etc/apt/keyrings/llvm.gpg) && \
    (echo "deb [signed-by=/etc/apt/keyrings/llvm.gpg] http://apt.llvm.org/noble/ llvm-toolchain-noble-22 main" > /etc/apt/sources.list.d/llvm.list) && \
    apt-get update && \
    apt-get install -y --no-install-recommends libllvm22 && \
    apt-get purge -y wget gnupg && \
    apt-get autoremove -y && \
    rm -rf /var/lib/apt/lists/*

COPY --from=builder /alumina/dist/ /

WORKDIR /workspace

# (The image works: aluminac compiles and links a program.)
RUN printf 'fn main() {\n    println!("Hello, world!");\n}\n' > /tmp/hello.alu && \
    aluminac -o /tmp/hello main=/tmp/hello.alu && \
    /tmp/hello && \
    rm /tmp/hello /tmp/hello.alu

ENTRYPOINT [ "/usr/bin/aluminac" ]

FROM environment AS boot-builder

WORKDIR /alumina
ADD . .
RUN make boot

# alumina-boot (the default target, which alumina-playground uses).
FROM ubuntu:24.04 AS alumina-boot

COPY --from=boot-builder /alumina/build/alumina-boot /usr/bin/alumina-boot
COPY ./sysroot /usr/include/alumina

WORKDIR /workspace
ENV ALUMINA_SYSROOT=/usr/include/alumina

ENTRYPOINT [ "/usr/bin/alumina-boot" ]
