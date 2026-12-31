# Alumina: the compiler (aluminac), its standard library, tools, tests and docs.
#
# aluminac is written in Alumina and compiles to native code with LLVM. It is
# compiled by an earlier release of itself, stage 0, which is downloaded:
#
#   stage 0 -> aluminac stage 1 -> stage 2, which is `aluminac`
#
# and `make bootstrap` checks the fixpoint (stage 3, built by stage 2, emits
# the same LLVM IR). Everything else is compiled with aluminac.
#
# STAGE0=<path to aluminac> uses another aluminac as stage 0, and STAGE0=boot
# uses alumina-boot, the original compiler (Rust, emitting C). For a platform
# without a release, see "Stage 0" below.
#
# Common targets:
#   make                 build aluminac (./aluminac)
#   make test            aluminac's test suites (see `test` below)
#   make check           all checks of aluminac, the standard library, and the tools
#   make check-boot      all checks of alumina-boot, including that it compiles aluminac
#   make docs            the standard library's documentation (build/<profile>/html)
#   make install         aluminac and the sysroot, into PREFIX
#   make dist            a release archive for this platform (build/dist)
#   make boot            alumina-boot only (lint-boot, test-boot: its Rust lints and tests)
#
# Profiles: debug (default), RELEASE=1 (-O3), PROFILING=1 (optimized, with
# debug info), DIST=1 (as released, see `dist` below). Requirements: curl, a C
# compiler, tree-sitter (the library and the CLI), LLVM 22 (or
# LLVM_CONFIG=<path to llvm-config>), python3 (tests).

PREFIX ?= /usr/local
LLVM_CONFIG ?= llvm-config-22
# (For the debug information tests.)
LLDB ?= $(shell command -v lldb-22 || command -v lldb)

BUILD_ROOT = build
SYSROOT = sysroot

ifdef DIST
	PROFILE = static
	CFLAGS += -O2
	ALUMINAC_FLAGS += -O3
	LLVM_STATIC = 1
else ifdef RELEASE
	PROFILE = release
	CFLAGS += -O2
	ALUMINAC_FLAGS += -O3
else ifdef PROFILING
	PROFILE = profiling
	CFLAGS += -O2 -g
	ALUMINAC_FLAGS += -O2 -g
else
	PROFILE = debug
	CFLAGS += -g
	ALUMINAC_FLAGS += -g --debug
endif
ALUMINAC_FLAGS += --cfg threading

BUILD_DIR = $(BUILD_ROOT)/$(PROFILE)

.DEFAULT_GOAL := all
.PHONY: all aluminac boot
all: aluminac

# A list of source files as <module>=<file> arguments: a/b/c.alu under $(2) is
# module $(3)a::b::c, and a/b/mod.alu is module $(3)a::b.
define alumina_modules
	$(foreach src,$(1),$(subst -,_,$(subst ::mod,::,$(subst /,::,$(basename $(subst $(2),$(3),$(src))))))=$(src))
endef

SYSROOT_FILES := $(shell find $(SYSROOT) -type f -name '*.alu')
LIBRARY_SOURCES := $(shell find libraries -type f -name '*.alu')
TREE_SITTER_SOURCES := $(shell find libraries/tree_sitter -type f -name '*.alu')
ALUMINAC_COMMON_SOURCES := $(shell find libraries/aluminac-common -type f -name '*.alu')
ALUMINAC_SOURCES := $(shell find src/aluminac -type f -name '*.alu')

# LLVM, linked dynamically (its shared library, as distributions have it), or
# with LLVM_STATIC=1 statically, only the parts aluminac uses, and with it all
# else that is not part of the system.
# (Evaluated only where used, so that targets not needing LLVM do not either.)
HOST_OS := $(shell uname -s)
ifdef LLVM_STATIC
	LLVM_COMPONENTS = core passes bitwriter aarch64 webassembly x86
	LLVM_LIBS = $(shell $(LLVM_CONFIG) --link-static --ldflags --libs $(LLVM_COMPONENTS)) $(LLVM_SYSTEM_LIBS)
	TREE_SITTER_LIBS ?= /usr/local/lib/libtree-sitter.a
ifeq ($(HOST_OS),Darwin)
	ZSTD_LIB ?= $(shell brew --prefix zstd)/lib/libzstd.a
	LLVM_SYSTEM_LIBS = $(ZSTD_LIB) -lz -lc++ -Wl,-dead_strip
else
	LLVM_SYSTEM_LIBS = -l:libzstd.a -l:libz.a -l:libstdc++.a -static-libgcc -lm -ldl -Wl,--gc-sections
endif
else
	LLVM_LIBS = $(shell $(LLVM_CONFIG) --link-shared --ldflags --libs --system-libs)
endif
# tree-sitter: e.g. TREE_SITTER_LIBS=/usr/local/lib/libtree-sitter.a to link it
# statically (the Docker image does).
TREE_SITTER_LIBS ?= -ltree-sitter

.PHONY: check-llvm
check-llvm:
	@command -v $(LLVM_CONFIG) >/dev/null 2>&1 || (echo "error: \`$(LLVM_CONFIG)\` not found: install LLVM 22, or pass LLVM_CONFIG=<path to llvm-config>." && exit 1)

## ------------------------------ alumina-boot ------------------------------

# Built by cargo (always optimized, as only its output is of interest);
# here so that it is rebuilt when its sources change.
BOOT = $(BUILD_ROOT)/alumina-boot
BOOT_SOURCES := $(shell find src/alumina-boot src/alumina-boot-macros -type f) common/grammar.js

$(BOOT): $(BOOT_SOURCES)
	cargo build --release
	@mkdir -p $(@D)
	cp $${CARGO_TARGET_DIR:-target}/release/alumina-boot $@

boot: $(BOOT)

.PHONY: check-boot lint-boot test-boot test-boot-diag test-boot-std test-boot-lang test-boot-bootstrap
lint-boot:
	cargo fmt -- --check
	cargo clippy --all-targets

test-boot:
	cargo test --all-targets

# The diagnostics tests (tests/diag): exactly what the annotations say, one
# compilation each.
BOOT_DIAG_TESTS = $(wildcard tests/diag/*$(TEST_FILTER)*.alu)
test-boot-diag: $(BOOT)
	@printf '%s\n' $(BOOT_DIAG_TESTS) \
		| xargs -P 8 -I '{}' python3 tools/diag.py '{}' $(BOOT) --sysroot $(SYSROOT)
	@echo "$(words $(BOOT_DIAG_TESTS)) diagnostics tests passed"

# The standard library's tests, compiled with alumina-boot.
test-boot-std: $(BOOT)
	@mkdir -p $(TESTS_DIR)
	$(BOOT) --debug --cfg threading --cfg test --cfg test_std --sysroot $(SYSROOT) -o $(TESTS_DIR)/boot-std.c
	$(CC) -w -o $(TESTS_DIR)/boot-std $(TESTS_DIR)/boot-std.c -lm -lpthread
	$(TESTS_DIR)/boot-std $(TEST_FLAGS)

# The language tests, which are for both compilers.
test-boot-lang: $(BOOT)
	@mkdir -p $(TESTS_DIR)
	$(BOOT) --debug --cfg threading $(CORO_FLAGS) --cfg test --sysroot $(SYSROOT) \
		$(call alumina_modules,$(LANG_TEST_FILES),tests/,) -o $(TESTS_DIR)/boot-lang.c
	$(CC) -w -DMINICORO_IMPL -o $(TESTS_DIR)/boot-lang -x c $(TESTS_DIR)/boot-lang.c \
		$(SYSROOT)/std/runtime/minicoro.h -lm -lpthread
	$(TESTS_DIR)/boot-lang $(TEST_FLAGS)

## ------------------------------ The grammar -------------------------------

# The tree-sitter parser (alumina-boot's build script makes its own).
PARSER = $(BUILD_DIR)/parser.o

$(BUILD_DIR)/src/parser.c: common/grammar.js
	cd common && tree-sitter generate -o $(abspath $(BUILD_DIR))/src grammar.js

$(PARSER): $(BUILD_DIR)/src/parser.c
	$(CC) $(CFLAGS) -I$(BUILD_DIR)/src -c $< -o $@

## -------------------------------- Stage 0 ---------------------------------

# The release that compiles aluminac. Increase it to use a language feature or an
# intrinsic in aluminac or the standard library that this release does not have.
STAGE0_VERSION = 0.2.0
STAGE0_DIR = $(BUILD_ROOT)/stage0
STAGE0_RELEASE = $(STAGE0_DIR)/$(STAGE0_VERSION)/bin/aluminac
STAGE0 ?= $(STAGE0_RELEASE)

$(STAGE0_RELEASE):
	@echo "Installing aluminac $(STAGE0_VERSION) into $(STAGE0_DIR)/$(STAGE0_VERSION)"
	@ALUMINA_VERSION=$(STAGE0_VERSION) ALUMINA_HOME=$(STAGE0_DIR)/$(STAGE0_VERSION) \
		ALUMINA_BIN=$(STAGE0_DIR)/$(STAGE0_VERSION)/bin ./install.sh >/dev/null \
		|| (echo "To compile aluminac without this release, see docs/internals/README.md#stage-0." && exit 1)

# To bootstrap aluminac on a platform without a release, compile it to an object
# file on another one, with `make stage0-object TARGET=<triple>`. This requires
# neither LLVM nor a C compiler for the new platform. Then copy the file, link it
# on the new platform with `make stage0-linked STAGE0_OBJECT=<file>`, and build
# aluminac with `make STAGE0=$(STAGE0_DIR)/aluminac`.
.PHONY: stage0-object stage0-linked
stage0-object: $(BUILD_DIR)/aluminac
	$(if $(TARGET),,$(error TARGET is not set, e.g. `make stage0-object TARGET=aarch64-unknown-linux-gnu`))
	@mkdir -p $(STAGE0_DIR)
	$(ALUMINAC) --target $(TARGET) -O2 --cfg threading --sysroot $(SYSROOT) \
		-c -o $(STAGE0_DIR)/aluminac-$(TARGET).o $(ALUMINAC_MODULES)

stage0-linked: $(PARSER) | check-llvm
	$(if $(STAGE0_OBJECT),,$(error STAGE0_OBJECT is not set (the file that `make stage0-object` creates)))
	@mkdir -p $(STAGE0_DIR)
	$(CC) -o $(STAGE0_DIR)/aluminac $(STAGE0_OBJECT) $(PARSER) -lm -lpthread $(TREE_SITTER_LIBS) $(LLVM_LIBS)

## -------------------------------- aluminac --------------------------------

ALUMINAC = $(BUILD_DIR)/aluminac
STAGE1 = $(BUILD_DIR)/aluminac-stage1
STAGE3 = $(BUILD_DIR)/aluminac-stage3
BOOT_STAGE1 = $(BUILD_DIR)/aluminac-boot

ALUMINAC_MODULES = \
	$(call alumina_modules,$(TREE_SITTER_SOURCES) $(ALUMINAC_COMMON_SOURCES),libraries/,/) \
	$(call alumina_modules,$(ALUMINAC_SOURCES),src/,/)
ALUMINAC_DEPS = $(SYSROOT_FILES) $(TREE_SITTER_SOURCES) $(ALUMINAC_COMMON_SOURCES) $(ALUMINAC_SOURCES) $(PARSER)
ALUMINAC_LINK = $(TREE_SITTER_LIBS) $(PARSER) $(LLVM_LIBS)

# Compiling with aluminac.
ALUMINAC_CMD = $(ALUMINAC) $(ALUMINAC_FLAGS) --sysroot $(SYSROOT)

ifeq ($(STAGE0),boot)
STAGE1 = $(BOOT_STAGE1)
else
$(STAGE1): $(ALUMINAC_DEPS) | check-llvm $(filter $(STAGE0_RELEASE),$(STAGE0))
	$(STAGE0) $(ALUMINAC_FLAGS) --sysroot $(SYSROOT) --link-args "$(ALUMINAC_LINK)" -o $@ $(ALUMINAC_MODULES)
endif

$(ALUMINAC): $(STAGE1) $(ALUMINAC_DEPS)
	$(STAGE1) $(ALUMINAC_FLAGS) --sysroot $(SYSROOT) --link-args "$(ALUMINAC_LINK)" -o $@ $(ALUMINAC_MODULES)

aluminac: $(ALUMINAC)
	ln -sf $(ALUMINAC) $@

# The bootstrap fixpoint: stage 2 (aluminac) and stage 3 must compile aluminac
# to the same LLVM IR. (The linked binaries can differ, e.g. the macOS linker
# stamps a UUID in them.)
$(STAGE3): $(ALUMINAC) $(ALUMINAC_DEPS)
	$(ALUMINAC) $(ALUMINAC_FLAGS) --sysroot $(SYSROOT) --link-args "$(ALUMINAC_LINK)" -o $@ $(ALUMINAC_MODULES)

$(BUILD_DIR)/bootstrap/stage2.ll: $(ALUMINAC) $(ALUMINAC_DEPS)
	@mkdir -p $(@D)
	$(ALUMINAC) $(ALUMINAC_FLAGS) -Z deny-warnings --sysroot $(SYSROOT) --emit-llvm -o $@ $(ALUMINAC_MODULES)

$(BUILD_DIR)/bootstrap/stage3.ll: $(STAGE3) $(ALUMINAC_DEPS)
	@mkdir -p $(@D)
	$(STAGE3) $(ALUMINAC_FLAGS) -Z deny-warnings --sysroot $(SYSROOT) --emit-llvm -o $@ $(ALUMINAC_MODULES)

.PHONY: bootstrap
bootstrap: $(BUILD_DIR)/bootstrap/stage2.ll $(BUILD_DIR)/bootstrap/stage3.ll
	@cmp -s $^ && echo "Bootstrap successful: stage 2 and stage 3 emit the same IR." \
		|| (echo "Bootstrap failed: stage 2 and stage 3 emit different IR." && exit 1)

# aluminac compiled with alumina-boot, through C.
$(BOOT_STAGE1).c: $(BOOT) $(ALUMINAC_DEPS) | check-llvm
	@mkdir -p $(@D)
	$(BOOT) --sysroot $(SYSROOT) --debug --cfg threading --cfg boot --output $@ $(ALUMINAC_MODULES)

# (Uninitialized locals filled with a pattern: the compiler reading one is
# then a bug that shows, not one that depends on what the stack held. GCC has it
# since version 12.)
INIT_LOCALS = $(shell $(CC) -ftrivial-auto-var-init=pattern -E -xc /dev/null >/dev/null 2>&1 && echo -ftrivial-auto-var-init=pattern)

$(BOOT_STAGE1): $(BOOT_STAGE1).c $(PARSER)
	$(CC) -g -w $(INIT_LOCALS) -o $@ $(BOOT_STAGE1).c $(PARSER) -lm -lpthread $(TREE_SITTER_LIBS) $(LLVM_LIBS)

$(BUILD_DIR)/bootstrap/boot.ll: $(BOOT_STAGE1) $(ALUMINAC_DEPS)
	@mkdir -p $(@D)
	$(BOOT_STAGE1) $(ALUMINAC_FLAGS) -Z deny-warnings --sysroot $(SYSROOT) --emit-llvm -o $@ $(ALUMINAC_MODULES)

# aluminac behaves the same when compiled with alumina-boot: it compiles itself to
# the same LLVM IR.
test-boot-bootstrap: $(BUILD_DIR)/bootstrap/boot.ll $(BUILD_DIR)/bootstrap/stage2.ll
	@cmp -s $^ && echo "aluminac compiled with alumina-boot emits the same IR." \
		|| (echo "aluminac compiled with alumina-boot emits different IR." && exit 1)

## ------------------------------- Node kinds -------------------------------

# The names of the grammar's node kinds and fields, for aluminac and its tools
# (their ids are looked up at run time, see tools/tree-sitter-codegen). The file
# is committed; `make regen-node-kinds` regenerates it when the grammar gains
# or loses names, and `make check-node-kinds` checks that it is up to date.
NODE_KINDS = libraries/aluminac-common/node_kinds.alu
CODEGEN = $(BUILD_DIR)/tree-sitter-codegen
CODEGEN_SOURCES := $(shell find tools/tree-sitter-codegen -type f -name '*.alu')

$(CODEGEN): $(ALUMINAC) $(SYSROOT_FILES) $(TREE_SITTER_SOURCES) $(CODEGEN_SOURCES) $(PARSER)
	$(ALUMINAC_CMD) --link-args "$(TREE_SITTER_LIBS) $(PARSER)" -o $@ \
		$(call alumina_modules,$(TREE_SITTER_SOURCES),libraries/,/) \
		$(call alumina_modules,$(CODEGEN_SOURCES),tools/,/)

$(BUILD_DIR)/gen/node_kinds.alu: $(CODEGEN)
	@mkdir -p $(@D)
	$(CODEGEN) --output $@

.PHONY: regen-node-kinds check-node-kinds
regen-node-kinds: $(BUILD_DIR)/gen/node_kinds.alu
	cp $< $(NODE_KINDS)

check-node-kinds: $(BUILD_DIR)/gen/node_kinds.alu
	@cmp -s $< $(NODE_KINDS) || (echo "$(NODE_KINDS) is out of date, run \`make regen-node-kinds\`." && exit 1)

## --------------------------------- Tests ----------------------------------

# (The compiler links the runtime support for coroutines, minicoro.)
CORO_FLAGS = --cfg coroutines

LANG_TEST_FILES := $(shell find tests/lang -type f -name '*.alu')
TESTS_DIR = $(BUILD_DIR)/tests

# The standard library's unit tests.
$(TESTS_DIR)/std: $(ALUMINAC) $(SYSROOT_FILES)
	@mkdir -p $(@D)
	$(ALUMINAC_CMD) $(CORO_FLAGS) --test --cfg test_std -o $@

# The language tests (tests/lang).
$(TESTS_DIR)/lang: $(ALUMINAC) $(SYSROOT_FILES) $(LANG_TEST_FILES)
	@mkdir -p $(@D)
	$(ALUMINAC_CMD) $(CORO_FLAGS) --test -o $@ \
		$(call alumina_modules,$(LANG_TEST_FILES),tests/,)

# The libraries' unit tests (libraries/).
$(TESTS_DIR)/libraries: $(ALUMINAC) $(SYSROOT_FILES) $(LIBRARY_SOURCES) $(PARSER)
	@mkdir -p $(@D)
	$(ALUMINAC_CMD) $(CORO_FLAGS) --test --link-args "$(TREE_SITTER_LIBS) $(PARSER)" -o $@ \
		$(call alumina_modules,$(LIBRARY_SOURCES),libraries/,/)

# aluminac's own unit tests.
$(TESTS_DIR)/aluminac: $(ALUMINAC) $(ALUMINAC_DEPS)
	@mkdir -p $(@D)
	$(ALUMINAC_CMD) --test --link-args "$(ALUMINAC_LINK)" -o $@ $(ALUMINAC_MODULES)

.PHONY: test test-std test-lang test-libraries test-unit test-features test-driver test-diag test-debuginfo test-docs test-alumina-doc test-guide test-wasi check-sysroot cross-check
test-std: $(TESTS_DIR)/std
	$< $(TEST_FLAGS)

test-lang: $(TESTS_DIR)/lang
	$< $(TEST_FLAGS)

test-libraries: $(TESTS_DIR)/libraries
	$< $(TEST_FLAGS)

test-unit: $(TESTS_DIR)/aluminac
	$< $(TEST_FLAGS)

# The compiler's feature tests (tests/aluminac/*.alu; TEST_FILTER=<name part>).
test-features: $(ALUMINAC)
	./tests/aluminac/run_tests.sh $(ALUMINAC) $(TEST_FILTER)

# aluminac's command line (how it finds the standard library, its errors).
test-driver: $(ALUMINAC)
	./tests/aluminac/driver.sh $(ALUMINAC)

# The diagnostics tests (tests/diag): the errors and warnings on the lines
# the annotations give.
test-diag: $(ALUMINAC)
	python3 tests/aluminac/diag_check.py $(ALUMINAC) $(TEST_FILTER)
	python3 tests/aluminac/hint_check.py $(ALUMINAC)

# All of the standard library, for each platform.
check-sysroot: $(ALUMINAC)
	./tests/aluminac/sysroot_check.sh $(ALUMINAC)

# The extension for Visual Studio Code (needs Node.js, so it is not in `test`).
.PHONY: test-vscode
test-vscode: $(ALUMINAC)
	cd tools/vscode-highlighting && ALUMINAC=$(abspath $(ALUMINAC)) node --test

# The debug information tests (tests/debuginfo): programs run in lldb.
test-debuginfo: $(ALUMINAC)
	LLDB="$(LLDB)" LLVM_DWARFDUMP="$$($(LLVM_CONFIG) --bindir)/llvm-dwarfdump" \
		python3 tests/debuginfo/run.py $(ALUMINAC) $(TEST_FILTER)

# Every example in the standard library's documentation, run.
test-docs: $(BUILD_DIR)/doctest
	$< $(TEST_FLAGS)

# The programs in docs, run.
test-guide: $(ALUMINAC)
	python3 tests/aluminac/guide_check.py $(ALUMINAC) $(wildcard docs/*.md)

# The tests of the standard library and the language in WebAssembly, with Node.js
# and wasi-sdk (https://github.com/WebAssembly/wasi-sdk). They are not a part of
# `make test`, as few have the latter.
WASI_SDK ?= /opt/wasi-sdk
WASI_CMD = CC=$(WASI_SDK)/bin/clang $(ALUMINAC) --target wasm32-wasip1 --sysroot $(SYSROOT) -g --debug --test

$(TESTS_DIR)/std.wasm: $(ALUMINAC) $(SYSROOT_FILES)
	@mkdir -p $(@D)
	$(WASI_CMD) --cfg test_std -o $@

$(TESTS_DIR)/lang.wasm: $(ALUMINAC) $(SYSROOT_FILES) $(LANG_TEST_FILES)
	@mkdir -p $(@D)
	$(WASI_CMD) -o $@ $(call alumina_modules,$(LANG_TEST_FILES),tests/,)

test-wasi: $(TESTS_DIR)/std.wasm $(TESTS_DIR)/lang.wasm
	node tests/wasi.mjs $(TESTS_DIR)/std.wasm $(TEST_FILTER)
	node tests/wasi.mjs $(TESTS_DIR)/lang.wasm $(TEST_FILTER)

# The tests of the standard library and the language, compiled for another Linux
# platform. RUNNER is the command that runs programs for it, e.g. `qemu-aarch64`,
# if the host cannot run them directly.
.PHONY: test-cross
test-cross: $(ALUMINAC)
	$(if $(TARGET),,$(error TARGET is not set, e.g. `make test-cross TARGET=x86_64-unknown-linux-musl`))
	@mkdir -p $(TESTS_DIR)
	$(ALUMINAC_CMD) --target $(TARGET) $(CORO_FLAGS) --test --cfg test_std -o $(TESTS_DIR)/std-$(TARGET)
	$(ALUMINAC_CMD) --target $(TARGET) $(CORO_FLAGS) --test -o $(TESTS_DIR)/lang-$(TARGET) \
		$(call alumina_modules,$(LANG_TEST_FILES),tests/,)
	$(RUNNER) $(TESTS_DIR)/std-$(TARGET) $(TEST_FLAGS)
	$(RUNNER) $(TESTS_DIR)/lang-$(TARGET) $(TEST_FLAGS)

test: test-unit test-features test-driver test-std test-lang test-libraries test-diag test-debuginfo test-docs test-alumina-doc test-guide check-sysroot

# The feature tests compiled with alumina-boot: they must behave the same.
cross-check: $(BOOT)
	./tests/aluminac/cross_check.sh $(BOOT) $(TEST_FILTER)

## ---------------------------------- Docs ----------------------------------

ALUMINA_DOC = $(BUILD_DIR)/alumina-doc
ALUMINA_DOC_SOURCES := $(shell find tools/alumina-doc -type f -name '*.alu')
DOC_INPUTS = $(call alumina_modules,$(SYSROOT_FILES),$(SYSROOT)/,/) $(call alumina_modules,$(LIBRARY_SOURCES),libraries/,/)

# alumina-doc uses the compiler's frontend, which does not depend on LLVM.
ALUMINA_DOC_MODULES = \
	$(call alumina_modules,$(TREE_SITTER_SOURCES) $(ALUMINAC_COMMON_SOURCES),libraries/,/) \
	$(call alumina_modules,$(filter-out src/aluminac/main.alu src/aluminac/codegen/%,$(ALUMINAC_SOURCES)),src/,/) \
	$(call alumina_modules,$(ALUMINA_DOC_SOURCES),tools/,/)
ALUMINA_DOC_LINK = $(TREE_SITTER_LIBS) $(PARSER)

$(ALUMINA_DOC): $(ALUMINAC) $(ALUMINAC_DEPS) $(ALUMINA_DOC_SOURCES)
	$(ALUMINAC_CMD) --link-args "$(ALUMINA_DOC_LINK)" -o $@ $(ALUMINA_DOC_MODULES)

# The test binary also contains the unit tests of the compiler, which depend on
# LLVM.
$(TESTS_DIR)/alumina-doc: $(ALUMINAC) $(ALUMINAC_DEPS) $(ALUMINA_DOC_SOURCES)
	@mkdir -p $(@D)
	$(ALUMINAC_CMD) --test --link-args "$(ALUMINAC_LINK)" -o $@ $(ALUMINA_DOC_MODULES)

# Unit tests of the documentation generator, and golden tests of its output for
# the files in tests/alumina-doc.
test-alumina-doc: $(TESTS_DIR)/alumina-doc $(ALUMINA_DOC)
	$< --filter alumina_doc
	python3 tests/alumina-doc/run.py $(ALUMINA_DOC)

# The HTML (build/<profile>/html) and the examples in it as tests (doctest.alu),
# written together.
$(BUILD_DIR)/doctest.alu: $(ALUMINA_DOC) $(SYSROOT_FILES) $(LIBRARY_SOURCES) tools/alumina-doc/static/*
	@rm -rf $(BUILD_DIR)/~doctest && mkdir -p $(BUILD_DIR)/~doctest
	$(ALUMINA_DOC) --output $(BUILD_DIR)/~doctest $(if $(ALUMINA_DOC_BASE_PATH),--base-url $(ALUMINA_DOC_BASE_PATH)) $(DOC_INPUTS)
	@cp -R tools/alumina-doc/static $(BUILD_DIR)/~doctest/html/
	@rm -rf $(BUILD_DIR)/html $(BUILD_DIR)/doctest.alu
	@mv $(BUILD_DIR)/~doctest/* $(BUILD_DIR)/ && rmdir $(BUILD_DIR)/~doctest

$(BUILD_DIR)/doctest: $(BUILD_DIR)/doctest.alu $(ALUMINAC) $(PARSER)
	$(ALUMINAC_CMD) $(CORO_FLAGS) --test --link-args "$(TREE_SITTER_LIBS) $(PARSER)" -o $@ \
		$(BUILD_DIR)/doctest.alu $(call alumina_modules,$(LIBRARY_SOURCES),libraries/,/)

.PHONY: docs serve-docs watch-docs
docs: $(BUILD_DIR)/doctest.alu

serve-docs:
	@cd $(BUILD_DIR)/html && python3 -m http.server

watch-docs:
	@BUILD_DIR=$(BUILD_DIR) tools/alumina-doc/watch_docs.sh

## -------------------------------- Examples --------------------------------

EXAMPLES := $(shell find examples -type f -name '*.alu')

$(BUILD_DIR)/examples/%: examples/%.alu $(ALUMINAC) $(SYSROOT_FILES)
	@mkdir -p $(@D)
	$(ALUMINAC_CMD) $(CORO_FLAGS) -o $@ main=$<

.PHONY: examples
examples: $(patsubst examples/%.alu,$(BUILD_DIR)/examples/%,$(EXAMPLES))

## ---------------------------------- CI ------------------------------------

.PHONY: check
check: bootstrap check-node-kinds test examples

# Requires Rust.
check-boot: lint-boot test-boot test-boot-diag test-boot-std test-boot-lang test-boot-bootstrap

## -------------------------------- Install ---------------------------------

# aluminac finds the sysroot in ../share/alumina, relative to itself. (Build
# with RELEASE=1 for an optimized compiler.)
# alumina-lldb is lldb with the formatters for Alumina's types.
.PHONY: install install-boot
install: $(ALUMINAC)
	mkdir -p $(DESTDIR)$(PREFIX)/bin $(DESTDIR)$(PREFIX)/share/alumina
	cp $(ALUMINAC) $(DESTDIR)$(PREFIX)/bin/aluminac
	rm -rf $(DESTDIR)$(PREFIX)/share/alumina/*
	cp -R $(SYSROOT)/. $(DESTDIR)$(PREFIX)/share/alumina/
	mkdir -p $(DESTDIR)$(PREFIX)/share/aluminac
	cp tools/lldb/alumina_lldb.py $(DESTDIR)$(PREFIX)/share/aluminac/
	cp tools/lldb/alumina-lldb $(DESTDIR)$(PREFIX)/bin/

install-boot: $(BOOT)
	mkdir -p $(DESTDIR)$(PREFIX)/bin $(DESTDIR)$(PREFIX)/share/alumina
	cp $(BOOT) $(DESTDIR)$(PREFIX)/bin/alumina-boot
	rm -rf $(DESTDIR)$(PREFIX)/share/alumina/*
	cp -R $(SYSROOT)/. $(DESTDIR)$(PREFIX)/share/alumina/

## -------------------------------- Releases --------------------------------

# A release: aluminac with all that it needs but a C compiler (to link with),
# for `install.sh` or to unpack anywhere, and its checksum. The version is the
# one in src/aluminac/main.alu, which a release's tag must match (v<version>).
#
# Releases are made by .github/workflows/release.yml: for Linux in the `dist`
# stage of the Dockerfile, on an old distribution, as they need its glibc or a
# newer one, and in the `dist-musl` stage, for distributions with musl.
VERSION := $(shell sed -n 's/^const VERSION: .* = "\(.*\)";/\1/p' src/aluminac/main.alu)
DIST_PLATFORM = $(subst arm64,aarch64,$(shell uname -m))-$(subst Darwin,macos,$(subst Linux,linux,$(HOST_OS)))$(if $(findstring musl,$(shell (ldd --version) 2>&1)),-musl)
DIST_NAME = aluminac-$(VERSION)-$(DIST_PLATFORM)
DIST_DIR = $(BUILD_ROOT)/dist
# (In the containers, the files are root's anyway.)
DIST_OWNER = $(if $(filter Darwin,$(HOST_OS)),--uid 0 --gid 0 --uname root --gname wheel)

.PHONY: dist dist-archive version
version:
	@echo $(VERSION)

dist:
	$(MAKE) DIST=1 dist-archive

# (Only the files are in the archive: unpacked into /usr/local, `tar` would
# otherwise change the owner and mode of the directories there.)
dist-archive: $(ALUMINAC)
	rm -rf $(DIST_DIR)/$(DIST_NAME) $(DIST_DIR)/$(DIST_NAME).tar.gz*
	$(MAKE) DIST=1 PREFIX=/$(DIST_NAME) DESTDIR=$(DIST_DIR) install
	strip $(DIST_DIR)/$(DIST_NAME)/bin/aluminac
	cp LICENSE.md THIRD-PARTY.md $(DIST_DIR)/$(DIST_NAME)/share/aluminac/
	./tests/aluminac/driver.sh $(DIST_DIR)/$(DIST_NAME)/bin/aluminac
	cd $(DIST_DIR) && find $(DIST_NAME) -type f | LC_ALL=C sort > $(DIST_NAME).files && \
		tar -czf $(DIST_NAME).tar.gz $(DIST_OWNER) -T $(DIST_NAME).files && rm $(DIST_NAME).files
	cd $(DIST_DIR) && (sha256sum $(DIST_NAME).tar.gz 2>/dev/null || shasum -a 256 $(DIST_NAME).tar.gz) > $(DIST_NAME).tar.gz.sha256

## -------------------------------- Various ---------------------------------

# quick.alu, for trying things out: `make quick` builds ./quick, `make quick-ir`
# writes its IR to quick.ll.
.PHONY: quick quick-ir
quick: $(ALUMINAC)
	$(ALUMINAC_CMD) -o $(BUILD_DIR)/quick quick=./quick.alu
	ln -sf $(BUILD_DIR)/quick $@

quick-ir: $(ALUMINAC)
	$(ALUMINAC_CMD) --emit-llvm -o quick.ll quick=./quick.alu

# Benchmarks and profiles of aluminac compiling the standard library's tests
# (use PROFILING=1 for an optimized compiler with symbols; TIMES=<n> runs,
# MARKDOWN=1 for a table).
BENCH_INPUT = --test --cfg test_std -c -o /dev/null
.PHONY: bench samply flamegraph
bench: $(ALUMINAC)
	./tools/bench.py -n$(or $(TIMES),20) $(if $(MARKDOWN),--markdown,) $(ALUMINAC_CMD) $(BENCH_INPUT)

samply: $(ALUMINAC)
	samply record -r 10000 --iteration-count 5 $(ALUMINAC_CMD) $(BENCH_INPUT)

flamegraph: $(ALUMINAC)
	flamegraph -F 10000 -o $(BUILD_DIR)/flamegraph.svg -- $(ALUMINAC_CMD) $(BENCH_INPUT)

.PHONY: libc-bindgen cloc clean clean-all
libc-bindgen:
	./tools/libc-bindgen/generate.sh

cloc:
	@cloc --read-lang-def=tools/cloc_language_def.txt $(shell git ls-files)

clean:
	rm -rf $(BUILD_ROOT)
	rm -f aluminac quick quick.ll

clean-all: clean
	cargo clean
