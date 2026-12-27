// The C side of c_abi_registers.alu.
#include <stdbool.h>
#include <stdarg.h>
#include <stdint.h>

typedef struct { double x, y, z; } Vec3;
typedef struct { double x, y; } Vec2;
typedef struct { float x, y, z; } Vec3f;
typedef struct { float x, y; } Vec2f;
typedef struct { int64_t a, b; } Pair;
typedef struct { __int128 a; } Wide;
typedef union { double one; double two[2]; } Floats;
typedef struct __attribute__((packed)) { uint8_t a; uint64_t b; } Packed;

double c_vec3(Vec3 a, Vec3 b, Vec3 c, double d) { return c.x * 100 + c.y * 10 + c.z + d / 10; }
double c_vec2(Vec2 a, Vec2 b, Vec2 c, double d, Vec2 e, double f) { return d * 1000 + e.x * 100 + e.y * 10 + f; }
float c_vec3f(Vec3f a, Vec3f b, Vec3f c, float d) { return c.x * 1000 + c.y * 100 + c.z * 10 + d; }
float c_vec2f(Vec3 a, Vec3 b, double c, double d, Vec2f e, Vec2f f, float g) {
    return e.x * 10000 + e.y * 1000 + f.x * 100 + f.y * 10 + g;
}
int64_t c_pair(int a, int b, int c, int d, int e, Pair p, Pair q, int last) {
    return p.a * 10000 + p.b * 1000 + q.a * 100 + q.b * 10 + last;
}
int64_t c_wide(int a, Wide w, int b, Wide x, int c, Wide y, int d) {
    return a * 1000000 + (int64_t)w.a * 100000 + b * 10000 + (int64_t)x.a * 1000 + c * 100 + (int64_t)y.a * 10 + d;
}
double c_floats(Floats a, int b, Floats c) { return a.two[1] * 100 + b * 10 + c.two[1]; }
int64_t c_packed(Packed a, int b, Packed c) { return a.a * 10000 + a.b * 1000 + b * 100 + c.a * 10 + c.b; }

double c_call_vec3(double (*f)(Vec3, Vec3, Vec3, double)) {
    Vec3 a = {1, 2, 3}, c = {7, 8, 9};
    return f(a, a, c, 5);
}
int64_t c_call_pair(int64_t (*f)(int, int, int, int, int, Pair, Pair, int)) {
    Pair p = {1, 2}, q = {3, 4};
    return f(1, 2, 3, 4, 5, p, q, 5);
}
double c_call_floats(double (*f)(Floats, int, Floats)) {
    Floats a = {.two = {0, 1}}, c = {.two = {0, 3}};
    return f(a, 2, c);
}

int c_i8(int8_t x) { return x; }
int c_u8(uint8_t x) { return x; }
int c_i16(int16_t x) { return x; }
int c_u16(uint16_t x) { return x; }
int c_bool(bool x) { return x; }
int c_call_i8(int8_t (*f)(int)) { return f(300); }
int c_call_u8(uint8_t (*f)(int)) { return f(300); }
int c_call_i16(int16_t (*f)(int)) { return f(70000); }
int c_call_u16(uint16_t (*f)(int)) { return f(70000); }

// (Its own alignment is not that of its members.)
typedef struct __attribute__((aligned(16))) { int64_t a, b; } Aligned;
typedef struct __attribute__((aligned(16))) { int32_t a; } Padded;
int64_t c_aligned(int a, Aligned s, int b, Padded p, int c) {
    return a * 100000 + s.a * 10000 + s.b * 1000 + b * 100 + p.a * 10 + c;
}
int64_t c_call_aligned(int64_t (*f)(int, Aligned, int, Padded, int)) {
    Aligned s = {2, 3};
    Padded p = {5};
    return f(1, s, 4, p, 6);
}
double c_variadic(int n, ...) {
    va_list args;
    va_start(args, n);
    Vec3 a = va_arg(args, Vec3);
    int b = va_arg(args, int);
    Pair c = va_arg(args, Pair);
    Vec2f d = va_arg(args, Vec2f);
    Vec3 e = va_arg(args, Vec3);
    int f = va_arg(args, int);
    va_end(args);
    return a.z * 100000 + b * 10000 + c.b * 1000 + d.y * 100 + e.x * 10 + f;
}

// (On x86_64, a float in the first eight bytes, and padding after it, before a second part.)
typedef struct __attribute__((aligned(8))) { float x; } Spaced;
typedef struct { Spaced a, b; } TwoSpaced;
double c_spaced(int n, TwoSpaced s, double x, TwoSpaced t) {
    return n * 100000 + s.a.x * 10000 + s.b.x * 1000 + x * 100 + t.a.x * 10 + t.b.x;
}
double c_call_spaced(double (*f)(int, TwoSpaced, double, TwoSpaced)) {
    TwoSpaced s = {{2}, {3}}, t = {{5}, {6}};
    return f(1, s, 4, t);
}
TwoSpaced c_make_spaced(float a, float b) {
    TwoSpaced s = {{a}, {b}};
    return s;
}
