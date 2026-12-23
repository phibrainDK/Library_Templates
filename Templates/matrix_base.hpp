#pragma once
#include <bits/stdc++.h>
using namespace std;

#ifndef FER
#define FER(i, a, b) for (int i = (a); i < (b); ++i)
#define MAT_LOCAL_FER
#endif

namespace mat {
using i64 = long long;
using u64 = unsigned long long;

// Vista sin copias. Cada cuadrante conserva el ancho de la fila original.
struct Block {
    int n, m, stride;
    i64 *data;
    i64 *operator[](int i) const { return data + i64(i) * stride; }
    Block part(int i, int j) const { return {n / 2, m / 2, stride, (*this)[i * (n / 2)] + j * (m / 2)}; }
};

struct Matrix {
    int n, m;
    vector<i64> a;
    Matrix(int n, int m) : n(n), m(m) {
        if (n < 0 or m < 0) throw invalid_argument("Matrix");
        a.resize(i64(n) * m);
    }
    i64 *operator[](int i) { return a.data() + i64(i) * m; }
    const i64 *operator[](int i) const { return a.data() + i64(i) * m; }
    operator Block() { return {n, m, m, a.data()}; }
};


inline Matrix identity(int n) {
    Matrix a(n, n);
    FER(i, 0, n) a[i][i] = 1;
    return a;
}

inline Matrix transpose(const Matrix &a) {
    Matrix b(a.m, a.n);
    for (int r = 0; r < a.n; r += 32)
        for (int c = 0; c < a.m; c += 32)
            FER(i, r, min(r + 32, a.n)) FER(j, c, min(c + 32, a.m)) b[j][i] = a[i][j];
    return b;
}

inline void normalize(Matrix &a, i64 mod) {
    if (mod <= 0) throw invalid_argument("mod");
    for (auto &x : a.a) {
        x %= mod;
        if (x < 0) x += mod;
    }
}
}  // namespace mat
using mat::Matrix;

#ifdef MAT_LOCAL_FER
#undef FER
#undef MAT_LOCAL_FER
#endif
