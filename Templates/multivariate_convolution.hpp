#pragma once
#include "ntt_poly.hpp"
#include "fft.hpp"

template <class T>
vector<T> cyclic_convolution(const vector<T> &a, const vector<T> &b, bool neg = false) {
    int n = int(size(a));
    assert(n == int(size(b)));
    auto c = a * b;
    for (int i = n; i < int(size(c)); ++i) c[i - n] += neg ? -c[i] : c[i];
    c.resize(n);
    return c;
}

// Orden mixto, primera variable menos significativa.
// La diferencia de colores cuenta acarreos modulo k. Para i+j<n hay a lo sumo k-1.
template <unsigned P>
vector<Modular<P>> multivariate_convolution(const vector<Modular<P>> &a, const vector<Modular<P>> &b,
                                            const vector<int> &dims) {
    using T = Modular<P>;
    int n = int(size(a)), k = int(size(dims)), len = 1 << __lg(4 * n - 1);
    assert(n == int(size(b)) and accumulate(dims.begin(), dims.end(), 1LL, multiplies<>()) == n);
    if (!k) return {a[0] * b[0]};
    vector<int> color(n);
    int step = 1;
    for (auto m : dims) {
        step *= m;
        for (int i = step; i < n; ++i) color[i] += i / step;
    }
    bool direct = (P - 1) % len == 0 and ntt::is_prime(P);
    vector<vector<T>> f(k, vector<T>(direct ? len : n)), g = f;
    for (int i = 0; i < n; ++i) {
        color[i] %= k;
        f[color[i]][i] = a[i], g[color[i]][i] = b[i];
    }
    if (direct)
        for (int j = 0; j < k; ++j) ntt::ntt(f[j], false), ntt::ntt(g[j], false);
    vector<T> ans(n), v(len);
    for (int c = 0; c < k; ++c) {
        fill(v.begin(), v.end(), T(0));
        for (int i = 0; i < k; ++i) {
            auto &x = f[i], &y = g[(c + k - i) % k];
            if (direct) {
                for (int j = 0; j < len; ++j) v[j] += x[j] * y[j];
            } else {
                auto u = x * y;
                for (int j = 0; j < n; ++j) v[j] += u[j];
            }
        }
        if (direct) ntt::ntt(v, true);
        for (int i = 0; i < n; ++i)
            if (color[i] == c) ans[i] = v[i];
    }
    return ans;
}

inline int primitive_root(int p) {
    int n = p - 1;
    vector<int> factors;
    for (int i = 2; i <= n / i; ++i) if (n % i == 0) {
        factors.push_back(i);
        while (n % i == 0) n /= i;
    }
    if (n > 1) factors.push_back(n);
    for (int g = 1; ; ++g) {
        bool ok = true;
        for (auto f : factors) {
            long long a = g, b = 1;
            for (int k = (p - 1) / f; k; k >>= 1, a = a * a % p)
                if (k & 1) b = b * a % p;
            if (b == 1) { ok = false; break; }
        }
        if (ok) return g;
    }
}

// Agrupa los indices no nulos segun su logaritmo discreto en F_p.
template <class T>
vector<T> mul_modp_convolution(const vector<T> &a, const vector<T> &b) {
    int p = int(size(a)), g = primitive_root(p);
    vector<T> u(p - 1), v(p - 1), c(p);
    c[0] = a[0] * accumulate(b.begin(), b.end(), T(0)) + b[0] * accumulate(a.begin() + 1, a.end(), T(0));
    for (int i = 0, x = 1; i < p - 1; ++i, x = 1LL * x * g % p) u[i] = a[x], v[i] = b[x];
    auto w = cyclic_convolution(u, v);
    for (int i = 0, x = 1; i < p - 1; ++i, x = 1LL * x * g % p) c[x] = w[i];
    return c;
}

// Los impares mod 2^k se escriben como (+/-) 5^j para k >= 2.
template <class T>
vector<T> mul_mod2n_convolution(const vector<T> &a, const vector<T> &b) {
    int n = int(size(a));
    assert(n and !(n & (n - 1)) and n == int(size(b)));
    vector<T> c(n);
    c[0] = accumulate(a.begin(), a.end(), T(0)) * accumulate(b.begin(), b.end(), T(0));
    for (int d = 1; d < n; d *= 2) {
        int m = n / d, h = max(1, m / 4);
        vector<T> u(h), v(h), x(h), y(h);
        for (int l = 1; l <= d; l *= 2) {
            int r = d / l;
            fill(u.begin(), u.end(), T(0)), fill(v.begin(), v.end(), T(0));
            fill(x.begin(), x.end(), T(0)), fill(y.begin(), y.end(), T(0));
            for (int j = 0, t = 1; j < h; ++j, t = 5LL * t % m) {
                for (int i = t * l; i < n; i += m * l) u[j] += a[i];
                for (int i = t * r; i < n; i += m * r) v[j] += b[i];
                if (m == 2) continue;
                for (int i = (m - t) * l; i < n; i += m * l) x[j] += a[i];
                for (int i = (m - t) * r; i < n; i += m * r) y[j] += b[i];
            }
            auto add = [&](const vector<T> &f, const vector<T> &g, bool neg) {
                auto w = cyclic_convolution(f, g);
                for (int j = 0, t = 1; j < h; ++j, t = 5LL * t % m)
                    c[(neg ? m - t : t) * d] += w[j];
            };
            add(u, v, false);
            if (m > 2) add(x, y, false), add(u, y, true), add(x, v, true);
        }
    }
    for (int i = 1; i < n; ++i) c[0] -= c[i];
    return c;
}

// p primo, n | p-1. i*j = C(i,2) + C(j+1,2) - C(i-j,2).
struct Bluestein {
    int n, p;
    vector<int> w, chirp, kernel;

    Bluestein(int n, int p, int g, bool inv = false) : n(n), p(p), w(n), chirp(n + 1, 1) {
        assert(n and (p - 1) % n == 0);
        long long z = 1;
        for (int k = (p - 1) / n; k; k >>= 1, g = 1LL * g * g % p)
            if (k & 1) z = z * g % p;
        w[0] = 1;
        for (int i = 1; i < n; ++i) w[i] = w[i - 1] * z % p;
        if (inv) reverse(w.begin() + 1, w.end());
        if (n <= 48) return;
        kernel.assign(2 * n - 1, 1);
        for (int i = 1; i < n; ++i) {
            chirp[i + 1] = 1LL * chirp[i] * w[i] % p;
            kernel[n - 1 + i] = 1LL * kernel[n - 2 + i] * w[(n + 1 - i) % n] % p;
            kernel[n - 1 - i] = 1LL * kernel[n - i] * w[n - i] % p;
        }
    }

    void apply(vector<int> &a, int step) const {
        vector<int> v(n);
        for (int l = 0; l < int(size(a)); l += step * n)
            for (int r = l; r < l + step; ++r) {
                if (n <= 48) {
                    for (int i = 0; i < n; ++i) {
                        long long s = 0;
                        for (int j = 0; j < n; ++j) s += 1LL * a[r + j * step] * w[i * j % n] % p;
                        v[i] = s % p;
                    }
                    for (int i = 0; i < n; ++i) a[r + i * step] = v[i];
                } else {
                    for (int i = 0; i < n; ++i) v[i] = 1LL * a[r + i * step] * chirp[i + 1] % p;
                    auto c = FFT::multiply_mod(v, kernel, p);
                    for (int i = 0; i < n; ++i) a[r + i * step] = c[n - 1 + i] * chirp[i] % p;
                }
            }
    }
};

inline void bluestein(vector<int> &a, int p, bool inv = false) {
    int n = int(size(a));
    if (!n) return;
    Bluestein(n, p, primitive_root(p), inv).apply(a, 1);
    if (inv) {
        long long scale = p - (p - 1) / n;
        for (auto &x : a) x = x * scale % p;
    }
}

inline vector<int> multivariate_cyclic(vector<int> a, vector<int> b, const vector<int> &dims, int p) {
    int g = primitive_root(p), step = 1;
    for (auto n : dims) {
        Bluestein dft(n, p, g);
        dft.apply(a, step), dft.apply(b, step);
        step *= n;
    }
    assert(step == int(size(a)) and size(a) == size(b));
    for (int i = 0; i < step; ++i) a[i] = 1LL * a[i] * b[i] % p;
    long long scale = 1;
    step = 1;
    for (auto n : dims) {
        Bluestein(n, p, g, true).apply(a, step);
        scale = scale * (p - (p - 1) / n) % p;
        step *= n;
    }
    for (auto &x : a) x = x * scale % p;
    return a;
}
