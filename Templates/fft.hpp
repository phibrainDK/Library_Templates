#pragma once
#define PHI_FFT_HPP
#include <bits/stdc++.h>

// FFT compleja aproximada y convoluciones enteras exactas. C++17, GCC/Clang.
namespace FFT {
using namespace std;
using U64 = unsigned long long;
using U128 = unsigned __int128;
static_assert(numeric_limits<U64>::digits == 64);

typedef complex<long double> base;
const long double C_PI = acosl(-1);

inline void fft(vector<base> &a, bool invert) {
    if (a.empty()) return;
    int n = int(std::size(a));
    if (n & (n - 1)) throw invalid_argument("FFT length must be a power of two");
    for (int i = 0, j = 0; i < n; ++i) {
        if (i > j) swap(a[i], a[j]);
        for (int k = n >> 1; (j ^= k) < k; k >>= 1)
            ;
    }
    for (int len = 2; len <= n; len <<= 1) {
        long double ang = 2 * C_PI / len * (invert ? -1 : 1);
        base wlen(cos(ang), sin(ang));
        for (int i = 0; i < n; i += len) {
            base w(1);
            for (int j = 0; j < len / 2; j++) {
                if ((j & 511) == 511) w = base(cos(ang * j), sin(ang * j));
                base u = a[i + j], v = a[i + j + len / 2] * w;
                a[i + j] = u + v;
                a[i + j + len / 2] = u - v;
                w *= wlen;
            }
        }
        if (len == n) break;
    }
    if (invert) {
        for (int i = 0; i < n; i++) a[i] /= n;
    }
}

inline vector<base> multiply_complex(const vector<base> &a, const vector<base> &b) {
    if (a.empty() or b.empty()) return {};
    auto total = std::size(a) + std::size(b) - 1;
    if (total > (1u << 30)) throw length_error("FFT length");
    int len = 1;
    while (len < int(total)) len <<= 1;
    auto f = a, g = b;
    f.resize(len);
    g.resize(len);
    fft(f, false);
    fft(g, false);
    for (int i = 0; i < len; ++i) f[i] *= g[i];
    fft(f, true);
    f.resize(total);
    return f;
}

inline vector<long double> multiply_real(const vector<long double> &a, const vector<long double> &b) {
    auto c = multiply_complex({a.begin(), a.end()}, {b.begin(), b.end()});
    vector<long double> ans;
    ans.reserve(std::size(c));
    for (auto x : c) ans.push_back(x.real());
    return ans;
}

namespace detail {
template <unsigned P>
unsigned power_mod(U64 a, unsigned e) {
    U64 r = 1;
    for (; e; e >>= 1, a = a * a % P)
        if (e & 1) r = r * a % P;
    return r;
}

// Mismo orden de frecuencias en ambas transformadas. No hace falta permutar.
template <unsigned P>
void transform(vector<unsigned> &a, bool inverse) {
    static const auto steps = [] {
        vector<vector<unsigned>> w(2, vector<unsigned>(26, 1));
        unsigned root = 2;
        while (power_mod<P>(root, (P - 1) / 2) == 1) ++root;
        for (int i = 0; i < 24; ++i) {
            w[0][i] = P - power_mod<P>(root, (P - 1) >> (i + 2));
            w[1][i] = power_mod<P>(w[0][i], P - 2);
        }
        return w;
    }();
    int n = int(std::size(a));
    for (int h = inverse ? 1 : n / 2; h > 0 and h < n; h = inverse ? h * 2 : h / 2) {
        U64 w = 1;
        for (int s = 0, k = 0; s < n; s += 2 * h) {
            for (int i = s; i < s + h; ++i) {
                unsigned x = a[i], y = a[i + h];
                if (not inverse) y = y * w % P;
                a[i] = x + y >= P ? x + y - P : x + y;
                unsigned diff = x >= y ? x - y : x + P - y;
                a[i + h] = inverse ? diff * w % P : diff;
            }
            w = w * steps[inverse][__builtin_ctz(++k)] % P;
        }
    }
    if (inverse) {
        U64 inv = power_mod<P>(n, P - 2);
        for (auto &x : a) x = x * inv % P;
    }
}

// Los cinco primos admiten 2^25. El producto supera 2^153.
// Para n+m-1 <= 2^25 cada coeficiente es menor que 2^24 * 2^128.
constexpr unsigned primes[] = {2013265921, 1811939329, 2113929217, 1711276033, 1107296257};
constexpr int capacity[] = {30, 61, 92, 123, 153};

template <unsigned p>
vector<unsigned> convolve_prime(const vector<U64> &a, const vector<U64> &b, int len) {
    auto forward = [&](const vector<U64> &v) {
        vector<unsigned> f(len);
        for (int i = 0; i < int(std::size(v)); ++i) f[i] = v[i] % p;
        transform<p>(f, false);
        return f;
    };
    auto f = forward(a);
    if (&a == &b) {
        for (auto &x : f) x = U64(x) * x % p;
    } else {
        auto g = forward(b);
        for (int i = 0; i < len; ++i) f[i] = U64(f[i]) * g[i] % p;
    }
    transform<p>(f, true);
    return f;
}

template <int K>
void append_digit(const vector<U64> &a, const vector<U64> &b, int len, int bits,
                  vector<vector<unsigned>> &digits) {
    constexpr unsigned p = primes[K];
    auto f = convolve_prime<p>(a, b, len);
    // Garner. Guardar los digitos evita construir el entero completo en __int128.
    for (int j = 0; j < K; ++j) {
        U64 inv = power_mod<p>(primes[j], p - 2);
        for (int i = 0; i < len; ++i) {
            unsigned y = digits[j][i] % p;
            f[i] = (f[i] + p - y) * inv % p;
        }
    }
    digits.push_back(move(f));
    if constexpr (K < 4)
        if (bits > capacity[K]) append_digit<K + 1>(a, b, len, bits, digits);
}

inline int width(U64 x) { return x ? 64 - __builtin_clzll(x) : 0; }

// m = 0 se reserva para el anillo de enteros sin signo de 64 bits.
inline vector<U64> exact(const vector<U64> &a, const vector<U64> &b, U64 m) {
    if (a.empty() or b.empty()) return {};
    auto total = std::size(a) + std::size(b) - 1;
    if (total > (1u << 25)) throw length_error("FFT exact: n + m - 1 > 2^25");
    vector<U64> ans(total);
    auto small = min(std::size(a), std::size(b));
    if (small < 24) {
        for (int i = 0; i < int(std::size(a)); ++i)
            for (int j = 0; j < int(std::size(b)); ++j) {
                auto &x = ans[i + j];
                if (m) x = (U128(a[i]) * b[j] + x) % m;
                else x += a[i] * b[j];
            }
        return ans;
    }
    int len = 1;
    while (len < int(total)) len <<= 1;
    // Use one NTT when the target prime supports this transform length.
    vector<unsigned> direct;
    if (m == 998244353 and len <= (1 << 23))
        direct = convolve_prime<998244353>(a, b, len);
    else if (m == primes[0]) direct = convolve_prime<primes[0]>(a, b, len);
    else if (m == primes[1]) direct = convolve_prime<primes[1]>(a, b, len);
    else if (m == primes[2]) direct = convolve_prime<primes[2]>(a, b, len);
    else if (m == primes[3]) direct = convolve_prime<primes[3]>(a, b, len);
    else if (m == primes[4]) direct = convolve_prime<primes[4]>(a, b, len);
    if (not direct.empty()) {
        copy_n(direct.begin(), total, ans.begin());
        return ans;
    }
    int bits = width(*max_element(a.begin(), a.end())) + width(*max_element(b.begin(), b.end()))
               + width(small - 1);
    vector<vector<unsigned>> digits;
    append_digit<0>(a, b, len, bits, digits);
    int last = int(std::size(digits)) - 1;
    for (int i = 0; i < int(total); ++i) {
        U64 x = digits[last][i];
        if (m) {
            x %= m;
            for (int j = last - 1; j >= 0; --j) x = (U128(x) * primes[j] + digits[j][i]) % m;
        } else {
            for (int j = last - 1; j >= 0; --j) x = x * primes[j] + digits[j][i];
        }
        ans[i] = x;
    }
    return ans;
}

template <class T>
vector<U64> convert(const vector<T> &a, U64 m) {
    static_assert(is_integral_v<T> and sizeof(T) <= 8);
    vector<U64> v;
    v.reserve(std::size(a));
    for (auto x : a) {
        if (m and x < 0) {
            U64 rem = (0ULL - U64(x)) % m;
            v.push_back(rem ? m - rem : 0);
        } else v.push_back(m ? U64(x) % m : U64(x));
    }
    return v;
}
}  // namespace detail

// Modulo en tiempo de ejecucion, primo o compuesto. Incluye entradas negativas.
template <class T>
vector<U64> multiply_mod(const vector<T> &a, const vector<T> &b, U64 m) {
    if (not m) throw invalid_argument("Use multiply_u64 for 2^64");
    auto x = detail::convert(a, m);
    if (&a == &b) return detail::exact(x, x, m);
    return detail::exact(x, detail::convert(b, m), m);
}

template <class T>
vector<U64> multiply_u64(const vector<T> &a, const vector<T> &b) {
    if constexpr (is_same_v<T, U64>) return detail::exact(a, b, 0);
    auto x = detail::convert(a, 0);
    if (&a == &b) return detail::exact(x, x, 0);
    return detail::exact(x, detail::convert(b, 0), 0);
}

// Alternativa aproximada. Empaqueta una parte de a y una de b por FFT.
// Para exactitud garantizada usa multiply_mod.
template <class T>
vector<U64> multiply_mod_complex(const vector<T> &a, const vector<T> &b, U64 m) {
    if (not m) throw invalid_argument("Expected positive modulus");
    if (a.empty() or b.empty()) return {};
    auto total = std::size(a) + std::size(b) - 1;
    if (total > (1u << 25)) throw length_error("FFT length");
    auto x = detail::convert(a, m), y = detail::convert(b, m);
    int len = 1;
    while (len < int(total)) len <<= 1;
    int shift = clamp((numeric_limits<long double>::digits - 20 - __lg(len)) / 2, 4, 15);
    U64 mask = (1ULL << shift) - 1;
    int nx = (detail::width(*max_element(x.begin(), x.end())) + shift - 1) / shift;
    int ny = (detail::width(*max_element(y.begin(), y.end())) + shift - 1) / shift;
    vector<U64> ans(total);
    if (not nx or not ny) return ans;
    vector<vector<base>> f(max(nx, ny));
    for (int k = 0; k < max(nx, ny); ++k) {
        f[k].resize(len);
        for (int i = 0; i < int(std::size(x)); ++i) f[k][i].real((x[i] >> (k * shift)) & mask);
        for (int i = 0; i < int(std::size(y)); ++i) f[k][i].imag((y[i] >> (k * shift)) & mask);
        fft(f[k], false);
    }
    vector<base> c(len);
    for (int k = nx + ny - 2; k >= 0; --k) {
        fill(c.begin(), c.end(), base(0));
        for (int j = max(0, k + 1 - ny); j <= min(k, nx - 1); ++j) {
            auto &u = f[j], &v = f[k - j];
            for (int i = 0; i < len; ++i) {
                int r = (len - i) & (len - 1);
                c[i] += (u[i] + conj(u[r])) * (v[i] - conj(v[r])) * base(0, -0.25L);
            }
        }
        fft(c, true);
        for (int i = 0; i < int(total); ++i)
            ans[i] = ((U128(ans[i]) << shift) + U64(llroundl(c[i].real()))) % m;
    }
    return ans;
}

// Compatibilidad con Bostan. Cada coeficiente de multiply_big debe caber en long long.
inline void multiply_big(const vector<long long> &a, const vector<long long> &b, vector<long long> &res) {
    auto c = multiply_u64(a, b);
    res.resize(std::size(c));
    for (int i = 0; i < int(std::size(c)); ++i)
        res[i] = c[i] <= LLONG_MAX ? (long long)c[i] : -1 - (long long)(~c[i]);
}

inline void multiply_with_big_modulo(const vector<long long> &a, const vector<long long> &b,
                                     vector<long long> &res, long long m) {
    if (m <= 0) throw invalid_argument("Expected positive modulus");
    auto c = multiply_mod(a, b, m);
    res.assign(c.begin(), c.end());
}
inline auto &multiply_with_modulo = multiply_with_big_modulo;
inline auto &multiply = multiply_with_big_modulo;
}  // namespace FFT
