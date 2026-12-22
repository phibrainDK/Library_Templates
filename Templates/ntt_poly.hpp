// poly = Poly<Mint> (NTT_POLY_MOD fijo). dpoly = Poly<DMint> (DMint::set_mod(p)).
// Cambiar p invalida todos los residuos, polinomios y tablas dinamicos anteriores.
// La multiplicacion elige NTT, bloques o CRT. Los algoritmos de campo requieren p primo.
// C++17. Las FPS usan modulo primo. Recurrencias de 64 bits con fft.hpp.
#pragma once
#include <bits/stdc++.h>
using namespace std;

namespace ntt {
constexpr bool is_prime(unsigned p) {
    if (p < 2 or p % 2 == 0) return p == 2;
    for (unsigned i = 3; i <= p / i; i += 2)
        if (p % i == 0) return false;
    return true;
}
}

template <class T, class F = multiplies<T>, class I>
T power(T a, I n, F op = multiplies<T>(), T e = {1}) {
    assert(n >= 0);
    T res = e;
    while (n) {
        if (n & 1) res = op(res, a);
        if (n >>= 1) a = op(a, a);
    }
    return res;
}

namespace ntt {
template<unsigned P>
struct ModConfig {
    static constexpr unsigned modulus = P;
    static constexpr bool prime = is_prime(P);
};

// Barrett: floor(2^64 / p) subestima el cociente a lo sumo en una unidad.
template<>
struct ModConfig<0> {
private:
    inline static unsigned p = 998244353;
    inline static bool field = true;
    inline static uint64_t reciprocal = (static_cast<__uint128_t>(1) << 64) / 998244353;
public:
    inline static const unsigned &modulus = p;
    inline static const bool &prime = field;
    static void set_mod(int64_t m) {
        if (m < 2 or m > INT_MAX) throw invalid_argument("Expected 2 <= modulus <= INT_MAX");
        if (m == p) return;
        p = m;
        field = is_prime(p);
        reciprocal = (static_cast<__uint128_t>(1) << 64) / p;
    }
    static unsigned reduce(uint64_t x) {
        uint64_t q = (__uint128_t(x) * reciprocal) >> 64;
        uint64_t r = x - q * p;
        return r >= p ? r - p : r;
    }
};
} // namespace ntt

template <unsigned P = 998'244'353>
struct Modular : ntt::ModConfig<P> {
    using M = Modular;
    using ntt::ModConfig<P>::modulus;
    using ntt::ModConfig<P>::prime;
    static constexpr unsigned tag = P;
    unsigned v;
    Modular() : v(0) {}
    template<class I, enable_if_t<is_integral_v<I>, int> = 0>
    Modular(I a) {
        if constexpr (P == 0) {
            if constexpr (is_signed_v<I>) {
                if (a < 0) {
                    v = M::reduce(0 - uint64_t(a));
                    if (v) v = modulus - v;
                    return;
                }
            }
            v = M::reduce(uint64_t(a));
        } else if constexpr (is_signed_v<I>) {
            int64_t r = int64_t(a) % P;
            v = r < 0 ? r + P : r;
        } else v = a % P;
    }
    M operator-() const { return M() -= *this; }
    M &operator+=(M r) {
        if ((v += r.v) >= modulus) v -= modulus;
        return *this;
    }
    M &operator-=(M r) {
        if ((v += modulus - r.v) >= modulus) v -= modulus;
        return *this;
    }
    M &operator*=(M r) {
        if constexpr (P == 0) v = M::reduce(uint64_t(v) * r.v);
        else v = uint64_t(v) * r.v % P;
        return *this;
    }
    M &operator/=(M r) { return *this *= r.inv(); }
    M pow(uint64_t k) const { return power(*this, k); }
    M inv() const {
        if (!v) throw domain_error("Inverse of zero");
        if (prime) return pow(modulus - 2);
        long long a = v, b = modulus, x = 1, y = 0;
        while (b) {
            long long q = a / b;
            a -= q * b, swap(a, b);
            x -= q * y, swap(x, y);
        }
        if (a != 1) throw domain_error("Non-invertible residue");
        return M(x);
    }
    friend M operator+(M l, M r) { return l += r; }
    friend M operator-(M l, M r) { return l -= r; }
    friend M operator*(M l, M r) { return l *= r; }
    friend M operator/(M l, M r) { return l /= r; }
    friend bool operator==(M l, M r) { return l.v == r.v; }
    friend bool operator!=(M l, M r) { return l.v != r.v; }
    bool operator<(const M &rhs) const { return v < rhs.v; }
    optional<M> sqrt() const {
        if (!prime) throw domain_error("sqrt requires a prime modulus");
        if (v == 0) return 0;
        if (modulus == 2) return 1;
        if (pow((modulus - 1) >> 1) == modulus - 1) return nullopt;
        uint64_t Q = modulus - 1LL, m = 0, i;
        M zQ;
        while (!(Q & 1)) Q >>= 1, m++;
        for (int z = 1;; z++)
            if (M(z).pow((modulus - 1) >> 1) == modulus - 1) {
                zQ = M(z).pow(Q);
                break;
            }
        M t = pow(Q), R = pow((Q + 1) >> 1), r;
        for (;;) {
            if (t == 1) {
                r = R;
                break;
            }
            for (i = 1; M(t).pow(1 << i) != 1; i++)
                ;
            M b = M(zQ).pow(1 << (m - 1 - i));
            m = i, zQ = b * b, t = t * zQ, R = R * b;
        }
        return min(r, modulus - r);
    }
    friend ostream &operator<<(ostream &os, M a) { return os << a.v; }
    friend istream &operator>>(istream &is, M &a) {
        int64_t w;
        if (is >> w) a = M(w);
        return is;
    }
};

namespace ntt {
#ifdef NTT_POLY_MOD
constexpr int64_t mod = NTT_POLY_MOD;
#else
constexpr int64_t mod = 1000003;
#endif
using Mint = Modular<mod>;
using DynamicModular = Modular<0>;
using DMint = DynamicModular;


template <class V>
int length_of(const V &a) { return int(std::size(a)); }

template <unsigned Mod>
void ntt(vector<Modular<Mod>> &a, bool inverse) {
    using T = Modular<Mod>;
    const unsigned p = T::modulus;
    if (!T::prime) throw domain_error("NTT requires a prime field");
    int n = length_of(a);
    if (n <= 0 or (n & (n - 1)) or (p - 1) % n)
        throw invalid_argument("Unsupported NTT length");
    if (n == 1) return;
    static vector<T> dw(30), idw(30);
    static unsigned cached = 0;
    if (cached != p) {
        cached = p;
        T root = 2;
        while (power(root, (p - 1) / 2) == 1) root += 1;
        for (int i = 0; i + 1 < __builtin_ctz(p - 1); ++i) {
            dw[i] = -power(root, (p - 1) >> (i + 2));
            idw[i] = 1 / dw[i];
        }
    }
    if (not inverse) {
        for (int32_t m = n; m >>= 1;) {
            T w = 1;
            int32_t m2 = m << 1;
            for (int32_t s = 0, k = 0; s < n; s += m2) {
                for (int32_t i = s, j = s + m; i < s + m; ++i, ++j) {
                    auto x = a[i], y = a[j] * w;
                    if (x.v >= p) x.v -= p;
                    a[i].v = x.v + y.v, a[j].v = x.v + (p - y.v);
                    // here a[i] is not normalised
                }
                if (s + m2 < n) w *= dw[__builtin_ctz(++k)];
            }
        }
    } else {
        // La transformada directa permite residuos en [0,2p).
        for (auto &x : a) if (x.v >= p) x.v -= p;
        for (int32_t m = 1; m < n; m <<= 1) {
            T w = 1;
            int32_t m2 = m << 1;
            for (int32_t s = 0, k = 0; s < n; s += m2) {
                for (int32_t i = s, j = s + m; i < s + m; ++i, ++j) {
                    auto x = a[i], y = a[j];
                    a[i] = x + y, a[j].v = x.v + (p - y.v), a[j] *= w;
                }
                if (s + m2 < n) w *= idw[__builtin_ctz(++k)];
            }
        }
        auto inv = 1 / T(n);
        for (auto &&e : a) e *= inv;
    }
}

// Convierte solo el bloque que se va a transformar.
template <unsigned P, class V>
vector<Modular<P>> transform_block(const V &a, int start, int count, int len) {
    vector<Modular<P>> f(len);
    if constexpr (is_same_v<typename V::value_type, Modular<P>>)
        copy_n(a.begin() + start, count, f.begin());
    else
        for (int i = 0; i < count; ++i) f[i] = a[start + i].v;
    ntt(f, false);
    return f;
}

template <unsigned P, class V>
vector<Modular<P>> multiply_ntt(const V &a, const V &b, bool square, bool cyclic = false) {
    using T = Modular<P>;
    const int limit = 1 << __builtin_ctz(T::modulus - 1);
    int n = length_of(a), m = length_of(b), total = cyclic ? n : n + m - 1;
    assert(!cyclic or (n == m and n <= limit and !(n & (n - 1))));
    if (total <= limit) {
        int len = 1 << __lg(2u * total - 1);
        auto f = transform_block<P>(a, 0, n, len);
        if (square) {
            for (auto &x : f) x *= x;
        } else {
            auto g = transform_block<P>(b, 0, m, len);
            for (int i = 0; i < len; ++i) f[i] *= g[i];
        }
        ntt(f, true);
        f.resize(total);
        return f;
    }

    // Si un operando cabe entero, el otro puede usar bloques mas largos.
    int block = max(limit / 2, limit - min(n, m) + 1);
    int na = (n - 1) / block + 1, nb = (m - 1) / block + 1;
    vector<vector<T>> f(na), g(square ? 0 : nb);
    for (int i = 0; i < na; ++i)
        f[i] = transform_block<P>(a, i * block, min(block, n - i * block), limit);
    if (not square)
        for (int i = 0; i < nb; ++i)
            g[i] = transform_block<P>(b, i * block, min(block, m - i * block), limit);

    vector<T> ans(total), c(limit);
    // Una sola inversa para todos los pares con el mismo desplazamiento.
    for (int k = 0; k < na + nb - 1; ++k) {
        fill(c.begin(), c.end(), T(0));
        for (int i = max(0, k + 1 - nb); i <= min(k, na - 1); ++i) {
            int j = k - i;
            if (square and i > j) break;
            auto &u = f[i], &v = square ? f[j] : g[j];
            if (square and i != j) {
                for (int t = 0; t < limit; ++t) {
                    T x = u[t] * v[t];
                    c[t] += x + x;
                }
            } else {
                for (int t = 0; t < limit; ++t) c[t] += u[t] * v[t];
            }
        }
        ntt(c, true);
        int start = k * block;
        for (int t = 0; t < min(limit, total - start); ++t) ans[start + t] += c[t];
    }
    return ans;
}

constexpr unsigned crt_p = 469762049, crt_q = 2013265921, crt_r = 167772161;
template <unsigned Mod, class F>
vector<Modular<Mod>> combine_crt(int total, int terms, F product) {
    using T = Modular<Mod>;
    constexpr unsigned p = crt_p, q = crt_q, r = crt_r;
    using Q = Modular<q>;
    using R = Modular<r>;
    __int128 bound = (__int128)terms * (T::modulus - 1) * (T::modulus - 1);
    assert(bound < (__int128)p * q * r);
    auto x = product(integral_constant<unsigned, p>{});
    vector<T> ans(total);
    if (bound < p) {
        for (int i = 0; i < total; ++i) ans[i] = x[i].v;
        return ans;
    }
    auto y = product(integral_constant<unsigned, q>{});
    const Q ip = Q(p).inv();
    const T mp = p, mpq = mp * T(q);
    for (int i = 0; i < total; ++i) {
        y[i] = (y[i] - Q(x[i].v)) * ip;
        ans[i] = T(x[i].v) + mp * T(y[i].v);
    }
    if (bound < 1LL * p * q) return ans;
    auto z = product(integral_constant<unsigned, r>{});
    const R ipq = (R(p) * R(q)).inv();
    for (int i = 0; i < total; ++i) {
        R digit = (z[i] - R(x[i].v) - R(p) * R(y[i].v)) * ipq;
        ans[i] += mpq * T(digit.v);
    }
    return ans;
}

template <unsigned Mod>
vector<Modular<Mod>> multiply_crt(const vector<Modular<Mod>> &a, const vector<Modular<Mod>> &b, bool square,
                                 bool cyclic = false) {
    int n = length_of(a), m = length_of(b), total = cyclic ? n : n + m - 1;
    int terms = cyclic ? count_if(a.begin(), a.end(), [](auto x) { return x.v != 0; }) : min(n, m);
    return combine_crt<Mod>(total, terms, [&](auto p) {
        return multiply_ntt<decltype(p)::value>(a, b, square, cyclic);
    });
}

template <unsigned Mod>
vector<Modular<Mod>> operator*(const vector<Modular<Mod>> &a, const vector<Modular<Mod>> &b) {
    static_assert(Mod == 0 or (Mod >= 2 and Mod <= INT_MAX));
    if (a.empty() or b.empty()) return {};
    int n = length_of(a), m = length_of(b);
    if (min(n, m) < 30) {
        vector<Modular<Mod>> ans(n + m - 1);
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < m; ++j) ans[i + j] += a[i] * b[j];
        return ans;
    }
    bool square = &a == &b or a == b;
    const int limit = 1 << __builtin_ctz(Modular<Mod>::modulus - 1);
    if (limit >= 64 and Modular<Mod>::prime) {
        // Evita el coste cuadratico en el numero de bloques para primos con pocas raices.
        if (n + m - 1 <= 8LL * limit) return multiply_ntt<Mod>(a, b, square);
    }
    return multiply_crt(a, b, square);
}

}  // namespace ntt

using mint = ntt::Mint;
using namespace ntt;

template<class Mint>
struct Poly {
    vector<Mint> a;
    Poly(vector<Mint> &&v) : a(move(v)) { normalize(); }
    inline void normalize() {
        while ((int)a.size() and a.back() == 0) a.pop_back();
    }
    template <class... Args>
    Poly(Args... args) : a(args...) {
        normalize();
    }
    Poly(const initializer_list<Mint> &x) : a(x.begin(), x.end()) { normalize(); }
    int size() const { return (int)a.size(); }
    inline Mint coef(const int i) const { return (0 <= i and i < size()) ? a[i] : Mint(0); }
    Mint operator[](const int i) { return coef(i); }
    bool is_zero() const { return a.empty(); }
    Poly operator+(const Poly &x) const {
        int n = max(size(), x.size());
        vector<Mint> ans(n);
        for (int i = 0; i < n; i++) ans[i] = coef(i) + x.coef(i);
        while ((int)ans.size() and ans.back() == 0) ans.pop_back();
        return ans;
    }
    Poly operator-(const Poly &x) const {
        int n = max(size(), x.size());
        vector<Mint> ans(n);
        for (int i = 0; i < n; i++) ans[i] = coef(i) - x.coef(i);
        while ((int)ans.size() and ans.back() == 0) ans.pop_back();
        return ans;
    }
    Poly operator*(const Poly &b) const {
        Poly ans;
        ans.a = a * b.a;
        ans.normalize();
        return ans;
    }
    Poly operator*(const Mint &x) const {
        int n = size();
        vector<Mint> ans(n);
        for (int i = 0; i < n; i++) ans[i] = a[i] * x;
        return ans;
    }
    Poly operator/(const Mint &x) const { return (*this) * x.inv(); }
    Poly &operator+=(const Poly &x) { return *this = (*this) + x; }
    Poly &operator-=(const Poly &x) { return *this = (*this) - x; }
    Poly &operator*=(const Poly &x) { return *this = (*this) * x; }
    Poly &operator*=(const Mint &x) { return *this = (*this) * x; }
    Poly &operator/=(const Mint &x) { return *this = (*this) / x; }
    Poly mod_xk(int k) const { return {a.begin(), a.begin() + min(k, size())}; }  // modulo by x^k
    Poly mul_xk(int k) const {
        assert(k >= 0);
        if (is_zero()) return {};
        Poly ans(*this);
        ans.a.insert(ans.a.begin(), k, 0);
        return ans;
    }
    Poly mul_xk2(long long k, int n) const {
        assert(k >= 0);
        if (k >= n) return {};
        return mod_xk(n - int(k)).mul_xk(int(k));
    }
    Poly div_xk(int k) const {  // divide by x^k
        return vector<Mint>(a.begin() + min(k, (int)a.size()), a.end());
    }
    Poly substr(int l, int r) const {  // return mod_xk(r).div_xk(l)
        l = min(l, size());
        r = min(r, size());
        return vector<Mint>(a.begin() + l, a.begin() + r);
    }
    Poly reverse_it(int n, bool rev = 0) const {  // reverses and leaves only n terms
        Poly ans(*this);
        if (rev) {  // if rev = 1 then tail goes to head
            ans.a.resize(max(n, (int)ans.a.size()));
        }
        reverse(ans.a.begin(), ans.a.end());
        return ans.mod_xk(n);
    }
    Poly differantiate() const {
        int n = size();
        if (!n) return {};
        vector<Mint> ans(n - 1);
        for (int i = 1; i < size(); i++) ans[i - 1] = coef(i) * i;
        return ans;
    }
    Poly integrate() const {
        int n = size();
        if (!Mint::prime or n >= int(Mint::modulus)) throw domain_error("FPS integration requires prime p > degree + 1");
        vector<Mint> ans(n + 1);
        if (n) ans[1] = 1;
        for (int i = 2; i <= n; ++i) ans[i] = -Mint(Mint::modulus / i) * ans[Mint::modulus % i];
        for (int i = 1; i <= n; ++i) ans[i] *= a[i - 1];
        return ans;
    }
    Poly compose(const Poly &g, int n) const;
    vector<Mint> power_projection(const vector<Mint> &w) const;
    Poly revert(int n) const;
    // [x^n] y, y = x * (*this)(y).
    Mint lagrange(int n) const {
        assert(n > 0 and n < int(Mint::modulus));
        return pow(n, n).coef(n - 1) / n;
    }
    // y' = (*this) y + b, y(0) = c.
    Poly ode(const Poly &b, Mint c, int n) const {
        if (n <= 0) return {};
        Poly e = mod_xk(n - 1).integrate().exp(n);
        return (e * ((b * e.inverse(n)).mod_xk(n - 1).integrate() + Poly{c})).mod_xk(n);
    }
    // F(x,y)=0. eval(y,k) devuelve {F, dF/dy} modulo x^k.
    template <class F>
    static Poly implicit(Mint y0, int n, F eval) {
        Poly y{y0};
        for (int h = 1; h < n; h *= 2) {
            int k = min(2 * h, n);
            auto [f, df] = eval(y, k);
            y -= (f.div_xk(h) * df.inverse(k - h)).mod_xk(k - h).mul_xk(h);
        }
        return y.mod_xk(n);
    }
    Poly inverse(int n) const {  // 1 / p(x) % x^n, O(nlogn)
        if (n <= 0) return {};
        if (coef(0) == 0) throw domain_error("FPS inverse: f[0] = 0");
        Poly ans{Mint(1) / a[0]};
        for (int i = 1; i < n; i *= 2) { ans = (ans * Mint(2) - ans * ans * mod_xk(2 * i)).mod_xk(2 * i); }
        return ans.mod_xk(n);
    }
    pair<Poly, Poly> divmod_slow(const Poly &b) const {  // when divisor or quotient is small
        if (b.is_zero()) throw domain_error("Division by zero polynomial");
        vector<Mint> A(a);
        vector<Mint> ans;
        if (size() < b.size()) return {Poly{}, *this};
        Mint inv = b.a.back().inv();
        while (A.size() >= b.a.size()) {
            ans.push_back(A.back() * inv);
            if (ans.back() != Mint(0)) {
                for (size_t i = 0; i < b.a.size(); i++) { A[A.size() - i - 1] -= ans.back() * b.a[b.a.size() - i - 1]; }
            }
            A.pop_back();
        }
        reverse(ans.begin(), ans.end());
        return {ans, A};
    }
    pair<Poly, Poly> divmod(const Poly &b) const {  // returns quotient and remainder of a mod b
        if (size() < b.size()) return {Poly{0}, *this};
        int d = size() - b.size();
        if (min(d, b.size()) < 250) return divmod_slow(b);
        Poly D = (reverse_it(d + 1) * b.reverse_it(d + 1).inverse(d + 1)).mod_xk(d + 1).reverse_it(d + 1, 1);
        return {D, *this - (D * b)};
    }
    Poly operator/(const Poly &t) const { return divmod(t).first; }
    Poly operator%(const Poly &t) const { return divmod(t).second; }
    Poly &operator/=(const Poly &t) { return *this = divmod(t).first; }
    Poly &operator%=(const Poly &t) { return *this = divmod(t).second; }
    Poly log(int n) const {  // ln p(x) mod x^n
        if (n <= 0) return {};
        if (coef(0) != 1) throw domain_error("FPS log: f[0] != 1");
        if (n == 1) return {};
        return (mod_xk(n).differantiate() * inverse(n - 1)).mod_xk(n - 1).integrate();
    }
    Poly exp(int n) const {
        if (n <= 0) return {};
        if (coef(0) != 0) throw domain_error("FPS exp: f[0] != 0");
        if (is_zero()) return {1};
        Poly ans{1};
        for (int i = 1; i < n; i *= 2) {
            int k = min(n, 2 * i);
            Poly c = ans.log(k).div_xk(i) - substr(i, k);
            ans -= (ans * c).mod_xk(k - i).mul_xk(i);
        }
        return ans;
    }
    Poly pow(long long k, int n) const {  // potencia binaria mod x^n
        assert(k >= 0);
        if (n <= 0) return {};
        if (!k) return {1};
        if (is_zero()) return *this;
        Poly ans({1}), b = mod_xk(n);
        while (k) {
            if (k & 1) ans = (ans * b).mod_xk(n);
            k >>= 1;
            if (k) b = (b * b).mod_xk(n);
        }
        return ans;
    }
    int leading_xk() const {  // minimum i such that C[i] > 0
        if (is_zero()) return 1000000000;
        int res = 0;
        while (res < size() and a[res] == Mint(0)) res++;
        return res;
    }
    Poly pow2(long long k, int n) const {  // p(x)^k mod x^n
        assert(k >= 0);
        if (n <= 0) return {};
        if (!k) return {1};
        if (is_zero()) return *this;
        if (k == 1) return mod_xk(n);
        int i = leading_xk();
        // Si i*k >= n no queda ningun termino. Comparar antes de multiplicar.
        if (i == size() or i > (n - 1) / k) return {};
        int shift = int(i * k), len = n - shift;
        Mint j = a[i];
        Poly t = substr(i, i + len) / j;
        if (t.size() == 1) return Poly{j.pow(k)}.mul_xk(shift);
        return ((t.log(len) * Mint(k)).exp(len) * j.pow(k)).mul_xk(shift);
    }
    Poly root(int n, int k = 2) const {  // kth root of p(x) mod x^n
        if (k <= 0) throw domain_error("FPS root: k <= 0");
        if (n <= 0 or is_zero()) return {};
        if (k == 1) return mod_xk(n);
        if (k % Mint::modulus == 0 or a[0] != 1) throw domain_error("FPS root: expected f[0]=1 and invertible k");
        Poly q({1});
        for (int i = 1; i < n; i <<= 1) {
            if (k == 2)
                q += mod_xk(2 * i) * q.inverse(2 * i);
            else
                q = q * Mint(k - 1) + mod_xk(2 * i) * q.inverse(2 * i).pow(k - 1, 2 * i);
            q = q.mod_xk(2 * i) / Mint(k);
        }
        return q.mod_xk(n);
    }
    Poly mulx(Mint x) {  // component-wise multiplication with x^k
        Mint cur = 1;
        Poly ans(*this);
        for (int i = 0; i < size(); i++) ans.a[i] *= cur, cur *= x;
        ans.normalize();
        return ans;
    }
    Poly mulx_sq(Mint x) {  // component-wise multiplication with x^{k^2}
        Mint cur = x, total = 1, xx = x * x;
        Poly ans(*this);
        for (int i = 0; i < size(); i++) ans.a[i] *= total, total *= cur, cur *= xx;
        ans.normalize();
        return ans;
    }
    vector<Mint> chirpz_even(Mint z, int n) {  // P(1), P(z^2), P(z^4), ..., P(z^2(n-1))
        if (n <= 0) return {};
        int m = size() - 1;
        if (is_zero()) return vector<Mint>(n, 0);
        if (z == 0) {
            vector<Mint> ans(n, a[0]);
            ans[0] = eval(Mint(1));
            return ans;
        }
        vector<Mint> vv(m + n);
        Mint iz = z.inv(), zz = iz * iz, cur = iz, total = 1;
        for (int i = 0; i <= max(n - 1, m); i++) {
            if (i <= m) vv[m - i] = total;
            if (i < n) vv[m + i] = total;
            total *= cur;
            cur *= zz;
        }
        Poly w = (mulx_sq(z) * vv).substr(m, m + n).mulx_sq(z);
        vector<Mint> ans(n);
        for (int i = 0; i < n; i++) ans[i] = w[i];
        return ans;
    }
    // O(nlogn)
    vector<Mint> chirpz(Mint z, int n) {  // P(1), P(z), P(z^2), ..., P(z^(n-1))
        auto even = chirpz_even(z, (n + 1) / 2);
        auto odd = mulx(z).chirpz_even(z, n / 2);
        vector<Mint> ans(n);
        for (int i = 0; i < n / 2; i++) {
            ans[2 * i] = even[i];
            ans[2 * i + 1] = odd[i];
        }
        if (n % 2 == 1) ans[n - 1] = even.back();
        return ans;
    }
    Poly shift_it(int m, const vector<Poly> &pw) const {
        if (size() <= 1) return *this;
        while (m >= size()) m /= 2;
        Poly q(a.begin() + m, a.end());
        return q.shift_it(m, pw) * pw[m] + mod_xk(m).shift_it(m, pw);
    };
    // p(x + c), o la matriz transpuesta aplicada a los pesos de una proyeccion.
    static vector<Mint> taylor(vector<Mint> v, Mint c, bool transpose) {
        int n = ntt::length_of(v);
        assert(n > 0);
        if (n > int(Mint::modulus)) throw length_error("Taylor: n > modulus");
        vector<Mint> fact(n, 1), kernel(n, 1);
        for (int i = 1; i < n; ++i) fact[i] = fact[i - 1] * i;
        Mint inv = fact.back().inv();
        for (int i = n - 1; i >= 0; --i) {
            kernel[i] = inv;
            v[i] *= transpose ? inv : fact[i];
            if (!transpose) fact[i] = inv;
            inv *= i;
        }
        Mint pw = 1;
        for (auto &x : kernel) x *= pw, pw *= c;
        if (!transpose) reverse(v.begin(), v.end());
        v = v * kernel;
        v.resize(n);
        if (!transpose) reverse(v.begin(), v.end());
        for (int i = 0; i < n; ++i) v[i] *= fact[i];
        return v;
    }
    Poly shift(Mint a) const {
        int n = size();
        if (n <= 1 or a == 0) return *this;
        if (n <= int(Mint::modulus)) return taylor(this->a, a, false);
        vector<Poly> pw(n);
        pw[0] = Poly({1});
        pw[1] = Poly({a, 1});
        int i = 2;
        for (; i < n; i *= 2) pw[i] = pw[i / 2] * pw[i / 2];
        return shift_it(i, pw);
    }
    Mint eval(Mint x) {  // evaluates in single point x
        Mint ans(0);
        for (int i = size() - 1; i >= 0; i--) {
            ans *= x;
            ans += a[i];
        }
        return ans;
    }
    Poly build(vector<Poly> &ans, int v, int l, int r, const vector<Mint> &vec) {  // builds evaluation tree for (x-a1)(x-a2)...(x-an)
        if (l == r) return ans[v] = Poly({-vec[l], 1});
        int mid = (l + r) >> 1;
        return ans[v] = build(ans, 2 * v, l, mid, vec) * build(ans, 2 * v + 1, mid + 1, r, vec);
    }
    vector<Mint> eval(vector<Poly> &tree, int v, int l, int r, vector<Mint> &vec) {  // auxiliary evaluation function
        if (l == r) return {eval(vec[l])};
        int mid = (l + r) >> 1;
        auto A = (*this % tree[2 * v]).eval(tree, 2 * v, l, mid, vec);
        auto B = (*this % tree[2 * v + 1]).eval(tree, 2 * v + 1, mid + 1, r, vec);
        A.insert(A.end(), B.begin(), B.end());
        return A;
    }
    // O(nlog^2n)
    vector<Mint> eval(vector<Mint> x) {  // evaluate polynomial in (x_0, ..., x_n-1)
        int n = x.size();
        if (!n or is_zero()) return vector<Mint>(n, Mint(0));
        vector<Poly> tree(4 * n);
        build(tree, 1, 0, n - 1, x);
        return eval(tree, 1, 0, n - 1, x);
    }
    // Sum C(n,i) for 0 <= i <= m per query. Prime modulus, m < modulus.
    template <class N = long long, class K = int>
    static vector<Mint> binomial_prefix(const vector<pair<N, K>> &queries);
    // P(x[i]) = y[i], grado < n. Los x[i] deben ser distintos modulo mod.
    static Poly interpolate(const vector<Mint> &x, const vector<Mint> &y) {
        int n = ntt::length_of(x);
        if (n != ntt::length_of(y)) throw invalid_argument("interpolate: size mismatch");
        if (!n) return {};
        vector<Poly> tree(4 * n);
        auto df = Poly{}.build(tree, 1, 0, n - 1, x).differantiate();
        return df.interpolate(tree, 1, 0, n - 1, 0, n - 1, y);
    }
    Poly interpolate(vector<Poly> &tree, int v, int l, int r, int ly, int ry, const vector<Mint> &y) {  // auxiliary interpolation function
        if (l == r) return {y[ly] / a[0]};
        int mid = (l + r) >> 1;
        int midy = (ly + ry) >> 1;
        auto A = (*this % tree[2 * v]).interpolate(tree, 2 * v, l, mid, ly, midy, y);
        auto B = (*this % tree[2 * v + 1]).interpolate(tree, 2 * v + 1, mid + 1, r, midy + 1, ry, y);
        return A * tree[2 * v + 1] + B * tree[2 * v];
    }
    // nullopt si no existe, Poly{} si f = 0 mod x^n.
    optional<Poly> sqrt(int n = -1) const {
        if (n < 0) n = size();
        int d = 0, m = min(n, size());
        while (d < m and a[d] == 0) ++d;
        if (d == m) return Poly{};
        if (d & 1) return nullopt;
        if (Mint::modulus == 2) {
            vector<Mint> v((m + 1) / 2);
            for (int i = d; i < m; ++i) {
                if ((i & 1) and a[i] != 0) return nullopt;
                if (!(i & 1)) v[i / 2] = a[i];
            }
            return Poly(move(v));
        }
        auto s = a[d].sqrt();
        if (!s) return nullopt;
        int len = n - d;
        vector<int> nz;
        for (int i = d + 1; i < m and ntt::length_of(nz) <= 16; ++i)
            if (a[i] != 0) nz.push_back(i - d);
        if (nz.empty()) return Poly{*s}.mul_xk(d / 2);
        if (ntt::length_of(nz) <= 16 and len <= int(Mint::modulus)) {
            // f = x^d F, g^2 = F. Usar 2 F g' = F' g para series dispersas.
            vector<Mint> g(len), inv(len);
            g[0] = *s;
            inv[1] = 1;
            Mint scale = Mint(1) / (a[d] + a[d]);
            for (int i = 1; i < len; ++i) {
                if (i > 1) inv[i] = -Mint(Mint::modulus / i) * inv[Mint::modulus % i];
                for (auto j : nz) {
                    if (j > i) break;
                    g[i] += Mint(3 * j - 2 * i) * a[d + j] * g[i - j];
                }
                g[i] *= inv[i] * scale;
            }
            return Poly(move(g)).mul_xk(d / 2);
        }
        Poly f = substr(d, m) / a[d];
        return (f.root(len) * s.value()).mul_xk(d / 2);
    }
    int deg() const { return size() - 1; }
    Poly monic() const { return is_zero() or a.back() == 1 ? *this : *this / a.back(); }
    Poly gcd(Poly b) const; // monico, O(M(n) log n) con Half-GCD
    Poly pow_mod(uint64_t k, const Poly &f) const; // modulo f, no x^n
    Poly composition_mod(const Poly &g, const Poly &f) const; // (*this)(g) % f
    vector<Mint> roots() const; // distintas, orden arbitrario
    vector<pair<Poly, int>> factorize() const; // (irreducible monico, multiplicidad), omite la unidad
};

using poly = Poly<Mint>;
using dpoly = Poly<DMint>;

namespace ntt {
template<class Mint>
struct PolyOps {
    using poly = Poly<Mint>;
    struct GcdMatrix {
        poly a{1}, b, c, d{1};
        pair<poly, poly> apply(const poly &x, const poly &y) const {
            return {a * x + b * y, c * x + d * y};
        }
        void step(const poly &q) {
            a -= q * c;
            b -= q * d;
            swap(a, c);
            swap(b, d);
        }
        GcdMatrix operator*(const GcdMatrix &r) const {
            return {a * r.a + b * r.c, a * r.b + b * r.d,
                    c * r.a + d * r.c, c * r.b + d * r.d};
        }
    };

    // deg(x) > deg(y). Detiene Euclides justo al cruzar la mitad del grado.
    static GcdMatrix half_gcd(poly x, poly y) {
        int m = x.size() / 2;
        GcdMatrix r;
        if (y.deg() < m) return r;
        if (m < 96) {
            while (y.deg() >= m) {
                auto [q, rem] = x.divmod(y);
                r.step(q);
                x = move(y);
                y = move(rem);
            }
            return r;
        }
        r = half_gcd(x.div_xk(m), y.div_xk(m));
        tie(x, y) = r.apply(x, y);
        if (y.deg() < m) return r;
        auto [q, rem] = x.divmod(y);
        r.step(q);
        if (rem.deg() < m) return r;
        int shift = 2 * m - y.deg();
        return half_gcd(y.div_xk(shift), rem.div_xk(shift)) * r;
    }

    // Convolucion ciclica con un operando fijo. Guarda su transformada en cada primo.
    struct FixedProduct {
        vector<Mint> direct;
        tuple<vector<Modular<crt_p>>, vector<Modular<crt_q>>, vector<Modular<crt_r>>> caches;
        template<unsigned P>
        static vector<Modular<P>> product(const poly &x, const poly &y, int len, vector<Modular<P>> &cache) {
            if (cache.empty()) cache = transform_block<P>(y.a, 0, y.size(), len);
            auto v = transform_block<P>(x.a, 0, x.size(), len);
            for (int i = 0; i < len; ++i) v[i] *= cache[i];
            ntt(v, true);
            return v;
        }
        vector<Mint> mul(const poly &x, const poly &y, int len, int take) {
            if (Mint::prime) {
                if ((Mint::modulus - 1) % len == 0) {
                    auto v = product(x, y, len, direct);
                    v.resize(take);
                    return v;
                }
            }
            if (len > (1 << 24)) {
                auto v = (x * y).a;
                v.resize(2 * len);
                for (int i = 0; i < take; ++i) v[i] += v[i + len];
                v.resize(take);
                return v;
            }
            return combine_crt<Mint::tag>(take, len, [&](auto p) {
                using V = vector<Modular<decltype(p)::value>>;
                return product(x, y, len, std::get<V>(caches));
            });
        }
    };

    // Reutiliza la inversa del divisor invertido en todos los productos modulo f.
    struct PolyReducer {
        poly f, inv, folded;
        FixedProduct reciprocal, divisor;
        int n;
        explicit PolyReducer(const poly &g) : f(g.monic()), n(f.deg()) {
            if (n < 0) throw domain_error("Zero polynomial modulus");
        }
        poly reduce(poly x) {
            if (x.deg() < n) return x;
            if (!n) return {};
            int k = x.size() - n;
            if (k > n) return x % f;
            if (k < 96 or n < (Mint::modulus == 998244353 ? 160 : 384)) {
                while (x.deg() >= n) {
                    Mint t = x.a.back();
                    int j = x.deg() - n;
                    x.a.pop_back();
                    if (t != 0)
                        for (int i = 0; i < n; ++i) x.a[i + j] -= t * f.a[i];
                }
                x.normalize();
                return x;
            }
            int len = 2 << __lg(n - 1);
            if (inv.is_zero()) {
                inv = f.reverse_it(n).inverse(n);
                folded = n == len ? f.mod_xk(n) + poly{1} : f;
            }
            auto q = reciprocal.mul(x.reverse_it(k), inv, 2 * len, k);
            reverse(q.begin(), q.end());
            auto low = divisor.mul(poly(move(q)), folded, len, n);
            // Los terminos altos de q*f coinciden con los de x y se cancelan.
            for (int i = 0; i < n; ++i) low[i] = x.a[i] + x.coef(i + len) - low[i];
            return poly(move(low));
        }
        poly power_mod(poly x, uint64_t k) {
            if (!n) return {};
            x = reduce(move(x));
            if (!k) return poly{1};
            poly r = x;
            for (int i = 62 - __builtin_clzll(k); i >= 0; --i) {
                r = reduce(r * r);
                if (k >> i & 1) r = reduce(r * x);
            }
            return r;
        }
    };

    using CoeffMatrix = vector<vector<Mint>>;

    // Strassen por bloques. Las columnas son coeficientes de x.
    static CoeffMatrix block_product(const CoeffMatrix &a, const CoeffMatrix &b) {
        int n = length_of(a), k = length_of(b), m = length_of(b[0]), h = n / 2;
        CoeffMatrix c(n, vector<Mint>(m));
        if (min(n, k) <= 128 or n % 2 or k % 2 or m % 2) {
            const int batch = min<uint64_t>(128, UINT64_MAX / (Mint::modulus - 1) / (Mint::modulus - 1));
            vector<uint64_t> sum(m);
            for (int i = 0; i < n; ++i) {
                for (int l = 0; l < k; l += batch) {
                    fill(sum.begin(), sum.end(), 0);
                    for (int r = l; r < min(k, l + batch); ++r) {
                        uint64_t t = a[i][r].v;
                        if (t) for (int j = 0; j < m; ++j) sum[j] += t * b[r][j].v;
                    }
                    for (int j = 0; j < m; ++j) c[i][j] += Mint(sum[j]);
                }
            }
            return c;
        }
        int w = m / 2;
        auto part = [](const CoeffMatrix &x, int u, int v = -1, int sign = 1) {
            int h = length_of(x) / 2, d = length_of(x[0]) / 2;
            CoeffMatrix y(h, vector<Mint>(d));
            for (int i = 0; i < h; ++i) for (int j = 0; j < d; ++j) {
                Mint t = x[i + u / 2 * h][j + u % 2 * d];
                if (v >= 0) {
                    Mint z = x[i + v / 2 * h][j + v % 2 * d];
                    t += sign == 1 ? z : -z;
                }
                y[i][j] = t;
            }
            return y;
        };
        auto add = [&](const CoeffMatrix &p, int u, int sign = 1) {
            for (int i = 0; i < h; ++i) for (int j = 0; j < w; ++j)
                c[i + u / 2 * h][j + u % 2 * w] += sign == 1 ? p[i][j] : -p[i][j];
        };
        auto p = block_product(part(a, 0, 3), part(b, 0, 3));
        add(p, 0); add(p, 3);
        p = block_product(part(a, 2, 3), part(b, 0));
        add(p, 2); add(p, 3, -1);
        p = block_product(part(a, 0), part(b, 1, 3, -1));
        add(p, 1); add(p, 3);
        p = block_product(part(a, 3), part(b, 2, 0, -1));
        add(p, 0); add(p, 2);
        p = block_product(part(a, 0, 1), part(b, 3));
        add(p, 0, -1); add(p, 1);
        add(block_product(part(a, 2, 0, -1), part(b, 0, 1)), 3);
        add(block_product(part(a, 1, 3, -1), part(b, 2, 3)), 0);
        return c;
    }

    // Brent-Kung. Reutiliza las potencias pequenas al componer con el mismo g.
    struct ModularComposition {
        PolyReducer &red;
        int k, rows;
        poly jump;
        CoeffMatrix powers;
        ModularComposition(PolyReducer &r, poly g, int len, int uses = 1) : red(r) {
            // k productos iniciales y ceil(len/k)-1 por evaluacion.
            k = min(len, int(ceil(sqrt(double(len) * min(uses, 16)))));
            rows = (len + k - 1) / k;
            int align = 1;
            while (min(k, rows) > 128 * align) align *= 2;
            k = (k + align - 1) / align * align;
            rows = (rows + align - 1) / align * align;
            int width = (r.n + align - 1) / align * align;
            g = r.reduce(move(g));
            jump = poly{1};
            for (int i = 0; i < k; ++i) {
                powers.push_back(jump.a);
                powers.back().resize(width);
                jump = r.reduce(jump * g);
            }
        }
        poly eval(const poly &a) const {
            if (a.size() > int64_t(rows) * k) throw invalid_argument("Composition input too large");
            CoeffMatrix coeff(rows, vector<Mint>(k));
            for (int i = 0; i < a.size(); ++i) coeff[i / k][i % k] = a.a[i];
            auto blocks = block_product(coeff, powers);
            poly ans;
            for (int i = rows - 1; i >= 0; --i) {
                if (!ans.is_zero()) ans = red.reduce(ans * jump);
                ans += poly(move(blocks[i]));
            }
            return ans;
        }
    };

    struct PolyFactorization {
        vector<pair<poly, int>> factors;
        mt19937 gen{random_device{}()};

        // Tr(a) en cada F_{p^d}. T_{2k} = T_k + T_k(x^{p^k}).
        poly tracer(poly a, int d, PolyReducer &red) {
            if (d == 1) return a;
            poly t = a;
            if (d <= 8 or (d - 1.) * (1 + int(__lg(Mint::modulus))) < 6 * std::sqrt(red.n) * __lg(d)) {
                for (int i = 1; i < d; ++i) t = red.power_mod(t, Mint::modulus) + a;
                return t;
            }
            poly h = red.power_mod(poly{0, 1}, Mint::modulus);
            for (int i = __lg(d) - 1; i >= 0; --i) {
                ModularComposition jump(red, h, red.n, i ? 2 : 1);
                t += jump.eval(t);
                if (i) h = jump.eval(h);
                if (d >> i & 1) {
                    t = red.power_mod(t, Mint::modulus) + a;
                    if (i) h = red.power_mod(h, Mint::modulus);
                }
            }
            return t;
        }

        // Cantor-Zassenhaus con traza. Para p=2 la traza ya es un bit.
        void equal_degree(const poly &f, int d, int mult) {
            if (f.deg() == d) {
                factors.emplace_back(f, mult);
                return;
            }
            PolyReducer red(f);
            uniform_int_distribution<unsigned> pick(0, Mint::modulus - 1);
            poly g;
            do {
                vector<Mint> v(red.n);
                for (auto &x : v) x = pick(gen);
                poly t = tracer(poly(move(v)), d, red);
                if (Mint::modulus != 2) t = red.power_mod(t, (Mint::modulus - 1) / 2) - poly{1};
                g = f.gcd(t);
            } while (!g.deg() or g.deg() == red.n);
            equal_degree(g, d, mult);
            equal_degree(f / g, d, mult);
        }

        // DDF por intervalos. H_j - h_i detecta grados que dividen j*k-i.
        void distinct_degree(poly f, int mult) {
            const poly x{0, 1};
            int n = f.deg(), k = max(1, int(std::sqrt(n / 2)));
            // Si la tabla de potencias crece demasiado, usa Frobenius secuencial.
            // Asi la DDF tambien tiene una ruta de memoria lineal.
            bool sequential = 5LL * n * k > (1 << 25);
            if (sequential) k = n / 2;
            PolyReducer red(f);
            vector<poly> baby{x};
            poly h = x;
            for (int d = 1; d <= k and 2 * d <= f.deg(); ++d) {
                h = red.power_mod(h, Mint::modulus);
                poly g = f.gcd(h - x);
                if (g.deg()) {
                    equal_degree(g, d, mult);
                    f /= g;
                    if (2 * (d + 1) > f.deg()) break;
                    red = PolyReducer(f);
                    h %= f;
                }
                if (!sequential and d < k) baby.push_back(h);
            }
            if (2 * (k + 1) <= f.deg()) {
                ModularComposition jump(red, h, red.n, f.deg() / (2 * k));
                for (int lo = k + 1; 2 * lo <= f.deg(); lo += k) {
                    h = jump.eval(h);
                    poly prod{1};
                    for (int i = 0; i < k; ++i)
                        prod = red.reduce(prod * (h - baby[i]));
                    poly group = f.gcd(prod);
                    if (!group.deg()) continue;
                    f /= group;
                    for (int i = k - 1; i >= 0 and group.deg(); --i) {
                        int d = lo + k - 1 - i;
                        poly g = group.gcd(h - baby[i]);
                        if (g.deg()) {
                            equal_degree(g, d, mult);
                            group /= g;
                        }
                    }
                }
            }
            if (f.deg() > 0) factors.emplace_back(move(f), mult);
        }

        // Yun en caracteristica positiva. El resto es una potencia p-esima.
        void square_free(const poly &f, int mult) {
            if (f.deg() <= 0) return;
            poly c = f.gcd(f.differantiate()), w = f / c;
            for (int i = 1; w.deg(); ++i) {
                poly y = w.gcd(c);
                if (w.deg() > y.deg()) distinct_degree(w / y, mult * i);
                w = move(y);
                c /= w;
            }
            if (c.deg()) {
                vector<Mint> v;
                for (int64_t i = 0; i < c.size(); i += Mint::modulus) v.push_back(c.a[i]);
                square_free(poly(move(v)), mult * Mint::modulus);
            }
        }
    };
};

// Nombres originales para la configuracion estatica.
using GcdMatrix = PolyOps<Mint>::GcdMatrix;
using FixedProduct = PolyOps<Mint>::FixedProduct;
using PolyReducer = PolyOps<Mint>::PolyReducer;
using ModularComposition = PolyOps<Mint>::ModularComposition;
using PolyFactorization = PolyOps<Mint>::PolyFactorization;
using CoeffMatrix = PolyOps<Mint>::CoeffMatrix;
inline CoeffMatrix block_product(const CoeffMatrix &a, const CoeffMatrix &b) {
    return PolyOps<Mint>::block_product(a, b);
}
template<class T>
auto half_gcd(Poly<T> x, Poly<T> y) {
    return PolyOps<T>::half_gcd(move(x), move(y));
}
} // namespace ntt

// Offline binomial prefixes by polynomial remainders.
// https://www.cnblogs.com/zkyJuruo/p/16995141.html
template <class Mint>
template <class N, class K>
vector<Mint> Poly<Mint>::binomial_prefix(const vector<pair<N, K>> &queries) {
    if (not Mint::prime) throw domain_error("binomial_prefix requires a prime modulus");
    struct Query {
        Mint x;
        int m, id;
    };
    int count = ntt::length_of(queries), top = 0;
    vector<Mint> ans(count);
    vector<Query> q;
    for (int i = 0; i < count; ++i) {
        auto [n, m] = queries[i];
        if (n < 0) throw domain_error("binomial_prefix requires n >= 0");
        if (m < 0) continue;
        if (uint64_t(m) >= Mint::modulus) throw domain_error("binomial_prefix requires m < modulus");
        Mint x(n);
        // For i < p, C(n,i) depends only on n modulo p.
        if (x.v <= unsigned(m)) ans[i] = Mint(2).pow(x.v);
        else if (m == 0) ans[i] = 1;
        else {
            q.push_back({x, int(m), i});
            top = max(top, int(m));
        }
    }
    if (q.empty()) return ans;
    vector<Mint> inv_fact(top + 1, 1);
    for (int i = 1; i <= top; ++i) inv_fact[i] = inv_fact[i - 1] * i;
    inv_fact[top] = inv_fact[top].inv();
    for (int i = top; i > 0; --i) inv_fact[i - 1] = inv_fact[i] * i;
    // Sparse batches and a single row need no product tree.
    long long work = 0;
    bool one_row = true;
    for (auto &item : q) {
        work += item.m;
        if (item.x != q[0].x) one_row = false;
    }
    if (one_row) {
        vector<Mint> row(top + 1, 1);
        Mint prod = 1;
        for (int i = 1; i <= top; ++i) {
            prod *= q[0].x - (i - 1);
            row[i] = row[i - 1] + prod * inv_fact[i];
        }
        for (auto &item : q) ans[item.id] = row[item.m];
        return ans;
    }
    // A short recurrence per point is cheaper than building the tree.
    if (work <= 16LL * top + 128LL * ntt::length_of(q)) {
        for (auto [x, m, id] : q) {
            Mint prod = 1, sum = 1;
            for (int i = 1; i <= m; ++i) {
                prod *= x - (i - 1);
                sum += prod * inv_fact[i];
            }
            ans[id] = sum;
        }
        return ans;
    }

    // Balance both terms i >= 0 and query events ~id, including gaps in m.
    sort(q.begin(), q.end(), [](const Query &a, const Query &b) { return a.m < b.m; });
    vector<int> events;
    events.reserve(top + 1 + ntt::length_of(q));
    int next = 0;
    for (int j = 0; j < ntt::length_of(q); ++j) {
        while (next <= q[j].m) events.push_back(next++);
        events.push_back(~j);
    }
    constexpr int cutoff = 32;
    int len = ntt::length_of(events);
    vector<Poly> tree(4 * ((len + cutoff - 1) / cutoff));
    auto linear = [](Poly &f, Mint root) {
        f.a.push_back(0);
        for (int j = f.size() - 1; j > 0; --j) f.a[j] = f.a[j - 1] - root * f.a[j];
        f.a[0] *= -root;
    };
    auto build = [&](auto &self, int v, int l, int r) -> void {
        if (r - l <= cutoff) {
            tree[v] = Poly{1};
            for (int j = l; j < r; ++j)
                if (events[j] < 0) linear(tree[v], q[~events[j]].x);
            return;
        }
        int mid = (l + r) / 2;
        self(self, 2 * v, l, mid);
        self(self, 2 * v + 1, mid, r);
        tree[v] = tree[2 * v] * tree[2 * v + 1];
    };
    build(build, 1, 0, len);

    // State for denominator D = product (X-x) over the local queries:
    // a[j] = [X^(-1-j)] F(X)/D(X). Multiplying F by g is a correlation.
    // Passing to a child multiplies by its sibling's D, so only the root
    // needs an FPS inverse. A cyclic convolution suffices for the middle.
    using V = vector<Mint>;
    auto project = [](const V &a, const Poly &g, int take) -> V {
        if (not take or a.empty() or g.is_zero()) return {};
        if (g.size() == 1 and g.a[0] == 1) return V(a.begin(), a.begin() + take);
        int n = take + g.deg();
        if (min(take, g.size()) <= 32) {
            V out(take);
            for (int i = 0; i < take; ++i)
                for (int j = 0; j < g.size(); ++j) out[i] += a[i + j] * g.a[j];
            return out;
        }
        V f(a.begin(), a.begin() + n), b(g.a.rbegin(), g.a.rend());
        int len = 1 << __lg(2u * n - 1);
        if ((Mint::modulus - 1) % len == 0) {
            f.resize(len);
            b.resize(len);
            ntt::ntt(f, false);
            ntt::ntt(b, false);
            for (int i = 0; i < len; ++i) f[i] *= b[i];
            ntt::ntt(f, true);
        } else f = f * b;
        return V(f.begin() + g.deg(), f.begin() + n);
    };
    // At a small leaf recover F mod D from the negative powers of F/D.
    auto recover = [](const V &a, const Poly &d) {
        V f(d.deg());
        if (not a.empty())
            for (int i = 0; i < d.deg(); ++i)
                for (int j = i + 1; j <= d.deg(); ++j) f[i] += d.a[j] * a[j - i - 1];
        return Poly(move(f));
    };
    // A block (s,p) maps incoming (sum,prod) to (sum + prod*s, prod*p).
    // Keep q coefficients of sum and q + number of terms of prod.
    using Block = pair<Poly, Poly>;
    auto solve = [&](auto &self, int v, int l, int r, V sum, V prod, bool needed) -> Block {
        if (r - l <= cutoff) {
            Poly f = recover(sum, tree[v]), h = recover(prod, tree[v]);
            Poly s, p{1};
            for (int j = l; j < r; ++j) {
                int i = events[j];
                if (i < 0) {
                    auto [x, m, id] = q[~i];
                    ans[id] = f.eval(x) + h.eval(x) * s.eval(x);
                } else {
                    s.a.resize(p.size());
                    for (int k = 0; k < p.size(); ++k) s.a[k] += p.a[k] * inv_fact[i];
                    linear(p, i);
                }
            }
            return {move(s), move(p)};
        }
        int mid = (l + r) / 2;
        const Poly &a = tree[2 * v], &b = tree[2 * v + 1];
        int na = a.deg(), nb = b.deg();
        V ls = project(sum, b, na), lp;
        if (na and na < mid - l) lp = project(prod, b, mid - l);
        auto [s, p] = self(self, 2 * v, l, mid, move(ls), move(lp), needed or nb);
        V rs = project(sum, a, nb), rp;
        if (nb and not prod.empty()) {
            V base = project(prod, a, r - l - na);
            if (not s.is_zero()) {
                V delta = project(base, s, nb);
                if (rs.empty()) rs = move(delta);
                else for (int i = 0; i < nb; ++i) rs[i] += delta[i];
            }
            if (nb < r - mid) rp = project(base, p, r - mid);
        }
        auto [t, u] = self(self, 2 * v + 1, mid, r, move(rs), move(rp), needed);
        if (not needed) return {};
        if (s.is_zero()) return {move(t), move(u)};
        if (t.is_zero()) return {move(s), move(p)};
        return {s + p * t, p * u};
    };
    int degree = tree[1].deg();
    Poly inv = tree[1].reverse_it(degree + 1).inverse(len - degree + 1);
    V initial(len);
    copy(inv.a.begin(), inv.a.end(), initial.begin() + degree - 1);
    solve(solve, 1, 0, len, {}, move(initial), false);
    return ans;
}

template<class Mint>
inline Poly<Mint> Poly<Mint>::gcd(Poly<Mint> b) const {
    Poly<Mint> x = *this;
    if (x.deg() < b.deg()) swap(x, b);
    while (!b.is_zero()) {
        if (!b.deg()) return Poly<Mint>{1};
        const int cutoff = (Mint::modulus - 1) % 8192 == 0 ? 4096 : 8192;
        if (x.deg() >= cutoff and b.deg() < x.deg() and b.deg() >= x.size() / 2)
            tie(x, b) = ntt::half_gcd(x, b).apply(x, b);
        else if (x.deg() - b.deg() >= 250 and b.deg() >= 250)
            x %= b;
        else {
            Mint inv = b.a.back().inv();
            while (x.deg() >= b.deg()) {
                Mint t = x.a.back() * inv;
                int j = x.deg() - b.deg();
                x.a.pop_back();
                for (int i = 0; i < b.deg(); ++i) x.a[i + j] -= t * b.a[i];
                x.normalize();
            }
        }
        if (x.deg() < b.deg()) swap(x, b);
    }
    return x.monic();
}

template<class Mint>
inline Poly<Mint> Poly<Mint>::pow_mod(uint64_t k, const Poly<Mint> &f) const {
    return typename ntt::PolyOps<Mint>::PolyReducer(f).power_mod(*this, k);
}

template<class Mint>
inline Poly<Mint> Poly<Mint>::composition_mod(const Poly<Mint> &g, const Poly<Mint> &f) const {
    typename ntt::PolyOps<Mint>::PolyReducer red(f);
    if (!red.n or is_zero()) return {};
    if (g.size() <= 1) {
        Mint ans = 0;
        for (int i = deg(); i >= 0; --i) ans = ans * g.coef(0) + a[i];
        return Poly<Mint>{ans};
    }
    return typename ntt::PolyOps<Mint>::ModularComposition(red, g, size()).eval(*this);
}

template<class Mint>
inline vector<pair<Poly<Mint>, int>> Poly<Mint>::factorize() const {
    if (is_zero()) throw domain_error("Cannot factor zero");
    if (!Mint::prime) throw domain_error("Factorization requires a prime field");
    typename ntt::PolyOps<Mint>::PolyFactorization solver;
    solver.square_free(monic(), 1);
    return move(solver.factors);
}

template<class Mint>
inline vector<Mint> Poly<Mint>::roots() const {
    if (is_zero()) throw domain_error("Zero polynomial has every field element as root");
    if (!Mint::prime) throw domain_error("Roots require a prime field");
    if (!deg()) return {};
    Poly<Mint> x{0, 1}, g = gcd(x.pow_mod(Mint::modulus, *this) - x);
    if (!g.deg()) return {};
    typename ntt::PolyOps<Mint>::PolyFactorization solver;
    solver.equal_degree(g, 1, 1);
    vector<Mint> ans;
    for (auto &e : solver.factors) ans.push_back(-e.first.a[0]);
    return ans;
}

// Kinoshita-Li (2024): Bostan-Mori en x sobre P(x,y)/(1-y*g(x)).
// La transpuesta calcula f(g). https://arxiv.org/abs/2404.05177
// Cada nivel guarda h coeficientes de x en bloques de 2h para evitar acarreos.
namespace ntt {
template<class Mint>
inline vector<Mint> project(vector<Mint> p, vector<Mint> q, int h, bool transpose) {
    int n = length_of(p), w = n / h, len = 4 * n;
    if (h == 1) return p;
    vector<Mint> r(len), t;
    r[0] = 1;
    for (int j = 0; j < w; ++j)
        for (int i = 0; i < h; ++i) r[(2 * j + 2) * h + i] = q[j * h + i];

    // Cambiar x por -x intercambia frecuencias contiguas en orden bit-reversed.
    bool direct = Mint::prime and (Mint::modulus - 1) % len == 0;
    auto mul = [&](vector<Mint> &v) {
        if (direct) {
            ntt(v, false);
            for (int i = 0; i < len; ++i) v[i] *= r[i ^ 1];
            ntt(v, true);
        } else if (len <= (1 << 25)) {
            v = multiply_crt(r, v, false, true);
        } else {
            auto u = v * r;
            for (int i = 0; i < len; ++i) v[i] = u[i];
            for (int i = len; i < length_of(u); ++i) v[i - len] += u[i];
        }
    };
    if (direct) {
        ntt(r, false);
        // Q(x,y)Q(-x,y) solo contiene grados pares en x.
        t.resize(len / 2);
        for (int i = 0; i < len; i += 2) t[i / 2] = r[i] * r[i + 1];
        ntt(t, true);
    } else {
        t = r;
        for (int i = 1; i < len; i += 2) r[i] = -r[i];
        mul(t);
    }
    t[0] -= 1;
    for (int j = 0; j < 2 * w; ++j)
        for (int i = 0; i < h / 2; ++i)
            q[j * (h / 2) + i] = t[(((j + 1) * h + i) % (len / 2)) * (direct ? 1 : 2)];

    vector<Mint>().swap(t);
    if (transpose) {
        p = project(move(p), move(q), h / 2, true);
        t.resize(len);
        for (int j = 0; j < 2 * w; ++j)
            for (int i = 0; i < h / 2; ++i) t[j * 2 * h + 2 * i] = p[j * (h / 2) + i];
        mul(t);
        for (int j = 0; j < w; ++j)
            for (int i = 0; i < h; ++i) p[j * h + i] = t[(w + j) * 2 * h + i];
        return p;
    }
    t.resize(len);
    for (int j = 0; j < w; ++j)
        for (int i = 0; i < h; ++i) t[j * 2 * h + i] = p[j * h + i];
    mul(t);
    for (int j = 0; j < 2 * w; ++j)
        for (int i = 0; i < h / 2; ++i) p[j * (h / 2) + i] = t[j * 2 * h + 2 * i + 1];
    vector<Mint>().swap(r);
    vector<Mint>().swap(t);
    return project(move(p), move(q), h / 2, false);
}

template<class Mint>
inline vector<Mint> project_series(const vector<Mint> &v, const vector<Mint> &g, int n, bool transpose) {
    int len = 1 << __lg(2 * n - 1);
    vector<Mint> p(len), q(len);
    for (int i = 0; i < min(n, length_of(v)); ++i) p[len - 1 - i] = v[i];
    for (int i = 1; i < min(n, length_of(g)); ++i) q[i] = -g[i];
    p = project(move(p), move(q), len, transpose);
    p.resize(n);
    return p;
}
}  // namespace ntt

template<class Mint>
inline Poly<Mint> Poly<Mint>::compose(const Poly<Mint> &g, int n) const {
    if (n <= 0 or is_zero()) return {};
    if (g.is_zero()) return {coef(0)};
    if (g.a[0] != 0) {
        Poly<Mint> h = g.mod_xk(n);
        h.a[0] = 0;
        h.normalize();
        // Desplazar antes de truncar: incluso los grados >= n aportan al termino constante.
        return shift(g.a[0]).compose(h, n);
    }
    return ntt::project_series(a, g.a, n, true);
}

// res[k] = sum_i w[i] * [x^i] (*this)^k. Si a[0] != 0 se requiere n <= mod.
template<class Mint>
inline vector<Mint> Poly<Mint>::power_projection(const vector<Mint> &w) const {
    int n = ntt::length_of(w);
    if (!n) return {};
    auto p = ntt::project_series(w, a, n, false);
    if (coef(0) != 0) return taylor(move(p), a[0], true);
    return p;
}

template<class Mint>
inline Poly<Mint> Poly<Mint>::revert(int n) const {
    if (n <= 1) return {};
    assert(coef(0) == 0 and coef(1) != 0 and n <= int(Mint::modulus));
    int d = n - 1;
    vector<Mint> w(n);
    w[d] = 1;
    auto p = power_projection(w);
    // Lagrange: [z^(d-k)] (z/g^-1(z))^d = d/k * [x^d] g(x)^k.
    vector<Mint> v(d);
    Mint scale = Mint(d) / p[d];
    for (int k = 1; k <= d; ++k) v[d - k] = p[k] * scale / k;
    return ((Poly<Mint>(move(v)).log(d) * (-Mint(d).inv())).exp(d) / a[1]).mul_xk(1);
}

template <class T>
vector<T> binomial_convolution(vector<T> a, vector<T> b) {
    if (a.empty() or b.empty()) return {};
    int n = int(size(a) + size(b)) - 1;
    vector<T> fact(n, 1);
    for (int i = 1; i < n; ++i) fact[i] = fact[i - 1] * i;
    T inv = T(1) / fact.back();
    for (int i = n - 1; i >= 0; --i) {
        if (i < int(size(a))) a[i] *= inv;
        if (i < int(size(b))) b[i] *= inv;
        inv *= i;
    }
    auto c = a * b;
    for (int i = 0; i < n; ++i) c[i] *= fact[i];
    return c;
}

// a[n] = c[0]*a[n-1] + ... + c[d-1]*a[n-d].
namespace ntt {
template <class T>
constexpr bool is_prime_field() {
    if constexpr (is_same_v<T, unsigned long long>) return false;
    else return T::prime;
}

template <class T>
struct Recurrence {
    using V = vector<T>;
    using U64 = unsigned long long;
    U64 m;  // 0 representa 2^64

    T sub(T x, T y) const {
        if constexpr (is_same_v<T, U64>) return x < y ? x - y + m : x - y;
        else return x - y;
    }

    V mul(const V &a, const V &b) const { return a * b; }

    // Normaliza una sola vez. Para kth_term el denominador ya empieza en 1.
    void normalize(V &p, V &q) const {
        if (q[0] == T(1)) return;
        __int128 base = m ? (__int128)m : (__int128)1 << 64;
        __int128 a = base, b, x = 0, y = 1;
        if constexpr (is_same_v<T, U64>) b = q[0];
        else b = q[0].v;
        while (b) {
            auto t = a / b;
            a -= t * b, swap(a, b);
            x -= t * y, swap(x, y);
        }
        if (a != 1) throw invalid_argument("Bostan-Mori: gcd(Q[0], mod) != 1");
        U64 inv = x < 0 ? x + base : x;
        for (auto v : {&p, &q}) for (auto &z : *v) {
            if constexpr (is_same_v<T, U64>) z = m ? (unsigned __int128)z * inv % m : z * inv;
            else z *= T(inv);
        }
    }

    // Q(-x) permuta las frecuencias contiguas de la NTT bit-reversed.
    void step(V &p, V &q) const {
        if constexpr (!is_same_v<T, U64>) {
            int n = max(length_of(p), length_of(q)) + length_of(q) - 1;
            int len = 1 << __lg(2u * n - 1);
            if (is_prime_field<T>() and min(length_of(p), length_of(q)) >= 30 and (m - 1) % len == 0) {
                int np = length_of(p) + length_of(q) - 1, nq = length_of(q);
                p.resize(len), q.resize(len);
                ntt(p, false), ntt(q, false);
                for (int i = 0; i < len; i += 2) {
                    p[i] *= q[i + 1], p[i + 1] *= q[i];
                    q[i / 2] = q[i] * q[i + 1];
                }
                // Q(x)Q(-x) solo tiene grados pares. Invertir a la mitad del largo.
                q.resize(len / 2);
                ntt(p, true), ntt(q, true);
                p.resize(np), q.resize(nq);
                return;
            }
        }
        auto r = q;
        for (int i = 1; i < length_of(r); i += 2) r[i] = sub(0, r[i]);
        p = mul(p, r), q = mul(q, r);
        for (int i = 0; i < length_of(q); i += 2) q[i / 2] = q[i];
        q.resize((length_of(q) + 1) / 2);
    }

    T bostan(V p, V q, long long k) const {
        assert(k >= 0 and !q.empty());
        if (m == 1) return 0;
        normalize(p, q);
        while (k and !p.empty()) {
            step(p, q);
            int n = 0;
            for (int i = k & 1; i < length_of(p); i += 2) p[n++] = p[i];
            p.resize(n);
            k >>= 1;
        }
        return p.empty() ? T(0) : p[0];
    }

    V denominator(const V &c) const {
        V q(length_of(c) + 1);
        q[0] = 1;
        for (int i = 0; i < length_of(c); ++i) q[i + 1] = sub(0, c[i]);
        return q;
    }

    T term(const V &a, const V &c, long long k) const {
        assert(length_of(a) == length_of(c) and k >= 0);
        if (k < length_of(a)) return a[k];
        auto q = denominator(c), p = mul(a, q);
        p.resize(length_of(a));
        return bostan(move(p), move(q), k);
    }

    // x^k modulo el polinomio caracteristico. Inversa de Q por Newton.
    V weights(const V &c, long long k) const {
        int d = length_of(c);
        assert(d and k >= 0);
        if (k < d or m == 1) {
            V ans(d);
            if (m != 1) ans[k] = 1;
            return ans;
        }
        V q = denominator(c), inv{T(1)}, f{T(1)};
        for (int h = 1; h < d; h *= 2) {
            int n = min(2 * h, d);
            auto v = mul(V(q.begin(), q.begin() + n), inv);
            v.resize(n);
            for (int i = 1; i < n; ++i) v[i] = sub(0, v[i]);
            inv = mul(inv, v);
            inv.resize(n);
        }
        reverse(q.begin(), q.end());
        for (int i = __lg(k); i >= 0; --i) {
            f = mul(f, f);
            if (k >> i & 1) f.insert(f.begin(), T(0));
            int n = length_of(f) - d;
            if (n <= 0) continue;
            auto u = mul(V(f.rbegin(), f.rbegin() + n), inv);
            u.resize(n);
            reverse(u.begin(), u.end());
            u = mul(u, q);
            f.resize(d);
            for (int j = 0; j < d; ++j) f[j] = sub(f[j], u[j]);
        }
        f.resize(d);
        return f;
    }
};
}  // namespace ntt

template <class T>
T bostan_mori(vector<T> p, vector<T> q, long long k) {
    return Recurrence<T>{T::modulus}.bostan(move(p), move(q), k);
}

template <class T>
T kth_term(const vector<T> &a, const vector<T> &c, long long k) {
    return Recurrence<T>{T::modulus}.term(a, c, k);
}

template <class T>
vector<T> kitamasa(const vector<T> &c, long long k) {
    return Recurrence<T>{T::modulus}.weights(c, k);
}

// Opcional al copiar al juez: pegar fft.hpp antes de este bloque para usar 64 bits.
#if __has_include("fft.hpp")
#include "fft.hpp"
#endif
#ifdef PHI_FFT_HPP
template <>
inline vector<FFT::U64> ntt::Recurrence<FFT::U64>::mul(const V &a, const V &b) const {
    return FFT::detail::exact(a, b, m);
}

template <class T>
FFT::U64 bostan_mori(const vector<T> &p, const vector<T> &q, long long k, FFT::U64 m) {
    if (!m) throw invalid_argument("Use bostan_mori_u64 for 2^64");
    return Recurrence<FFT::U64>{m}.bostan(FFT::detail::convert(p, m), FFT::detail::convert(q, m), k);
}

template <class T>
FFT::U64 kth_term(const vector<T> &a, const vector<T> &c, long long k, FFT::U64 m) {
    if (!m) throw invalid_argument("Use kth_term_u64 for 2^64");
    return Recurrence<FFT::U64>{m}.term(FFT::detail::convert(a, m), FFT::detail::convert(c, m), k);
}

template <class T>
vector<FFT::U64> kitamasa(const vector<T> &c, long long k, FFT::U64 m) {
    if (!m) throw invalid_argument("Use kitamasa_u64 for 2^64");
    return Recurrence<FFT::U64>{m}.weights(FFT::detail::convert(c, m), k);
}

template <class T>
FFT::U64 bostan_mori_u64(const vector<T> &p, const vector<T> &q, long long k) {
    return Recurrence<FFT::U64>{0}.bostan(FFT::detail::convert(p, 0), FFT::detail::convert(q, 0), k);
}

template <class T>
FFT::U64 kth_term_u64(const vector<T> &a, const vector<T> &c, long long k) {
    return Recurrence<FFT::U64>{0}.term(FFT::detail::convert(a, 0), FFT::detail::convert(c, 0), k);
}

template <class T>
vector<FFT::U64> kitamasa_u64(const vector<T> &c, long long k) {
    return Recurrence<FFT::U64>{0}.weights(FFT::detail::convert(c, 0), k);
}
#endif
