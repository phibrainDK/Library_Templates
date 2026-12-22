#pragma once
#include <bits/stdc++.h>
using namespace std;

// Pollard-Rho y Miller-Rabin. Se conserva la API pollard:: para codigo anterior.
namespace pollard {
inline constexpr int MAXP = 1000000 + 1;
inline constexpr int MAXV = 25;
inline constexpr int MAXC = 10000 + 1;

inline int ptot = 0;
inline int pr[MAXP] = {};
inline int d[MAXP] = {};
inline int cnt = 0;
inline long long p[MAXC] = {};

inline long long mod_add(long long x, long long y, long long m) {
    return x >= m - y ? x - (m - y) : x + y;
}
inline long long mod_mul(long long x, long long y, long long m) {
    return (__int128)x * y % m;
}
inline long long mod_pow(long long x, long long k, long long m) {
    long long ret = 1 % m;
    x %= m;
    if (x < 0) x += m;
    for (; k > 0; k >>= 1, x = mod_mul(x, x, m)) {
        if (k & 1) ret = mod_mul(ret, x, m);
    }
    return ret;
}
inline bool miller_rabin(long long n) {
    if (n == 2) return true;
    if (n < 2 or !(n & 1)) return false;
    long long s = 0, r = n - 1;
    for (; !(r & 1); r >>= 1, ++s) {}
    // Mismos testigos que Library Checker en primality_test/lib/prime.hpp.
    for (auto base : {2, 325, 9375, 28178, 450775, 9780504, 1795265022}) {
        if (base % n == 0) continue;
        long long cur = mod_pow(base, r, n), nxt;
        for (long long j = 0; j < s; ++j) {
            nxt = mod_mul(cur, cur, n);
            if (nxt == 1 and cur != 1 and cur != n - 1) return false;
            cur = nxt;
        }
        if (cur != 1) return false;
    }
    return true;
}
inline long long gcd(long long a, long long b) {
    int ret = 0;
    while (a) {
        if (!b) return a << ret;
        for (; !(a & 1) and !(b & 1); ++ret, a >>= 1, b >>= 1) {}
        for (; !(a & 1); a >>= 1) {}
        for (; !(b & 1); b >>= 1) {}
        if (a < b) swap(a, b);
        a -= b;
    }
    return b << ret;
}
inline long long pollard_rho(long long n) {
    static long long seq[MAXP] = {};
    while (1) {
        long long x = rand() % n, y = x, c = rand() % n;
        long long *px = seq, *py = seq, tim = 0, prd = 1;
        while (py + 1 < seq + MAXP) {
            *py++ = y = mod_add(mod_mul(y, y, n), c, n);
            *py++ = y = mod_add(mod_mul(y, y, n), c, n);
            if ((x = *px++) == y) break;
            long long tmp = prd;
            prd = mod_mul(prd, abs(y - x), n);
            if (!prd) {
                prd = gcd(tmp, n);
                if (prd > 1 and prd < n) return prd;
                break;
            }
            if ((++tim) == MAXV) {
                if ((prd = gcd(prd, n)) > 1 and prd < n) return prd;
                tim = 0;
            }
        }
        if (tim and (prd = gcd(prd, n)) > 1 and prd < n) return prd;
    }
}
inline void decompose(long long n) {
    for (int i = 0; i < cnt; ++i) {
        if (n % p[i] == 0) {
            p[cnt++] = p[i];
            n /= p[i];
        }
    }
    if (n < MAXP) {
        for (; n > 1; p[cnt++] = d[n], n /= d[n]) {}
    } else if (miller_rabin(n)) {
        p[cnt++] = n;
    } else {
        long long fact = pollard_rho(n);
        decompose(fact), decompose(n / fact);
    }
}
inline void build() {
    if (ptot) return;
    for (int i = 2; i < MAXP; ++i) {
        if (!d[i]) pr[ptot++] = d[i] = i;
        for (int j = 0, k; (k = i * pr[j]) < MAXP; ++j) {
            d[k] = pr[j];
            if (d[i] == pr[j]) break;
        }
    }
}
inline void construct(vector<pair<long long, long long>> &v) {
    sort(p, p + cnt);
    for (int i = 0; i < cnt;) {
        long long ctr = 0;
        for (long long pp = p[i]; i < cnt and p[i] == pp; ++i, ++ctr) {}
        v.push_back({p[i - 1], ctr});
    }
    cnt = 0;
}
inline void make(long long n) {
    if (n < 1) throw invalid_argument("Expected a positive integer");
    build();
    decompose(n);
}
inline vector<pair<long long, long long>> factor(long long n) {
    make(n);
    vector<pair<long long, long long>> v;
    construct(v);
    return v;
}
}  // namespace pollard

namespace nt {
typedef int ll;
using i64 = long long;
using pollard::mod_pow;

namespace detail {
inline i64 residue(i64 a, i64 m) {
    if (a >= 0 and a < m) return a;
    a %= m;
    return a < 0 ? a + m : a;
}

// Solo el primer coeficiente de Bezout es necesario para invertir y fusionar.
inline pair<uint64_t, i64> gcd_coeff(uint64_t a, uint64_t b) {
    __int128 x = 1, u = 0;
    while (b) {
        uint64_t q = a / b, r = a % b;
        a = b;
        b = r;
        x -= q * u;
        swap(x, u);
    }
    return {a, i64(x)};
}
} // namespace detail

// (g,x,y), con a*x + b*y = g >= 0.
inline tuple<i64, i64, i64> ext_gcd(i64 a, i64 b) {
    auto magnitude = [](i64 v) { return v < 0 ? -uint64_t(v) : uint64_t(v); };
    auto [g, x] = detail::gcd_coeff(magnitude(a), magnitude(b));
    if (g > LLONG_MAX) throw overflow_error("ext_gcd: gcd exceeds int64");
    if (a < 0) x = -x;
    i64 y = b ? (__int128(g) - __int128(a) * x) / b : 0;
    return {i64(g), x, y};
}

inline i64 inv_mod(i64 a, i64 m) {
    if (m <= 0) throw invalid_argument("inv_mod: expected positive modulus");
    a = detail::residue(a, m);
    if (a == 1) return 1;
    auto [g, x] = detail::gcd_coeff(a, m);
    return g == 1 ? (x < 0 ? x + m : x) : -1;
}

// (residuo, mcm). (0,0) indica incompatibilidad.
inline pair<i64, i64> crt(i64 a, i64 m, i64 b, i64 n) {
    if (m <= 0 or n <= 0) throw invalid_argument("crt: expected positive moduli");
    if (m < n) {
        swap(a, b);
        swap(m, n);
    }
    a = detail::residue(a, m);
    b = detail::residue(b, n);
    if (n == 1) return {a, m};
    i64 rem = m % n;
    if (!rem) return a % n == b ? make_pair(a, m) : make_pair(0LL, 0LL);
    auto [g, x] = detail::gcd_coeff(rem, n);
    i64 d = i64(g), delta = b - a;
    if (delta % d) return {0, 0};
    n /= d;
    if (__int128(m) * n > LLONG_MAX) throw overflow_error("crt: lcm exceeds int64");
    i64 t = pollard::mod_mul(delta / d, x, n);
    if (t < 0) t += n;
    return {a + m * t, m * n};
}

template <class R = i64, class M = i64>
inline pair<i64, i64> crt(const vector<R> &r, const vector<M> &mods) {
    if (std::size(r) != std::size(mods)) throw invalid_argument("crt: size mismatch");
    i64 a = 0, m = 1;
    for (ll i = 0; i < int(std::size(r)); ++i) {
        tie(a, m) = crt(a, m, r[i], mods[i]);
        if (!m) break;
    }
    return {a, m};
}

// Garner: modulos de entrada coprimos dos a dos. El destino es arbitrario.
template <class R = i64, class M = i64>
inline i64 garner(const vector<R> &r, const vector<M> &mods, i64 target) {
    if (std::size(r) != std::size(mods)) throw invalid_argument("garner: size mismatch");
    if (target <= 0) throw invalid_argument("garner: expected positive target");
    for (auto m : mods) if (m <= 0) throw invalid_argument("garner: expected positive moduli");
    ll n = int(std::size(r));
    vector<i64> value(n + 1), scale(n + 1, 1);
    for (ll i = 0; i < n; ++i) {
        i64 m = mods[i];
        if (m == 1) continue;
        i64 inv = inv_mod(scale[i], m);
        if (inv < 0) throw domain_error("garner: moduli must be pairwise coprime");
        i64 digit = pollard::mod_mul(detail::residue(r[i], m) - value[i], inv, m);
        if (digit < 0) digit += m;
        for (ll j = i + 1; j <= n; ++j) {
            i64 p = j == n ? target : mods[j];
            value[j] = (__int128(scale[j]) * digit + value[j]) % p;
            scale[j] = pollard::mod_mul(scale[j], m, p);
        }
    }
    return value[n];
}

// Las consultas de nt no consumen un make() pendiente de la API antigua.
inline vector<pair<i64, i64>> factor(i64 n) {
    if (!pollard::cnt) return pollard::factor(n);
    if (n < 1) throw invalid_argument("Expected a positive integer");
    vector<i64> saved(pollard::p, pollard::p + pollard::cnt);
    pollard::cnt = 0;
    auto result = pollard::factor(n);
    copy(saved.begin(), saved.end(), pollard::p);
    pollard::cnt = int(size(saved));
    return result;
}

inline bool is_prime(i64 n) { return pollard::miller_rabin(n); }

inline i64 euler_phi(i64 n) {
    i64 ans = n;
    for (auto [p, e] : factor(n)) ans -= ans / p;
    return ans;
}

// Unidades modulo m >= 2. Reutiliza los divisores primos de phi(m).
struct UnitGroup {
    i64 m, phi;
    bool cyclic;
    vector<pair<i64, i64>> factors;

    explicit UnitGroup(i64 modulus) : m(modulus), phi(m) {
        if (m < 2) throw invalid_argument("Expected modulus >= 2");
        auto f = factor(m);
        int odd = 0;
        for (auto [p, e] : f) {
            phi -= phi / p;
            if (p != 2) ++odd;
        }
        // Hay generador exactamente para 2, 4, p^k y 2*p^k con p primo impar.
        cyclic = m == 2 or m == 4 or (m % 4 != 0 and odd == 1);
        factors = factor(phi);
    }

    i64 order(i64 a) const {
        a %= m;
        if (std::gcd(a, m) != 1) return -1;
        i64 d = phi;
        for (auto [p, e] : factors)
            while (d % p == 0 and mod_pow(a, d / p, m) == 1) d /= p;
        return d;
    }

    bool is_primitive_root(i64 g) const {
        if (!cyclic or std::gcd(g % m, m) != 1) return false;
        for (auto [p, e] : factors)
            if (mod_pow(g, phi / p, m) == 1) return false;
        return true;
    }

    i64 primitive_root() const {
        if (cyclic)
            for (i64 g = 1; g < m; ++g)
                if (is_primitive_root(g)) return g;
        return -1;
    }
};

inline i64 multiplicative_order(i64 a, i64 m) { return UnitGroup(m).order(a); }
inline bool is_primitive_root(i64 g, i64 m) { return UnitGroup(m).is_primitive_root(g); }
inline i64 primitive_root(i64 m) { return UnitGroup(m).primitive_root(); }

// En F_p devuelve una raiz de la unidad de orden exactamente k, o -1.
inline i64 root_of_unity(i64 k, i64 p) {
    if (k <= 0 or !is_prime(p) or (p - 1) % k) return -1;
    if (k == 1) return 1;
    return mod_pow(primitive_root(p), (p - 1) / k, p);
}

#ifndef FER
#define FER(i, a, b) for (ll i = (a); i < (b); ++i)
#define NT_LOCAL_FER
#endif
#ifndef pb
#define pb push_back
#define NT_LOCAL_PB
#endif

inline i64 isqrt(i64 x) {
    if (x < 0) throw domain_error("Negative square root");
    i64 r = sqrtl(x);
    while ((__int128)r * r > x) --r;
    while ((__int128)(r + 1) * (r + 1) <= x) ++r;
    return r;
}

inline i64 icbrt(i64 x) {
    if (x < 0) throw domain_error("Expected nonnegative argument");
    i64 r = cbrtl(x);
    while ((__int128)r * r * r > x) --r;
    while ((__int128)(r + 1) * (r + 1) * (r + 1) <= x) ++r;
    return r;
}

// Primos <= n en orden. Un byte representa 30 enteros. No guarda la salida.
template<class F>
void for_each_prime(ll n, F emit) {
    if (n < 2) return;
    for (auto p : {2, 3, 5, 7, 11, 13, 17}) if (p <= n) emit(p);
    if (n < 19) return;
    static constexpr ll rs[] = {1, 7, 11, 13, 17, 19, 23, 29};
    constexpr ll period = 7 * 11 * 13 * 17, len = 2 * period;
    struct Step {
        ll p, pos[8];
    };
    ll v = max(17LL, isqrt(n));
    vector<bool> composite(v + 1);
    vector<Step> steps;
    vector<unsigned char> pre(period, 255), block(len);
    FER(p, 2, v + 1) {
        if (composite[p]) continue;
        if (p <= v / p)
            for (ll j = p * p; j <= v; j += p) composite[j] = true;
        if (p < 7) continue;
        Step s{p, {}};
        FER(t, 0, 8) {
            i64 j = p <= 17 ? p : 1LL * p * p;
            while (j % 30 != rs[t]) j += 2 * p;
            s.pos[t] = j / 30;
            if (p <= 17)
                for (ll i = s.pos[t]; i < period; i += p) pre[i] &= ~(1 << t);
        }
        if (p > 17) steps.pb(s);
    }
    ll total = n / 30 + 1;
    for (ll beg = 0; beg < total; beg += len) {
        ll end = min(total, beg + len);
        copy(pre.begin(), pre.end(), block.begin());
        copy(pre.begin(), pre.end(), block.begin() + period);
        if (!beg) block[0] &= 254;
        for (auto &s : steps) {
            if (1LL * s.p * s.p >= 30LL * end) break;
            FER(t, 0, 8) {
                ll i = s.pos[t] - beg;
                for (; i < end - beg; i += s.p) block[i] &= ~(1 << t);
                s.pos[t] = beg + i;
            }
        }
        FER(i, beg, end) {
            for (ll mask = block[i - beg]; mask; mask &= mask - 1) {
                ll r = rs[__builtin_ctz(mask)];
                if (r > n - 30 * i) return;
                emit(30 * i + r);
            }
        }
    }
}

inline vector<ll> sieve(ll n) {
    vector<ll> primes;
    if (n > 100) primes.reserve(n / (log(n) - 1.15));
    for_each_prime(n, [&](ll p) { primes.pb(p); });
    return primes;
}

// Criba de Euler. Cada compuesto se visita una vez, con su menor primo.
struct LinearSieve {
    ll n;
    vector<ll> primes, spf, mu, phi;

    explicit LinearSieve(ll limit) : n(limit) {
        if (n < 0 or n == INT_MAX) throw invalid_argument("Invalid sieve limit");
        spf.resize(n + 1);
        mu.resize(n + 1);
        phi.resize(n + 1);
        if (n) spf[1] = mu[1] = phi[1] = 1;
        FER(i, 2, n + 1) {
            if (!spf[i]) {
                primes.pb(i);
                spf[i] = i;
                mu[i] = -1;
                phi[i] = i - 1;
            }
            for (auto p : primes) {
                if (p > n / i) break;
                ll j = i * p;
                spf[j] = p;
                if (p == spf[i]) {
                    phi[j] = phi[i] * p;
                    break;
                }
                mu[j] = -mu[i];
                phi[j] = phi[i] * (p - 1);
            }
        }
    }

    // f(p^e) = value(p, e, p^e). El resto se deduce por multiplicatividad.
    template<class T, class F>
    vector<T> multiplicative(F value) const {
        vector<T> f(n + 1);
        if (n) f[1] = 1;
        FER(i, 2, n + 1) {
            ll p = spf[i], j = i, e = 0;
            do {
                j /= p;
                ++e;
            } while (spf[j] == p);
            f[i] = f[j] * value(p, e, i / j);
        }
        return f;
    }
};

// Lehmer. Una instancia sirve para todas las consultas <= limit.
// partial(x,a) cuenta los enteros de [1,x] sin los primeros a primos.
struct PrimeCounter {
    i64 limit;
    ll bound, width, rows;
    vector<ll> primes, cnt, table;

    explicit PrimeCounter(i64 max_n) : limit(max_n) {
        if (limit < 0 or isqrt(limit) >= INT_MAX) throw invalid_argument("Invalid prime count limit");
        bound = max(32LL, isqrt(limit));
        primes = sieve(bound);
        cnt.resize(bound + 1);
        for (auto p : primes) cnt[p] = 1;
        FER(i, 1, bound + 1) cnt[i] += cnt[i - 1];
        width = min(bound + 1, 1 << 15);
        rows = min(cnt[bound], 64);
        table.resize((rows + 1) * width);
        iota(table.begin(), table.begin() + width, 0);
        FER(a, 1, rows + 1) {
            ll off = (a - 1) * width;
            FER(i, 0, width)
                table[off + width + i] = table[off + i] - table[off + i / primes[a - 1]];
        }
    }

    i64 count(i64 n) const {
        if (n < 2) return 0;
        if (n > limit) throw out_of_range("PrimeCounter limit exceeded");
        return lehmer(n);
    }

private:
    i64 partial(i64 x, ll a) const {
        if (!a or !x) return x;
        if (a <= rows and x < width) return table[a * width + x];
        if (x <= bound) {
            if (a >= cnt[x]) return 1;
            if (1LL * primes[a] * primes[a] > x) return 1 + cnt[x] - a;
        }
        return partial(x, a - 1) - partial(x / primes[a - 1], a - 1);
    }

    i64 lehmer(i64 x) const {
        if (x <= bound) return cnt[x];
        ll root = isqrt(x), b = cnt[root], a = cnt[isqrt(root)], c = cnt[icbrt(x)];
        i64 ans = partial(x, a) + 1LL * (b + a - 2) * (b - a + 1) / 2;
        FER(i, a, b) {
            i64 w = x / primes[i];
            ans -= lehmer(w);
            if (i >= c) continue;
            ll last = cnt[isqrt(w)];
            FER(j, i, last) ans -= cnt[w / primes[j]] - j;
        }
        return ans;
    }
};

inline i64 prime_pi(i64 n) {
    return n < 2 ? 0 : PrimeCounter(n).count(n);
}

// Si g(n) = sum_{d|n} f(d), total(x) devuelve la suma de g hasta x.
// Agrupa indices con el mismo cociente floor(x/i) y memoriza los resultados.
template<class T, class F>
struct Summatory {
    vector<T> pref;
    F total;
    unordered_map<i64, T> memo;

    Summatory(const vector<ll> &f, F total) : pref(size(f)), total(total) {
        if (f.empty()) throw invalid_argument("Expected a 1-indexed table");
        FER(i, 1, int(size(f))) pref[i] = pref[i - 1] + f[i];
    }

    T operator()(i64 x) {
        if (x <= 0) return 0;
        if (x < i64(size(pref))) return pref[x];
        auto it = memo.find(x);
        if (it != memo.end()) return it->second;
        T ans = total(x);
        for (i64 l = 2, r; l <= x; l = r + 1) {
            i64 q = x / l;
            r = x / q;
            ans -= T(r - l + 1) * (*this)(q);
            if (r == x) break;
        }
        return memo[x] = ans;
    }
};

template<class F>
auto summatory(const vector<ll> &f, F total) {
    return Summatory<invoke_result_t<F, i64>, F>(f, total);
}

inline auto mertens(const LinearSieve &s) {
    return summatory(s.mu, [](i64) { return 1LL; });
}

inline auto totient_sum(const LinearSieve &s) {
    return summatory(s.phi, [](i64 x) { return __int128(x) * (x + __int128(1)) / 2; });
}

#ifdef NT_LOCAL_FER
#undef FER
#undef NT_LOCAL_FER
#endif
#ifdef NT_LOCAL_PB
#undef pb
#undef NT_LOCAL_PB
#endif
} // namespace nt
