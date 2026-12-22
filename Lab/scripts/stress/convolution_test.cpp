#include "../../../Templates/subset_convolution.hpp"
#include "../../../Templates/dirichlet.hpp"
#include "../../../Templates/min_plus_convolution.hpp"
#include "../../../Templates/bostan_mori.hpp"
#include "../../../Templates/relaxed_convolution.hpp"
#include "../../../Templates/multivariate_convolution.hpp"

typedef int ll;
typedef unsigned long long ull;
using V = vector<Mint>;
#define sz(x) ll((x).size())
#define all(x) (x).begin(), (x).end()
#define FER(i, a, b) for (ll i = (a); i < (b); ++i)

mt19937_64 rnd(42);
V gen(ll n) {
    V a(n);
    for (auto &x : a) x = rnd() % mod;
    return a;
}

void masks() {
    FER(k, 0, 12) {
        ll n = 1 << k;
        auto a = gen(n), b = gen(n);
        V x(n), y(n), z(n), s(n);
        vector<ull> u(n), v(n), w(n);
        FER(i, 0, n) u[i] = rnd(), v[i] = rnd();
        FER(i, 0, n) FER(j, 0, n) {
            Mint t = a[i] * b[j];
            x[i ^ j] += t, y[i | j] += t, z[i & j] += t;
            if (!(i & j)) s[i | j] += t;
            w[i ^ j] += u[i] * v[j];
        }
        assert(xor_convolution(u, v) == w);
        assert(xor_convolution(a, b) == x);
        assert(or_convolution(a, b) == y);
        assert(and_convolution(a, b) == z);
        assert(subset_convolution(a, b) == s);
        auto f = ranked_zeta(a);
        ranked_mobius(f);
        FER(i, 0, n) assert(f[__builtin_popcount(i)][i] == a[i]);
        a[0] = 0;
        assert(set_log(set_exp(a)) == a);
        a[0] = 3;
        V e(n);
        e[0] = 1;
        assert(subset_convolution(a, set_inverse(a)) == e);
    }
}

void arithmetic() {
    FER(n, 1, 75) {
        Dirichlet d(n);
        auto a = gen(n + 1), b = gen(n + 1);
        a[0] = b[0] = 0, a[1] = 7;
        V x(n + 1), y(n + 1), e(n + 1);
        FER(i, 1, n + 1) FER(j, 1, n + 1) {
            ll l = lcm(i, j);
            x[gcd(i, j)] += a[i] * b[j];
            if (l <= n) y[l] += a[i] * b[j];
        }
        assert(d.gcd_convolution(a, b) == x and d.lcm_convolution(a, b) == y);
        e[1] = 1;
        assert(d.multiply(a, d.inverse(a)) == e);
    }
    for (auto n : {1, 2, 3, 4, 8, 17, 64, 97, 128}) {
        auto a = gen(n), b = gen(n);
        V c(n), d(n), e(n);
        FER(i, 0, n) FER(j, 0, n) {
            c[i * j % n] += a[i] * b[j];
            d[(i + j) % n] += a[i] * b[j];
            e[(i + j) % n] += (i + j < n ? a[i] : -a[i]) * b[j];
        }
        assert(cyclic_convolution(a, b) == d and cyclic_convolution(a, b, true) == e);
        assert((ntt::is_prime(n) ? mul_modp_convolution(a, b) : mul_mod2n_convolution(a, b)) == c);
    }
    vector<int> v(97);
    for (auto &x : v) x = rnd() % 389;
    auto w = v;
    bluestein(w, 389);
    bluestein(w, 389, true);
    assert(w == v);
    auto a = gen(60), b = gen(60);
    V c(60);
    FER(i, 0, 60) FER(j, 0, 60)
        if (i % 3 + j % 3 < 3 and i / 3 % 4 + j / 3 % 4 < 4 and i / 12 + j / 12 < 5)
            c[i + j] += a[i] * b[j];
    assert(multivariate_convolution(a, b, {3, 4, 5}) == c);
}

void online() {
    for (auto n : {1, 15, 64, 127, 256, 513}) {
        auto a = gen(n), b = gen(n);
        auto c = a * b;
        RelaxedConvolution<> r;
        SemiRelaxed<> s(b);
        FER(i, 0, n) {
            assert(r.push(a[i], b[i]) == c[i]);
            assert(s.push(a[i]) == c[i]);
        }
        for (auto m : {0, 10, 33, n}) {
            b = gen(m);
            SemiRelaxed<> fixed(b);
            auto f = a;
            FER(i, 0, n) {
                Mint x = 0;
                FER(j, 0, min(i + 1, m)) {
                    x += a[i - j] * b[j];
                    if (j) f[i] += f[i - j] * b[j];
                }
                assert(fixed.push(a[i]) == x);
            }
            assert(cdq_convolution(a, b) == f);
        }
    }
}

void recurrence64() {
    using U = unsigned __int128;
    using W = vector<ull>;
    for (auto m : {0ULL, 1ULL, 2ULL, 12ULL, 1000000007ULL, 1ULL << 63,
                   18446744073709551557ULL, ULLONG_MAX}) {
        auto reduce = [m](U x) -> ull { return m ? x % m : x; };
        for (auto d : {1, 3, 32, 71}) {
            W a(d), c(d);
            for (auto &x : a) x = rnd();
            for (auto &x : c) x = rnd();
            auto v = a;
            v.resize(3 * d + 1);
            FER(i, d, sz(v)) FER(j, 0, d) v[i] = reduce(v[i] + U(c[j]) * v[i - j - 1]);
            for (auto k : {0, d - 1, d, 3 * d}) {
                auto x = m ? kth_term(a, c, k, m) : kth_term_u64(a, c, k);
                assert(x == reduce(v[k]));
                auto w = m ? kitamasa(c, k, m) : kitamasa_u64(c, k);
                ull y = 0;
                FER(j, 0, d) y = reduce(y + U(w[j]) * a[j]);
                assert(y == x);
            }
        }
        long long k = 1000000000000000000LL;
        ull t = m > 1 ? m - 1 : ULLONG_MAX;
        W p{t}, q{t, 1};
        assert((m ? bostan_mori(p, q, k, m) : bostan_mori_u64(p, q, k)) == reduce(1));
    }
    vector<long long> p{3}, q{3, -3, -3};
    assert(bostan_mori(p, q, 10, 16) == 9);
    assert(bostan_mori_u64(p, q, 10) == 89);
    vector<Modular<16>> u{3}, v{3, -3, -3};
    assert(bostan_mori(u, v, 10).v == 9);
    bool rejected = false;
    try { bostan_mori(W{1}, W{2, 1}, 5, 12); }
    catch (const invalid_argument &) { rejected = true; }
    assert(rejected);
}

void series() {
    assert(poly{}.pow2(0, 2).a == V{1});
    assert(poly{}.pow(0, 2).a == V{1});
    poly x32 = poly{1}.mul_xk(32);
    assert(x32.pow2(1LL << 59, 33).is_zero());
    assert(x32.pow2(LLONG_MAX, 33).is_zero());
    assert(x32.pow2(2, 64).is_zero());
    assert(x32.pow2(2, 65).coef(64) == 1);
    for (auto k : {0LL, 1LL, 2LL, 3LL, 15LL, 1000000000000000000LL, LLONG_MAX}) {
        for (auto d : {0, 1, 2, 7, 64}) {
            poly f = poly{3, 5, 1}.mul_xk(d);
            assert(f.pow2(k, 65).a == f.pow(k, 65).a);
        }
    }
    assert(poly{}.power_projection({}).empty());
    for (auto n : {1, 2, 5, 16, 31, 65, 128}) {
        auto w = gen(n);
        poly f(gen(n + 3));
        for (auto c : {0, 7}) {
            poly g(gen(n));
            g.a.resize(n);
            g.a[0] = c;
            g.normalize();
            auto v = g.power_projection(w);
            poly y, pw{1};
            for (int i = f.size() - 1; i >= 0; --i) y = (y * g + poly{f[i]}).mod_xk(n);
            assert(f.compose(g, n).a == y.a);
            FER(i, 0, n) {
                Mint sum = 0;
                FER(j, 0, n) sum += w[j] * pw[j];
                assert(v[i] == sum);
                pw = (pw * g).mod_xk(n);
            }
        }
    }
    for (auto n : {2, 3, 7, 32, 65, 128}) {
        auto a = gen(n), b = gen(n);
        b[0] = 0, b[1] = 3;
        poly f(a), g(b), y;
        for (ll i = n - 1; i >= 0; --i) y = (y * g + poly{a[i]}).mod_xk(n);
        assert(f.compose(g, n).a == y.a);
        assert(g.compose(g.revert(n), n).a == poly({0, 1}).a);
        auto sol = f.ode(g, 5, n);
        assert(sol.coef(0) == 5);
        assert(sol.differantiate().a == (sol * f + g).mod_xk(n - 1).a);
        auto h = poly::implicit(1, n, [](poly t, ll k) {
            return make_pair(t - poly{1} - (t * t).mul_xk(1).mod_xk(k), poly{1} - (t * Mint(2)).mul_xk(1));
        });
        assert(h.coef(n - 1) == poly({1, 2, 1}).lagrange(n - 1));
        V v = a, res(2 * n - 1), row(2 * n);
        row[0] = 1;
        FER(k, 0, 2 * n - 1) {
            FER(i, max(0, k + 1 - n), min(n, k + 1)) res[k] += row[i] * a[i] * b[k - i];
            for (ll i = k + 1; i; --i) row[i] += row[i - 1];
        }
        assert(binomial_convolution(a, b) == res);
        v.resize(n * 4);
        FER(i, n, sz(v)) FER(j, 0, n) v[i] += b[j] * v[i - j - 1];
        for (auto k : {0, n - 1, n, 4 * n - 1}) {
            auto r = kitamasa(b, k);
            assert(inner_product(all(r), a.begin(), Mint(0)) == v[k]);
            assert(kth_term(a, b, k) == v[k]);
        }
    }
}

int main() {
    masks(), arithmetic(), online(), series(), recurrence64();
    assert(min_plus_concave(vector<ll>{0, 4, 0}, vector<ll>(3)) == vector<ll>(5));
    FER(t, 0, 5000) {
        vector<ll> a(1 + rnd() % 65), b(1 + rnd() % 60);
        ll d = -25;
        FER(i, 1, sz(a)) a[i] = a[i - 1] + (d += rnd() % 3);
        for (auto &x : b) x = rnd() % 100;
        auto c = min_plus_naive(a, b);
        auto mx = max_plus_convex(a, b);
        assert(min_plus(a, b) == c);
        for (auto &x : a) x = -x;
        for (auto &x : b) x = -x;
        for (auto &x : c) x = -x;
        for (auto &x : mx) x = -x;
        assert(min_plus_concave(a, b) == mx and mx == min_plus_naive(a, b));
        assert(max_plus(a, b) == c);
        assert(max_plus(a, a, true) == max_plus(a, a));
    }
    cout << "OK " << mod << '\n';
}
