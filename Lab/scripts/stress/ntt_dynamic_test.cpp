#include "../../../Templates/ntt_poly.hpp"

typedef int ll;
using V = vector<DMint>;
#define FER(i, a, b) for (ll i = (a); i < (b); ++i)
#define sz(x) ll((x).size())
mt19937_64 rng(42);

V gen(ll n) {
    V a(n);
    for (auto &x : a) x = rng();
    return a;
}

void arithmetic(ll p) {
    assert(DMint::modulus == unsigned(p));
    assert(DMint(LLONG_MIN).v == (LLONG_MIN % p + p) % p);
    assert(DMint(UINT64_MAX).v == UINT64_MAX % p);
    for (uint64_t x : vector<uint64_t>{0, 1, unsigned(p - 1), unsigned(p), UINT64_MAX})
        assert(DMint::reduce(x) == x % p);
    FER(i, 0, 20000) {
        uint64_t a = rng(), b = rng();
        assert(DMint::reduce(a) == a % p);
        assert((DMint(a) * DMint(b)).v == (a % p) * (b % p) % p);
        assert((DMint(a) + DMint(b)).v == (a % p + b % p) % p);
        assert((DMint(a) - DMint(b)).v == (a % p + p - b % p) % p);
    }
    for (auto n : {1, 29, 30, 54, 128, 513}) {
        V a = gen(n);
        for (auto b : {a, gen(n + 3)}) {
            V c(n + sz(b) - 1);
            FER(i, 0, n) FER(j, 0, sz(b))
                c[i + j].v = (c[i + j].v + uint64_t(a[i].v) * b[j].v) % p;
            assert(a * b == c);
            assert(ntt::multiply_crt(a, b, a == b) == c);
        }
        if (DMint::prime and !(n & (n - 1)) and (p - 1) % n == 0) {
            auto b = a;
            ntt::ntt(b, false);
            ntt::ntt(b, true);
            assert(b == a);
        }
    }
}

void series(ll n) {
    V a = gen(n), b = gen(n);
    a[0] = 1;
    b[0] = 0;
    b[1] = 1;
    dpoly f(a), g(b), x{0, 1}, one{1};
    assert((f * f.inverse(n)).mod_xk(n).a == one.a);
    assert(f.log(n).exp(n).a == f.a);
    assert(f.pow(3, n).a == f.pow2(3, n).a);
    assert(g.compose(g.revert(n), n).a == x.a);
    auto y = f.ode(g, 3, n);
    assert(y[0] == 3 and y.differantiate().a == (y * f + g).mod_xk(n - 1).a);
    auto h = dpoly::implicit(1, n, [&](dpoly t, ll k) {
        return make_pair(t - one - (t * t).mul_xk(1).mod_xk(k), one - (t * DMint(2)).mul_xk(1));
    });
    assert(h[n - 1] == dpoly({1, 2, 1}).lagrange(n - 1));
    if (DMint::modulus > 3) {
        assert(f.root(n, 3).pow(3, n).a == f.a);
        assert((f * f).sqrt(n)->pow(2, n).a == f.pow(2, n).a);
    }
    V points(n);
    iota(points.begin(), points.end(), 0);
    assert(dpoly::interpolate(points, f.eval(points)).a == f.a);
    for (auto c : {0, 1}) {
        dpoly r = g + dpoly{c}, expected, pw{1};
        auto proj = r.power_projection(a);
        FER(i, 0, n) {
            expected += pw * a[i];
            DMint sum = 0;
            FER(j, 0, n) sum += a[j] * pw[j];
            assert(proj[i] == sum);
            pw = (pw * r).mod_xk(n);
        }
        assert(f.compose(r, n).a == expected.a);
    }
    if (2 * n - 1 <= int(DMint::modulus)) {
        V v(2 * n - 1), row(2 * n);
        row[0] = 1;
        FER(i, 0, sz(v)) {
            FER(j, max(0, i + 1 - n), min(n, i + 1)) v[i] += row[j] * a[j] * b[i - j];
            for (ll j = i + 1; j; --j) row[j] += row[j - 1];
        }
        assert(binomial_convolution(a, b) == v);
    }
}

void recurrence() {
    ll n = 68, k = 400;
    V a = gen(n), c = gen(n), v = a;
    v.resize(k + 1);
    FER(i, n, k + 1) FER(j, 0, n) v[i] += v[i - j - 1] * c[j];
    assert(kth_term(a, c, k) == v[k]);
    auto w = kitamasa(c, k);
    assert(inner_product(w.begin(), w.end(), a.begin(), DMint(0)) == v[k]);
    V q(n + 1, -1);
    FER(j, 0, n) q[j + 1] = c[j];
    V b = a * q;
    b.resize(n);
    assert(bostan_mori(b, q, k) == v[k]);
}

void factors() {
    dpoly x{0, 1}, a(gen(38)), f = x * x * (x + dpoly{1}) * (a * a + dpoly{1});
    if (f.is_zero()) return;
    dpoly rebuilt{1};
    V roots;
    for (auto &[g, e] : f.factorize()) {
        assert(g.a.back() == 1 and rebuilt.gcd(g).deg() == 0);
        if (g.deg() == 1) roots.push_back(-g[0]);
        FER(i, 0, e) rebuilt *= g;
    }
    auto actual = f.roots();
    sort(actual.begin(), actual.end());
    sort(roots.begin(), roots.end());
    assert(actual == roots and rebuilt.a == f.monic().a);
    dpoly m = dpoly(gen(513)) + x.mul_xk(512), r = x;
    FER(i, 0, 14) r = (r * r) % m;
    assert(r.a == x.pow_mod(1 << 14, m).a);
    dpoly composed;
    for (ll i = a.deg(); i >= 0; --i) composed = (composed * f + dpoly{a[i]}) % m;
    assert(composed.a == a.composition_mod(f, m).a);
}

int main() {
    static_assert(sizeof(DMint) == sizeof(unsigned));
    Poly<Modular<17>> fixed{1, 2, 1};
    for (auto p : {998244353, 2013265921, 257, 2, 3, 17, 1000003, 1000000007,
                   INT_MAX, 16, 65, 1000000000, 998244353}) {
        DMint::set_mod(p);
        arithmetic(p);
        recurrence();
        if (DMint::prime) {
            series(min(p, 85));
            factors();
        } else {
            ll errors = 0;
            try { dpoly{1}.factorize(); } catch (const domain_error &) { ++errors; }
            try { dpoly{1}.roots(); } catch (const domain_error &) { ++errors; }
            try { DMint(1).sqrt(); } catch (const domain_error &) { ++errors; }
            assert(errors == 3 and DMint(p - 1).inv() == p - 1);
        }
        assert(fixed.roots() == vector<Modular<17>>{16});
        assert(Mint(-1).v == mod - 1);
        cerr << "OK dynamic " << p << '\n';
    }
    for (auto p : {-1LL, 0LL, 1LL, 2147483648LL}) {
        try { DMint::set_mod(p); assert(false); } catch (const invalid_argument &) {}
        assert(DMint::modulus == 998244353);
    }
}
