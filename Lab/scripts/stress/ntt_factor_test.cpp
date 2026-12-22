#include "../../../Templates/ntt_poly.hpp"

typedef int ll;
#define FER(i, l, r) for (ll i = (l); i < (r); ++i)
#define sz(x) ll((x).size())
#define pb push_back
mt19937 rng(142);

poly random_poly(ll n) {
    vector<Mint> a(n);
    for (auto &x : a) x = rng();
    a.pb(1);
    return poly(move(a));
}

poly slow_gcd(poly a, poly b) {
    while (!b.is_zero()) {
        a = a.divmod_slow(b).second;
        swap(a, b);
    }
    return a.monic();
}

poly slow_pow(poly a, uint64_t k, const poly &f) {
    poly b{1};
    while (k) {
        if (k & 1) b = (b * a) % f;
        a = a * a % f;
        k >>= 1;
    }
    return b;
}

void verify(poly f) {
    auto factors = f.factorize();
    poly prod{1}, x{0, 1};
    vector<Mint> expected;
    for (auto &[g, e] : factors) {
        assert(g.deg() > 0 and g.a.back() == 1 and e > 0);
        assert(slow_gcd(prod, g).deg() == 0);
        poly h = x;
        FER(d, 1, g.deg() / 2 + 1) {
            h = slow_pow(h, mod, g);
            assert(slow_gcd(g, h - x).deg() == 0);
        }
        FER(i, 0, e) prod *= g;
        if (g.deg() == 1) expected.pb(-g.a[0]);
    }
    assert(prod.a == f.monic().a);
    auto roots = f.roots();
    sort(roots.begin(), roots.end());
    sort(expected.begin(), expected.end());
    assert(roots == expected);
    if (mod <= 17)
        FER(i, 0, mod) assert((f.eval(i) == 0) == binary_search(roots.begin(), roots.end(), Mint(i)));
}

int main() {
    assert(poly{}.gcd({}).is_zero());
    assert(poly{1}.pow_mod(0, poly{1}).is_zero());
    ll errors = 0;
    try { poly{}.roots(); } catch (const domain_error &) { ++errors; }
    try { poly{}.factorize(); } catch (const domain_error &) { ++errors; }
    try { poly{1}.pow_mod(0, {}); } catch (const domain_error &) { ++errors; }
    assert(errors == 3);
    FER(i, 0, 100) {
        poly f = random_poly(i % 23), g = random_poly(i % 11 + 1), h = random_poly(7);
        verify(f * Mint(mod - 1));
        if (i < 20) verify(f * f * h * h * h);
        poly r;
        for (ll j = f.deg(); j >= 0; --j) r = (r * h + poly{f.a[j]}) % g;
        assert(f.composition_mod(h, g).a == r.a);
    }
    if (mod == 2) FER(mask, 1, 1024) {
        vector<Mint> v;
        FER(i, 0, 10) v.pb(mask >> i & 1);
        verify(poly(move(v)));
    }
    for (auto n : {97, 385, 512, 520}) {
        poly f = random_poly(n), a = random_poly(n - 1);
        assert(a.pow_mod(UINT64_MAX, f).a == slow_pow(a, UINT64_MAX, f).a);
    }
    for (auto d : {15, 32, 77}) {
        poly f = random_poly(33), a = random_poly(31), t = a;
        ntt::PolyReducer red(f);
        FER(i, 1, d) t = slow_pow(t, mod, f) + a;
        assert(ntt::PolyFactorization{}.trace(a, d, red).a == t.a);
    }
    verify(random_poly(93));
    poly many{1};
    FER(i, 0, 512) many *= poly{-i, 1};
    auto roots = many.roots();
    assert(sz(roots) == min<int64_t>(512, mod));
    sort(roots.begin(), roots.end());
    FER(i, 0, sz(roots)) assert(roots[i] == i);
    poly rebuilt{1};
    for (auto &[g, e] : many.factorize()) {
        assert(g.deg() == 1);
        FER(i, 0, e) rebuilt *= g;
    }
    assert(rebuilt.a == many.a);
    poly a = random_poly(17000), g = random_poly(12), f = random_poly(17), r;
    for (ll j = a.deg(); j >= 0; --j) r = (r * g + poly{a.a[j]}) % f;
    assert(a.composition_mod(g, f).a == r.a);
    for (auto n : {193, 512, 4096, 4201, 8192}) {
        poly x = random_poly(n), y = random_poly(n - 1), z = random_poly(n / 5);
        auto [u, v] = ntt::half_gcd(x, y).apply(x, y);
        assert(u.deg() >= x.size() / 2 and v.deg() < x.size() / 2);
        assert((x * z).gcd(y * z).a == (slow_gcd(x, y) * z).a);
    }
    cerr << "OK factorization " << mod << '\n';
}
