#include "../../../Templates/ntt_poly.hpp"

typedef int ll;
using V = vector<Mint>;
#define sz(x) ll((x).size())
#define FER(i, a, b) for (ll i = (a); i < (b); ++i)
mt19937 rng(42);

poly gen_poly(ll n) {
    V a(n);
    for (auto &x : a) x = rng();
    return poly(move(a));
}

void check_sqrt(const poly &f, ll n, bool exists) {
    auto g = f.sqrt(n);
    assert(g.has_value() == exists);
    if (g) {
        assert(g->size() <= n);
        assert(((*g) * (*g)).mod_xk(n).a == f.mod_xk(n).a);
        assert(g->is_zero() == f.mod_xk(n).is_zero());
    }
}

void roots() {
    if (mod <= 17) {
        ll n = mod <= 3 ? 6 : 3, total = 1;
        FER(i, 0, n) total *= mod;
        auto decode = [&](ll mask) {
            V a(n);
            for (auto &x : a) x = mask % mod, mask /= mod;
            return poly(move(a));
        };
        vector<bool> possible(total);
        FER(i, 0, total) {
            auto g = decode(i);
            ll mask = 0;
            for (ll j = n - 1; j >= 0; --j) {
                Mint x = 0;
                FER(k, 0, j + 1) x += g[k] * g[j - k];
                mask = mask * mod + x.v;
            }
            possible[mask] = true;
        }
        FER(i, 0, total) check_sqrt(decode(i), n, possible[i]);
    }
    assert(Mint(0).sqrt().value() == 0);
    check_sqrt({}, 4, true);
    check_sqrt(poly{0, 1}, 4, false);
    check_sqrt(poly{0, 0, 1}, 2, true);
    check_sqrt(poly{1, 2}, 0, true);
    poly raw;
    raw.a.resize(8);
    check_sqrt(raw, 8, true);
    if (mod == 2) {
        check_sqrt(poly{1, 1}, 2, false);
        check_sqrt(poly{1, 0, 1}, 3, true);
        return;
    }
    Mint bad = 2;
    while (bad.pow((mod - 1) / 2) == 1) bad += 1;
    assert(!bad.sqrt());
    check_sqrt(poly{bad}, 4, false);
    check_sqrt(poly{0, 0, bad}, 4, false);
    check_sqrt(poly{0, 0, bad}, 2, true);
    for (auto n : {1, 2, 3, 16, 17, 33, 77, 256, 513}) {
        for (auto d : {0, 1, n / 2, n - 1, n}) {
            auto f = gen_poly(n);
            f = (f * f).mul_xk(2 * d);
            check_sqrt(f, n, true);
            check_sqrt(poly{4, 3, 1}.mul_xk(2 * d), n, true);
        }
    }
}

void fps() {
    assert(poly::interpolate({}, {}).is_zero());
    assert(poly::interpolate({3}, {2}).a == V{2});
    assert(poly::interpolate({0, 1, 2}, {1, 6, 17}).a == V({1, 2, 3}));
    assert(poly{}.mul_xk(3).is_zero());
    assert(poly{}.exp(0).is_zero());
    assert(poly{1}.exp(0).is_zero());
    assert(poly{1}.eval(V{}).empty());
    assert(poly{1}.coef(-1) == 0);
    poly f{1, 2, 3};
    assert(f.mulx(0).size() == 1 and f.mulx_sq(0).size() == 1);
    assert(f.chirpz(0, 4) == V({6, 1, 1, 1}));
    assert(f.chirpz(2, 0).empty());
    for (auto n : {2, 3, 9, 16, 17, 33, 96, 257}) {
        if (n > mod) continue;
        auto a = gen_poly(n);
        a.a.resize(n);
        a.a[0] = 1;
        a.normalize();
        assert((a * a.inverse(n)).mod_xk(n).a == V{1});
        assert(a.log(n).exp(n).a == a.a);
        assert(a.root(n, 3).pow(3, n).a == a.a);
        assert(a.pow2(5, n).a == a.pow(5, n).a);
        assert(a.differantiate().integrate().a == (a - poly{1}).a);
        auto b = a.shift(7);
        assert(b.eval(4) == a.eval(11));
        Mint z = 1;
        V points(n);
        for (auto &x : points) x = z, z *= 3;
        auto vals = a.eval(points);
        assert(a.chirpz(3, n) == vals);
        FER(i, 0, n) assert(a.eval(points[i]) == vals[i]);
        iota(points.begin(), points.end(), 0);
        vals = a.eval(points);
        assert(poly::interpolate(points, vals).a == a.a);
    }
    for (auto n : {1, 7, 260, 500}) {
        poly b = gen_poly(n), q = gen_poly(n + 1), r = gen_poly(n - 1);
        if (b.size() != n) continue;
        auto qr = (b * q + r).divmod(b);
        assert(qr.first.a == q.a and qr.second.a == r.a);
    }
}

int main() {
    roots();
    if (mod > 3) fps();
    assert(Mint(2).pow(ULLONG_MAX) == (mod == 2 ? Mint(0) : Mint(2).pow(ULLONG_MAX % (mod - 1))));
    assert(Modular<16>(3).inv() == 11);
    ll errors = 0;
    try { (void)(Mint(1) / Mint(0)); } catch (const domain_error &) { ++errors; }
    try { (void)Modular<16>(2).inv(); } catch (const domain_error &) { ++errors; }
    try { (void)poly{1}.divmod(poly{}); } catch (const domain_error &) { ++errors; }
    try { (void)poly{}.inverse(4); } catch (const domain_error &) { ++errors; }
    try { (void)poly{}.log(4); } catch (const domain_error &) { ++errors; }
    assert(errors == 5);
    cout << "OK " << mod << '\n';
}
