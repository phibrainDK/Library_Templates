// Welzl's algorithm: minimum enclosing circle of a set of points.
// Expected O(n) after random shuffle.
#pragma once
#include <bits/stdc++.h>
using namespace std;

using ld = long double;
const ld EPS = 1e-12;

struct Point {
    ld x, y;
    Point operator+(const Point &p) const { return {x + p.x, y + p.y}; }
    Point operator-(const Point &p) const { return {x - p.x, y - p.y}; }
    Point operator*(ld k) const { return {x * k, y * k}; }
};

inline ld dist2(Point a, Point b) {
    ld dx = a.x - b.x;
    ld dy = a.y - b.y;
    return dx * dx + dy * dy;
}

struct Circle {
    Point c;
    ld r;
    bool contains(Point p) const { return dist2(c, p) <= r * r + EPS; }
};

inline Circle circle2(Point a, Point b) {
    Point c = (a + b) * 0.5L;
    ld r = sqrtl(dist2(a, b)) / 2.0L;
    return {c, r};
}

// Circuncirculo de 3 puntos (colineales -> mayor de los 3 pares).
inline Circle circle3(Point a, Point b, Point c) {
    ld ax = a.x, ay = a.y;
    ld bx = b.x, by = b.y;
    ld cx = c.x, cy = c.y;
    ld d = 2.0L * (ax * (by - cy) + bx * (cy - ay) + cx * (ay - by));
    if (fabsl(d) < EPS) {
        Circle ans = circle2(a, b);
        Circle t = circle2(a, c);
        if (t.r > ans.r) ans = t;
        t = circle2(b, c);
        if (t.r > ans.r) ans = t;
        return ans;
    }
    ld a2 = ax * ax + ay * ay;
    ld b2 = bx * bx + by * by;
    ld c2 = cx * cx + cy * cy;
    ld ux = (a2 * (by - cy) + b2 * (cy - ay) + c2 * (ay - by)) / d;
    ld uy = (a2 * (cx - bx) + b2 * (ax - cx) + c2 * (bx - ax)) / d;
    Point center = {ux, uy};
    return {center, sqrtl(dist2(center, a))};
}

// rng debe estar declarado fuera (ej: mt19937_64 rng(chrono::steady_clock::now().time_since_epoch().count());)
template <class Rng>
inline Circle minimum_enclosing_circle(vector<Point> p, Rng &rng) {
    shuffle(p.begin(), p.end(), rng);
    int n = (int)p.size();
    Circle ans = {{0, 0}, -1};
    for (int i = 0; i < n; ++i) {
        if (ans.r >= 0 && ans.contains(p[i])) continue;
        ans = {p[i], 0};
        for (int j = 0; j < i; ++j) {
            if (ans.contains(p[j])) continue;
            ans = circle2(p[i], p[j]);
            for (int k = 0; k < j; ++k) {
                if (ans.contains(p[k])) continue;
                ans = circle3(p[i], p[j], p[k]);
            }
        }
    }
    return ans;
}
