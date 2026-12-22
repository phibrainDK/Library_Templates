// Push-Relabel max-flow con gap heuristic.
// O(V^2 * sqrt(E)) practico, muy rapido en grafos densos.
#pragma once
#include <bits/stdc++.h>
using namespace std;

using ll = long long;

struct PR_Edge {
    ll from, to, cap, flow, index;
    PR_Edge(ll from, ll to, ll cap, ll flow, ll index)
        : from(from), to(to), cap(cap), flow(flow), index(index) {}
};

struct PushRelabel {
    ll N;
    vector<vector<PR_Edge>> G;
    vector<ll> excess, dist, active, count;
    queue<ll> Q;

    PushRelabel(ll N = 0) { init(N); }

    inline void init(ll n) {
        N = n;
        G.assign(N, {});
        excess.assign(N, 0);
        dist.assign(N, 0);
        active.assign(N, 0);
        count.assign(2 * N, 0);
        while (!Q.empty()) Q.pop();
    }

    inline void AddEdge(ll from, ll to, ll cap) {
        G[from].push_back(PR_Edge(from, to, cap, 0, (ll)G[to].size()));
        if (from == to) G[from].back().index++;
        G[to].push_back(PR_Edge(to, from, 0, 0, (ll)G[from].size() - 1));
    }

    inline void Enqueue(ll v) {
        if (!active[v] && excess[v] > 0) {
            active[v] = 1;
            Q.push(v);
        }
    }

    inline void Push(PR_Edge &e) {
        ll amt = min(excess[e.from], e.cap - e.flow);
        if (dist[e.from] <= dist[e.to] || amt == 0) return;
        e.flow += amt;
        G[e.to][e.index].flow -= amt;
        excess[e.to] += amt;
        excess[e.from] -= amt;
        Enqueue(e.to);
    }

    inline void Gap(ll k) {
        for (ll v = 0; v < N; ++v) {
            if (dist[v] < k) continue;
            count[dist[v]]--;
            dist[v] = max(dist[v], N + 1);
            count[dist[v]]++;
            Enqueue(v);
        }
    }

    inline void Relabel(ll v) {
        count[dist[v]]--;
        dist[v] = 2 * N;
        for (auto &e : G[v])
            if (e.cap - e.flow > 0)
                dist[v] = min(dist[v], dist[e.to] + 1);
        count[dist[v]]++;
        Enqueue(v);
    }

    inline void Discharge(ll v) {
        for (ll i = 0; excess[v] > 0 && i < (ll)G[v].size(); ++i)
            Push(G[v][i]);
        if (excess[v] > 0) {
            if (count[dist[v]] == 1)
                Gap(dist[v]);
            else
                Relabel(v);
        }
    }

    inline ll GetMaxFlow(ll s, ll t) {
        count[0] = N - 1;
        count[N] = 1;
        dist[s] = N;
        active[s] = active[t] = 1;
        for (auto &e : G[s]) {
            excess[s] += e.cap;
            Push(e);
        }
        while (!Q.empty()) {
            ll v = Q.front();
            Q.pop();
            active[v] = 0;
            Discharge(v);
        }
        ll totflow = 0;
        for (auto &e : G[s]) totflow += e.flow;
        return totflow;
    }
};
