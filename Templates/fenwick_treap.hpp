#pragma once

#include <chrono>
#include <cstdint>
#include <utility>
#include <vector>

/*
 * Dynamic 2D range counter for points (position, value).
 *
 * Preconditions:
 * - insert and erase positions are in [0, size()).
 * - Each position has at most one active point.
 * - Values are distinct across all active points.
 * - erase(position, value) receives a point currently present.
 * - insert(position, value) receives a value currently absent.
 * - count receives 0 <= left <= right <= size().
 *
 * count(left, right, low, high) returns points in
 * [left, right) x [low, high).
 * Bounds are int64_t so an interval can include INT_MIN or INT_MAX.
 * insert and erase take expected O(log^2 n); build takes expected
 * O(n log^2 n); count takes expected O(log^2 n). Memory usage is O(n log n).
 */
class FenwickTreap {
    struct Node {
        int key;
        uint32_t priority;
        int left, right, size;

        Node(int key_ = 0, uint32_t priority_ = 0)
            : key(key_), priority(priority_), left(0), right(0), size(1) {}
    };

    int n_ = 0;
    int free_head_ = 0;
    std::vector<int> roots_;
    std::vector<Node> pool_;
    uint64_t seed_ = std::chrono::steady_clock::now().time_since_epoch().count();

    uint32_t next_priority() {
        seed_ += 0x9e3779b97f4a7c15ULL;
        uint64_t z = seed_;
        z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
        z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
        return z ^ (z >> 31);
    }

    int subtree_size(int node) const { return node ? pool_[node].size : 0; }

    void pull(int node) {
        pool_[node].size = 1 + subtree_size(pool_[node].left) + subtree_size(pool_[node].right);
    }

    int new_node(int value) {
        if (free_head_) {
            int node = free_head_;
            free_head_ = pool_[node].left;
            pool_[node] = Node(value, next_priority());
            return node;
        }
        pool_.emplace_back(value, next_priority());
        return static_cast<int>(pool_.size()) - 1;
    }

    void split(int node, int key, int &left, int &right) {
        if (!node) {
            left = right = 0;
            return;
        }
        if (pool_[node].key < key) {
            left = node;
            split(pool_[node].right, key, pool_[node].right, right);
            pull(left);
        } else {
            right = node;
            split(pool_[node].left, key, left, pool_[node].left);
            pull(right);
        }
    }

    int merge(int left, int right) {
        if (!left || !right) return left | right;
        if (pool_[left].priority > pool_[right].priority) {
            pool_[left].right = merge(pool_[left].right, right);
            pull(left);
            return left;
        }
        pool_[right].left = merge(left, pool_[right].left);
        pull(right);
        return right;
    }

    int insert_node(int root, int node) {
        if (!root) return node;
        if (pool_[node].priority > pool_[root].priority) {
            split(root, pool_[node].key, pool_[node].left, pool_[node].right);
            pull(node);
            return node;
        }
        if (pool_[node].key < pool_[root].key)
            pool_[root].left = insert_node(pool_[root].left, node);
        else
            pool_[root].right = insert_node(pool_[root].right, node);
        pull(root);
        return root;
    }

    int erase_node(int root, int value) {
        if (pool_[root].key == value) {
            int result = merge(pool_[root].left, pool_[root].right);
            pool_[root].left = free_head_;
            free_head_ = root;
            return result;
        }
        if (value < pool_[root].key)
            pool_[root].left = erase_node(pool_[root].left, value);
        else
            pool_[root].right = erase_node(pool_[root].right, value);
        pull(root);
        return root;
    }

    int order_of_key(int root, int64_t value) const {
        int result = 0;
        while (root) {
            if (pool_[root].key < value) {
                result += subtree_size(pool_[root].left) + 1;
                root = pool_[root].right;
            } else {
                root = pool_[root].left;
            }
        }
        return result;
    }

    int count_in_range(int root, int64_t low, int64_t high) const {
        while (root) {
            if (pool_[root].key < low) {
                root = pool_[root].right;
            } else if (pool_[root].key >= high) {
                root = pool_[root].left;
            } else {
                int left = pool_[root].left;
                int right = pool_[root].right;
                return 1 + subtree_size(left) - order_of_key(left, low) + order_of_key(right, high);
            }
        }
        return 0;
    }

    int membership_count() const {
        int result = 0;
        for (int position = 1; position <= n_; ++position)
            for (int index = position; index <= n_; index += index & -index) ++result;
        return result;
    }

    int prefix_count(int end, int64_t low, int64_t high) const {
        int result = 0;
        for (; end; end -= end & -end) result += count_in_range(roots_[end], low, high);
        return result;
    }

public:
    FenwickTreap() = default;
    FenwickTreap(const FenwickTreap &) = delete;
    FenwickTreap &operator=(const FenwickTreap &) = delete;

    FenwickTreap(FenwickTreap &&other) noexcept
        : n_(std::exchange(other.n_, 0)), free_head_(std::exchange(other.free_head_, 0)),
          roots_(std::move(other.roots_)), pool_(std::move(other.pool_)), seed_(other.seed_) {}

    FenwickTreap &operator=(FenwickTreap &&other) noexcept {
        if (this == &other) return *this;
        n_ = std::exchange(other.n_, 0);
        free_head_ = std::exchange(other.free_head_, 0);
        roots_ = std::move(other.roots_);
        pool_ = std::move(other.pool_);
        seed_ = other.seed_;
        return *this;
    }

    void build(const std::vector<int> &values) {
        n_ = static_cast<int>(values.size());
        std::vector<int>().swap(roots_);
        roots_.assign(n_ + 1, 0);
        std::vector<Node>().swap(pool_);
        pool_.reserve(membership_count() + 1);
        pool_.emplace_back();
        free_head_ = 0;
        for (int position = 0; position < n_; ++position) insert(position, values[position]);
    }

    int size() const { return n_; }

    void insert(int position, int value) {
        for (++position; position <= n_; position += position & -position)
            roots_[position] = insert_node(roots_[position], new_node(value));
    }

    void erase(int position, int value) {
        for (++position; position <= n_; position += position & -position)
            roots_[position] = erase_node(roots_[position], value);
    }

    int count(int left, int right, int64_t low, int64_t high) const {
        return prefix_count(right, low, high) - prefix_count(left, low, high);
    }
};
