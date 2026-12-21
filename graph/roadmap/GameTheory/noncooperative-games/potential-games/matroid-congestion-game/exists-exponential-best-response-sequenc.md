# Non-matroid strategy spaces admit exponentially long best-response sequences

There is
a constant `C` with the following property. Let `F` be a nonempty family of subsets of a finite
set `R` that is an anti-chain, no member of `F` being a proper subset of another, and that is not
the set of bases of any matroid on `R`, and let `n ≥ 1`. Then there are a congestion game `G`
with `4n` players and a finite set `R'` of at most `C n |R|` resources, injections `f i : R ↪ R'`
for the players `i` and natural-number delays `D r k`, nondecreasing in the load `k`, such that

* the resource sets of player `i`'s strategies are exactly the images `f i '' X` of the members
  `X` of `F`,
* `G.delay r k = D r k` for every resource `r` and load `k`, and
* some sequence of `2ⁿ` best-response moves `s 0 → s 1 → ⋯ → s (2ⁿ)` exists in `G`.

Ackermann, Röglin and Vöcking's version (Theorem 3.1): for every non-matroid anti-chain `Σ` on a
set of resources `R` and every `n ∈ ℕ` there is a congestion game with `4n` players, each with a
strategy space isomorphic to `Σ`, and `O(n · |R|)` resources with non-negative and
non-decreasing delay functions, that has a best response sequence of length `2ⁿ`.

## Sources

- H. Ackermann, H. Röglin and B. Vöcking, "On the impact of combinatorial structure on congestion games", Journal of the ACM 55(6) (2008), 1–22, numbering of the authors' version of 18 December 2007 (the version read): Theorem 3.1.
