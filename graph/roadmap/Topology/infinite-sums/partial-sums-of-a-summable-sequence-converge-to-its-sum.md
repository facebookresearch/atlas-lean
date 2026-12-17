# Partial sums of a summable sequence converge to its sum

Let $M$ be an additive commutative monoid with a topology, and let $f : \mathbb{N} \to M$ be summable: its sums over the
finite subsets of $\mathbb{N}$ converge to some element of $M$ as the finite subset grows, that is, along the filter of
finite subsets ordered by inclusion. Write $\sum_{i \ge 0} f(i)$ for the sum of $f$, an element to which these finite
sums converge, chosen once for all (the only one when $M$ is Hausdorff). Then the partial sums $\sum_{i < n} f(i)$ tend
to $\sum_{i \ge 0} f(i)$ as $n \to \infty$.

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, file
  Mathlib/Topology/Algebra/InfiniteSum/NatInt.lean, lines 52–58.
  <https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/InfiniteSum/NatInt.lean#L52-L58>
