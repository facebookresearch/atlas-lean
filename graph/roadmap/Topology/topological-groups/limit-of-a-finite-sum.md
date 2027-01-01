# Limit of a finite sum

Let $M$ be an additive commutative monoid with a topology in which addition $M \times M \to M$ is continuous (for
example $\mathbb{R}$), let $F$ be a filter on a set $\alpha$, and let the index set $s$ be finite. Suppose that every
$i \in s$ has a function $f_i : \alpha \to M$ tending to $a_i \in M$ along $F$. Then $x \mapsto \sum_{i \in s} f_i(x)$
tends to $\sum_{i \in s} a_i$ along $F$.

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, file
  Mathlib/Topology/Algebra/Monoid.lean, lines 940–944.
  <https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Monoid.lean#L940-L944>
