# Prime ideal theorem for distributive lattices

In a distributive lattice, every ideal disjoint from a filter extends to a prime ideal disjoint from that filter.

Let $L$ be a distributive lattice. An *ideal* of $L$ is a nonempty subset $I \subseteq L$ that is closed downwards ($y \le x \in I$ gives $y \in I$) and upward directed (any two elements of $I$ have an upper bound in $I$). A *filter* of $L$ is a nonempty subset $F \subseteq L$ that is closed upwards and downward directed (any two elements of $F$ have a lower bound in $F$). An ideal $J$ is *prime* when $J \ne L$ and its complement $L \setminus J$ is a filter. If $F$ is a filter and $I$ an ideal of $L$ with $F \cap I = \varnothing$, then there is a prime ideal $J$ of $L$ with $I \subseteq J$ and $F \cap J = \varnothing$.

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: `DistribLattice.prime_ideal_of_disjoint_filter_ideal`, <https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/PrimeSeparator.lean#L46-L48>, with `Order.Ideal` (<https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Ideal.lean#L65-L69>), `Order.PFilter` (<https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/PFilter.lean#L44-L45>) and `Order.Ideal.IsPrime` (<https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/PrimeIdeal.lean#L80-L81>).
