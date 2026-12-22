# Every member of a ZF set has strictly smaller ordinal rank

Let $x$ and $y$ be sets in `ZFSet` (the quotient of well-founded trees by extensional equivalence at a fixed universe level). If $y \in x$, then

$$\operatorname{rank}(y) < \operatorname{rank}(x),$$

where $\operatorname{rank}$ is the ordinal rank defined recursively on membership by $\operatorname{rank}(z) = \sup_{w \in z}(\operatorname{rank}(w) + 1)$.

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: `ZFSet.rank_lt_of_mem`, <https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/SetTheory/ZFC/Rank.lean#L145-L146>.
- Tim Button, *Set Theory: An Open Introduction*, Open Logic Project, Fall 2021 edition, §11.6, Proposition 11.18, p. 159 (if $B \in A$, then $\operatorname{rank}(B) \in \operatorname{rank}(A)$), <https://builds.openlogicproject.org/courses/set-theory/settheory-screen.pdf>.
- J. Donald Monk, *Notes on Set Theory*, July 22, 2024, Chapter 12, Theorem 12.7(ii), pp. 175–176 (for every $y \in x$, $\operatorname{rank}(y) < \operatorname{rank}(x)$), <https://euclid.colorado.edu/~monkd/full.pdf>.
