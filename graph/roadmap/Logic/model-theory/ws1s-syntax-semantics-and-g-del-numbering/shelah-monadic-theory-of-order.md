# Shelah's composition method for monadic theories of order

Shelah's composition method shows that the monadic second-order theory of every ordinal below omega two is decidable, reproves decidability of the monadic theory of countable linear orders, and reduces the monadic theory of an ordered sum to the monadic theory of its index order labelled by the types of the summands.

**Theorem (Shelah, 1975).** For a linear order $(L, <)$, the monadic theory of $L$ is the set of sentences of monadic second-order logic over $<$ (with quantification over elements and over subsets of $L$) true in $L$. (i) Composition: for every $k$ the monadic $k$-type of an ordered sum $\sum_{i \in I} L_i$ is computable from the monadic theory of the index order $I$ expanded by the predicates recording which summands have each $k$-type. (ii) The monadic theory of every ordinal $\alpha < \omega_2$ is decidable, and the monadic theory of the class of all countable linear orders is decidable.

## Expansion

The composition theorem is proved by a Feferman–Vaught style analysis of Ehrenfeucht–Fraïssé games for monadic second-order logic on ordered sums: a strategy on each summand and on the index order combine. Decidability for countable ordinals and for the class of countable orders then follows from Ramsey-theoretic decompositions: every countable order can be decomposed into summands of homogeneous types, and the finitely many possible $k$-types can be computed by iterating the composition over $\omega$, $\omega^*$ and shuffles. For ordinals below $\omega_2$ the analysis uses the closed unbounded filter on $\omega_1$.

Key unstated prerequisites needed before this node is ready for formalization:

- Monadic Ehrenfeucht–Fraïssé games and the composition of monadic types under ordered sums
- Ramsey-type homogeneous decompositions of linear orders for monadic types

## Depends on

None.

## Proof depends on

None.

## Sources

- S. Shelah, "The monadic theory of order", Annals of Mathematics 102(3) (1975), 379–419, [doi:10.2307/1971037](https://doi.org/10.2307/1971037) (composition theorem and decidability theorems).
