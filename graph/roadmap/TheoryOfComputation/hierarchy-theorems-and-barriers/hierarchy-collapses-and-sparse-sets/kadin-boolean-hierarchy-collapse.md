# Kadin's theorem: a collapse of the Boolean hierarchy collapses the polynomial hierarchy

Kadin's theorem links the Boolean hierarchy over NP to the polynomial hierarchy: if the Boolean hierarchy has only finitely many distinct levels, then the polynomial hierarchy collapses to its third level.

**Theorem (Kadin, 1988).** Let $\mathrm{BH}_1 = \mathrm{NP}$ and $\mathrm{BH}_{k+1} = \{A \setminus B : A \in \mathrm{NP},\ B \in \mathrm{BH}_k\}$, and $\mathrm{BH} = \bigcup_{k \ge 1} \mathrm{BH}_k$. If $\mathrm{BH}_k = \mathrm{co}\mbox{-}\mathrm{BH}_k$ for some $k \ge 1$ (equivalently, $\mathrm{BH} = \mathrm{BH}_k$), then $\mathrm{PH} = \Delta_3^p = \mathrm{P}^{\Sigma_2^p}$.

## Expansion

Kadin shows that a collapse $\mathrm{BH}_k = \mathrm{co}\mbox{-}\mathrm{BH}_k$ yields a sparse set $S \in \mathrm{NP}$ such that $\mathrm{coNP} \subseteq \mathrm{NP}^S$, by the hard/easy argument: an instance is easy if the many-one reduction witnesses membership via a shorter tuple, and the hard strings of each length form a sparse NP set. A $\mathrm{P}^{\Sigma_2^p}$ machine can compute the census of the hard strings by binary search and then answer every $\Sigma_3^p$ question with that census as advice, hence $\mathrm{PH} = \Delta_3^p$.

Key unstated prerequisites needed before this node is ready for formalization:

- Definition of the Boolean hierarchy $\mathrm{BH}_k$ and its complete problems $\mathrm{SAT}$-differences.
- The hard/easy string argument producing a sparse NP advice set from a reduction between $\mathrm{BH}_k$ and its complement.

## Depends on

- [Collapse of the polynomial hierarchy to a level](../../complexity-classes/polynomial-hierarchy/collapse-of-the-polynomial-hierarchy-to-a-level.md)

## Proof depends on

- [Collapse of the polynomial hierarchy to a level](../../complexity-classes/polynomial-hierarchy/collapse-of-the-polynomial-hierarchy-to-a-level.md)

## Sources

- J. Kadin, "The polynomial time hierarchy collapses if the Boolean hierarchy collapses", SIAM Journal on Computing 17(6) (1988), 1263–1282, [doi:10.1137/0217080](https://doi.org/10.1137/0217080) (main theorem, stated in the abstract and Section 1).
