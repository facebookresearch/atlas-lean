# Right cancellation and the tensor-square test for a commutative ring map

Let $f:R\to S$ be the structure map of a commutative unital $R$-algebra $S$, where $R$ is a commutative ring with identity. The following conditions are equivalent:

- For every commutative ring $T$ with identity and all unital maps $g,h:S\to T$, the equality $g\circ f=h\circ f$ forces $g=h$. In this case $f$ is an epimorphism of commutative rings.
- The $R$-linear map $S\otimes_R S\to S$ sending $x\otimes y$ to $xy$ is injective.

## Sources

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Tag 04VN](https://stacks.math.columbia.edu/tag/04VN), Lemma 10.107.1, first and fourth conditions. The multiplication map in that statement is an isomorphism; the pinned predicate uses its injectivity.
- Silvana Bazzoni and Leonid Positselski, [*Matlis Category Equivalences for a Ring Epimorphism*](https://arxiv.org/pdf/1907.04973v1), arXiv:1907.04973v1 (11 July 2019), Introduction, pp. 1–2, opening characterization by right cancellation.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [CommRingCat.epi_iff_epi](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Category/Ring/Epi.lean#L26 "CommRingCat.epi_iff_epi").
