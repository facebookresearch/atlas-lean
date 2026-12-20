# Formal smoothness is equivalent to the square-zero lifting test

Let $A$ be a commutative unital algebra over a commutative ring $R$ with identity. Then $A$ is formally smooth over $R$ if and only if the following test holds. For every commutative unital $R$-algebra $B$ and every ideal $I$ of $B$ satisfying $I^2=0$, reduction induces a surjection

$$\operatorname{Hom}_{R\text{-alg}}(A,B)\longrightarrow\operatorname{Hom}_{R\text{-alg}}(A,B/I),\qquad h\longmapsto q\circ h,$$

where $q:B\to B/I$ is the quotient map. Thus at least one lift is required for each map to $B/I$, not a unique lift. It suffices to take the test algebras in the larger of the universes of $R$ and $A$.

## Sources

- The Stacks Project, *Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Definition 10.138.1, Tag 00TI](https://stacks.math.columbia.edu/tag/00TI), for the existence of a dotted arrow in each square-zero lifting diagram.
- The Stacks Project, *Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Proposition 10.138.8, Tag 031J](https://stacks.math.columbia.edu/tag/031J), for equivalent criteria for formal smoothness; the pinned equivalence here uses surjectivity on algebra maps.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Algebra.FormallySmooth.iff_comp_surjective](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Smooth/Basic.lean#L368 "Algebra.FormallySmooth.iff_comp_surjective").
