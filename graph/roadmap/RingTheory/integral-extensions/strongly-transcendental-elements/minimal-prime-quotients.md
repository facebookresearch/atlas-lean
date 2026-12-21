# Strong transcendence modulo a minimal prime

Let $R$ be a commutative ring, let $S$ be a reduced commutative $R$-algebra, and let $\mathfrak q$ be a minimal prime ideal of $S$. If $x\in S$ is strongly transcendental over $R$ in $S$, then the residue class of $x$ in $S/\mathfrak q$ is strongly transcendental over $R$ in that quotient. The structure map for the conclusion is the composite $R\to S\to S/\mathfrak q$; it is not required to be injective.

## Sources

- The Stacks Project, *Algebra*, §10.123, [Lemma 10.123.8, Tag 00Q0](https://stacks.math.columbia.edu/tag/00Q0), revision `58aa52616ac4dd2abbe09658e4f090f126371076`, for an inclusion of reduced rings, with the image of the base ring in the quotient as coefficient ring. The pinned version assumes reducedness of the ambient algebra only and retains the original base via the quotient map.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [isStronglyTranscendental_mk_of_mem_minimalPrimes](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Algebraic/StronglyTranscendental.lean#L125 "isStronglyTranscendental_mk_of_mem_minimalPrimes").
