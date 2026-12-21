# Testing formal smoothness by a section modulo the square of a presentation kernel

Let $P$ and $A$ be commutative unital $R$-algebras over a commutative ring $R$ with identity. Suppose $P$ is formally smooth over $R$ and $f:P\to A$ is a surjective $R$-algebra homomorphism. Put $J=\ker f$ and let $\bar f:P/J^2\to A$ be induced by $f$. Then $A$ is formally smooth over $R$ if and only if there is an $R$-algebra map $s:A\to P/J^2$ for which $\bar f\circ s=\operatorname{id}_A$. The section is sought in $P/J^2$, not in $P$.

## Sources

- The Stacks Project, *Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Proposition 10.138.8(1)–(3), Tag 031J](https://stacks.math.columbia.edu/tag/031J), for a surjection from a formally smooth algebra.
- The Stacks Project, *Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Lemma 10.138.5, Tag 00TL](https://stacks.math.columbia.edu/tag/00TL), for the polynomial-source case; the extension to formally smooth sources is also stated in [Remark 10.138.6, Tag 00TM](https://stacks.math.columbia.edu/tag/00TM).
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Algebra.FormallySmooth.iff_split_surjection](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Smooth/Basic.lean#L328 "Algebra.FormallySmooth.iff_split_surjection").
