# Detecting whether the right tensor factor is nonzero

Let $R$ be a commutative ring with identity and let $M$ and $P$ be $R$-modules. If $M$ is faithfully flat over $R$, then

$$M\otimes_R P\ne 0\quad\Longleftrightarrow\quad P\ne 0.$$

Here a module is nonzero if it has two distinct elements. The right factor $P$ is arbitrary, including the zero module. It need not be flat or finitely generated, and its universe need not be bounded by those of $R$ and $M$.

## Sources

- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`Module.FaithfullyFlat.nontrivial_tensorProduct_iff_right`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Flat/FaithfullyFlat/Basic.lean#L227-L229), with the [ring and left module](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Flat/FaithfullyFlat/Basic.lean#L57) and the [independent right module](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Flat/FaithfullyFlat/Basic.lean#L214).
