# When adjoining a root of a monic polynomial gives a nonzero ring

Let $R$ be a commutative ring with identity and let $f\in R[X]$ be monic. Then

$$
0\ne 1\text{ in }R[X]/(f)\quad\Longleftrightarrow\quad \deg f>0.
$$

Here monic means that the leading coefficient is $1$. The zero polynomial has leading coefficient $0$ and degree $-\infty$, so the conventions also cover the zero ring.

## Sources

- Mathlib, [nontriviality of the root adjunction](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/AdjoinRoot.lean#L87 "AdjoinRoot.nontrivial_iff_of_monic").
