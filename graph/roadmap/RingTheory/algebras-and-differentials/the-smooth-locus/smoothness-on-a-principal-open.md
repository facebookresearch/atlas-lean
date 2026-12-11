# A principal open lies in the smooth locus exactly when its algebra is smooth

Let $A$ be a finitely presented commutative algebra over a commutative ring $R$ with identity, and let $f\in A$. Put $D(f)=\{\mathfrak p\in\operatorname{Spec} A\mid f\notin\mathfrak p\}$. Let $U_{A/R}$ be the set of primes where the local ring of $A$ is formally smooth over $R$. Then

$$D(f)\subseteq U_{A/R}\quad\Longleftrightarrow\quad A[1/f]\text{ is smooth over }R.$$

The right side concerns the algebra of the whole principal open, not just the local ring at one of its points. Smooth here means both formally smooth and finitely presented.

## Related results

- [Smoothness at a prime from smoothness of a basic open](../smooth-and-formally-smooth-algebras/is-smooth-at-of-formally-smooth-localiza.md)

## Sources

- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [Algebra.basicOpen_subset_smoothLocus_iff_smooth](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Smooth/Locus.lean#L92 "Algebra.basicOpen_subset_smoothLocus_iff_smooth").
