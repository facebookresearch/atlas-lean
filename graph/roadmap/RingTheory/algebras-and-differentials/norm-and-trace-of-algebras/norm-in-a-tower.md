# Composition of norms in a free algebra tower

Let $R$ and $S$ be commutative rings with identity and let $T$ be an associative ring with identity. Suppose $S$ is an $R$-algebra, $T$ is an $S$-algebra and an $R$-algebra, and the structure map $R\to T$ is the composite through $S$. The scalar images in $T$ are central. If $S$ is free as an $R$-module and $T$ is free as an $S$-module, then, for each $a\in T$,

$$
N_{S/R}\bigl(N_{T/S}(a)\bigr)=N_{T/R}(a).
$$

The bases need not be finite. The norm here uses the determinant convention giving $1$ on a module with no finite basis.

## Sources

- The Stacks Project, revision 58aa52616ac4dd2abbe09658e4f090f126371076, Fields, Lemma 9.20.5, norm identity for finite towers of fields; the unrestricted free ranks and noncommutative top algebra are not part of the source, <https://stacks.math.columbia.edu/tag/0BIJ>.
- J. S. Milne, *Fields and Galois Theory*, v5.10 (September 2022), <https://www.jmilne.org/math/CourseNotes/FT.pdf>, Chapter 5, Proposition 5.48, p. 84, for finite field towers.
- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [Algebra.norm_norm](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Norm/Transitivity.lean#L199 "Algebra.norm_norm"), [Algebra.norm_eq_one_of_not_exists_basis](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Norm/Defs.lean#L70 "Algebra.norm_eq_one_of_not_exists_basis").
