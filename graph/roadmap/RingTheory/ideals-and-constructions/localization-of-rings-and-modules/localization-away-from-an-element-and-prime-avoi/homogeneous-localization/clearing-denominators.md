# Every sufficiently large power clears a homogeneous denominator

Let $A=\bigoplus_{i\in D}A_i$ be an internally graded commutative ring with identity, where $D$ is a commutative additive monoid with decidable equality. Fix $f\in A_m$. For $z$ in the homogeneous localization away from $f$, write $z_{\mathrm{ord}}$ for its value in $A[1/f]$ and $i:A\to A[1/f]$ for the ordinary localization map. There is an integer $N\ge0$ such that for every $n\ge N$ there exists $b_n\in A_{nm}$ with

$$
 i(f)^n z_{\mathrm{ord}}=i(b_n)\quad\text{in }A[1/f].
$$

It is the **image** of the indicated component that occurs: the map $i$ is not assumed injective. The numerator may depend on $n$.

## Sources

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Constructions of Schemes, Lemma 27.8.6, proof](https://stacks.math.columbia.edu/tag/01MA), rewriting a homogeneous numerator over a higher power of the denominator in positive integer degree. The eventual statement in a general monoid grading is the pinned theorem.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [HomogeneousLocalization.Away.eventually_smul_mem](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/GradedAlgebra/HomogeneousLocalization.lean#L626 "HomogeneousLocalization.Away.eventually_smul_mem").
