# Decomposition of a real $L^p$ functional into bounded positive functionals

Let $E=L^p(\mathbb R^n,\mu;\mathbb R)$ for a positive Radon measure $\mu$ and $1\le p<\infty$. Let $L:E\to\mathbb R$ be bounded and real linear. For $u\ge0$ let $P(u)$ and $N(u)$ be respectively the supremum of $L(g)$ and the negative of its infimum as $g$ runs through $E$ with $0\le g\le u$, using the almost-everywhere order.

For arbitrary $f\in E$, write $f^+=\max(f,0)$ and $f^-=\max(-f,0)$. The formulas

$$
 L^+(f)=P(f^+)-P(f^-),\qquad L^-(f)=N(f^+)-N(f^-)
$$

define bounded real linear functionals on all of $E$. Both are positive: each takes a nonnegative value on every class that is nonnegative $\mu$-almost everywhere. Their difference is $L$.

## Depends on

- [The space $L^p$ of a measure](../normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Regular measure](../../measures/regular-measures/radon-measures/regular.md)
- [Continuous dual of a topological module](../../../Topology/topological-modules/dual-space.md)
- [Least upper bound of a subset](../../../Order/ordered-sets/supremum.md)
- [Linear extension from the positive cone of a vector lattice](../../../Algebra/ordered-algebraic-structures/ordered-rings-and-fields/linear-extension-from-the-positive-cone-of-a-vector-lattice.md): apply to each of the two maps on nonnegative classes.
- [Bounded linear operator between normed spaces, and its operator norm](../../../Analysis/operator-theory/bounded-operators/bounded-linear-operator.md)

## Proof depends on

- [Order-interval bounds and additivity for a real $L^p$ functional](order-intervals-for-a-real-lp-functional.md): supplies addition, nonnegative homogeneity and bounds for the cone maps, and their difference there.
- [Monotonicity of the integral almost everywhere](../../integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-mono-ae.md): domination by $|f|$ bounds the norms of the two parts by the norm of $f$.

## Sources

- Juha Kinnunen, *Real Analysis*, Aalto University, 2026 (PDF of 2 April 2026), [§5.1, Theorem 5.2, p. 115](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=118) (hypotheses and positivity); [proof, step (11), pp. 120–122](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=123), particularly [p. 122, extension by the positive and negative parts of the input](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=125).
- D. H. Fremlin, *Measure Theory*, vol. 3, chapter 35, [Lemma 355D, p. 39](https://www1.essex.ac.uk/maths/people/fremlin/chap35.pdf#page=39), for the linearity step in the extension from the cone. The norm bound uses Kinnunen's [cone bounds on p. 121](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=124), not a continuity assertion in Lemma 355D.
- Mathlib, [`MeasureTheory.Lp.coeFn_le`, `coeFn_nonneg` and `instIsOrderedAddMonoid`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/LpOrder.lean#L44-L61) for the almost-everywhere order and its translation invariance; [`MeasureTheory.Lp.instLattice`, `coeFn_sup` and `coeFn_inf`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/LpOrder.lean#L90-L103) for the lattice operations. See also [`MeasureTheory.Lp.coeFn_zero` and `coeFn_neg`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/LpSpace/Basic.lean#L194-L200) for representatives, [`MeasureTheory.Lp.coeFn_smul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/LpSpace/Basic.lean#L480-L481) for scalar multiplication and [`MeasureTheory.Lp.norm_le_norm_of_ae_le`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/LpSpace/Basic.lean#L379-L382) for norm comparison.

## Related topics

- [Construction of positive and negative Jordan parts](../../../Analysis/function-spaces/compact-riesz-representations/real-dual-jordan-2.md)
