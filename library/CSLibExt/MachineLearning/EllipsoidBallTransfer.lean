/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Affine transfer of an ellipsoid approximation to a ball

An invertible affine change of variables carries a two-layer network to a two-layer network with
the same activation and the same number of units, and it carries the squared error of
approximating the indicator of an ellipsoid against one density to the squared error of
approximating the indicator of a ball against the transported density.

## Main statement

* `Cslib.MachineLearning.DepthSeparation.ellipsoid_to_ball_approximation_transfer`

## References

* For `Cslib.MachineLearning.DepthSeparation.ellipsoid_to_ball_approximation_transfer`, as
  credited on the repository page
  `graph/roadmap/ComputerScience/machine-learning/neural-networks/`
  `depth-separation-and-multivariate-expressivity/ellipsoid-to-ball-approximation-transfer.md`:
  [I. Safran and O. Shamir, *Depth-width tradeoffs in approximating natural functions with
  neural networks*][safran2017depth] (Section 3, proof of Theorem 1, equations (1)–(4))
  (not read; unverified)
-/

public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace Cslib.MachineLearning.DepthSeparation

/-- **Affine transfer of an ellipsoid approximation to a ball.** Let $d \ge 2$ and $w \ge 1$ be
integers, let $A \in \mathbb{R}^{d \times d}$ be invertible, and take $b \in \mathbb{R}^d$ and
$r, t > 0$. Put $T(x) = (t/r)(Ax + b)$. For a continuous probability density $\rho$ with respect
to Lebesgue measure on $\mathbb{R}^d$, set $\gamma(x) = |\det((t/r)A)| \rho(T(x))$. Fix a Borel
measurable activation $\sigma : \mathbb{R} \to \mathbb{R}$, and call a two-layer network of width
at most $w$ a function $F(x) = \sum_{j=1}^m a_j \sigma(u_j^\top x + \beta_j)$ with
$1 \le m \le w$, $u_j \in \mathbb{R}^d$ and $a_j, \beta_j \in \mathbb{R}$. Then for every such
network $F$, the function $H = F \circ T^{-1}$ is also a two-layer network with the same
activation and width at most $w$, and

$$
\int_{\mathbb{R}^d} \bigl(H(y) - \mathbf{1}\{\|y\|_2 \le t\}\bigr)^2 \rho(y)\,dy
  = \int_{\mathbb{R}^d} \bigl(F(x) - \mathbf{1}\{\|Ax + b\|_2 \le r\}\bigr)^2 \gamma(x)\,dx,
$$

where $\|\cdot\|_2$ is the Euclidean norm and $\mathbf{1}\{P\}$ is $1$ when $P$ holds and $0$
otherwise.

In the statement below, $\mathbb{R}^d$ is `EuclideanSpace ℝ (Fin d)`, $A$ acts by
`Matrix.toEuclideanLin A`, $u_j^\top x$ is the inner product $\langle u_j, x \rangle$, and the
indicators are those of `Metric.closedBall 0 t` and of the ellipsoid $\{x : \|Ax + b\|_2 \le r\}$.
The inverse $T^{-1}(y) = A^{-1}((r/t)y - b)$ is written out as `Tinv`; the first two conjuncts state
that it inverts $T$, and the third gives the units of $H$. The integrals are Bochner integrals,
taken as $0$ when the integrand is not integrable. The hypotheses $d \ge 2$ and $w \ge 1$, the
continuity, nonnegativity and unit mass of $\rho$, and the measurability of $\sigma$ are the page's;
the proof does not use them, since the change of variables and the rewriting of the network hold for
every function $\rho$ and every activation $\sigma$.

Source: as stated on the repository page
`graph/roadmap/ComputerScience/machine-learning/neural-networks/`
`depth-separation-and-multivariate-expressivity/ellipsoid-to-ball-approximation-transfer.md`,
which credits [I. Safran and O. Shamir, *Depth-width tradeoffs in approximating natural functions
with neural networks*][safran2017depth], Section 3, proof of Theorem 1, equations (1)–(4)
(not read; unverified). -/
@[nolint unusedArguments]
theorem ellipsoid_to_ball_approximation_transfer {d w : ℕ} (_hd : 2 ≤ d) (_hw : 1 ≤ w)
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.det ≠ 0) (b : EuclideanSpace ℝ (Fin d)) {r t : ℝ}
    (hr : 0 < r) (ht : 0 < t) (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (_hρ_cont : Continuous ρ)
    (_hρ_nonneg : ∀ y, 0 ≤ ρ y) (_hρ_int : ∫ y, ρ y = 1) (σ : ℝ → ℝ) (_hσ : Measurable σ)
    {m : ℕ} (hm : 1 ≤ m) (hmw : m ≤ w) (a β : Fin m → ℝ)
    (u : Fin m → EuclideanSpace ℝ (Fin d)) :
    let T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun x ↦ (t / r) • (Matrix.toEuclideanLin A x + b)
    let Tinv : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun y ↦ Matrix.toEuclideanLin A⁻¹ ((r / t) • y - b)
    let F : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∑ j, a j * σ (⟪u j, x⟫ + β j)
    let γ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ |((t / r) • A).det| * ρ (T x)
    (∀ x, Tinv (T x) = x) ∧ (∀ y, T (Tinv y) = y) ∧
    (∃ (m' : ℕ) (a' β' : Fin m' → ℝ) (u' : Fin m' → EuclideanSpace ℝ (Fin d)),
      1 ≤ m' ∧ m' ≤ w ∧ ∀ y, F (Tinv y) = ∑ j, a' j * σ (⟪u' j, y⟫ + β' j)) ∧
    ∫ y, (F (Tinv y) - (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) t).indicator 1 y) ^ 2 *
        ρ y =
      ∫ x, (F x - {x | ‖Matrix.toEuclideanLin A x + b‖ ≤ r}.indicator 1 x) ^ 2 * γ x := by
  intro T Tinv F γ
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have hcr : (r / t) * (t / r) = 1 := by field_simp
  have hrc : (t / r) * (r / t) = 1 := by field_simp
  have hLiL : ∀ x, Matrix.toEuclideanLin A⁻¹ (Matrix.toEuclideanLin A x) = x := by
    intro x
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, Matrix.nonsing_inv_mul _ hAu,
      Matrix.toLpLin_one, LinearMap.id_apply]
  have hLLi : ∀ y, Matrix.toEuclideanLin A (Matrix.toEuclideanLin A⁻¹ y) = y := by
    intro y
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, Matrix.mul_nonsing_inv _ hAu,
      Matrix.toLpLin_one, LinearMap.id_apply]
  have hTinvT : ∀ x, Tinv (T x) = x := by
    intro x
    simp only [Tinv, T, smul_smul, hcr, one_smul, add_sub_cancel_right, hLiL]
  have hTTinv : ∀ y, T (Tinv y) = y := by
    intro y
    simp only [Tinv, T, hLLi, sub_add_cancel, smul_smul, hrc, one_smul]
  refine ⟨hTinvT, hTTinv, ?_, ?_⟩
  · set Li := Matrix.toEuclideanLin A⁻¹
    refine ⟨m, a, fun j ↦ β j - ⟪LinearMap.adjoint Li (u j), b⟫,
      fun j ↦ (r / t) • LinearMap.adjoint Li (u j), hm, hmw, fun y ↦ ?_⟩
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 2
    simp only [Tinv]
    rw [← LinearMap.adjoint_inner_left, inner_sub_right, real_inner_smul_right,
      real_inner_smul_left]
    ring
  · set L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
      (t / r) • Matrix.toEuclideanLin A with hLdef
    have hT : ∀ x, T x = L x + (t / r) • b := by
      intro x
      simp only [T, L, LinearMap.smul_apply, smul_add]
    have hdetL : LinearMap.det L = ((t / r) • A).det := by
      rw [hLdef, LinearMap.det_smul, LinearMap.det_toLpLin, Matrix.det_smul,
        finrank_euclideanSpace, Fintype.card_fin]
    have hdet0 : LinearMap.det L ≠ 0 := by
      rw [hdetL, Matrix.det_smul]
      exact mul_ne_zero (pow_ne_zero _ (div_pos ht hr).ne') hA
    have hLinj : Function.Injective L := by
      intro x y hxy
      have h := congrArg (fun z ↦ Matrix.toEuclideanLin A⁻¹ ((r / t) • z)) hxy
      simpa only [L, LinearMap.smul_apply, smul_smul, hcr, one_smul, hLiL] using h
    have hemb : MeasurableEmbedding L :=
      (LinearMap.isClosedEmbedding_of_injective
        (LinearMap.ker_eq_bot.mpr hLinj)).measurableEmbedding
    set g : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
      (F (Tinv y) - (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) t).indicator 1 y) ^ 2 * ρ y
    have hind : ∀ x, (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) t).indicator
        (1 : EuclideanSpace ℝ (Fin d) → ℝ) (T x) =
        {x | ‖Matrix.toEuclideanLin A x + b‖ ≤ r}.indicator 1 x := by
      intro x
      have hiff : T x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) t ↔
          x ∈ {x | ‖Matrix.toEuclideanLin A x + b‖ ≤ r} := by
        rw [Metric.mem_closedBall, dist_zero_right, Set.mem_ofPred_eq]
        simp only [T, norm_smul, Real.norm_of_nonneg (div_pos ht hr).le]
        rw [div_mul_eq_mul_div, div_le_iff₀ hr]
        constructor <;> intro h <;> nlinarith
      by_cases h : x ∈ {x | ‖Matrix.toEuclideanLin A x + b‖ ≤ r}
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hiff.mpr h), Pi.one_apply, Pi.one_apply]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hiff.mp h)]
    have hpt : ∀ x, (F x - {x | ‖Matrix.toEuclideanLin A x + b‖ ≤ r}.indicator 1 x) ^ 2 * γ x =
        |LinearMap.det L| * g (T x) := by
      intro x
      simp only [g, γ, hTinvT, hind, hdetL]
      ring
    have hmap : Measure.map L volume = ENNReal.ofReal |(LinearMap.det L)⁻¹| • volume :=
      Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet0
    calc ∫ y, g y = ∫ z, g (z + (t / r) • b) := (integral_add_right_eq_self g _).symm
      _ = |LinearMap.det L| * (|(LinearMap.det L)⁻¹| * ∫ z, g (z + (t / r) • b)) := by
        rw [← mul_assoc, abs_inv, mul_inv_cancel₀ (abs_ne_zero.mpr hdet0), one_mul]
      _ = |LinearMap.det L| * ∫ z, g (z + (t / r) • b) ∂(Measure.map L volume) := by
        rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul]
      _ = |LinearMap.det L| * ∫ x, g (L x + (t / r) • b) := by
        rw [hemb.integral_map (fun z ↦ g (z + (t / r) • b))]
      _ = ∫ x, (F x - {x | ‖Matrix.toEuclideanLin A x + b‖ ≤ r}.indicator 1 x) ^ 2 * γ x := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        simp only [hpt, hT]

end Cslib.MachineLearning.DepthSeparation
