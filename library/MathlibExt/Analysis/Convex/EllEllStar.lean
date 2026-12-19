/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import MathlibExt.Analysis.Convex.EllPosition.Conversion
public import MathlibExt.Analysis.Convex.EllPosition.FTJ
public import MathlibExt.Analysis.Convex.EllPosition.John
public import MathlibExt.Analysis.Convex.EllPosition.PisierL2
public import MathlibExt.Analysis.Convex.EllPosition.Polar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# The `ℓ ℓ*` theorem

**Theorem 4.7 of Regev and Stephens-Davidowitz, arXiv:1611.05979v6** (not read; unverified)
(`exists_ellNorm_mul_ellNorm_innerPolar_le`): for a
symmetric convex body `K` in an `n`-dimensional real inner product space (`n ≥ 1`) there is a
linear map `A` of determinant one with
`ℓ_K(A) ℓ_{K°}((A⁻¹)ᵀ) ≤ n (log₂ n + 2) / π`,
where `ℓ_L(B) = (∫ gauge L (B x)² exp (-π ‖x‖²) dx)^{1/2}` (`ellNorm`).

The proof combines

* **Lewis' lemma** (`IsSymmBody.trace_mul_ellGauss_le`): at a minimizer `A` of `ℓ_K` among maps
  of determinant one, `tr S · ℓ_K(A) ≤ n ℓ_K(A S)`;
* the **Figiel–Tomczak-Jaegermann argument**: with `F` a measurable norming selection for the
  dual gauge and `T` its Gaussian projection, `tr T = ∫ ⟪x, F x⟫ ≈ ‖H‖₂²` and
  `ℓ_K(A T) ≤ ‖P‖ ‖H‖₂`;
* **Pisier's bound** (`DualGauges.gaussPair_le`) on the Gaussian projection `P`, with the
  Euclidean structure at distance `√n` given by John's theorem
  (`DualGauges.exists_euclidean_sqrt`): `‖P‖ ≤ (√n)^{(4/π) arctan r} / r` for every
  `0 < r ≤ 1`, which is at most `2 (log₂ n + 2)` for a suitable `r` (`exists_pisier_radius_sqrt`).

`IsSymmBody.exists_ellGauss_mul_le` states the resulting bound `n d^{(4/π) arctan r} / r` for a
Euclidean structure at any distance `d`, in the normalization of the standard Gaussian measure
`γ`. The lemmas of `Lewis` and `Pisier` use that normalization (`ellGauss`), while `ellNorm` uses
the weight `exp (-π ‖x‖²)`; the two differ by the factor `√(2π)` (`ellNorm_eq`), which turns
`n · 2 (log₂ n + 2)` into `n (log₂ n + 2) / π`.

## References

* T. Figiel, N. Tomczak-Jaegermann, *Projections onto Hilbertian subspaces of Banach spaces*, Israel
  J. Math. 33 (1979) (not read; unverified).
* D. R. Lewis, *Ellipsoids defined by Banach ideal norms*, Mathematika 26 (1979)
  (not read; unverified).
* G. Pisier, *Holomorphic semigroups and the geometry of Banach spaces*, Ann. of Math. 115 (1982)
  (not read; unverified).
* G. Pisier, *The volume of convex bodies and Banach space geometry*, Cambridge University Press,
  1989 (not read; unverified).
* O. Regev and N. Stephens-Davidowitz, *A reverse Minkowski theorem*, Annals of Mathematics 199
  (2024); arXiv:1611.05979v6, Theorem 4.7 (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.ConvexGeometry

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Module Metric
open MathlibExt.GeometryOfNumbers (innerPolar ellNorm innerPolar_subset_closedBall)
open scoped RealInnerProductSpace Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- An elementary limit: if `(1 - δ)² X ≤ Y` for all `δ ∈ (0, 1)`, then `X ≤ Y`. -/
private theorem le_of_forall_one_sub_sq_mul_le {X Y : ℝ}
    (h : ∀ δ : ℝ, 0 < δ → δ < 1 → (1 - δ) ^ 2 * X ≤ Y) : X ≤ Y := by
  by_contra hcon
  push Not at hcon
  have hY : 0 ≤ Y := by
    have := h (1 / 2) (by norm_num) (by norm_num)
    nlinarith
  set δ := (X - Y) / (4 * X) with hδ
  have hXpos : 0 < X := lt_of_le_of_lt hY hcon
  have hδ0 : 0 < δ := div_pos (by linarith) (by positivity)
  have hδ1 : δ < 1 := by
    rw [hδ, div_lt_one (by positivity)]; linarith
  have h1 := h δ hδ0 hδ1
  have h2 : (1 - 2 * δ) * X ≤ (1 - δ) ^ 2 * X := by nlinarith
  have h3 : (1 - 2 * δ) * X = X - (X - Y) / 2 := by
    rw [hδ]; field_simp; ring
  linarith

namespace IsSymmBody

variable {K : Set E} (hK : IsSymmBody K)
include hK

/-- **The $\ell\ell^\ast$ estimate for a Euclidean structure at distance $d$, in Gaussian
normalization.** Let $E$ be a real inner product space of finite dimension $n \ge 1$, $\gamma$ the
standard Gaussian measure on $E$ (the probability measure with density
$(2\pi)^{-n/2} e^{-\lVert x\rVert^2/2}$, where $n = \dim E$, with respect to the Lebesgue measure
that gives the unit cube of an orthonormal basis volume $1$), $K \subseteq E$ a symmetric convex
body, that is, a compact convex set with $-x \in K$ for every $x \in K$ and with the origin in its
interior, and let $K^\circ$ be the polar body of $K$, the set of all $y \in E$ with
$\langle k, y\rangle \le 1$ for every $k \in K$. For a set $L$,
$\lVert y\rVert_L = \inf\{t > 0 : y \in tL\}$ denotes its gauge. Let $d \ge 1$, and suppose that for
every pair of dual gauges $(N, H)$ on $E$ (nonnegative, continuous, even, subadditive functions,
each bounded by a multiple of the norm, with $N$ positively homogeneous and
$\langle x, y\rangle \le N(x) H(y)$) such that $N$ vanishes only at $0$, $N(x) \ge c \lVert x\rVert$
for some $c > 0$, and $H$ norms $N$ (for every $x$ and every $t < N(x)$ some $z$ has $H(z) \le 1$
and $t < \langle x, z\rangle$), there is an invertible continuous linear map $S$ with
$N(x) \le \lVert S x\rVert \le d \, N(x)$ for every $x$. Then for every real $r$ with $0 < r \le 1$
there is an invertible continuous linear map $A : E \to E$ with $\det A = 1$ and $\bigl(\int_E
\lVert Ax\rVert_K^2 \, d\gamma(x)\bigr)^{1/2} \bigl(\int_E \lVert (A^{-1})^T x\rVert_{K^\circ}^2 \,
d\gamma(x)\bigr)^{1/2} \le n \, d^{(4/\pi) \arctan r} / r$, where $(A^{-1})^T$ is the adjoint of
$A^{-1}$. -/
theorem exists_ellGauss_mul_le (hn : 1 ≤ finrank ℝ E) {d : ℝ} (hd : 1 ≤ d)
    (hSd : ∀ D : DualGauges E, (∀ x, D.N x = 0 → x = 0) →
      (∃ c > 0, ∀ x, c * ‖x‖ ≤ D.N x) → (∀ x, ∀ t < D.N x, ∃ z, D.H z ≤ 1 ∧ t < ⟪x, z⟫) →
        ∃ S : E ≃L[ℝ] E, (∀ x, D.N x ≤ ‖S x‖) ∧ ∀ x, ‖S x‖ ≤ d * D.N x)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ∃ A : E ≃L[ℝ] E, LinearMap.det (A : E →ₗ[ℝ] E) = 1 ∧
      √(∫ x, gauge K (A x) ^ 2 ∂(stdGaussian E)) *
        √(∫ x, gauge (innerPolar K) (ContinuousLinearMap.adjoint (A.symm : E →L[ℝ] E) x) ^ 2
          ∂(stdGaussian E)) ≤
        finrank ℝ E * (d ^ (4 / Real.pi * Real.arctan r) / r) := by
  set γ := stdGaussian E
  set n := finrank ℝ E with hndef
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨A0, hA0, hmin⟩ := hK.exists_det_eq_one_isMin
  have hdet0 : LinearMap.det (A0 : E →ₗ[ℝ] E) ≠ 0 := by
    change A0.det ≠ 0; rw [hA0]; exact one_ne_zero
  let A : E ≃L[ℝ] E :=
    (LinearMap.equivOfDetNeZero (A0 : E →ₗ[ℝ] E) hdet0).toContinuousLinearEquiv
  have hA : ∀ x, A x = A0 x := fun x ↦ rfl
  have hAeq : (A : E →L[ℝ] E) = A0 := by ext x; rfl
  refine ⟨A, ?_, ?_⟩
  · change LinearMap.det ((A : E →L[ℝ] E) : E →ₗ[ℝ] E) = 1
    rw [hAeq]
    exact hA0
  set D := hK.posGauges A with hD
  set B := ContinuousLinearMap.adjoint (A.symm : E →L[ℝ] E) with hB
  have hDN : ∀ x, D.N x = gauge K (A x) := fun x ↦ rfl
  have hDH : ∀ x, D.H x = gauge (innerPolar K) (B x) := fun x ↦ rfl
  set κ := d ^ (4 / Real.pi * Real.arctan r) / r with hκ
  have hκ0 : 0 ≤ κ := div_nonneg (Real.rpow_nonneg (by linarith) _) hr0.le
  set M := √(∫ x, gauge K (A x) ^ 2 ∂γ) with hM
  set Ms := √(∫ x, gauge (innerPolar K) (B x) ^ 2 ∂γ) with hMs
  have hM0 : 0 ≤ M := Real.sqrt_nonneg _
  have hMs0 : 0 ≤ Ms := Real.sqrt_nonneg _
  -- Lewis' first-order condition, in terms of `D.N`
  have hlewis : ∀ S : E →L[ℝ] E,
      LinearMap.trace ℝ E S * M ≤ n * √(∫ x, D.N (S x) ^ 2 ∂γ) := by
    intro S
    have h := hK.trace_mul_ellGauss_le hn hA0 hmin S
    have e1 : ellGauss K A0 = M := by
      rw [hM, ellGauss]; simp_rw [hA]; rfl
    have e2 : ellGauss K (A0 ∘L S) = √(∫ x, D.N (S x) ^ 2 ∂γ) := by
      rw [ellGauss]; simp_rw [hDN, hA]; rfl
    rwa [e1, e2] at h
  -- bounds
  obtain ⟨r₀, hr₀, hball⟩ := hK.exists_ball_subset
  obtain ⟨R, hR, hsub⟩ := hK.exists_subset_closedBall
  have hKo := hK.isSymmBody_innerPolar
  obtain ⟨CN, hCN, hleN⟩ := D.N_le
  obtain ⟨CH, hCH, hleH⟩ := D.H_le
  have hBA : ∀ y, B (ContinuousLinearMap.adjoint (A : E →L[ℝ] E) y) = y := by
    intro y
    refine ext_inner_right ℝ fun z ↦ ?_
    rw [hB, ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
    simp
  have hAB : ∀ y, ContinuousLinearMap.adjoint (A : E →L[ℝ] E) (B y) = y := by
    intro y
    refine ext_inner_right ℝ fun z ↦ ?_
    rw [hB, ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
    simp
  set CU := ‖(A.symm : E →L[ℝ] E)‖ * R with hCU
  have hCU0 : 0 ≤ CU := by positivity
  have hUx : ∀ u, ‖u‖ ≤ CU * D.N u := by
    intro u
    have h1 := hK.norm_div_le_gauge hR hsub (A u)
    rw [div_le_iff₀ hR] at h1
    calc ‖u‖ = ‖(A.symm : E →L[ℝ] E) (A u)‖ := by simp
      _ ≤ ‖(A.symm : E →L[ℝ] E)‖ * ‖A u‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖(A.symm : E →L[ℝ] E)‖ * (R * D.N u) := by
          gcongr; rw [hDN]; linarith
      _ = CU * D.N u := by ring
  have hU : ∀ u, D.N u ≤ 1 → ‖u‖ ≤ CU := fun u hu ↦
    (hUx u).trans (mul_le_of_le_one_right hCU0 hu)
  set CV := ‖ContinuousLinearMap.adjoint (A : E →L[ℝ] E)‖ * r₀⁻¹ with hCV
  have hCV0 : 0 ≤ CV := by positivity
  have hV : ∀ v, D.H v ≤ 1 → ‖v‖ ≤ CV := by
    intro v hv
    have h1 := hKo.norm_div_le_gauge (inv_pos.2 hr₀)
      (innerPolar_subset_closedBall hr₀ hball) (B v)
    rw [div_le_iff₀ (inv_pos.2 hr₀)] at h1
    calc ‖v‖ = ‖ContinuousLinearMap.adjoint (A : E →L[ℝ] E) (B v)‖ := by rw [hAB]
      _ ≤ ‖ContinuousLinearMap.adjoint (A : E →L[ℝ] E)‖ * ‖B v‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖ContinuousLinearMap.adjoint (A : E →L[ℝ] E)‖ * r₀⁻¹ := by
          gcongr; rw [← hDH] at h1; nlinarith [inv_pos.2 hr₀]
  have hpos : ∀ x, D.N x = 0 → x = 0 := by
    intro x hx
    have h1 := hK.norm_div_le_gauge hR hsub (A x)
    rw [← hDN, hx, div_le_iff₀ hR, zero_mul] at h1
    have : A x = 0 := norm_le_zero_iff.1 h1
    simpa using congrArg A.symm this
  have hlow : ∃ c > 0, ∀ x, c * ‖x‖ ≤ D.N x := by
    refine ⟨(CU + 1)⁻¹, by positivity, fun x ↦ ?_⟩
    rw [inv_mul_le_iff₀ (by positivity)]
    nlinarith [hUx x, D.N_nonneg x]
  have hnorm : ∀ x, ∀ t < D.N x, ∃ z, D.H z ≤ 1 ∧ t < ⟪x, z⟫ := by
    intro x t ht
    obtain ⟨y, hy, hty⟩ := hK.exists_mem_innerPolar_lt (A x) (by rw [← hDN]; exact ht)
    refine ⟨ContinuousLinearMap.adjoint (A : E →L[ℝ] E) y, ?_, ?_⟩
    · change gauge (innerPolar K) (B _) ≤ 1
      rw [hBA]
      exact gauge_le_one_of_mem hy
    · rw [real_inner_comm, ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
      exact hty
  obtain ⟨S, hS1, hS2⟩ := hSd D hpos hlow hnorm
  have hP := fun {ψ F : E → E} (hψ : MemLp ψ 2 γ) (hF : MemLp F 2 γ) ↦
    D.gaussPair_le S hd hS1 hS2 hr0 hr1 hψ hF
  have hid : MemLp (fun x : E ↦ x) 2 γ := IsGaussian.memLp_two_id
  have hintH : Integrable (fun x ↦ D.H x ^ 2) γ :=
    integrable_comp_sq_of_memLp D.H_cont D.H_nonneg hleH hid
  -- the main inequality for each `δ`
  refine le_of_forall_one_sub_sq_mul_le fun δ hδ0 hδ1 ↦ ?_
  have h1δ : 0 < 1 - δ := by linarith
  -- the norming selection for `H`
  obtain ⟨sF, hsFm, hsFU, hsF⟩ := exists_measurable_selection (U := {u | D.N u ≤ 1})
    (by simp [D.N_zero]) D.H_cont D.H_nonneg continuous_id (fun x t ht ↦ by
      obtain ⟨k, hk, hk'⟩ := hK.exists_mem_gauge_innerPolar_le (B x)
      refine ⟨A.symm k, ?_, ?_⟩
      · change gauge K (A (A.symm k)) ≤ 1
        simpa using gauge_le_one_of_mem hk
      · have e : ⟪A.symm k, id x⟫ = ⟪k, B x⟫ := by
          rw [hB, ContinuousLinearMap.adjoint_inner_right]; rfl
        rw [e]; rw [hDH] at ht; linarith) hδ0
  set F : E → E := fun x ↦ D.H x • sF x with hFdef
  have hFm : Measurable F := D.H_cont.measurable.smul hsFm
  have hFle : ∀ x, ‖F x‖ ≤ CH * CU * ‖x‖ := fun x ↦ by
    rw [hFdef, norm_smul, Real.norm_eq_abs, abs_of_nonneg (D.H_nonneg x)]
    calc D.H x * ‖sF x‖ ≤ (CH * ‖x‖) * CU :=
          mul_le_mul (hleH x) (hU _ (hsFU x)) (norm_nonneg _) (by positivity)
      _ = CH * CU * ‖x‖ := by ring
  have hFmem : MemLp F 2 γ :=
    (hid.const_smul (CH * CU)).of_le hFm.aestronglyMeasurable (ae_of_all _ fun x ↦
      (hFle x).trans_eq (by rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (show (0 : ℝ) ≤ CH * CU by positivity)]))
  have hFint : Integrable (fun y ↦ ‖y‖ * ‖F y‖) γ := by
    refine (integrable_norm_sq_stdGaussian.const_mul (CH * CU)).mono'
      (continuous_norm.aestronglyMeasurable.mul hFm.aestronglyMeasurable.norm)
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc ‖y‖ * ‖F y‖ ≤ ‖y‖ * (CH * CU * ‖y‖) :=
          mul_le_mul_of_nonneg_left (hFle y) (norm_nonneg _)
      _ = CH * CU * ‖y‖ ^ 2 := by ring
  have hNF : ∀ x, D.N (F x) ≤ D.H x := fun x ↦ by
    rw [hFdef, D.N_smul _ _ (D.H_nonneg x)]
    exact mul_le_of_le_one_right (D.H_nonneg x) (hsFU x)
  have hxF : ∀ x, (1 - δ) * D.H x ^ 2 ≤ ⟪x, F x⟫ := fun x ↦ by
    rw [hFdef, real_inner_smul_right, real_inner_comm]
    have h := mul_le_mul_of_nonneg_left (hsF x) (D.H_nonneg x)
    calc (1 - δ) * D.H x ^ 2 = D.H x * ((1 - δ) * D.H x) := by ring
      _ ≤ _ := h
  set T := gaussProj F with hTdef
  have htrace : LinearMap.trace ℝ E T = ∫ x, ⟪x, F x⟫ ∂γ :=
    trace_gaussProj hFm.aestronglyMeasurable hFint
  -- the norming selection for `N ∘ T`
  obtain ⟨sψ, hsψm, hsψU, hsψ⟩ := exists_measurable_selection (U := {v | D.H v ≤ 1})
    (by simp only [Set.mem_ofPred_eq]; rw [hDH, map_zero, gauge_zero]; exact zero_le_one)
    (D.N_cont.comp T.continuous) (fun x ↦ D.N_nonneg _) T.continuous (fun x t ht ↦ by
      obtain ⟨y, hy, hty⟩ := hK.exists_mem_innerPolar_lt (A (T x)) (by rw [← hDN]; exact ht)
      refine ⟨ContinuousLinearMap.adjoint (A : E →L[ℝ] E) y, ?_, ?_⟩
      · change gauge (innerPolar K) (B _) ≤ 1
        rw [hBA]
        exact gauge_le_one_of_mem hy
      · rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
        exact hty) hδ0
  set ψ : E → E := fun x ↦ D.N (T x) • sψ x with hψdef
  have hψm : Measurable ψ := (D.N_cont.comp T.continuous).measurable.smul hsψm
  have hψle : ∀ x, ‖ψ x‖ ≤ CN * ‖(T : E →L[ℝ] E)‖ * CV * ‖x‖ := fun x ↦ by
    rw [hψdef, norm_smul, Real.norm_eq_abs, abs_of_nonneg (D.N_nonneg _)]
    calc D.N (T x) * ‖sψ x‖ ≤ (CN * (‖(T : E →L[ℝ] E)‖ * ‖x‖)) * CV := by
          refine mul_le_mul ((hleN _).trans ?_) (hV _ (hsψU x)) (norm_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_left (T.le_opNorm x) hCN
      _ = CN * ‖(T : E →L[ℝ] E)‖ * CV * ‖x‖ := by ring
  have hψmem : MemLp ψ 2 γ :=
    (hid.const_smul (CN * ‖(T : E →L[ℝ] E)‖ * CV)).of_le hψm.aestronglyMeasurable
      (ae_of_all _ fun x ↦ (hψle x).trans_eq (by rw [Pi.smul_apply, norm_smul,
        Real.norm_eq_abs,
        abs_of_nonneg (show (0 : ℝ) ≤ CN * ‖(T : E →L[ℝ] E)‖ * CV by positivity)]))
  have hHψ : ∀ x, D.H (ψ x) ≤ D.N (T x) := fun x ↦ by
    rw [hDH, hψdef, map_smul, gauge_smul_of_nonneg (D.N_nonneg _), smul_eq_mul]
    refine mul_le_of_le_one_right (D.N_nonneg _) ?_
    have := hsψU x
    simpa [hDH] using this
  have hψT : ∀ x, (1 - δ) * D.N (T x) ^ 2 ≤ ⟪ψ x, T x⟫ := fun x ↦ by
    rw [hψdef, real_inner_smul_left]
    have h := mul_le_mul_of_nonneg_left (hsψ x) (D.N_nonneg (T x))
    calc (1 - δ) * D.N (T x) ^ 2 = D.N (T x) * ((1 - δ) * D.N (T x)) := by ring
      _ ≤ _ := h
  -- integrability facts
  have hTmem : MemLp (fun x ↦ T x) 2 γ := hid.continuousLinearMap_comp T
  have hintNT : Integrable (fun x ↦ D.N (T x) ^ 2) γ :=
    integrable_comp_sq_of_memLp D.N_cont D.N_nonneg hleN hTmem
  have hintψT : Integrable (fun x ↦ ⟪ψ x, T x⟫) γ := by
    refine (integrable_norm_sq_stdGaussian.const_mul
      (CN * ‖(T : E →L[ℝ] E)‖ * CV * ‖(T : E →L[ℝ] E)‖)).mono'
      ((hψm.aestronglyMeasurable).inner T.continuous.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    calc |⟪ψ x, T x⟫| ≤ ‖ψ x‖ * ‖T x‖ := abs_real_inner_le_norm _ _
      _ ≤ (CN * ‖(T : E →L[ℝ] E)‖ * CV * ‖x‖) * (‖(T : E →L[ℝ] E)‖ * ‖x‖) :=
          mul_le_mul (hψle x) (T.le_opNorm x) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hintxF : Integrable (fun x ↦ ⟪x, F x⟫) γ :=
    hFint.mono' (continuous_id.aestronglyMeasurable.inner hFm.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
  have hintNF : Integrable (fun x ↦ D.N (F x) ^ 2) γ :=
    integrable_comp_sq_of_memLp D.N_cont D.N_nonneg hleN hFmem
  have hintHψ : Integrable (fun x ↦ D.H (ψ x) ^ 2) γ :=
    integrable_comp_sq_of_memLp D.H_cont D.H_nonneg hleH hψmem
  set LT := √(∫ x, D.N (T x) ^ 2 ∂γ) with hLT
  have hLT0 : 0 ≤ LT := Real.sqrt_nonneg _
  have hMsH : Ms = √(∫ x, D.H x ^ 2 ∂γ) := rfl
  -- (a) the Figiel–Tomczak-Jaegermann step
  have ha : (1 - δ) * LT ^ 2 ≤ κ * (LT * Ms) := by
    have h1 : (1 - δ) * LT ^ 2 ≤ ∫ x, ⟪ψ x, T x⟫ ∂γ := by
      rw [hLT, Real.sq_sqrt (integral_nonneg fun x ↦ sq_nonneg _), ← integral_const_mul]
      exact integral_mono (hintNT.const_mul _) hintψT hψT
    have h2 := hP hψmem hFmem
    rw [gaussPair_eq_integral hψmem F] at h2
    have h3 : √(∫ x, D.H (ψ x) ^ 2 ∂γ) ≤ LT := Real.sqrt_le_sqrt (integral_mono hintHψ hintNT
      fun x ↦ pow_le_pow_left₀ (D.H_nonneg _) (hHψ x) 2)
    have h4 : √(∫ x, D.N (F x) ^ 2 ∂γ) ≤ Ms := by
      rw [hMsH]
      exact Real.sqrt_le_sqrt (integral_mono hintNF hintH
        fun x ↦ pow_le_pow_left₀ (D.N_nonneg _) (hNF x) 2)
    calc (1 - δ) * LT ^ 2 ≤ ∫ x, ⟪ψ x, T x⟫ ∂γ := h1
      _ ≤ κ * (√(∫ x, D.H (ψ x) ^ 2 ∂γ) * √(∫ x, D.N (F x) ^ 2 ∂γ)) := h2
      _ ≤ κ * (LT * Ms) := by
          gcongr
  have ha' : (1 - δ) * LT ≤ κ * Ms := by
    rcases hLT0.lt_or_eq with h | h
    · have : LT * ((1 - δ) * LT) ≤ LT * (κ * Ms) := by nlinarith
      exact le_of_mul_le_mul_left this h
    · rw [← h, mul_zero]; exact mul_nonneg hκ0 hMs0
  -- (b) the trace step
  have hb : (1 - δ) * Ms ^ 2 ≤ LinearMap.trace ℝ E T := by
    rw [htrace, hMsH, Real.sq_sqrt (integral_nonneg fun x ↦ sq_nonneg _), ← integral_const_mul]
    exact integral_mono (hintH.const_mul _) hintxF hxF
  -- (c) Lewis
  have hc := hlewis T
  -- combine
  have h5 : (1 - δ) * Ms ^ 2 * M ≤ n * LT :=
    (mul_le_mul_of_nonneg_right hb hM0).trans hc
  have h6 : (1 - δ) ^ 2 * Ms ^ 2 * M ≤ n * (κ * Ms) := by
    calc (1 - δ) ^ 2 * Ms ^ 2 * M = (1 - δ) * ((1 - δ) * Ms ^ 2 * M) := by ring
      _ ≤ (1 - δ) * (n * LT) := mul_le_mul_of_nonneg_left h5 h1δ.le
      _ = n * ((1 - δ) * LT) := by ring
      _ ≤ n * (κ * Ms) := mul_le_mul_of_nonneg_left ha' (by linarith)
  rcases hMs0.lt_or_eq with hMsp | hMsz
  · have : Ms * ((1 - δ) ^ 2 * (M * Ms)) ≤ Ms * (n * κ) := by nlinarith
    exact le_of_mul_le_mul_left this hMsp
  · rw [← hMsz, mul_zero, mul_zero]
    exact mul_nonneg (by linarith) hκ0

end IsSymmBody

/-- **Choice of the radius.** For every natural number $n \ge 1$ there is a real number $r$ with
$0 < r \le 1$ and $(\sqrt{n})^{(4/\pi) \arctan r} / r \le 2 (\log_2 n + 2)$, where the power is a
real power of the positive number $\sqrt{n}$. -/
theorem exists_pisier_radius_sqrt (n : ℕ) (hn : 1 ≤ n) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
      (√(n : ℝ)) ^ (4 / Real.pi * Real.arctan r) / r ≤ 2 * (Real.logb 2 n + 2) := by
  have hpi := Real.pi_pos
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl2' : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hsq1 : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.2 hn1
  have hlogb0 : 0 ≤ Real.logb 2 n := Real.logb_nonneg one_lt_two hn1
  have he := Real.exp_one_lt_d9
  rcases le_or_gt Real.pi (2 * Real.log n) with hbig | hsmall
  · have hlogpos : 0 < Real.log n := by linarith
    set r := Real.pi / (2 * Real.log n) with hr
    have hr0 : 0 < r := by positivity
    have hr1 : r ≤ 1 := by rw [hr, div_le_one (by positivity)]; exact hbig
    refine ⟨r, hr0, hr1, ?_⟩
    have h1 : (√(n : ℝ)) ^ (4 / Real.pi * Real.arctan r) ≤ (√(n : ℝ)) ^ (4 / Real.pi * r) :=
      Real.rpow_le_rpow_of_exponent_le hsq1
        (mul_le_mul_of_nonneg_left (Real.arctan_le_self hr0.le) (by positivity))
    have h2 : (√(n : ℝ)) ^ (4 / Real.pi * r) = Real.exp 1 := by
      rw [Real.rpow_def_of_pos (by linarith), Real.log_sqrt (by linarith), hr]
      congr 1
      field_simp
      norm_num
    calc (√(n : ℝ)) ^ (4 / Real.pi * Real.arctan r) / r ≤ Real.exp 1 / r := by
          rw [← h2]; exact div_le_div_of_nonneg_right h1 hr0.le
      _ = Real.exp 1 * (2 / Real.pi) * Real.log n := by rw [hr]; field_simp
      _ ≤ 2 / Real.log 2 * Real.log n := by
          apply mul_le_mul_of_nonneg_right _ hlog0
          rw [mul_div_assoc', div_le_div_iff₀ hpi hl2]
          nlinarith
      _ = 2 * Real.logb 2 n := by rw [Real.logb]; ring
      _ ≤ 2 * (Real.logb 2 n + 2) := by linarith
  · refine ⟨1, one_pos, le_rfl, ?_⟩
    rw [Real.arctan_one, show 4 / Real.pi * (Real.pi / 4) = 1 by field_simp, Real.rpow_one,
      div_one]
    have hlt : Real.log n < 2 := by have := Real.pi_lt_four; linarith
    have hn16 : (n : ℝ) ≤ 16 := by
      have h := Real.exp_lt_exp.2 hlt
      rw [Real.exp_log (by linarith)] at h
      have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1]
    have h4 : √(n : ℝ) ≤ 4 := by
      rw [show (4 : ℝ) = √16 by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hn16
    linarith

/-- **The $\ell\ell^\ast$ theorem.** Let $E$ be a real inner product space of finite dimension
$n \ge 1$, with Lebesgue measure $dx$ normalized so that the unit cube of an orthonormal basis has
volume $1$. Let $K \subseteq E$ be a compact convex set with $-x \in K$ for every $x \in K$ and with
the origin in its interior, and let $K^\circ$ be the polar body of $K$, the set of all $y \in E$
with $\langle k, y\rangle \le 1$ for every $k \in K$. For a set $L \subseteq E$ and a linear map
$B : E \to E$, let
$\ell_L(B) = \bigl(\int_E \lVert Bx\rVert_L^2 \, e^{-\pi\lVert x\rVert^2} \, dx\bigr)^{1/2}$ be the
$\ell$-norm of $B$ with respect to $L$, where $\lVert y\rVert_L = \inf\{t > 0 : y \in tL\}$ is the
gauge of $L$ ($0$ when no such $t$ exists), and the integral is a Bochner integral (equal to $0$ if
the integrand is not integrable; for the two sets used here it is integrable). Then there is an
invertible linear map $A : E \to E$ with $\det A = 1$ and

$$
\ell_K(A) \, \ell_{K^\circ}\bigl((A^{-1})^T\bigr) \le \frac{n (\log_2 n + 2)}{\pi},
$$

where $(A^{-1})^T$ is the adjoint of $A^{-1}$ (its transpose in an orthonormal basis) and $\log_2$
is the logarithm to base $2$. The proof here combines the existence of a minimizer of $\ell_K$ on
maps of determinant one together with its first-order condition (Lewis's lemma), a bound on the
Gaussian projection obtained from a two-constants argument in the unit disc, and John's theorem that
every norm on $E$ is within a factor $\sqrt{n}$ of a Euclidean norm.

Source: O. Regev and N. Stephens-Davidowitz, *A reverse Minkowski theorem*, Annals of Mathematics
199 (2024); arXiv:1611.05979v6, Theorem 4.7 in Section 4.1, which states this bound for symmetric
convex bodies in $\mathbb{R}^n$ (with the $\ell$-norm and the polar body defined in the paragraph
before it) and attributes it to earlier work without proving it (not read; unverified). -/
theorem exists_ellNorm_mul_ellNorm_innerPolar_le (K : Set E) (hconv : Convex ℝ K)
    (hcomp : IsCompact K) (hsymm : ∀ x ∈ K, -x ∈ K) (h0 : (0 : E) ∈ interior K)
    (hn : 1 ≤ finrank ℝ E) :
    ∃ A : E ≃L[ℝ] E, LinearMap.det (A : E →ₗ[ℝ] E) = 1 ∧
      ellNorm K A * ellNorm (innerPolar K) ((A.symm : E →L[ℝ] E).adjoint) ≤
        finrank ℝ E * (Real.logb 2 (finrank ℝ E) + 2) / π := by
  have hK : IsSymmBody K := ⟨hconv, hcomp, hsymm, h0⟩
  obtain ⟨r, hr0, hr1, hκ⟩ := exists_pisier_radius_sqrt (finrank ℝ E) hn
  have hn1 : (1 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hn
  have hd : (1 : ℝ) ≤ √(finrank ℝ E : ℝ) := Real.one_le_sqrt.2 hn1
  have hSd : ∀ D : DualGauges E, (∀ x, D.N x = 0 → x = 0) →
      (∃ c > 0, ∀ x, c * ‖x‖ ≤ D.N x) → (∀ x, ∀ t < D.N x, ∃ z, D.H z ≤ 1 ∧ t < ⟪x, z⟫) →
        ∃ S : E ≃L[ℝ] E, (∀ x, D.N x ≤ ‖S x‖) ∧
          ∀ x, ‖S x‖ ≤ √(finrank ℝ E : ℝ) * D.N x := by
    intro D hpos hlow hnorm
    rcases lt_or_ge (finrank ℝ E) 2 with h1 | h2
    · have h1' : finrank ℝ E = 1 := by omega
      obtain ⟨S, hS1, hS2⟩ := D.exists_euclidean_of_finrank_eq_one h1' hpos
      refine ⟨S, hS1, fun x ↦ (hS2 x).trans_eq ?_⟩
      rw [h1']
      simp
    · exact D.exists_euclidean_sqrt h2 hlow hnorm
  obtain ⟨A, hA, hle⟩ := hK.exists_ellGauss_mul_le hn hd hSd hr0 hr1
  refine ⟨A, hA, ?_⟩
  rw [ellNorm_eq, ellNorm_eq]
  have hpi := Real.pi_pos
  have hc : (√(2 * Real.pi))⁻¹ * (√(2 * Real.pi))⁻¹ = 1 / (2 * Real.pi) := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity), one_div]
  calc (√(2 * Real.pi))⁻¹ * √(∫ z, gauge K (A z) ^ 2 ∂(stdGaussian E)) *
        ((√(2 * Real.pi))⁻¹ * √(∫ z, gauge (innerPolar K)
          (ContinuousLinearMap.adjoint (A.symm : E →L[ℝ] E) z) ^ 2 ∂(stdGaussian E)))
      = 1 / (2 * Real.pi) * (√(∫ z, gauge K (A z) ^ 2 ∂(stdGaussian E)) *
          √(∫ z, gauge (innerPolar K)
            (ContinuousLinearMap.adjoint (A.symm : E →L[ℝ] E) z) ^ 2 ∂(stdGaussian E))) := by
        rw [← hc]; ring
    _ ≤ 1 / (2 * Real.pi) * (finrank ℝ E *
          ((√(finrank ℝ E : ℝ)) ^ (4 / Real.pi * Real.arctan r) / r)) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ ≤ 1 / (2 * Real.pi) * (finrank ℝ E * (2 * (Real.logb 2 (finrank ℝ E) + 2))) := by
        gcongr
    _ = finrank ℝ E * (Real.logb 2 (finrank ℝ E) + 2) / π := by
        field_simp

end MathlibExt.ConvexGeometry
