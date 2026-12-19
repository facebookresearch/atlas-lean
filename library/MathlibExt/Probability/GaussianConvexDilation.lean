/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ReverseMinkowski.Defs
import MathlibExt.NumberTheory.ReverseMinkowski.GaussianWeight
public import MathlibExt.Probability.GaussianL1Poincare
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Dimension-free Gaussian mass gain under dilation of convex bodies

Let `γ` be the Gaussian measure with density `exp (-π ‖x‖²)` on a finite-dimensional real inner
product space and `K` a closed convex set containing the ball of radius `r > 0` about `0`. If
`γ(t K) ≥ 2/3`, then for every `τ ≥ 0`

`γ((t + τ) K) ≥ 1 - exp (-2 r τ) / 3`.

In the notation of the reverse Minkowski theorem, `γ(t K) = gaussMass (1 / t) K`.

This replaces the use of the Gaussian isoperimetric inequality in Lemma 4.11 of Regev and
Stephens-Davidowitz (not read; unverified) by a bound whose deficit decays exponentially, rather
than like a Gaussian, in `τ`; it follows from the Gaussian `L¹`-Poincaré inequality
(`MathlibExt.GaussianMeasure.integral_abs_sub_integral_le`).

## Proof

For a closed set `A` with `γ(A) ≥ 1/2` and `δ > 0`, apply the Poincaré inequality to the
`δ⁻¹`-Lipschitz function `f = min 1 (dist(·, A) / δ)`, which is `0` on `A`, `1` on
`B = {dist(·, A) ≥ δ}`, and whose derivative vanishes on `A ∪ B`; this gives
`(1 + 2δ) (1 - γ(A_δ)) ≤ 1 - γ(A)` for the closed `δ`-neighbourhood `A_δ`. Since
`(a + δ) K ⊇ (a K)_{r δ}`, iterating `m` steps of length `τ / m` gives
`(1 + 2 r τ / m)^m (1 - γ((t + τ) K)) ≤ 1/3`, and `m → ∞` gives
`1 - γ((t + τ) K) ≤ exp (-2 r τ) / 3`.

## Main results

* `gaussMass_dilate_ge`: the dimension-free gain.

## References

* O. Regev, N. Stephens-Davidowitz, *A reverse Minkowski theorem*, Annals of Mathematics 199
  (2024); arXiv:1611.05979v6, Section 4.1, Theorem 4.10 and Lemma 4.11 (not read; unverified).
* G. Pisier, *Probabilistic methods in the geometry of Banach spaces*, Probability and Analysis
  (Varenna, 1985), Lecture Notes in Math. 1206, Springer, 1986, 167–241 (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.GaussianMeasure

set_option autoImplicit false

open MeasureTheory Real Filter Topology Set MathlibExt.GeometryOfNumbers
open scoped Pointwise

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma infDist_le_subset {K : Set E} (hK : Convex ℝ K) (hKc : IsClosed K) {r : ℝ}
    (hr : 0 < r) (hball : Metric.closedBall 0 r ⊆ K) {a δ : ℝ} (ha : 0 < a) (hδ : 0 ≤ δ) :
    {x | Metric.infDist x (a • K) ≤ r * δ} ⊆ (a + δ) • K := by
  intro x hx
  have hx' : Metric.infDist x (a • K) ≤ r * δ := hx
  have h0 : (0 : E) ∈ K := hball (Metric.mem_closedBall_self hr.le)
  have hA : IsClosed (a • K) := hKc.smul_of_ne_zero ha.ne'
  have hne : (a • K).Nonempty := ⟨0, 0, h0, smul_zero a⟩
  obtain ⟨y, hy, hxy⟩ := hA.exists_infDist_eq_dist hne x
  have hxy' : x - y ∈ δ • K := by
    have : x - y ∈ δ • Metric.closedBall (0 : E) r := by
      rw [smul_closedBall δ (0 : E) hr.le, smul_zero, Real.norm_of_nonneg hδ,
        mem_closedBall_zero_iff, ← dist_eq_norm, ← hxy]
      linarith
    exact Set.smul_set_mono hball this
  rw [hK.add_smul ha.le hδ]
  exact ⟨y, hy, x - y, hxy', add_sub_cancel y x⟩

end Geometry

section Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The Gaussian measure `γ(S) = ∫_S exp (-π ‖x‖²)`.

Source: defined here. -/
private noncomputable def gm (S : Set E) : ℝ := ∫ x in S, rexp (-π * ‖x‖ ^ 2)

private lemma integrable_g : Integrable (fun x : E ↦ rexp (-π * ‖x‖ ^ 2)) :=
  integrable_exp_neg_mul_sq_norm pi_pos

private lemma gm_le_one (S : Set E) : gm S ≤ 1 :=
  (setIntegral_le_integral integrable_g (ae_of_all _ fun _ ↦ (exp_pos _).le)).trans_eq
    integral_exp_neg_pi_mul_sq_norm

private lemma gm_mono {S T : Set E} (h : S ⊆ T) : gm S ≤ gm T :=
  setIntegral_mono_set integrable_g.integrableOn (ae_of_all _ fun _ ↦ (exp_pos _).le)
    (ae_of_all _ fun _ hx ↦ h hx)

private lemma gm_compl {S : Set E} (hS : MeasurableSet S) : gm Sᶜ = 1 - gm S := by
  rw [gm, setIntegral_compl hS integrable_g, integral_exp_neg_pi_mul_sq_norm, gm]

private lemma gm_union {S T : Set E} (hST : Disjoint S T) (hT : MeasurableSet T) :
    gm (S ∪ T) = gm S + gm T :=
  setIntegral_union hST hT integrable_g.integrableOn integrable_g.integrableOn

private lemma integrable_mul_g {h : E → ℝ} (hm : AEStronglyMeasurable h) {c : ℝ}
    (hb : ∀ x, |h x| ≤ c) : Integrable (fun x ↦ h x * rexp (-π * ‖x‖ ^ 2)) := by
  refine (integrable_g.const_mul c).mono'
    (hm.mul (by fun_prop : Continuous fun x : E ↦ rexp (-π * ‖x‖ ^ 2)).aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (exp_pos _).le]
  exact mul_le_mul_of_nonneg_right (hb x) (exp_pos _).le

/-- One step: for a closed `A` with `γ(A) ≥ 1/2` and `δ > 0`,
`(1 + 2δ) (1 - γ{dist(·, A) ≤ δ}) ≤ 1 - γ(A)`. -/
private lemma one_step {A : Set E} (hA : IsClosed A) {δ : ℝ} (hδ : 0 < δ) (hp : 1 / 2 ≤ gm A) :
    (1 + 2 * δ) * (1 - gm {x | Metric.infDist x A ≤ δ}) ≤ 1 - gm A := by
  have hδ0 := hδ.ne'
  set f : E → ℝ := fun x ↦ min 1 (Metric.infDist x A / δ) with hf
  set B : Set E := {x | δ ≤ Metric.infDist x A} with hB
  have hBc : IsClosed B := isClosed_le continuous_const (Metric.continuous_infDist_pt A)
  have hAm := hA.measurableSet
  have hBm := hBc.measurableSet
  have hAB : Disjoint A B := Set.disjoint_left.2 fun x hxA hxB ↦ by
    have h1 : δ ≤ Metric.infDist x A := hxB
    rw [Metric.infDist_zero_of_mem hxA] at h1
    linarith
  have hlip : LipschitzWith (Real.toNNReal δ⁻¹) f := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.coe_toNNReal _ (inv_nonneg.2 hδ.le), Real.dist_eq]
    have h1 := abs_min_sub_min_le_max 1 (Metric.infDist x A / δ) 1 (Metric.infDist y A / δ)
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _), ← sub_div, abs_div, abs_of_pos hδ] at h1
    have h2 := (Metric.lipschitz_infDist_pt A).dist_le_mul x y
    rw [Real.dist_eq, NNReal.coe_one, one_mul] at h2
    calc |f x - f y| ≤ |Metric.infDist x A - Metric.infDist y A| / δ := h1
      _ ≤ dist x y / δ := div_le_div_of_nonneg_right h2 hδ.le
      _ = δ⁻¹ * dist x y := by ring
  have hf0 : ∀ x, 0 ≤ f x := fun x ↦ le_min zero_le_one (div_nonneg Metric.infDist_nonneg hδ.le)
  have hf1 : ∀ x, f x ≤ 1 := fun x ↦ min_le_left _ _
  have hfA : ∀ x ∈ A, f x = 0 := fun x hx ↦ by
    simp [hf, Metric.infDist_zero_of_mem hx]
  have hfB : ∀ x ∈ B, f x = 1 := fun x hx ↦ by
    have h1 : δ ≤ Metric.infDist x A := hx
    exact min_eq_left ((le_div_iff₀ hδ).2 (by linarith))
  have hDA : ∀ x ∈ A, fderiv ℝ f x = 0 := fun x hx ↦
    IsLocalMin.fderiv_eq_zero (Eventually.of_forall fun y ↦ by rw [hfA x hx]; exact hf0 y)
  have hDB : ∀ x ∈ B, fderiv ℝ f x = 0 := fun x hx ↦
    IsLocalMax.fderiv_eq_zero (Eventually.of_forall fun y ↦ by rw [hfB x hx]; exact hf1 y)
  have hDnorm : ∀ x, ‖fderiv ℝ f x‖ ≤ δ⁻¹ := fun x ↦ by
    have := norm_fderiv_le_of_lipschitz ℝ hlip (x₀ := x)
    rwa [Real.coe_toNNReal _ (inv_nonneg.2 hδ.le)] at this
  have hfi : Integrable (fun x ↦ f x * rexp (-π * ‖x‖ ^ 2)) :=
    integrable_mul_g hlip.continuous.aestronglyMeasurable (c := 1) fun x ↦ by
      rw [abs_of_nonneg (hf0 x)]; exact hf1 x
  set m := ∫ y, f y * rexp (-π * ‖y‖ ^ 2) with hm
  have hm0 : 0 ≤ m := integral_nonneg fun x ↦ mul_nonneg (hf0 x) (exp_pos _).le
  have hm1 : m ≤ 1 := (integral_mono hfi integrable_g fun x ↦
    mul_le_of_le_one_left (exp_pos _).le (hf1 x)).trans_eq integral_exp_neg_pi_mul_sq_norm
  have hP := integral_abs_sub_integral_le hlip
  rw [← hm] at hP
  have hlow : m * gm A + (1 - m) * gm B ≤ ∫ x, |f x - m| * rexp (-π * ‖x‖ ^ 2) := by
    have e1 : ∫ x, A.indicator (fun x ↦ m * rexp (-π * ‖x‖ ^ 2)) x = m * gm A := by
      rw [integral_indicator hAm, integral_const_mul]; rfl
    have e2 : ∫ x, B.indicator (fun x ↦ (1 - m) * rexp (-π * ‖x‖ ^ 2)) x = (1 - m) * gm B := by
      rw [integral_indicator hBm, integral_const_mul]; rfl
    rw [← e1, ← e2, ← integral_add ((integrable_g.const_mul m).indicator hAm)
      ((integrable_g.const_mul (1 - m)).indicator hBm)]
    refine integral_mono (((integrable_g.const_mul m).indicator hAm).add
      ((integrable_g.const_mul (1 - m)).indicator hBm)) ?_ fun x ↦ ?_
    · refine integrable_mul_g ((hlip.continuous.sub continuous_const).abs.aestronglyMeasurable)
        (c := 1 + m) fun x ↦ ?_
      rw [abs_abs, abs_le]
      constructor <;> linarith [hf0 x, hf1 x]
    · by_cases hxA : x ∈ A
      · have hxB : x ∉ B := Set.disjoint_left.1 hAB hxA
        rw [Set.indicator_of_mem hxA, Set.indicator_of_notMem hxB, add_zero, hfA x hxA, zero_sub,
          abs_neg, abs_of_nonneg hm0]
      · rw [Set.indicator_of_notMem hxA, zero_add]
        by_cases hxB : x ∈ B
        · rw [Set.indicator_of_mem hxB, hfB x hxB, abs_of_nonneg (by linarith)]
        · rw [Set.indicator_of_notMem hxB]; positivity
  have hup : ∫ x, ‖fderiv ℝ f x‖ * rexp (-π * ‖x‖ ^ 2) ≤ δ⁻¹ * gm (A ∪ B)ᶜ := by
    have e : ∫ x, (A ∪ B)ᶜ.indicator (fun x ↦ δ⁻¹ * rexp (-π * ‖x‖ ^ 2)) x =
        δ⁻¹ * gm (A ∪ B)ᶜ := by
      rw [integral_indicator (hAm.union hBm).compl, integral_const_mul]; rfl
    rw [← e]
    refine integral_mono (integrable_mul_g (measurable_fderiv ℝ f).norm.aestronglyMeasurable
      (c := δ⁻¹) fun x ↦ ?_) ((integrable_g.const_mul _).indicator (hAm.union hBm).compl)
      fun x ↦ ?_
    · rw [abs_norm]; exact hDnorm x
    · by_cases hx : x ∈ (A ∪ B)ᶜ
      · rw [Set.indicator_of_mem hx]
        exact mul_le_mul_of_nonneg_right (hDnorm x) (exp_pos _).le
      · rw [Set.indicator_of_notMem hx]
        have hx' : x ∈ A ∪ B := not_not.1 hx
        have hD : fderiv ℝ f x = 0 := by
          rcases hx' with hxA | hxB
          · exact hDA x hxA
          · exact hDB x hxB
        rw [hD, norm_zero, zero_mul]
  have hun := gm_union hAB hBm
  have hcomp := gm_compl (hAm.union hBm)
  have hle := gm_le_one (A ∪ B)
  set p := gm A
  set q := gm B
  have hpq : 0 ≤ m * (p - q) := mul_nonneg hm0 (by linarith)
  have key : q ≤ 1 / 2 * (δ⁻¹ * (1 - (p + q))) := by
    rw [hcomp, hun] at hup
    have := mul_le_mul_of_nonneg_left hup (by norm_num : (0 : ℝ) ≤ 1 / 2)
    linarith
  have h2 : 2 * δ * q ≤ 1 - (p + q) :=
    calc 2 * δ * q ≤ 2 * δ * (1 / 2 * (δ⁻¹ * (1 - (p + q)))) :=
          mul_le_mul_of_nonneg_left key (by positivity)
      _ = 1 - (p + q) := by field_simp
  have hT : 1 - q ≤ gm {x | Metric.infDist x A ≤ δ} := by
    rw [← gm_compl hBm]
    exact gm_mono fun x hx ↦ by
      have : ¬ δ ≤ Metric.infDist x A := hx
      change Metric.infDist x A ≤ δ
      linarith
  calc (1 + 2 * δ) * (1 - gm {x | Metric.infDist x A ≤ δ}) ≤ (1 + 2 * δ) * q :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ 1 - p := by linarith

/-- **Gaussian mass of dilates of a convex set.** Let $E$ be a real inner product space of finite
dimension $n$, with its standard Lebesgue measure (the unit cube of every orthonormal basis has
volume $1$). For $s > 0$ and a set $S \subseteq E$, the Gaussian mass of $S$ with parameter $s$ is
$\gamma_s(S) = s^{-n} \int_S e^{-\pi \lVert x \rVert^2 / s^2} \, dx$; thus $\gamma_{1/t}(K) =
\int_{tK} e^{-\pi \lVert x \rVert^2} \, dx$ is the standard Gaussian measure of the dilate $tK$. Let
$K \subseteq E$ be a closed convex set that contains the closed ball of radius $r > 0$ about the
origin, and let $t > 0$ and $\tau \ge 0$. If $\gamma_{1/t}(K) \ge 2/3$, then $\gamma_{1/(t +
\tau)}(K) \ge 1 - e^{-2 r \tau} / 3$. The bound does not depend on the dimension $n$. -/
theorem gaussMass_dilate_ge (K : Set E) (hK : Convex ℝ K) (hKc : IsClosed K)
    {r : ℝ} (hr : 0 < r) (hball : Metric.closedBall 0 r ⊆ K) {t τ : ℝ} (ht : 0 < t)
    (hτ : 0 ≤ τ) (h : 2 / 3 ≤ gaussMass (1 / t) K) :
    1 - Real.exp (-(2 * r * τ)) / 3 ≤ gaussMass (1 / (t + τ)) K := by
  have htτ : 0 < t + τ := by linarith
  rw [gaussMass_eq_setIntegral (by positivity)] at h ⊢
  simp only [one_div, inv_inv] at h ⊢
  change 2 / 3 ≤ gm (t • K) at h
  change 1 - rexp (-(2 * r * τ)) / 3 ≤ gm ((t + τ) • K)
  rcases hτ.eq_or_lt with hτ0 | hτ0
  · subst hτ0
    simp only [mul_zero, neg_zero, exp_zero, add_zero]
    linarith
  have hstep : ∀ m : ℕ, ∀ k : ℕ, 2 / 3 ≤ gm ((t + k * (τ / (m + 1))) • K) ∧
      (1 + 2 * (r * (τ / (m + 1)))) ^ k * (1 - gm ((t + k * (τ / (m + 1))) • K)) ≤
        1 - gm (t • K) := by
    intro m k
    set δ := τ / (m + 1) with hδ
    have hδ0 : 0 < δ := by positivity
    induction k with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, add_zero, pow_zero, one_mul]
      exact ⟨h, le_rfl⟩
    | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have ha : 0 < t + k * δ := by positivity
      have hA : IsClosed ((t + k * δ) • K) := hKc.smul_of_ne_zero ha.ne'
      have hos := one_step hA (mul_pos hr hδ0) (by linarith)
      have hsub := infDist_le_subset hK hKc hr hball ha hδ0.le
      have hk1 : t + ((k + 1 : ℕ) : ℝ) * δ = t + k * δ + δ := by push_cast; ring
      rw [hk1]
      have hT := gm_mono hsub
      have hA' : gm ((t + k * δ) • K) ≤ gm {x | Metric.infDist x ((t + k * δ) • K) ≤ r * δ} :=
        gm_mono fun x hx ↦ by
          change Metric.infDist x _ ≤ r * δ
          rw [Metric.infDist_zero_of_mem hx]
          positivity
      have hpos : 0 ≤ (1 + 2 * (r * δ)) ^ k := by positivity
      refine ⟨by linarith, ?_⟩
      calc (1 + 2 * (r * δ)) ^ (k + 1) * (1 - gm ((t + k * δ + δ) • K))
          ≤ (1 + 2 * (r * δ)) ^ k * ((1 + 2 * (r * δ)) *
              (1 - gm {x | Metric.infDist x ((t + k * δ) • K) ≤ r * δ})) := by
            rw [pow_succ, mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hpos
        _ ≤ (1 + 2 * (r * δ)) ^ k * (1 - gm ((t + k * δ) • K)) :=
            mul_le_mul_of_nonneg_left hos hpos
        _ ≤ 1 - gm (t • K) := ih2
  have hlim : ∀ m : ℕ, (1 + 2 * r * τ / ((m + 1 : ℕ) : ℝ)) ^ (m + 1) *
      (1 - gm ((t + τ) • K)) ≤ 1 / 3 := by
    intro m
    have h1 := (hstep m (m + 1)).2
    have e1 : t + ((m + 1 : ℕ) : ℝ) * (τ / (m + 1)) = t + τ := by push_cast; field_simp
    have e2 : 1 + 2 * (r * (τ / (m + 1))) = 1 + 2 * r * τ / ((m + 1 : ℕ) : ℝ) := by
      push_cast; ring
    rw [e1, e2] at h1
    linarith
  have hconv := (Real.tendsto_one_add_div_pow_exp (2 * r * τ)).comp (tendsto_add_atTop_nat 1)
  have hQ := le_of_tendsto' (hconv.mul_const (1 - gm ((t + τ) • K))) hlim
  set Q := 1 - gm ((t + τ) • K) with hQdef
  have h2 : Q = rexp (2 * r * τ) * Q * rexp (-(2 * r * τ)) := by
    rw [mul_comm (rexp _) Q, mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
  have h3 : Q ≤ rexp (-(2 * r * τ)) / 3 := by
    rw [h2]
    have := exp_pos (-(2 * r * τ))
    nlinarith
  linarith

end Measure

end MathlibExt.GaussianMeasure
