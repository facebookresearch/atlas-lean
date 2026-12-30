/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal.BallMoebius
public import MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal.Subsolutions
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Module.Alternating.Curry

/-!
# Uniform Taylor estimates for the automorphisms of the ball

For `‖z₀‖ < 1` and `‖z₀ + t‖ < 1`, `moebiusShift z₀ t` is a ball automorphism sending `z₀` to
`z₀ + t`. For `H` jointly `C²` on a compact parameter set times a closed ball about zero, the first
and symmetric second differences at zero are bounded uniformly by a constant times `‖t‖` and `‖t‖²`,
respectively (`exists_uniform_taylor`).
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal

local notation "En" => KahlerClassGeometry.Coordinates

open Complex Set
open scoped ContDiff Topology

variable {n : ℕ}

theorem exists_uniform_taylor {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {K : Set P}
    (hK : IsCompact K) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {H : P × En n → ℝ}
    (hH : ∀ p ∈ K, ∀ t ∈ Metric.closedBall (0 : En n) t₀, ContDiffAt ℝ 2 H (p, t)) :
    ∃ C, 0 ≤ C ∧ ∀ p ∈ K, ∀ t ∈ Metric.closedBall (0 : En n) t₀,
      |H (p, t) - H (p, 0)| ≤ C * ‖t‖ ∧
      |H (p, t) + H (p, -t) - 2 * H (p, 0)| ≤ C * ‖t‖ ^ 2 := by
  let S : Set (P × En n) := K ×ˢ Metric.closedBall (0 : En n) t₀
  have hS : IsCompact S := hK.prod (isCompact_closedBall _ _)
  let J : En n →L[ℝ] P × En n := ContinuousLinearMap.inr ℝ P (En n)
  let D : P × En n → En n →L[ℝ] ℝ := fun y ↦ (fderiv ℝ H y).comp J
  have hd1 : ∀ y ∈ S, ContDiffAt ℝ 1 (fderiv ℝ H) y := fun y hy ↦
    (hH y.1 hy.1 y.2 hy.2).fderiv_right (by norm_num)
  have hD : ∀ y ∈ S, ContDiffAt ℝ 1 D y := fun y hy ↦ (hd1 y hy).clm_comp contDiffAt_const
  let D2 : P × En n → En n →L[ℝ] En n →L[ℝ] ℝ := fun y ↦ (fderiv ℝ D y).comp J
  have c1 : ContinuousOn D S := fun y hy ↦ (hD y hy).continuousAt.continuousWithinAt
  have c2 : ContinuousOn D2 S := fun y hy ↦
    (((hD y hy).fderiv_right (m := 0) (by norm_num)).continuousAt.clm_comp
      continuousAt_const).continuousWithinAt
  obtain ⟨C1, hC1⟩ := hS.exists_bound_of_continuousOn c1
  obtain ⟨C2, hC2⟩ := hS.exists_bound_of_continuousOn (E := En n →L[ℝ] En n →L[ℝ] ℝ) (f := D2) c2
  have hline : ∀ (p : P) (t : En n), HasFDerivAt (fun t : En n ↦ (p, t)) J t := fun p t ↦
    (hasFDerivAt_const p t).prodMk (hasFDerivAt_id t)
  have hHd : ∀ p ∈ K, ∀ t ∈ Metric.closedBall (0 : En n) t₀,
      HasFDerivAt (fun t ↦ H (p, t)) (D (p, t)) t := fun p hp t ht ↦
    ((hH p hp t ht).differentiableAt (by norm_num)).hasFDerivAt.comp t (hline p t)
  have hDd : ∀ p ∈ K, ∀ t ∈ Metric.closedBall (0 : En n) t₀,
      HasFDerivAt (fun t ↦ D (p, t)) (D2 (p, t)) t := fun p hp t ht ↦
    ((hD (p, t) ⟨hp, ht⟩).differentiableAt (by norm_num)).hasFDerivAt.comp t (hline p t)
  refine ⟨max C1 0 + 2 * max C2 0, by positivity, fun p hp t ht ↦ ?_⟩
  have h0 : (0 : En n) ∈ Metric.closedBall (0 : En n) t₀ := Metric.mem_closedBall_self ht₀
  have hconv := convex_closedBall (0 : En n) t₀
  have a1 : |H (p, t) - H (p, 0)| ≤ C1 * ‖t‖ := by
    have := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (f := fun t ↦ H (p, t))
      (f' := fun t ↦ D (p, t)) (C := C1) (fun s hs ↦ (hHd p hp s hs).hasFDerivWithinAt)
      (fun s hs ↦ hC1 (p, s) ⟨hp, hs⟩) h0 ht
    simpa using this
  constructor
  · refine a1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have := le_max_left C1 0
    have := le_max_right C2 0
    linarith
  · have hsub : Metric.closedBall (0 : En n) ‖t‖ ⊆ Metric.closedBall (0 : En n) t₀ :=
      Metric.closedBall_subset_closedBall (by simpa using ht)
    have hneg : ∀ s ∈ Metric.closedBall (0 : En n) t₀, -s ∈ Metric.closedBall (0 : En n) t₀ :=
      fun s hs ↦ by simpa using hs
    have b1 : ∀ s ∈ Metric.closedBall (0 : En n) t₀, HasFDerivAt (fun s ↦ H (p, s) + H (p, -s))
        (D (p, s) - D (p, -s)) s := fun s hs ↦ by
      have e1 := (hHd p hp (-s) (hneg s hs)).comp s (hasFDerivAt_id s).neg
      have e2 := (hHd p hp s hs).add e1
      refine e2.congr_fderiv ?_
      ext v; simp [sub_eq_add_neg]
    have b2 : ∀ s ∈ Metric.closedBall (0 : En n) ‖t‖,
        ‖D (p, s) - D (p, -s)‖ ≤ max C2 0 * (2 * ‖t‖) := fun s hs ↦ by
      have hs1 := hsub hs
      have := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ)
        (f := fun t ↦ D (p, t)) (f' := fun t ↦ D2 (p, t)) (C := max C2 0)
        (fun s hs ↦ (hDd p hp s hs).hasFDerivWithinAt)
        (fun s hs ↦ (hC2 (p, s) ⟨hp, hs⟩).trans (le_max_left _ _)) (hneg s hs1) hs1
      refine this.trans (mul_le_mul_of_nonneg_left ?_ (le_max_right _ _))
      rw [sub_neg_eq_add, ← two_smul ℝ s, norm_smul]
      have : ‖s‖ ≤ ‖t‖ := by simpa using hs
      simpa using this
    have b3 := (convex_closedBall (0 : En n) ‖t‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (𝕜 := ℝ) (f := fun s ↦ H (p, s) + H (p, -s)) (f' := fun s ↦ D (p, s) - D (p, -s))
      (fun s hs ↦ (b1 s (hsub hs)).hasFDerivWithinAt) b2
      (Metric.mem_closedBall_self (norm_nonneg t)) (by simp : t ∈ Metric.closedBall (0 : En n) ‖t‖)
    simp only [neg_zero, sub_zero, Real.norm_eq_abs] at b3
    have e : H (p, t) + H (p, -t) - 2 * H (p, 0) =
        H (p, t) + H (p, -t) - (H (p, 0) + H (p, 0)) := by ring
    rw [e]
    refine b3.trans ?_
    have := le_max_right C1 0
    nlinarith [sq_nonneg ‖t‖]

private theorem contDiffAt_curry {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {m : ℕ∞}
    {q : ℕ} {A : P → En n [⋀^Fin (q + 1)]→L[ℝ] ℝ} {x : P} (hA : ContDiffAt ℝ m A x) :
    ContDiffAt ℝ m (fun y ↦ (A y).curryLeft) x := by
  have h := ContDiffAt.continuousLinearMap_comp (f := A) (G := En n →L[ℝ] En n [⋀^Fin q]→L[ℝ] ℝ)
    (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := En n) (F := ℝ)
      (n := q)).toContinuousLinearMap hA
  exact h

theorem contDiffAt_two_apply {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {m : ℕ∞}
    {A : P → TwoForm n} {a b : P → En n} {x : P} (hA : ContDiffAt ℝ m A x) (ha : ContDiffAt ℝ m a x)
    (hb : ContDiffAt ℝ m b x) : ContDiffAt ℝ m (fun y ↦ A y ![a y, b y]) x := by
  have h1 : ContDiffAt ℝ m (fun y ↦ (A y).curryLeft) x := contDiffAt_curry (q := 1) (A := A) hA
  have h2 : ContDiffAt ℝ m (fun y ↦ (A y).curryLeft (a y)) x := h1.clm_apply ha
  let e : (En n [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] (En n →L[ℝ] ℝ) :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := En n) (F := ℝ)
      (0 : Fin 1)).symm.toContinuousLinearEquiv
  have h3 : ContDiffAt ℝ m (fun y ↦ e ((A y).curryLeft (a y))) x := h2.continuousLinearMap_comp e
  have h4 := h3.clm_apply hb
  have h5 : (fun y ↦ A y ![a y, b y]) = fun y ↦ e ((A y).curryLeft (a y)) (b y) := by
    funext y
    have h6 : ∀ (β : En n [⋀^Fin 1]→L[ℝ] ℝ) (v : En n), e β v = β ![v] := by
      intro β v
      obtain ⟨L, rfl⟩ := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := En n)
        (F := ℝ) (0 : Fin 1)).surjective β
      have : e (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := En n)
        (F := ℝ) (0 : Fin 1) L) = L := LinearIsometryEquiv.symm_apply_apply _ L
      rw [this]; rfl
    rw [h6]; rfl
  rw [h5]; exact h4

-- The complex matrix with the entries `(T eⱼ)ᵢ` attached to a real linear map `T` of `ℂⁿ`.
def realLinMat (T : En n →L[ℝ] En n) : Matrix (Fin n) (Fin n) ℂ := fun i j ↦ T (stdVec j) i

theorem realLinMat_restrict (L : En n →L[ℂ] En n) : realLinMat (L.restrictScalars ℝ) = linMat L :=
    rfl

theorem contDiffAt_realLinMat_det {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {m : ℕ∞}
    {T : P → En n →L[ℝ] En n} {x : P} (hT : ContDiffAt ℝ m T x) :
    ContDiffAt ℝ m (fun y ↦ (realLinMat (T y)).det) x := by
  have h1 : ∀ i j, ContDiffAt ℝ m (fun y ↦ realLinMat (T y) i j) x := fun i j ↦ by
    have h2 : ContDiffAt ℝ m (fun y ↦ T y (stdVec j)) x := hT.clm_apply contDiffAt_const
    have h3 : ContDiffAt ℝ m (fun y ↦ ((EuclideanSpace.proj i : En n →L[ℂ] ℂ).restrictScalars ℝ)
      (T y (stdVec j))) x := h2.continuousLinearMap_comp _
    exact h3
  simp only [Matrix.det_apply]
  refine ContDiffAt.sum fun σ _ ↦ ?_
  exact (contDiffAt_prod fun i _ ↦ h1 (σ i) i).const_smul _

-- The composition `moebius (z₀ + t) ∘ moebius z₀`. If `z₀` and `z₀ + t` lie in the open unit ball,
-- it is an automorphism of the ball which sends `z₀` to `z₀ + t`.
def moebiusShift (z₀ t z : En n) : En n := moebius (z₀ + t) (moebius z₀ z)

theorem moebiusShift_base {z₀ : En n} (hz₀ : ‖z₀‖ < 1) (t : En n) :
    moebiusShift z₀ t z₀ = z₀ + t := by
  rw [moebiusShift, moebius_self hz₀, moebius_zero]

private theorem moebius_det {a z : En n} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    (linMat (fderiv ℂ (moebius a) z)).det ≠ 0 := by
  have hd := moebius_denom ha hz
  have h1 := (moebius_holo hd).differentiableAt (by simp)
  have hw := moebius_closedBall ha hz
  have h2 := (moebius_holo (moebius_denom ha hw)).differentiableAt (by simp)
  have h3 : moebius a ∘ moebius a =ᶠ[𝓝 z] id := by
    have hc : ContinuousAt (fun y ↦ 1 - inner ℂ a y) z := by fun_prop
    filter_upwards [hc.eventually (isOpen_ne.mem_nhds hd)] with y hy
    exact moebius_moebius ha hy
  have h4 := fderiv_comp z h2 h1
  rw [h3.fderiv_eq, fderiv_id] at h4
  have h6 := congrArg (fun T ↦ (linMat T).det) h4
  simp only [linMat_comp, linMat_id, Matrix.det_mul, Matrix.det_one] at h6
  intro h0
  rw [h0, mul_zero] at h6
  exact one_ne_zero h6

theorem moebiusShift_holo {z₀ t z : En n} (hz₀ : ‖z₀‖ < 1) (ht : ‖z₀ + t‖ < 1) (hz : ‖z‖ ≤ 1) :
    ContDiffAt ℂ ∞ (moebiusShift z₀ t) z :=
  (moebius_holo (moebius_denom ht (moebius_closedBall hz₀ hz))).comp z
    (moebius_holo (moebius_denom hz₀ hz))

theorem moebiusShift_det {z₀ t z : En n} (hz₀ : ‖z₀‖ < 1) (ht : ‖z₀ + t‖ < 1) (hz : ‖z‖ ≤ 1) :
    (linMat (fderiv ℂ (moebiusShift z₀ t) z)).det ≠ 0 := by
  have hw := moebius_closedBall hz₀ hz
  have h1 := (moebius_holo (moebius_denom hz₀ hz)).differentiableAt (by simp)
  have h2 := (moebius_holo (moebius_denom ht hw)).differentiableAt (by simp)
  have h4 : fderiv ℂ (moebiusShift z₀ t) z = _ := fderiv_comp z h2 h1
  rw [h4, linMat_comp, Matrix.det_mul]
  exact mul_ne_zero (moebius_det ht hw) (moebius_det hz₀ hz)

theorem moebiusShift_zero {z₀ z : En n} (hz₀ : ‖z₀‖ < 1) (hz : ‖z‖ ≤ 1) :
    moebiusShift z₀ 0 =ᶠ[𝓝 z] id := by
  have hc : ContinuousAt (fun y ↦ 1 - inner ℂ z₀ y) z := by fun_prop
  filter_upwards [hc.eventually (isOpen_ne.mem_nhds (moebius_denom hz₀ hz))] with y hy
  rw [moebiusShift, add_zero]; exact moebius_moebius hz₀ hy

theorem moebiusShift_smooth {z₀ t z : En n} (hz₀ : ‖z₀‖ < 1) (ht : ‖z₀ + t‖ < 1) (hz : ‖z‖ ≤ 1) :
    ContDiffAt ℝ ∞ (fun y : (En n × En n) × En n ↦ moebiusShift y.1.1 y.1.2 y.2) ((z₀, t), z) := by
  have h1 : ContDiffAt ℝ ∞ (fun y : (En n × En n) × En n ↦ moebius y.1.1 y.2) ((z₀, t), z) :=
    ContDiffAt.comp (g := fun y : En n × En n ↦ moebius y.1 y.2)
      (f := fun y : (En n × En n) × En n ↦ (y.1.1, y.2)) ((z₀, t), z)
      (moebius_smooth hz₀ (moebius_denom hz₀ hz)) (by fun_prop)
  have h2 : ContDiffAt ℝ ∞ (fun y : (En n × En n) × En n ↦ (y.1.1 + y.1.2, moebius y.1.1 y.2))
      ((z₀, t), z) := by
    refine ContDiffAt.prodMk ?_ h1
    fun_prop
  exact ContDiffAt.comp (g := fun y : En n × En n ↦ moebius y.1 y.2)
    (f := fun y : (En n × En n) × En n ↦ (y.1.1 + y.1.2, moebius y.1.1 y.2)) ((z₀, t), z)
    (moebius_smooth ht (moebius_denom ht (moebius_closedBall hz₀ hz))) h2

theorem moebiusShift_deriv_smooth {z₀ t z : En n} (hz₀ : ‖z₀‖ < 1) (ht : ‖z₀ + t‖ < 1)
    (hz : ‖z‖ ≤ 1) :
    ContDiffAt ℝ ∞ (fun y : (En n × En n) × En n ↦ fderiv ℝ (moebiusShift y.1.1 y.1.2) y.2)
      ((z₀, t), z) := by
  have h1 : ContDiffAt ℝ ∞ (Function.uncurry
      fun (y : (En n × En n) × En n) (w : En n) ↦ moebiusShift y.1.1 y.1.2 w) (((z₀, t), z), z) :=
    ContDiffAt.comp (g := fun y : (En n × En n) × En n ↦ moebiusShift y.1.1 y.1.2 y.2)
      (f := fun y : ((En n × En n) × En n) × En n ↦ (y.1.1, y.2)) (((z₀, t), z), z)
      (moebiusShift_smooth hz₀ ht hz) (by fun_prop)
  exact ContDiffAt.fderiv (f := fun (y : (En n × En n) × En n) (w : En n) ↦
    moebiusShift y.1.1 y.1.2 w)
    (g := fun y ↦ y.2) h1 contDiffAt_snd (by simp)

end MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal
