/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Asymptotics.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Kerr metric in Boyer–Lindquist coordinates

## i. Geometry

For positive mass and real spin, the Boyer–Lindquist metric is smooth and Lorentzian where
`0 < θ < π`, `Σ ≠ 0` and `Δ ≠ 0`. Its ingoing form remains smooth and Lorentzian at `Δ = 0`
when the other two chart conditions hold.

## References

- [R. P. Kerr, *Gravitational Field of a Spinning Mass as an Example of Algebraically Special
  Metrics* (pp. 237–238)][kerr1963spinning] (not read; unverified).
- [R. H. Boyer and R. W. Lindquist, *Maximal Analytic Extension of the Kerr Metric*
  (pp. 265–281)][boyerLindquist1967] (not read; unverified).
- [S. A. Teukolsky, *The Kerr Metric*
  (§2, Eqs. (2.1), (2.7) and the following paragraph)][teukolsky2015kerr] (not read; unverified).
- [D. Tong, *General Relativity* (§6.1.2, Eq. (6.3), and §6.3.2)][tong2019generalRelativity]
  (not read; unverified).
-/

open Set Filter Topology Asymptotics Matrix
open scoped ContDiff

namespace WantedExt.Physics

open Real

@[expose] public section

/-- The Christoffel symbols `Γⁱⱼₖ = ½ gⁱˡ (∂ⱼ gₗₖ + ∂ₖ gₗⱼ - ∂ₗ gⱼₖ)` of a metric `g` given in
coordinates on `ℝⁿ`, with `gⁱˡ` the entries of the inverse matrix `(g x)⁻¹`. -/
noncomputable def coordChristoffel {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) (i j k : Fin n) : ℝ :=
  (1 / 2) * ∑ l, (g x)⁻¹ i l *
    (fderiv ℝ (fun y => g y l k) x (Pi.single j 1) + fderiv ℝ (fun y => g y l j) x (Pi.single k 1)
      - fderiv ℝ (fun y => g y j k) x (Pi.single l 1))

/-- The Riemann tensor `Rⁱⱼₖₗ = ∂ₖ Γⁱₗⱼ - ∂ₗ Γⁱₖⱼ + Γⁱₖₘ Γᵐₗⱼ - Γⁱₗₘ Γᵐₖⱼ` of a metric `g` given in
coordinates on `ℝⁿ`. -/
noncomputable def coordRiemann {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) (i j k l : Fin n) : ℝ :=
  fderiv ℝ (fun y => coordChristoffel g y i l j) x (Pi.single k 1) -
    fderiv ℝ (fun y => coordChristoffel g y i k j) x (Pi.single l 1) +
    ∑ m, (coordChristoffel g x i k m * coordChristoffel g x m l j -
      coordChristoffel g x i l m * coordChristoffel g x m k j)

/-- The Kretschmann scalar `K = R_{ijkl} R^{ijkl} = g_{ip} g^{jq} g^{kr} g^{ls} R^i_{jkl} R^p_{qrs}`
of a metric `g` given in coordinates on `ℝⁿ`. -/
noncomputable def coordKretschmann {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q, ∑ r, ∑ s,
    g x i p * (g x)⁻¹ j q * (g x)⁻¹ k r * (g x)⁻¹ l s * coordRiemann g x i j k l *
      coordRiemann g x p q r s

/-- The Kerr function `Σ = r ^ 2 + a ^ 2 * cos θ ^ 2`. -/
noncomputable def kerrSigma (a r θ : ℝ) : ℝ := r ^ 2 + a ^ 2 * cos θ ^ 2

/-- The Kerr function `Δ = r ^ 2 - 2 * M * r + a ^ 2`. -/
def kerrDelta (M a r : ℝ) : ℝ := r ^ 2 - 2 * M * r + a ^ 2

/-- The Boyer–Lindquist chart of the Kerr metric: the open set of `x = (t, r, θ, φ)` with
`θ ∈ (0, π)`, `Σ ≠ 0` and `Δ ≠ 0`. The coordinate `φ` is taken in `ℝ`; the metric does not depend
on it, so it descends to `φ ∈ ℝ/2πℤ`. -/
def kerrChart (M a : ℝ) : Set (Fin 4 → ℝ) :=
  {x | x 2 ∈ Ioo 0 π ∧ kerrSigma a (x 1) (x 2) ≠ 0 ∧ kerrDelta M a (x 1) ≠ 0}

/-- The components of the Kerr metric with mass `M` and rotation parameter `a` in Boyer–Lindquist
coordinates `x = (t, r, θ, φ)`, in units `G = c = 1` and signature `(-, +, +, +)`:
`g = -(1 - 2Mr/Σ) dt² - (4Mar sin²θ/Σ) dt dφ + (Σ/Δ) dr² + Σ dθ²
  + (r² + a² + 2Ma²r sin²θ/Σ) sin²θ dφ²`. -/
noncomputable def kerrMetric (M a : ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let r := x 1
  let θ := x 2
  let S := kerrSigma a r θ
  let D := kerrDelta M a r
  !![-(1 - 2 * M * r / S), 0, 0, -(2 * M * a * r * sin θ ^ 2 / S);
     0, S / D, 0, 0;
     0, 0, S, 0;
     -(2 * M * a * r * sin θ ^ 2 / S), 0, 0, (r ^ 2 + a ^ 2 + 2 * M * a ^ 2 * r * sin θ ^ 2 / S) *
       sin θ ^ 2]

/-- The components of the Kerr metric in ingoing Kerr coordinates `y = (v, r, θ, φ̃)`:
`g = -(1 - 2Mr/Σ) (dv - a sin²θ dφ̃)² + 2 (dv - a sin²θ dφ̃) (dr - a sin²θ dφ̃)
  + Σ (dθ² + sin²θ dφ̃²)`. It is related to `kerrMetric` by `dv = dt + (r² + a²)/Δ dr` and
`dφ̃ = dφ + a/Δ dr`, and has no `1/Δ`. -/
noncomputable def kerrMetricIngoing (M a : ℝ) (y : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let r := y 1
  let θ := y 2
  let S := kerrSigma a r θ
  !![-(1 - 2 * M * r / S), 1, 0, -(2 * M * a * r * sin θ ^ 2 / S);
     1, 0, 0, -(a * sin θ ^ 2);
     0, 0, S, 0;
     -(2 * M * a * r * sin θ ^ 2 / S), -(a * sin θ ^ 2), 0,
       S * sin θ ^ 2 + a ^ 2 * sin θ ^ 4 + 2 * M * a ^ 2 * r * sin θ ^ 4 / S]

end

private lemma sigma_pos {a r θ : ℝ} (h : kerrSigma a r θ ≠ 0) : 0 < kerrSigma a r θ := by
  refine lt_of_le_of_ne ?_ h.symm
  unfold kerrSigma
  positivity

private lemma chart_open (M a : ℝ) : IsOpen (kerrChart M a) := by
  have hS : Continuous (fun x : Fin 4 → ℝ => kerrSigma a (x 1) (x 2)) := by
    unfold kerrSigma
    fun_prop
  have hD : Continuous (fun x : Fin 4 → ℝ => kerrDelta M a (x 1)) := by
    unfold kerrDelta
    fun_prop
  exact (isOpen_Ioo.preimage (continuous_apply 2)).inter
    ((isOpen_ne.preimage hS).inter (isOpen_ne.preimage hD))

private lemma metric_smooth (M a : ℝ) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun x => kerrMetric M a x i j) (kerrChart M a) := by
  intro x hx
  obtain ⟨_, hS, hD⟩ := hx
  apply ContDiffAt.contDiffWithinAt
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, kerrMetric, kerrSigma,
      kerrDelta, Matrix.of_apply, Matrix.cons_val] <;>
    fun_prop (disch := assumption)

private lemma ingoing_smooth (M a : ℝ) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun y => kerrMetricIngoing M a y i j)
      {y | y 2 ∈ Ioo 0 π ∧ kerrSigma a (y 1) (y 2) ≠ 0} := by
  intro x hx
  obtain ⟨_, hS⟩ := hx
  apply ContDiffAt.contDiffWithinAt
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, kerrMetricIngoing,
      kerrSigma, Matrix.of_apply, Matrix.cons_val] <;>
    fun_prop (disch := assumption)

private lemma sigma_zero {a : ℝ} (ha : a ≠ 0) (r θ : ℝ) (hθ : θ ∈ Ioo 0 π) :
    kerrSigma a r θ = 0 ↔ r = 0 ∧ θ = π / 2 := by
  constructor
  · intro h
    obtain ⟨hr, hc⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg r)
      (mul_nonneg (sq_nonneg a) (sq_nonneg (cos θ)))).mp h
    refine ⟨by simpa using hr, strictAntiOn_cos.injOn (Ioo_subset_Icc_self hθ)
      ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ ?_⟩
    simpa [cos_pi_div_two, ha] using hc
  · rintro ⟨rfl, rfl⟩
    simp [kerrSigma]

private lemma delta_roots {M a : ℝ} (h : |a| ≤ M) (r : ℝ) :
    kerrDelta M a r = 0 ↔ r = M + √(M ^ 2 - a ^ 2) ∨ r = M - √(M ^ 2 - a ^ 2) := by
  have hs := Real.sq_sqrt (sub_nonneg.mpr (sq_le_sq' (neg_le_of_abs_le h) (le_of_abs_le h)))
  have he : kerrDelta M a r = ((r - M) - √(M ^ 2 - a ^ 2)) *
      ((r - M) + √(M ^ 2 - a ^ 2)) := by unfold kerrDelta; nlinarith
  rw [he, mul_eq_zero]
  constructor <;> rintro (h | h) <;> first | left; linarith | right; linarith

private lemma delta_no_root {M a : ℝ} (hM : 0 < M) (ha : M < |a|) (r : ℝ) :
    kerrDelta M a r ≠ 0 := by
  have h := sq_lt_sq' (by linarith only [hM, ha] : -|a| < M) ha
  rw [sq_abs] at h
  unfold kerrDelta
  nlinarith [sq_nonneg (r - M)]

private abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℝ
/-- The Minkowski metric matrix with diagonal `(-1, 1, 1, 1)`. -/
private noncomputable def eta : Mat4 := diagonal ![-1, 1, 1, 1]
/-- A matrix is Lorentzian if an invertible change of frame carries it to `eta`. -/
private def Lor (A : Mat4) : Prop := ∃ P : Mat4, IsUnit P ∧ Pᵀ * A * P = eta

private lemma lor_of_frame (A P : Mat4) (h : Pᵀ * A * P = eta) : Lor A := by
  refine ⟨P, isUnit_of_mul_isUnit_right (x := Pᵀ * A) ?_, h⟩
  rw [h, Matrix.isUnit_iff_isUnit_det]
  simp [eta, Matrix.det_diagonal, Fin.prod_univ_four, Matrix.cons_val]

private lemma ingoing_lor {M a : ℝ} (x : Fin 4 → ℝ) (hθ : x 2 ∈ Ioo 0 π)
    (hS : kerrSigma a (x 1) (x 2) ≠ 0) : Lor (kerrMetricIngoing M a x) := by
  let S := kerrSigma a (x 1) (x 2)
  let s := sin (x 2)
  let b := 2 * M * x 1 / S
  let k := a * s ^ 2
  let z := √S
  have hz : z ≠ 0 := (sqrt_pos.mpr (sigma_pos hS)).ne'
  have hs : s ≠ 0 := (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  have hz2 : z ^ 2 = S := sq_sqrt (sigma_pos hS).le
  let A : Mat4 := !![b-1,1,0,-(b*k); 1,0,0,-k; 0,0,S,0; -(b*k),-k,0,S*s^2+(1+b)*k^2]
  have he : kerrMetricIngoing M a x = A := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [kerrMetricIngoing, A, b, k, S, s, Matrix.cons_val] <;> ring
  rw [he]
  let P : Mat4 := !![1,1,0,k/(s*z); -b/2,1-b/2,0,k/(s*z); 0,0,1/z,0; 0,0,0,1/(s*z)]
  apply lor_of_frame A P
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [A, P, eta, Matrix.mul_apply, Fin.sum_univ_four, Matrix.cons_val,
      ← hz2] <;> field_simp <;> ring

/-- The Jacobian adding `u dr` to the time differential and `v dr` to the azimuthal differential. -/
private def shear (u v : ℝ) : Mat4 := !![1,u,0,0; 0,1,0,0; 0,0,1,0; 0,v,0,1]

private lemma shear_cancel (u v : ℝ) : shear u v * shear (-u) (-v) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shear, Matrix.mul_apply, Fin.sum_univ_four, Matrix.cons_val]

private lemma pullback {M a : ℝ} {x : Fin 4 → ℝ} (hx : x ∈ kerrChart M a) (y : Fin 4 → ℝ)
    (hr : y 1 = x 1) (hθ : y 2 = x 2) :
    let J := shear ((x 1 ^ 2 + a ^ 2) / kerrDelta M a (x 1)) (a / kerrDelta M a (x 1))
    Jᵀ * kerrMetricIngoing M a y * J = kerrMetric M a x := by
  obtain ⟨_, hS, hD⟩ := hx
  dsimp only
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [shear, Matrix.mul_apply, Fin.sum_univ_four, Matrix.cons_val, kerrMetricIngoing,
      kerrMetric, hr, hθ] <;> field_simp [hD, hS] <;>
    simp only [kerrDelta, kerrSigma, Real.cos_sq' (x 2)] <;> ring

private lemma chart_lor {M a : ℝ} (x : Fin 4 → ℝ) (hx : x ∈ kerrChart M a) :
    Lor (kerrMetric M a x) := by
  let u := (x 1 ^ 2 + a ^ 2) / kerrDelta M a (x 1)
  let v := a / kerrDelta M a (x 1)
  obtain ⟨P, _, hP⟩ := ingoing_lor (M := M) x hx.1 hx.2.1
  have h := pullback hx x rfl rfl
  change (shear u v)ᵀ * _ * shear u v = _ at h
  apply lor_of_frame _ (shear (-u) (-v) * P)
  rw [← h, Matrix.transpose_mul]
  have ht := congrArg Matrix.transpose (shear_cancel u v)
  rw [Matrix.transpose_mul, Matrix.transpose_one] at ht
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (shear u v),
    shear_cancel, Matrix.one_mul, ← Matrix.mul_assoc (shear (-u) (-v))ᵀ,
    ← Matrix.mul_assoc (shear (-u) (-v))ᵀ, ht, Matrix.one_mul]
  simpa only [Matrix.mul_assoc] using hP

private lemma radial_error (A b : ℝ) (hb : 0 ≤ b) :
    (fun r : ℝ => A * r / (r ^ 2 + b) - A / r) =O[atTop] (fun r : ℝ => (r ^ 2)⁻¹) := by
  apply Asymptotics.isBigO_iff.mpr
  refine ⟨|A| * b, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  have h : 0 < r := by linarith
  have hS : 0 < r ^ 2 + b := by positivity
  have he : A * r / (r ^ 2 + b) - A / r = -(A * b) / (r * (r ^ 2 + b)) := by
    field_simp
    ring
  rw [he]
  simp only [Real.norm_eq_abs, abs_div, abs_neg, abs_mul, abs_of_nonneg hb, abs_of_pos h,
    abs_of_pos hS, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg r))]
  rw [← div_eq_mul_inv]
  have hle : r ^ 2 ≤ r * (r ^ 2 + b) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sq_nonneg r), mul_nonneg h.le hb]
  exact div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) hb) (sq_pos_of_pos h) hle

private lemma asymptotics_metric (M a t θ φ : ℝ) :
    (fun r : ℝ => kerrMetric M a ![t, r, θ, φ] 0 0 - (-1 + 2 * M / r)) =O[atTop]
        (fun r : ℝ => (r ^ 2)⁻¹) ∧
    (fun r : ℝ => kerrMetric M a ![t, r, θ, φ] 0 3 - (-(2 * (a * M) * sin θ ^ 2 / r))) =O[atTop]
        (fun r : ℝ => (r ^ 2)⁻¹) := by
  have hb : 0 ≤ a ^ 2 * cos θ ^ 2 := by positivity
  constructor
  · convert radial_error (2*M) _ hb using 2
    simp [kerrMetric, kerrSigma, Matrix.cons_val]
    ring
  · convert radial_error (-(2*(a*M)*sin θ^2)) _ hb using 2
    simp [kerrMetric, kerrSigma, Matrix.cons_val]
    ring

private lemma frame_drag {M a : ℝ} (hM : 0 < M) (x : Fin 4 → ℝ) (hx : x ∈ kerrChart M a)
    (hr : 0 < x 1) :
    (0 < a → 0 < -(kerrMetric M a x 0 3 / kerrMetric M a x 3 3)) ∧
    (a < 0 → -(kerrMetric M a x 0 3 / kerrMetric M a x 3 3) < 0) := by
  have hs := sin_pos_of_pos_of_lt_pi hx.1.1 hx.1.2
  have hS := sigma_pos hx.2.1
  have hφ : 0 < kerrMetric M a x 3 3 := by
    simp only [kerrMetric, Matrix.of_apply, Matrix.cons_val]
    change 0 < (x 1 ^ 2 + a ^ 2 + 2 * M * a ^ 2 * x 1 * sin (x 2) ^ 2 /
      kerrSigma a (x 1) (x 2)) * sin (x 2) ^ 2
    positivity
  have he : kerrMetric M a x 0 3 = -(2 * M * a * x 1 * sin (x 2) ^ 2 /
      kerrSigma a (x 1) (x 2)) := rfl
  rw [he]
  simp only [neg_div, neg_neg]
  constructor
  · intro ha
    positivity
  · intro ha
    exact div_neg_of_neg_of_pos (div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) ha) hr)
        (sq_pos_of_pos hs)) hS) hφ

private lemma shifts (M a : ℝ) (x : Fin 4 → ℝ) (s : ℝ) :
    kerrMetric M a (x + s • Pi.single 0 1) = kerrMetric M a x ∧
    kerrMetric M a (x + s • Pi.single 3 1) = kerrMetric M a x := by
  simp [kerrMetric]

private lemma spin_flip (M a : ℝ) (x : Fin 4 → ℝ) :
    (diagonal ![1, 1, 1, -1])ᵀ * kerrMetric M (-a) (Function.update x 3 (-x 3)) *
        diagonal ![1, 1, 1, -1] = kerrMetric M a x := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [kerrMetric, kerrSigma, kerrDelta, Matrix.cons_val, Function.update_of_ne, neg_div]

private abbrev Space := Fin 4 → ℝ
/-- The continuous linear projection onto coordinate `i`. -/
private noncomputable def proj (i : Fin 4) : Space →L[ℝ] ℝ :=
  ContinuousLinearMap.proj i
/-- The derivative of `f` at `x` is the covector `u dr + v dθ`. -/
private def DPair (f : Space → ℝ) (x : Space) (u v : ℝ) : Prop :=
  HasFDerivAt f (u • proj 1 + v • proj 2) x

private lemma DPair.const (b : ℝ) (x : Space) : DPair (fun _ => b) x 0 0 := by
  simpa [DPair] using hasFDerivAt_const b x

private lemma DPair.rad (x : Space) : DPair (fun y => y 1) x 1 0 := by
  simpa [DPair, proj] using hasFDerivAt_apply (𝕜 := ℝ) 1 x

private lemma DPair.pol (x : Space) : DPair (fun y => y 2) x 0 1 := by
  simpa [DPair, proj] using hasFDerivAt_apply (𝕜 := ℝ) 2 x

private lemma DPair.add {f g : Space → ℝ} {x u v w z} (h : DPair f x u v) (j : DPair g x w z) :
    DPair (fun y => f y + g y) x (u + w) (v + z) := by
  apply (HasFDerivAt.add h j).congr_fderiv
  simp [add_smul, add_add_add_comm]

private lemma DPair.mul {f g : Space → ℝ} {x u v w z} (h : DPair f x u v) (j : DPair g x w z) :
    DPair (fun y => f y * g y) x (u * g x + f x * w) (v * g x + f x * z) := by
  apply (HasFDerivAt.mul h j).congr_fderiv
  ext t
  simp [smul_eq_mul, proj]
  ring

private lemma DPair.inv {f : Space → ℝ} {x u v} (h : DPair f x u v) (hn : f x ≠ 0) :
    DPair (fun y => (f y)⁻¹) x (-(f x)⁻¹ ^ 2 * u) (-(f x)⁻¹ ^ 2 * v) := by
  apply ((hasDerivAt_inv hn).comp_hasFDerivAt x h).congr_fderiv
  ext t
  simp [smul_eq_mul, proj, inv_pow]
  ring

private lemma DPair.sin {f : Space → ℝ} {x u v} (h : DPair f x u v) :
    DPair (fun y => Real.sin (f y)) x (cos (f x) * u) (cos (f x) * v) := by
  apply (HasFDerivAt.sin h).congr_fderiv
  ext t
  simp [smul_eq_mul, proj]
  ring

private lemma DPair.cos {f : Space → ℝ} {x u v} (h : DPair f x u v) :
    DPair (fun y => Real.cos (f y)) x (-Real.sin (f x) * u) (-Real.sin (f x) * v) := by
  apply (HasFDerivAt.cos h).congr_fderiv
  ext t
  simp [smul_eq_mul, proj]
  ring

private lemma DPair.component {f : Space → ℝ} {x u v} (h : DPair f x u v) (k : Fin 4) :
    fderiv ℝ f x (Pi.single k 1) = if k = 1 then u else if k = 2 then v else 0 := by
  rw [h.fderiv]
  fin_cases k <;> simp [proj]

-- Polynomial expressions in the chart coordinates and their three nonvanishing denominators.
private inductive Term where
  | num (q : ℚ)
  | mass | spin | radius | sine | cosine | invSigma | invDelta | invSine
  | plus (u v : Term) | times (u v : Term)

private instance termNat (n : ℕ) : OfNat Term n := ⟨.num n⟩
private instance termAdd : Add Term := ⟨.plus⟩
private instance termMul : Mul Term := ⟨.times⟩
private instance termNeg : Neg Term := ⟨fun x => .times (.num (-1)) x⟩
private instance termSub : Sub Term := ⟨fun x y => x + -y⟩

/-- Evaluate a coordinate expression at `x` with mass `M` and spin `a`. -/
private noncomputable def Term.val (M a : ℝ) (x : Space) : Term → ℝ
  | .num q => q
  | .mass => M
  | .spin => a
  | .radius => x 1
  | .sine => sin (x 2)
  | .cosine => cos (x 2)
  | .invSigma => (kerrSigma a (x 1) (x 2))⁻¹
  | .invDelta => (kerrDelta M a (x 1))⁻¹
  | .invSine => (sin (x 2))⁻¹
  | .plus u v => u.val M a x + v.val M a x
  | .times u v => u.val M a x * v.val M a x

@[simp] private lemma Term.val_add (u v : Term) (M a : ℝ) (x : Space) :
    (u + v).val M a x = u.val M a x + v.val M a x := rfl
@[simp] private lemma Term.val_mul (u v : Term) (M a : ℝ) (x : Space) :
    (u * v).val M a x = u.val M a x * v.val M a x := rfl
@[simp] private lemma Term.val_neg (u : Term) (M a : ℝ) (x : Space) :
    (-u).val M a x = -u.val M a x := by
  change ((-1 : ℚ) : ℝ) * _ = _
  simp
@[simp] private lemma Term.val_sub (u v : Term) (M a : ℝ) (x : Space) :
    (u - v).val M a x = u.val M a x - v.val M a x := by
  change (u + -v).val M a x = _
  simp [sub_eq_add_neg]
@[simp] private lemma Term.val_nat (n : ℕ) (M a : ℝ) (x : Space) :
    (OfNat.ofNat n : Term).val M a x = (n : ℝ) := by
  change ((n : ℚ) : ℝ) = _
  exact_mod_cast rfl

@[simp] private lemma Term.val_zero (M a : ℝ) (x : Space) : (0 : Term).val M a x = 0 := by
  change ((0 : ℚ) : ℝ) = 0
  norm_num

/-- Differentiate an expression with respect to `θ` if `polar` is true, and to `r` otherwise. -/
private def Term.diff (polar : Bool) : Term → Term
  | .num _ | .mass | .spin => 0
  | .radius => if polar then 0 else 1
  | .sine => if polar then .cosine else 0
  | .cosine => if polar then -sine else 0
  | .invSigma => -(invSigma * invSigma) *
      (if polar then -(2 * spin * spin * cosine * sine) else 2 * radius)
  | .invDelta => if polar then 0 else -(invDelta * invDelta) * (2 * radius - 2 * mass)
  | .invSine => if polar then -(invSine * invSine) * cosine else 0
  | .plus u v => u.diff polar + v.diff polar
  | .times u v => u.diff polar * v + u * v.diff polar

private lemma Term.derivative (e : Term) {M a : ℝ} {x : Space} (hx : x ∈ kerrChart M a) :
    DPair (fun y => e.val M a y) x ((e.diff false).val M a x) ((e.diff true).val M a x) := by
  obtain ⟨hθ, hS, hD⟩ := hx
  have hr := DPair.rad x
  have ht := DPair.pol x
  have hs := ht.sin
  have hc := ht.cos
  induction e with
  | num q => simpa [diff, val] using DPair.const (q : ℝ) x
  | mass => simpa [diff, val] using DPair.const M x
  | spin => simpa [diff, val] using DPair.const a x
  | radius => simpa [diff, val] using hr
  | sine => simpa [diff, val, termNat] using hs
  | cosine => simpa [diff, val, termNat, termNeg] using hc
  | plus u v hu hv => exact hu.add hv
  | times u v hu hv => exact hu.mul hv
  | invSine =>
    have h := hs.inv (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
    simpa [diff, val, termMul, termNeg, termNat, pow_two] using h
  | invDelta =>
    have h := (((hr.mul hr).add (((DPair.const (-2 * M) x).mul hr))).add
      (DPair.const (a ^ 2) x)).inv (by simpa [kerrDelta, pow_two, sub_eq_add_neg] using hD)
    convert h using 2 <;>
      simp [diff, val, kerrDelta, pow_two, sub_eq_add_neg]
    ring_nf
    simp
  | invSigma =>
    have h := ((hr.mul hr).add ((DPair.const (a ^ 2) x).mul (hc.mul hc))).inv
      (by simpa [kerrSigma, pow_two] using hS)
    convert h using 2 <;>
      simp [diff, val, kerrSigma, pow_two]
    all_goals ring_nf
    simp

/-- The symbolic partial derivative in coordinate `k`, zero in the time and azimuthal directions. -/
private def Term.partial (k : Fin 4) (e : Term) : Term :=
  if k = 1 then e.diff false else if k = 2 then e.diff true else 0

private lemma Term.partial_val (e : Term) {M a : ℝ} {x : Space} (hx : x ∈ kerrChart M a)
    (k : Fin 4) : fderiv ℝ (fun y => e.val M a y) x (Pi.single k 1) = (e.partial k).val M a x := by
  rw [(e.derivative hx).component]
  unfold Term.partial
  split <;> first | rfl | split <;> simp

/-- Sum four symbolic terms indexed by the spacetime coordinates. -/
private def four (f : Fin 4 → Term) : Term := f 0 + f 1 + f 2 + f 3

private lemma four_val (M a : ℝ) (x : Space) (f : Fin 4 → Term) :
    (four f).val M a x = ∑ k, (f k).val M a x := by
  simp [four, Fin.sum_univ_four, add_assoc]

/-- The symbolic `(i, j)` entry of the Boyer–Lindquist metric. -/
private def metricExpr (i j : Fin 4) : Term :=
  let R := Term.radius
  let A := Term.spin
  let s := Term.sine
  let B := 2 * Term.mass * R * Term.invSigma
  let S := R * R + A * A * Term.cosine * Term.cosine
  let L := R * R + A * A + B * A * A * s * s
  !![B - 1, 0, 0, -(B * A * s * s);
     0, S * Term.invDelta, 0, 0;
     0, 0, S, 0;
     -(B * A * s * s), 0, 0, L * s * s] i j

/-- The symbolic `(i, j)` entry of the inverse metric on the Boyer–Lindquist chart. -/
private def inverseExpr (i j : Fin 4) : Term :=
  let R := Term.radius
  let A := Term.spin
  let s := Term.sine
  let B := 2 * Term.mass * R * Term.invSigma
  let L := R * R + A * A + B * A * A * s * s
  let D := R * R - 2 * Term.mass * R + A * A
  !![-(L * Term.invDelta), 0, 0, -(B * A * Term.invDelta);
     0, D * Term.invSigma, 0, 0;
     0, 0, Term.invSigma, 0;
     -(B * A * Term.invDelta), 0, 0, (1 - B) * Term.invDelta * Term.invSine * Term.invSine] i j

private lemma metric_val (M a : ℝ) (x : Space) (i j : Fin 4) :
    (metricExpr i j).val M a x = kerrMetric M a x i j := by
  fin_cases i <;> fin_cases j <;>
    simp [metricExpr, kerrMetric, kerrSigma, Matrix.cons_val, Term.val, div_eq_mul_inv] <;> ring_nf
  simp

private lemma inverse_val {M a : ℝ} {x : Space} (hx : x ∈ kerrChart M a) (i j : Fin 4) :
    (kerrMetric M a x)⁻¹ i j = (inverseExpr i j).val M a x := by
  suffices h : kerrMetric M a x * (of fun u v => (inverseExpr u v).val M a x) = 1 from
    congrFun (congrFun (Matrix.inv_eq_right_inv h) i) j
  obtain ⟨hθ, hS, hD⟩ := hx
  have hs := (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  ext u v
  fin_cases u <;> fin_cases v <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, inverseExpr, kerrMetric,
      Matrix.cons_val, Term.val] <;>
    field_simp [hS, hD, hs] <;>
    simp only [kerrSigma, kerrDelta, Real.cos_sq' (x 2)] <;> ring

/-- The Christoffel symbol `Γⁱⱼₖ` expressed using the metric, its inverse and its first
derivatives. -/
private def gammaExpr (i j k : Fin 4) : Term := .num (1/2) * four fun l =>
  inverseExpr i l * ((metricExpr l k).partial j + (metricExpr l j).partial k -
    (metricExpr j k).partial l)

private lemma gamma_val {M a : ℝ} {x : Space} (hx : x ∈ kerrChart M a) (i j k : Fin 4) :
    coordChristoffel (kerrMetric M a) x i j k = (gammaExpr i j k).val M a x := by
  unfold coordChristoffel gammaExpr
  simp only [Term.val_sub, Term.val, four_val, Rat.cast_div,
    Rat.cast_one, Rat.cast_ofNat]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  rw [inverse_val hx]
  simp_rw [← metric_val, Term.partial_val _ hx]

/-- The symbolic Riemann tensor component `Rⁱⱼₖₗ` in Boyer–Lindquist coordinates. -/
private def curvatureExpr (i j k l : Fin 4) : Term :=
  (gammaExpr i l j).partial k - (gammaExpr i k j).partial l + four fun m =>
    gammaExpr i k m * gammaExpr m l j - gammaExpr i l m * gammaExpr m k j

private lemma curvature_val {M a : ℝ} {x : Space} (hx : x ∈ kerrChart M a) (i j k l : Fin 4) :
    coordRiemann (kerrMetric M a) x i j k l = (curvatureExpr i j k l).val M a x := by
  have he (u v w : Fin 4) : (fun y => coordChristoffel (kerrMetric M a) y u v w) =ᶠ[𝓝 x]
      (fun y => (gammaExpr u v w).val M a y) := by
    filter_upwards [(chart_open M a).mem_nhds hx] with y hy using gamma_val hy u v w
  unfold coordRiemann curvatureExpr
  rw [(he i l j).fderiv_eq, (he i k j).fderiv_eq]
  simp only [Term.partial_val _ hx, Term.val_add, Term.val_sub, Term.val_mul, four_val,
    gamma_val hx]

/-- Monomial exponents on the part of the chart where `r ≠ 0`: `r`, `Δ` and `sin θ` can be
inverted there, while `a` and `cos θ` may vanish. -/
private structure Powers where
  r : ℤ := 0
  d : ℤ := 0
  s : ℤ := 0
  a : ℕ := 0
  c : ℕ := 0
  deriving DecidableEq

/-- Add the exponent vectors of two monomials to obtain the exponents of their product. -/
private def Powers.combine (p q : Powers) : Powers :=
  ⟨p.r + q.r, p.d + q.d, p.s + q.s, p.a + q.a, p.c + q.c⟩

/-- Evaluate a monomial at the supplied values of `r`, `Δ`, `sin θ`, `a` and `cos θ`. -/
private noncomputable def Powers.value (u : Powers) (r d s a c : ℝ) : ℝ :=
  r ^ u.r * d ^ u.d * s ^ u.s * a ^ u.a * c ^ u.c

private lemma Powers.combine_value (p q : Powers) {r d s : ℝ} (hr : r ≠ 0) (hd : d ≠ 0)
    (hs : s ≠ 0) (a c : ℝ) :
    (p.combine q).value r d s a c = p.value r d s a c * q.value r d s a c := by
  simp [Powers.value, Powers.combine, zpow_add₀ hr, zpow_add₀ hd, zpow_add₀ hs, pow_add]
  ring

private abbrev Laurent := List (Powers × ℚ)

/-- Evaluate a Laurent polynomial by summing its monomials with their rational coefficients. -/
private noncomputable def Laurent.value (r d s a c : ℝ) : Laurent → ℝ
  | [] => 0
  | (u, b) :: p => u.value r d s a c * (b : ℝ) + value r d s a c p

/-- Add one monomial to a polynomial, combining like powers and dropping a zero coefficient. -/
private def Laurent.insert (u : Powers) (b : ℚ) : Laurent → Laurent
  | [] => if b = 0 then [] else [(u,b)]
  | (v,e) :: p => if u = v then
      (if b + e = 0 then p else (v,b+e) :: p)
    else (v,e) :: insert u b p

private lemma Laurent.insert_value (u : Powers) (b : ℚ) (p : Laurent) (r d s a c : ℝ) :
    value r d s a c (insert u b p) = u.value r d s a c * b + value r d s a c p := by
  induction p with
  | nil => by_cases h : b = 0 <;> simp [insert, h, value]
  | cons z p ih =>
    rcases z with ⟨v,e⟩
    by_cases h : u = v
    · subst v
      by_cases hb : b + e = 0
      · have he : e = -b := by linarith
        simp [insert, value, he]
      · simp [insert, hb, value]
        ring
    · simp [insert, h, value, ih, add_left_comm]

/-- Add two Laurent polynomials by collecting terms with matching exponents. -/
private def Laurent.plus : Laurent → Laurent → Laurent
  | [], q => q
  | (u,b) :: p, q => insert u b (plus p q)

private lemma Laurent.plus_value (p q : Laurent) (r d s a c : ℝ) :
    value r d s a c (plus p q) = value r d s a c p + value r d s a c q := by
  induction p with
  | nil => simp [plus, value]
  | cons z p ih => rcases z with ⟨u,b⟩; simp [plus, insert_value, value, ih, add_assoc]

/-- Multiply every term of a Laurent polynomial by the monomial with powers `u` and coefficient
`b`. -/
private def Laurent.monomialMul (u : Powers) (b : ℚ) : Laurent → Laurent
  | [] => []
  | (v,e) :: q => (u.combine v,b*e) :: monomialMul u b q

/-- Multiply two Laurent polynomials by distributing the product over their monomials. -/
private def Laurent.times : Laurent → Laurent → Laurent
  | [], _ => []
  | (u,b) :: p, q => plus (monomialMul u b q) (times p q)

private lemma Laurent.times_value (p q : Laurent) {r d s : ℝ} (hr : r ≠ 0) (hd : d ≠ 0)
    (hs : s ≠ 0) (a c : ℝ) :
    value r d s a c (times p q) = value r d s a c p * value r d s a c q := by
  have H (u : Powers) (b : ℚ) (q : Laurent) : value r d s a c (monomialMul u b q) =
      u.value r d s a c * b * value r d s a c q := by
    induction q with
    | nil => simp [monomialMul, value]
    | cons z q ih =>
      rcases z with ⟨v,e⟩
      simp [monomialMul, value, Powers.combine_value _ _ hr hd hs, ih]
      ring
  induction p with
  | nil => simp [times, value]
  | cons z p ih =>
    rcases z with ⟨u,b⟩
    simp [times, plus_value, H, value, ih, add_mul]

/-- Express the mass as `(r² + a² - Δ) / (2r)` for `r ≠ 0`, omitting the spin term when `a = 0`. -/
private def massPoly (equator : Bool) : Laurent :=
  [({r := 1},1/2), ({r := -1,d := 1},-1/2)] ++
    (if equator then [({r := -1,a := 2},1/2)] else [])

/-- Expand an expression as a Laurent polynomial on the equator or at zero spin, where `Σ = r²`. -/
private def Term.expand (equator : Bool) : Term → Laurent
  | .num q => if q = 0 then [] else [({}, q)]
  | .mass => massPoly equator
  | .spin => if equator then [({a := 1},1)] else []
  | .radius => [({r := 1},1)]
  | .sine => if equator then [({},1)] else [({s := 1},1)]
  | .cosine => if equator then [] else [({c := 1},1)]
  | .invSigma => [({r := -2},1)]
  | .invDelta => [({d := -1},1)]
  | .invSine => if equator then [({},1)] else [({s := -1},1)]
  | .plus u v => (u.expand equator).plus (v.expand equator)
  | .times u v => (u.expand equator).times (v.expand equator)

/-- Select the equatorial values `sin θ = 1`, `cos θ = 0` when `equator` is true, and `a = 0`
otherwise. -/
private def Special (equator : Bool) (a θ : ℝ) : Prop :=
  if equator then sin θ = 1 ∧ cos θ = 0 else a = 0

private lemma expand_correct (e : Term) (b : Bool) {M a : ℝ} {x : Space}
    (hx : x ∈ kerrChart M a) (hr : x 1 ≠ 0) (hb : Special b a (x 2)) :
    Laurent.value (x 1) (kerrDelta M a (x 1)) (sin (x 2)) a (cos (x 2)) (e.expand b) =
      e.val M a x := by
  obtain ⟨hθ, _, hD⟩ := hx
  have hs := (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  induction e with
  | plus u v hu hv => exact (Laurent.plus_value ..).trans (congrArg₂ (· + ·) hu hv)
  | times u v hu hv => exact (Laurent.times_value _ _ hr hD hs _ _).trans (congrArg₂ (· * ·) hu hv)
  | num q => by_cases h : q = 0 <;> simp [Term.expand, h, Laurent.value, Powers.value, Term.val]
  | mass =>
    cases b <;> simp [Special] at hb <;>
      simp [Term.expand, massPoly, Laurent.value, Powers.value, Term.val, kerrDelta, *] <;>
      field_simp <;> ring
  | _ =>
    cases b <;> simp [Special] at hb <;>
      simp [Term.expand, Laurent.value, Powers.value, Term.val, kerrSigma, *]

/-- Sum the four Laurent polynomials in a contraction over one spacetime index. -/
private def lfour (f : Fin 4 → Laurent) :=
  ((f 0).plus (f 1)).plus ((f 2).plus (f 3))

/-- Tabulate a function on `Fin 4` in a four-entry vector for repeated lookup. -/
private def tab4 {α : Type} (f : Fin 4 → α) : Fin 4 → α :=
  let v := Vector.ofFn f
  fun i => v[i]

private lemma tab4_apply {α : Type} (f : Fin 4 → α) (i : Fin 4) : tab4 f i = f i := by
  simp [tab4]

/-- The Laurent polynomial obtained by contracting two copies of the specialized Riemann tensor. -/
private def scalarPoly (b : Bool) : Laurent :=
  let g i j := (metricExpr i j).expand b
  let h i j := (inverseExpr i j).expand b
  let R := tab4 fun i => tab4 fun j => tab4 fun k => tab4 fun l => (curvatureExpr i j k l).expand b
  lfour fun i => lfour fun j => lfour fun k => lfour fun l =>
    (R i j k l).times (lfour fun p => (g i p).times (lfour fun q => (h j q).times
      (lfour fun r => (h k r).times (lfour fun s => (h l s).times (R p q r s)))))

/-- The Laurent polynomial for the expected Kretschmann scalar `48 M² / r⁶` in specialization
`b`. -/
private def targetPoly (b : Bool) : Laurent :=
  Laurent.times [({r := -6},48)] ((massPoly b).times (massPoly b))

/-- Subtract the expected scalar from the curvature contraction in the Laurent representation. -/
private def difference (b : Bool) := (scalarPoly b).plus (Laurent.times [({},-1)] (targetPoly b))

set_option maxHeartbeats 8000000 in
-- Kernel reduction contracts the curvature components and compares the resulting coefficients.
private lemma contraction_checked (b : Bool) : difference b = [] := by
  cases b <;> decide +kernel

private lemma lfour_value (f : Fin 4 → Laurent) (r d s a c : ℝ) :
    Laurent.value r d s a c (lfour f) = ∑ i, Laurent.value r d s a c (f i) := by
  simp [lfour, Laurent.plus_value, Fin.sum_univ_four, add_assoc]

private lemma scalar_correct (b : Bool) {M a : ℝ} {x : Space} (hx : x ∈ kerrChart M a)
    (hr : x 1 ≠ 0) (hb : Special b a (x 2)) :
    coordKretschmann (kerrMetric M a) x = 48 * M ^ 2 / x 1 ^ 6 := by
  let V := Laurent.value (x 1) (kerrDelta M a (x 1)) (sin (x 2)) a (cos (x 2))
  have hD := hx.2.2
  have hs := (sin_pos_of_pos_of_lt_pi hx.1.1 hx.1.2).ne'
  have hg : V (scalarPoly b) = coordKretschmann (kerrMetric M a) x := by
    simp only [V, scalarPoly, lfour_value, Laurent.times_value _ _ hr hD hs, tab4_apply,
      expand_correct _ _ hx hr hb, ← curvature_val hx, metric_val, ← inverse_val hx,
      coordKretschmann, Finset.mul_sum]
    repeat' (apply Finset.sum_congr rfl; intro _ _)
    ring
  have hm : V (massPoly b) = M := expand_correct Term.mass b hx hr hb
  have ht : V (targetPoly b) = 48 * M ^ 2 / x 1 ^ 6 := by
    dsimp only [V] at hm ⊢
    simp [targetPoly, Laurent.times_value _ _ hr hD hs, hm, Laurent.value, Powers.value,
      div_eq_mul_inv]
    ring
  have h := congrArg V (contraction_checked b)
  change V ((scalarPoly b).plus (Laurent.times [({},-1)] (targetPoly b))) = 0 at h
  have hn : V [({},-1)] = -1 := by simp [V, Laurent.value, Powers.value]
  dsimp only [V] at hg ht hn h
  rw [Laurent.plus_value, Laurent.times_value _ _ hr hD hs, hg, ht, hn] at h
  linarith only [h]

private lemma scalar_limit {M : ℝ} (hM : 0 < M) :
    Tendsto (fun r : ℝ => 48 * M ^ 2 / r ^ 6) (𝓝[≠] 0) atTop := by
  have h := (tendsto_pow_atTop (α := ℝ) (by norm_num : 6 ≠ 0)).comp
    (tendsto_norm_inv_nhdsNE_zero_atTop (α := ℝ))
  have he (z : ℝ) : |z| ^ 6 = z ^ 6 := Even.pow_abs (by decide : Even 6) z
  simpa [Function.comp_def, Real.norm_eq_abs, he, inv_pow, div_eq_mul_inv] using
    h.const_mul_atTop (by positivity : 0 < 48 * M ^ 2)

private lemma special_limit {M a : ℝ} (hM : 0 < M) (t θ φ : ℝ) (hθ : θ ∈ Ioo 0 π)
    (b : Bool) (hb : Special b a θ) :
    Tendsto (fun r : ℝ => coordKretschmann (kerrMetric M a) ![t, r, θ, φ]) (𝓝[≠] 0) atTop := by
  have hD : ∀ᶠ r in 𝓝[≠] (0 : ℝ), kerrDelta M a r ≠ 0 := by
    by_cases ha : a = 0
    · filter_upwards [self_mem_nhdsWithin, eventually_ne_nhdsWithin (by linarith : 0 ≠ 2*M)]
        with r hr h2
      change r ≠ 0 at hr
      simpa only [kerrDelta, ha, zero_pow (by decide : 2 ≠ 0), add_zero,
        show r ^ 2 - 2*M*r = r*(r-2*M) by ring] using mul_ne_zero hr (sub_ne_zero.mpr h2)
    · have H : Continuous (kerrDelta M a) := by unfold kerrDelta; fun_prop
      exact ((H.continuousAt).eventually_ne (by simpa [kerrDelta] using ha)).filter_mono
        nhdsWithin_le_nhds
  apply (scalar_limit hM).congr'
  filter_upwards [self_mem_nhdsWithin, hD] with r hr hd
  change r ≠ 0 at hr
  have hs : kerrSigma a r θ ≠ 0 := by unfold kerrSigma; positivity
  have hx : ![t, r, θ, φ] ∈ kerrChart M a := ⟨hθ, hs, hd⟩
  exact (scalar_correct b hx hr hb).symm

/-- **The Kerr metric in Boyer–Lindquist coordinates.** Units `G = c = 1`, signature
`(-, +, +, +)`. Let `M > 0` and `a ∈ ℝ`, put `Σ = r² + a² cos² θ` (`kerrSigma`) and
`Δ = r² - 2Mr + a²` (`kerrDelta`), and let `g = kerrMetric M a` be the components
`g = -(1 - 2Mr/Σ) dt² - (4Mar sin²θ/Σ) dt dφ + (Σ/Δ) dr² + Σ dθ²
  + (r² + a² + 2Ma²r sin²θ/Σ) sin²θ dφ²` on the chart `kerrChart M a` of `(t, r, θ, φ)` with
`θ ∈ (0, π)`, `Σ ≠ 0`, `Δ ≠ 0`. Its angular momentum is `J = a M`. Then:

* the chart is open, and on it `g` is a smooth Lorentzian metric of signature `(-, +, +, +)`: at
  each point some invertible `P` has `Pᵀ g P = diag(-1, 1, 1, 1)`;
* `∂_t` and `∂_φ` are Killing fields: the components of `g` do not depend on `t` or `φ` (so the
  translations in `t` and `φ` are isometries, and `φ` may be taken in `ℝ/2πℤ`), and for these
  constant vector fields the Killing equation reduces to `∂_t gᵢⱼ = ∂_φ gᵢⱼ = 0`;
* `M` is the mass and `J = a M` the angular momentum: as `r → ∞` at fixed `θ`,
  `g_tt = -1 + 2M/r + O(1/r²)` and `g_tφ = -2J sin²θ/r + O(1/r²)`;
* `a > 0` means rotation in the direction of increasing `φ`: for `r > 0` the frame-dragging angular
  velocity `ω = -g_tφ / g_φφ` has the sign of `a`;
* `a ↦ -a` together with `φ ↦ -φ` leaves `g` unchanged;
* for `a ≠ 0` and `θ ∈ (0, π)`, `Σ = 0` exactly at `r = 0`, `θ = π/2`, and this ring is a
  curvature singularity: the Kretschmann scalar of `g` tends to `+∞` as `r → 0` (through
  `r ≠ 0`) in the equatorial plane `θ = π/2`; for `a = 0`, `Σ = r²`, vanishing at `r = 0` for
  every `θ`;
* for `a ≠ 0`, `Δ = 0` exactly at `r = M ± √(M² - a²)` when `|a| ≤ M`, and never when `|a| > M`;
  for `a = 0`, `Δ = r (r - 2M)`;
* the zeros of `Δ` (for every `a`, including `r = 2M` when `a = 0`) are coordinate singularities:
  the ingoing Kerr form `kerrMetricIngoing M a` is smooth and Lorentzian at every point with
  `θ ∈ (0, π)` and `Σ ≠ 0`, including where `Δ = 0`, and on the chart its pullback under
  `dv = dt + (r² + a²)/Δ dr`, `dφ̃ = dφ + a/Δ dr` (Jacobian `Jac`, at any point with the same `r`
  and `θ`, as the ingoing components depend only on `r` and `θ`) is `g`;
* for `a = 0`, the Kretschmann scalar of `g` is `48 M² / r⁶` on the chart, and it diverges as
  `r → 0`: `r = 0` is the Schwarzschild curvature singularity.

The coordinate-singularity clause states the regularity of the ingoing form cited by Teukolsky;
horizons and extremality are treated separately. The ring-singularity clause uses the standard
Kerr Kretschmann scalar, which equals `48 M² / r⁶` on the equator `θ = π/2`.

Sources: R. P. Kerr, "Gravitational field of a spinning mass as an example of algebraically
special metrics", Phys. Rev. Lett. 11 (1963), 237–238; R. H. Boyer and R. W. Lindquist, "Maximal
analytic extension of the Kerr metric", J. Math. Phys. 8 (1967), 265–281; S. A. Teukolsky,
"The Kerr metric", Class. Quantum Grav. 32 (2015), 124006, arXiv:1410.2130v2, §2, Eqs. (2.1)
and (2.7) and the paragraph after (2.7); D. Tong, *General Relativity*, Cambridge Part III lecture
notes (2019), §6.1.2, Eq. (6.3), and §6.3.2. -/
public theorem kerrMetric_boyerLindquist {M : ℝ} (hM : 0 < M) (a : ℝ) :
    let g := kerrMetric M a
    let J := a * M
    let η : Matrix (Fin 4) (Fin 4) ℝ := diagonal ![-1, 1, 1, 1]
    let IsLorentzian : Matrix (Fin 4) (Fin 4) ℝ → Prop := fun A =>
      ∃ P : Matrix (Fin 4) (Fin 4) ℝ, IsUnit P ∧ Pᵀ * A * P = η
    -- the chart is open; `g` is a smooth Lorentzian metric on it
    IsOpen (kerrChart M a) ∧
    (∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) (kerrChart M a)) ∧
    (∀ x ∈ kerrChart M a, IsLorentzian (g x)) ∧
    -- `∂_t` and `∂_φ` are Killing fields
    (∀ x : Fin 4 → ℝ, ∀ s : ℝ,
      g (x + s • Pi.single 0 1) = g x ∧ g (x + s • Pi.single 3 1) = g x) ∧
    (∀ x ∈ kerrChart M a, ∀ i j,
      fderiv ℝ (fun y => g y i j) x (Pi.single 0 1) = 0 ∧
        fderiv ℝ (fun y => g y i j) x (Pi.single 3 1) = 0) ∧
    -- mass `M` and angular momentum `J = a M`
    (∀ t θ φ : ℝ,
      (fun r : ℝ => g ![t, r, θ, φ] 0 0 - (-1 + 2 * M / r)) =O[atTop] (fun r : ℝ => (r ^ 2)⁻¹) ∧
      (fun r : ℝ => g ![t, r, θ, φ] 0 3 - (-(2 * J * sin θ ^ 2 / r))) =O[atTop]
        (fun r : ℝ => (r ^ 2)⁻¹)) ∧
    -- `a > 0` is rotation towards increasing `φ`
    (∀ x ∈ kerrChart M a, 0 < x 1 →
      (0 < a → 0 < -(g x 0 3 / g x 3 3)) ∧ (a < 0 → -(g x 0 3 / g x 3 3) < 0)) ∧
    -- `a ↦ -a` with `φ ↦ -φ` is a symmetry
    (∀ x : Fin 4 → ℝ,
      (diagonal ![1, 1, 1, -1])ᵀ * kerrMetric M (-a) (Function.update x 3 (-x 3)) *
        diagonal ![1, 1, 1, -1] = g x) ∧
    -- zeros of `Σ`: for `a ≠ 0`, the ring `r = 0`, `θ = π/2`, a curvature singularity
    (a ≠ 0 → ∀ r θ : ℝ, θ ∈ Ioo 0 π → (kerrSigma a r θ = 0 ↔ r = 0 ∧ θ = π / 2)) ∧
    (a ≠ 0 → ∀ t φ : ℝ,
      Tendsto (fun r : ℝ => coordKretschmann g ![t, r, π / 2, φ]) (𝓝[≠] 0) atTop) ∧
    (a = 0 → ∀ r θ : ℝ, kerrSigma a r θ = r ^ 2 ∧ (kerrSigma a r θ = 0 ↔ r = 0)) ∧
    -- zeros of `Δ`
    (a ≠ 0 → |a| ≤ M → ∀ r : ℝ,
      kerrDelta M a r = 0 ↔ r = M + √(M ^ 2 - a ^ 2) ∨ r = M - √(M ^ 2 - a ^ 2)) ∧
    (a ≠ 0 → M < |a| → ∀ r : ℝ, kerrDelta M a r ≠ 0) ∧
    (a = 0 → ∀ r : ℝ, kerrDelta M a r = r * (r - 2 * M)) ∧
    -- the zeros of `Δ` are coordinate singularities
    (∀ i j, ContDiffOn ℝ ∞ (fun y => kerrMetricIngoing M a y i j)
      {y | y 2 ∈ Ioo 0 π ∧ kerrSigma a (y 1) (y 2) ≠ 0}) ∧
    (∀ y : Fin 4 → ℝ, y 2 ∈ Ioo 0 π → kerrSigma a (y 1) (y 2) ≠ 0 →
      IsLorentzian (kerrMetricIngoing M a y)) ∧
    (∀ x ∈ kerrChart M a, ∀ y : Fin 4 → ℝ, y 1 = x 1 → y 2 = x 2 →
      let D := kerrDelta M a (x 1)
      let Jac : Matrix (Fin 4) (Fin 4) ℝ :=
        !![1, (x 1 ^ 2 + a ^ 2) / D, 0, 0;
           0, 1, 0, 0;
           0, 0, 1, 0;
           0, a / D, 0, 1]
      Jacᵀ * kerrMetricIngoing M a y * Jac = g x) ∧
    -- for `a = 0`, the Kretschmann scalar and the curvature singularity at `r = 0`
    (a = 0 → (∀ x ∈ kerrChart M a, coordKretschmann g x = 48 * M ^ 2 / x 1 ^ 6) ∧
      ∀ t θ φ : ℝ, θ ∈ Ioo 0 π →
        Tendsto (fun r : ℝ => coordKretschmann g ![t, r, θ, φ]) (𝓝[≠] 0) atTop) := by
  refine ⟨chart_open M a, metric_smooth M a, chart_lor, shifts M a, ?_,
    asymptotics_metric M a, frame_drag hM, spin_flip M a, sigma_zero, ?_, ?_,
    fun _ h => delta_roots h, fun _ h => delta_no_root hM h, ?_, ingoing_smooth M a,
    fun y hθ hS => ingoing_lor y hθ hS, fun _ hx => pullback hx, ?_⟩
  · intro x hx i j
    simp_rw [← metric_val, Term.partial_val _ hx]
    simp [Term.partial]
  · intro _ t φ
    exact special_limit hM t _ φ ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ true
      ⟨sin_pi_div_two, cos_pi_div_two⟩
  · rintro rfl r θ
    simp [kerrSigma]
  · rintro rfl r
    unfold kerrDelta
    ring
  · rintro rfl
    constructor
    · intro x hx
      have hr : x 1 ≠ 0 := by simpa [kerrSigma] using hx.2.1
      exact scalar_correct false hx hr rfl
    · intro t θ φ hθ
      exact special_limit hM t θ φ hθ false rfl

end WantedExt.Physics
