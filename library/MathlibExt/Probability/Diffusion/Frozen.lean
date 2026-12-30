/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Distributions.GaussianDensityProduct
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Gaussian tests on a log population face

We use the Gaussian at each destination as a separate test of the martingale problem.
The integrated error bounds below thus require no spatial derivatives of a payoff or of the
coefficients. The scale `s` is the square root of elapsed time.
-/

noncomputable section

namespace MathlibExt.Probability.Diffusion.Frozen

open MeasureTheory Set Matrix Real WithLp
open scoped Matrix.Norms.Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "V" => ι → ℝ
local notation "M" => Matrix ι ι ℝ
local notation "n" => Fintype.card ι

private def prefactor (A : M) : ℝ := ((√(2 * π)) ^ n)⁻¹ * (√A.det)⁻¹

/-- Gaussian density with covariance `s² A` and mean `x`, evaluated at `y`, for positive
scale `s` and positive definite `A`. -/
@[expose] public def density (A : M) (s : ℝ) (x y : V) : ℝ :=
  (s ^ n)⁻¹ * MetaMathlibExt.multivariateGaussianPDFReal 0 A (toLp 2 (s⁻¹ • (y - x)))

private theorem formula (A : M) (s : ℝ) (x y : V) :
    density A s x y = (s ^ n)⁻¹ * prefactor A *
      exp (-((y - x) ⬝ᵥ A⁻¹ *ᵥ (y - x)) / (2 * s ^ 2)) := by
  simp only [density, MetaMathlibExt.multivariateGaussianPDFReal, sub_zero, ofLp_toLp,
    prefactor, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, ← mul_assoc]
  congr 2
  ring

/-- At a fixed positive definite covariance and positive scale the density has unit mass,
by `MetaMathlibExt.integral_multivariateGaussianPDFReal`. -/
public theorem integral_density {A : M} (hA : A.PosDef) {s : ℝ} (hs : 0 < s) (x : V) :
    ∫ y, density A s x y = 1 := by
  let g := MetaMathlibExt.multivariateGaussianPDFReal 0 A
  let f := fun z : V => g (toLp 2 z)
  have mass : (∫ z, f z) = 1 :=
    ((PiLp.volume_preserving_toLp ι).integral_comp
      (MeasurableEquiv.toLp 2 (ι → ℝ)).measurableEmbedding g).trans
        (MetaMathlibExt.integral_multivariateGaussianPDFReal 0 hA)
  change (∫ y, (s ^ n)⁻¹ * f (s⁻¹ • (y - x))) = 1
  rw [integral_const_mul, integral_sub_right_eq_self (fun z => f (s⁻¹ • z)),
    Measure.integral_comp_smul_of_nonneg volume f s⁻¹ (hR := by positivity),
    mass, smul_eq_mul, mul_one, Module.finrank_pi, inv_pow, inv_inv,
    inv_mul_cancel₀ (by positivity)]

/-- For positive definite covariance and positive scale the density is positive, by
`MetaMathlibExt.multivariateGaussianPDFReal_pos` and positive rescaling. -/
public theorem density_pos {A : M} (hA : A.PosDef) {s : ℝ} (hs : 0 < s) (x y : V) :
    0 < density A s x y := by
  exact mul_pos (by positivity) (MetaMathlibExt.multivariateGaussianPDFReal_pos 0 hA _)

/-- At fixed covariance, scale and destination the Gaussian is twice continuously
differentiable as a function of the starting point. -/
public theorem smooth (A : M) (s : ℝ) (y : V) :
    ContDiff ℝ 2 (fun x => density A s x y) := by
  simp only [formula, mulVec, dotProduct]
  fun_prop

private theorem first {A : M} (hA : A.PosDef) (s : ℝ) (x y : V) (i : ι) :
    fderiv ℝ (fun w => density A s w y) x (Pi.single i 1) =
      density A s x y * (A⁻¹ *ᵥ (y - x)) i / s ^ 2 := by
  let v := y - x
  let e : V := Pi.single i 1
  have H : HasDerivAt (fun t : ℝ => density A s (x + t • e) y)
      (fderiv ℝ (fun w => density A s w y) x e) 0 :=
    ((smooth A s y).differentiable (by decide) x).hasFDerivAt.hasLineDerivAt e
  have q (t : ℝ) : (y - (x + t • e)) ⬝ᵥ A⁻¹ *ᵥ (y - (x + t • e)) =
      v ⬝ᵥ A⁻¹ *ᵥ v - 2 * t * (A⁻¹ *ᵥ v) i + t ^ 2 * (e ⬝ᵥ A⁻¹ *ᵥ e) := by
    rw [← sub_sub]
    change (v - t • e) ⬝ᵥ A⁻¹ *ᵥ (v - t • e) = _
    rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, mulVec_smul,
      dotProduct_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul,
      hA.inv.isHermitian.isSymm.dotProduct_mulVec_comm (x := v) (y := e)]
    simp only [e, single_dotProduct, smul_eq_mul]
    ring
  simp only [formula, q] at H
  have d := hasDerivAt_id' (0 : ℝ)
  have H' := H.unique (((((hasDerivAt_const _ (v ⬝ᵥ A⁻¹ *ᵥ v)).sub
      ((d.const_mul 2).mul_const ((A⁻¹ *ᵥ v) i))).add
      ((d.fun_pow 2).mul_const (e ⬝ᵥ A⁻¹ *ᵥ e))).neg.div_const (2 * s ^ 2)).exp.const_mul _)
  simp only [formula]
  rw [show Pi.single i (1 : ℝ) = e from rfl, H']
  simp [v]
  ring

private theorem second {A : M} (hA : A.PosDef) (s : ℝ) (x y : V) (i j : ι) :
    fderiv ℝ (fun w => fderiv ℝ (fun u => density A s u y) w (Pi.single i 1)) x
        (Pi.single j 1) = density A s x y *
      ((A⁻¹ *ᵥ (y - x)) i * (A⁻¹ *ᵥ (y - x)) j / s ^ 2 - A⁻¹ i j) / s ^ 2 := by
  let e : V := Pi.single j 1
  have d : HasDerivAt (fun t : ℝ => density A s (x + t • e) y)
      (fderiv ℝ (fun w => density A s w y) x e) 0 :=
    ((smooth A s y).differentiable (by decide) x).hasFDerivAt.hasLineDerivAt e
  have dg : HasDerivAt (fun t : ℝ => (A⁻¹ *ᵥ (y - (x + t • e))) i) (-A⁻¹ i j) 0 := by
    simp only [← sub_sub, mulVec_sub, mulVec_smul, e, mulVec_single_one, Pi.sub_apply,
      Pi.smul_apply, col_apply, smul_eq_mul]
    simpa [mulVec_sub] using
      (((hasDerivAt_id' (0 : ℝ)).mul_const (A⁻¹ i j)).const_sub ((A⁻¹ *ᵥ (y - x)) i))
  simp only [first hA]
  let f := fun w => density A s w y * (A⁻¹ *ᵥ (y - w)) i / s ^ 2
  have hf : DifferentiableAt ℝ f x := by
    have H := (smooth A s y).differentiable (by decide)
    unfold f
    simp only [mulVec, dotProduct]
    fun_prop
  have H : HasDerivAt (fun t : ℝ => f (x + t • e)) (fderiv ℝ f x e) 0 :=
    hf.hasFDerivAt.hasLineDerivAt e
  change fderiv ℝ f x e = _
  rw [H.unique ((d.mul dg).div_const (s ^ 2))]
  simp only [e, zero_smul, add_zero, first hA]
  ring

private theorem contract {A : M} (hA : A.PosDef) (s : ℝ) (v : V) :
    (∑ i, ∑ j, A i j * ((A⁻¹ *ᵥ v) i * (A⁻¹ *ᵥ v) j / s ^ 2 - A⁻¹ i j)) =
      (v ⬝ᵥ A⁻¹ *ᵥ v) / s ^ 2 - n := by
  have h := A.mul_nonsing_inv hA.det_pos.ne'.isUnit
  have q (i : ι) : (∑ j, A i j * (A⁻¹ *ᵥ v) j) = v i := by
    change (A *ᵥ A⁻¹ *ᵥ v) i = _
    rw [mulVec_mulVec, h, one_mulVec]
  have r (i : ι) : (∑ j, A i j * A⁻¹ i j) = 1 := by
    simp_rw [show ∀ j, A⁻¹ i j = A⁻¹ j i from fun j => hA.inv.isHermitian.isSymm.apply j i]
    rw [← Matrix.mul_apply, h, one_apply_eq]
  have t (i j : ι) : A i j * ((A⁻¹ *ᵥ v) i * (A⁻¹ *ᵥ v) j / s ^ 2 - A⁻¹ i j) =
      (A i j * (A⁻¹ *ᵥ v) j) * (A⁻¹ *ᵥ v) i / s ^ 2 - A i j * A⁻¹ i j := by ring
  simp only [t, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul, q, r,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rfl

variable [Nonempty ι]

/-- In positive finite dimension, for positive scale `s` and positive definite `A`,
differentiation in elapsed time at `s²` gives half the contraction of `A` with the
starting-point Hessian. -/
public theorem heat {A : M} (hA : A.PosDef) {s : ℝ} (hs : 0 < s) (x y : V) :
    HasDerivAt (fun t => density A (√t) x y)
      ((1 / 2 : ℝ) * ∑ i, ∑ j, A i j * fderiv ℝ
        (fun w => fderiv ℝ (fun u => density A s u y) w (Pi.single i 1)) x (Pi.single j 1))
      (s ^ 2) := by
  let q := (y - x) ⬝ᵥ A⁻¹ *ᵥ (y - x)
  have spatial : (∑ i, ∑ j, A i j * fderiv ℝ
      (fun w => fderiv ℝ (fun u => density A s u y) w (Pi.single i 1)) x (Pi.single j 1)) =
      density A s x y * (q / s ^ 2 - n) / s ^ 2 := by
    unfold q
    rw [← contract hA s (y - x)]
    simp only [second hA, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [spatial]
  simp only [formula]
  have d := (hasDerivAt_id' (s ^ 2)).sqrt (by positivity)
  have dp := ((d.fun_pow n).inv (by positivity)).mul_const (prefactor A)
  have de := ((hasDerivAt_const (s ^ 2) (-q)).div
    ((d.fun_pow 2).const_mul 2) (by positivity)).exp
  convert dp.fun_mul de using 1
  simp only [Pi.inv_apply, Pi.div_apply, sqrt_sq hs.le, q, Nat.cast_ofNat]
  have hn : s ^ (n - 1) = s ^ n / s := by
    rw [eq_div_iff hs.ne', ← pow_succ, Nat.sub_add_cancel Fintype.card_pos]
  rw [hn]
  field_simp
  ring

/-- The starting-point diffusion generator with drift `b` and covariance `B`, minus the
elapsed-time derivative, applied to the Gaussian frozen at `A` with scale `s`. -/
@[expose] public def residual (A B : M) (b : V) (s : ℝ) (x y : V) : ℝ :=
  (∑ i, b i * fderiv ℝ (fun u => density A s u y) x (Pi.single i 1)) +
    (1 / 2 : ℝ) * (∑ i, ∑ j, B i j * fderiv ℝ
      (fun w => fderiv ℝ (fun u => density A s u y) w (Pi.single i 1)) x (Pi.single j 1)) -
    deriv (fun t => density A (√t) x y) (s ^ 2)

private theorem residual_eq {A : M} (hA : A.PosDef) (B : M) (b : V) {s : ℝ}
    (hs : 0 < s) (x y : V) :
    residual A B b s x y = density A s x y / s ^ 2 *
      ((∑ i, b i * (A⁻¹ *ᵥ (y - x)) i) + (1 / 2 : ℝ) *
        ∑ i, ∑ j, (B i j - A i j) *
          ((A⁻¹ *ᵥ (y - x)) i * (A⁻¹ *ᵥ (y - x)) j / s ^ 2 - A⁻¹ i j)) := by
  rw [residual, (heat hA hs x y).deriv, add_sub_assoc, ← mul_sub, mul_add]
  simp only [second hA]
  simp only [first hA, ← Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by ring
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring

omit [DecidableEq ι] in
private theorem moment {c : ℝ} (hc : 0 < c) (m : ℕ) :
    Integrable (fun z : V => ‖z‖ ^ m * exp (-c * ‖z‖ ^ 2)) := by
  let k := Module.finrank ℝ (ι → ℝ) - 1
  rw [integrable_fun_norm_addHaar volume (f := fun r => r ^ m * exp (-c * r ^ 2))]
  have i := integrable_rpow_mul_exp_neg_mul_sq hc
    (s := ((k + m : ℕ) : ℝ)) (lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (by positivity))
  simpa only [Real.rpow_natCast, pow_add, k, smul_eq_mul, mul_assoc] using i.integrableOn

private structure Bounds (K : Set M) (c C : ℝ) : Prop where
  pos : 0 < c
  size : 0 < C
  pd : ∀ A ∈ K, A.PosDef
  decay : ∀ A ∈ K, ∀ z : V, c * ‖z‖ ^ 2 ≤ (z ⬝ᵥ A⁻¹ *ᵥ z) / 2
  inv : ∀ A ∈ K, ‖A⁻¹‖ ≤ C
  norm : ∀ A ∈ K, |prefactor A| ≤ C
  lip : ∀ A ∈ K, ∀ B ∈ K, |prefactor A - prefactor B| ≤ C * ‖A - B‖

variable {K : Set (Matrix ι ι ℝ)} {c C : ℝ}

private theorem coeff_bounds (hK : IsCompact K) (hne : K.Nonempty)
    (hp : ∀ A ∈ K, A.PosDef) : ∃ c C, Bounds K c C := by
  have iA (A : M) (hA : A.PosDef) : ContinuousAt (fun B : M => B⁻¹) A := by
    simp only [nonsing_inv_eq_ringInverse]
    exact (show ContDiffAt ℝ 1 Ring.inverse A from
      contDiffAt_ringInverse ℝ hA.isUnit.unit).continuousAt
  have pA (A : M) (hA : A.PosDef) : ContDiffAt ℝ 1 prefactor A := by
    have hd : ContDiffAt ℝ 1 (fun B : M => B.det) A := by
      simp only [Matrix.det_apply']
      refine ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod fun i _ => ?_)
      exact (Matrix.entryLinearMap ℝ ℝ (σ i) i).toContinuousLinearMap.contDiff.contDiffAt
    exact contDiffAt_const.mul ((hd.sqrt hA.det_pos.ne').inv (sqrt_pos.mpr hA.det_pos).ne')
  have lip : LocallyLipschitzOn K prefactor := by
    intro A hA
    obtain ⟨L, t, ht, hL⟩ := (pA A (hp A hA)).exists_lipschitzOnWith
    exact ⟨L, t, mem_nhdsWithin_of_mem_nhds ht, hL⟩
  obtain ⟨L, hL⟩ := lip.exists_lipschitzOnWith_of_compact hK
  obtain ⟨I, hI⟩ := hK.exists_bound_of_continuousOn (f := fun A => A⁻¹)
    (continuousOn_of_forall_continuousAt fun A hA => iA A (hp A hA))
  obtain ⟨P, hP⟩ := hK.exists_bound_of_continuousOn lip.continuousOn
  let C := max (max I P) (max 1 (L : ℝ))
  let Q := fun p : (M) × (V) => (p.2 ⬝ᵥ p.1⁻¹ *ᵥ p.2) / 2
  let S := Metric.sphere (0 : V) 1
  have cont : ContinuousOn Q (K ×ˢ S) := by
    refine continuousOn_of_forall_continuousAt fun p h => ?_
    have hi : ContinuousAt (fun q : (M) × (V) => q.1⁻¹) p :=
      (iA p.1 (hp _ h.1)).comp continuousAt_fst
    unfold Q
    fun_prop
  obtain ⟨⟨B, u⟩, ⟨hb, hu⟩, hm⟩ := (hK.prod (isCompact_sphere (0 : V) 1)).exists_isMinOn
    (hne.prod (NormedSpace.sphere_nonempty.mpr zero_le_one)) cont
  have hu' : u ≠ 0 := by
    intro h
    simp [h] at hu
  refine ⟨Q (B, u), C, ?_, ?_, hp, ?_, ?_, ?_, ?_⟩
  · exact half_pos (by simpa using (hp B hb).inv.dotProduct_mulVec_pos hu')
  · exact lt_of_lt_of_le one_pos (le_max_of_le_right (le_max_left _ _))
  · intro A hA z
    by_cases hz : z = 0
    · simp [hz]
    have he : ‖z‖⁻¹ • z ∈ S := by
      simp [S, norm_smul, norm_ne_zero_iff.mpr hz]
    have hq : Q (B, u) ≤ Q (A, ‖z‖⁻¹ • z) := hm ⟨hA, he⟩
    apply (le_div_iff₀ (by positivity : 0 < ‖z‖ ^ 2)).mp
    refine hq.trans_eq ?_
    simp only [Q, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  · exact fun A hA => (hI A hA).trans (le_max_of_le_left (le_max_left _ _))
  · exact fun A hA => (hP A hA).trans (le_max_of_le_left (le_max_right _ _))
  · intro A hA B hB
    have hd := hL.dist_le_mul A hA B hB
    rw [Real.dist_eq, dist_eq_norm] at hd
    exact hd.trans (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_right _ _))
      (norm_nonneg _))

omit [Nonempty ι] in
private theorem Bounds.change (h : Bounds K c C) {A B : M} (ha : A ∈ K) (hb : B ∈ K)
    (z : V) : |(z ⬝ᵥ A⁻¹ *ᵥ z) / 2 - (z ⬝ᵥ B⁻¹ *ᵥ z) / 2| ≤
      n * C ^ 2 * ‖A - B‖ * ‖z‖ ^ 2 := by
  have hc := h.size
  have hi : A⁻¹ - B⁻¹ = A⁻¹ * (B - A) * B⁻¹ := by
    rw [mul_sub, sub_mul, mul_assoc, B.mul_nonsing_inv (h.pd B hb).det_pos.ne'.isUnit,
      A.nonsing_inv_mul (h.pd A ha).det_pos.ne'.isUnit, mul_one, one_mul]
  have he : ‖A⁻¹ - B⁻¹‖ ≤ C ^ 2 * ‖A - B‖ := by
    rw [hi]
    calc
      _ ≤ ‖A⁻¹‖ * ‖B - A‖ * ‖B⁻¹‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ C * ‖B - A‖ * C := by gcongr <;> [exact h.inv A ha; exact h.inv B hb]
      _ = _ := by rw [norm_sub_rev]; ring
  have hv := ((A⁻¹ - B⁻¹).linfty_opNorm_mulVec z).trans
    (mul_le_mul_of_nonneg_right he (norm_nonneg z))
  rw [← sub_div, ← dotProduct_sub, ← sub_mulVec, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine (half_le_self (abs_nonneg _)).trans ?_
  rw [dotProduct]
  calc
    _ ≤ ∑ _i : ι, ‖z‖ * (C ^ 2 * ‖A - B‖ * ‖z‖) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul]
      exact mul_le_mul (norm_le_pi_norm z i) ((norm_le_pi_norm _ i).trans hv)
        (abs_nonneg _) (norm_nonneg _)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

private theorem exp_change {u v w : ℝ} (hu : u ≤ w) (hv : v ≤ w) :
    |exp u - exp v| ≤ |u - v| * exp w := by
  have aux (a b : ℝ) (ha : a ≤ w) : exp a - exp b ≤ |a - b| * exp w := by
    have e := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (b - a)) (exp_pos a).le
    rw [← exp_add, sub_add_cancel] at e
    exact (show exp a - exp b ≤ (a - b) * exp a by linarith).trans
      (mul_le_mul (le_abs_self _) (exp_le_exp.mpr ha) (exp_pos _).le (abs_nonneg _))
  refine abs_le.mpr ⟨?_, aux u v hu⟩
  rw [neg_le, neg_sub, abs_sub_comm]
  exact aux v u hv

omit [Nonempty ι] in
private theorem Bounds.replacement (h : Bounds K c C) {A B : M} (ha : A ∈ K) (hb : B ∈ K)
    (z : V) : |MetaMathlibExt.multivariateGaussianPDFReal 0 A (toLp 2 z) -
      MetaMathlibExt.multivariateGaussianPDFReal 0 B (toLp 2 z)| ≤
        ‖A - B‖ * (C + n * C ^ 3 * ‖z‖ ^ 2) * exp (-c * ‖z‖ ^ 2) := by
  let q := fun T : M => -(z ⬝ᵥ T⁻¹ *ᵥ z) / 2
  have hd (T : M) (ht : T ∈ K) : q T ≤ -c * ‖z‖ ^ 2 := by
    rw [neg_mul]
    simpa only [q, neg_div] using neg_le_neg (h.decay T ht z)
  have hc := h.size
  have he := (exp_change (hd A ha) (hd B hb)).trans
    (mul_le_mul_of_nonneg_right (show |q A - q B| ≤ n * C ^ 2 * ‖A - B‖ * ‖z‖ ^ 2 by
      simp only [q, neg_div, neg_sub_neg, abs_sub_comm _ ((z ⬝ᵥ A⁻¹ *ᵥ z) / 2)]
      exact h.change ha hb z) (exp_pos _).le)
  simp only [MetaMathlibExt.multivariateGaussianPDFReal, sub_zero, ofLp_toLp]
  change |prefactor A * exp (q A) - prefactor B * exp (q B)| ≤ _
  rw [show prefactor A * exp (q A) - prefactor B * exp (q B) =
    (prefactor A - prefactor B) * exp (q A) + prefactor B * (exp (q A) - exp (q B)) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (exp_pos _)]
  refine (add_le_add (mul_le_mul (h.lip A ha B hb) (exp_le_exp.mpr (hd A ha))
    (exp_pos _).le (by positivity)) (mul_le_mul (h.norm B hb) he (abs_nonneg _) hc.le)).trans_eq ?_
  ring

private theorem Bounds.error (h : Bounds K c C) {A B : M} (ha : A ∈ K) {b : V}
    {L s : ℝ} (hs : 0 < s) (hl : 0 ≤ L) (hb : ‖b‖ ≤ L) (x z : V)
    (hd : ‖B - A‖ ≤ L * (s * ‖z‖)) :
    s ^ n * |residual A B b s x (x + s • z)| ≤
      (L * C * (n * C * ‖z‖ + (n : ℝ) ^ 2 / 2 * ‖z‖ *
        ((C * ‖z‖) ^ 2 + C)) * exp (-c * ‖z‖ ^ 2)) / s := by
  have hc := h.size
  have hp := h.pd A ha
  let y := x + s • z
  have hy : y - x = s • z := add_sub_cancel_left _ _
  have hm : ‖y - x‖ = s * ‖z‖ := by rw [hy, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
  have hk : s ^ n * density A s x y ≤ C * exp (-c * ‖z‖ ^ 2) := by
    rw [density, hy, inv_smul_smul₀ hs.ne', ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    simp only [MetaMathlibExt.multivariateGaussianPDFReal, sub_zero, ofLp_toLp]
    refine mul_le_mul ((le_abs_self _).trans (h.norm A ha)) (exp_le_exp.mpr ?_)
      (exp_pos _).le hc.le
    rw [neg_mul, neg_div]
    exact neg_le_neg (h.decay A ha z)
  let w := A⁻¹ *ᵥ (y - x)
  have hw (i : ι) : |w i| ≤ s * (C * ‖z‖) := by
    refine (norm_le_pi_norm w i).trans (((A⁻¹).linfty_opNorm_mulVec (y - x)).trans ?_)
    rw [hm, mul_left_comm s]
    gcongr
    exact h.inv A ha
  have hg : |∑ i, b i * w i| ≤ n * (L * (s * (C * ‖z‖))) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.univ) fun i _ => show |b i * w i| ≤ L * (s * (C * ‖z‖)) by
        rw [abs_mul]
        exact mul_le_mul ((norm_le_pi_norm b i).trans hb) (hw i) (abs_nonneg _) hl)
  have hh (i j : ι) : |(B i j - A i j) * (w i * w j / s ^ 2 - A⁻¹ i j)| ≤
      L * (s * ‖z‖) * ((C * ‖z‖) ^ 2 + C) := by
    rw [abs_mul]
    refine mul_le_mul (((B - A).norm_apply_le_linfty_opNorm i j).trans hd)
      ((abs_sub _ _).trans (add_le_add ?_ (((A⁻¹).norm_apply_le_linfty_opNorm i j).trans
        (h.inv A ha)))) (abs_nonneg _) (by positivity)
    rw [abs_div, abs_of_pos (by positivity : 0 < s ^ 2), abs_mul, div_le_iff₀ (by positivity)]
    exact (mul_le_mul (hw i) (hw j) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have ht := (Finset.abs_sum_le_sum_abs _ Finset.univ).trans (Finset.sum_le_sum
    fun i _ => (Finset.abs_sum_le_sum_abs _ Finset.univ).trans
      (Finset.sum_le_sum fun j _ => hh i j))
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at ht
  rw [residual_eq hp B b hs, abs_mul, abs_div, abs_of_pos (density_pos hp hs _ _),
    abs_of_pos (by positivity : 0 < s ^ 2), ← mul_assoc, ← mul_div_assoc]
  have hh' := (abs_add_le _ _).trans (add_le_add hg
    (show |(1 / 2 : ℝ) * (∑ i, ∑ j, (B i j - A i j) * (w i * w j / s ^ 2 - A⁻¹ i j))| ≤
        1 / 2 * (n * (n * (L * (s * ‖z‖) * ((C * ‖z‖) ^ 2 + C)))) by
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
      exact mul_le_mul_of_nonneg_left ht (by norm_num)))
  refine (mul_le_mul (div_le_div_of_nonneg_right hk (sq_nonneg _)) hh'
    (abs_nonneg _) (by positivity)).trans_eq ?_
  field_simp

omit [DecidableEq ι] [Nonempty ι] in
private theorem scaled {f g : V → ℝ} (hf : Continuous f) (hg : Integrable g)
    {s : ℝ} (hs : 0 < s) (x : V) (h : ∀ z, s ^ n * |f (x + s • z)| ≤ g z) :
    Integrable f ∧ (∫ y, |f y|) ≤ ∫ z, g z := by
  have hs' : 0 < s ^ n := by positivity
  let F := fun z => f (x + s • z)
  have H : Integrable F := by
    refine (hg.div_const (s ^ n)).mono' (by unfold F; fun_prop) (.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, le_div_iff₀ hs', mul_comm]
    exact h z
  have hi := (integrable_comp_smul_iff volume (fun z => f (x + z)) hs.ne').mp H
  refine ⟨by simpa using hi.comp_add_left (-x), ?_⟩
  have h' := integral_mono (H.abs.const_mul (s ^ n)) hg h
  rw [integral_const_mul, show (∫ z, |F z|) = (s ^ n)⁻¹ * (∫ y, |f y|) from ?_,
    ← mul_assoc, mul_inv_cancel₀ hs'.ne', one_mul] at h'
  · exact h'
  · exact (Measure.integral_comp_smul_of_nonneg volume (fun z => |f (x + z)|) s
      (hR := hs.le)).trans (by rw [Module.finrank_pi, smul_eq_mul,
        integral_add_left_eq_self (fun y => |f y|)])

/-- In positive finite dimension, let a Lipschitz covariance field take values in a compact
set of positive definite matrices. For all starts, positive scales `s` and drifts bounded by
the nonnegative Lipschitz bound `L`, the residual and the difference between destination and
starting densities are integrable. Their L¹ norms are at most `D/s` and `D s`, respectively,
for a common `D ≥ 0`. -/
public theorem frozen_bounds (hK : IsCompact K) (hp : ∀ A ∈ K, A.PosDef)
    {a : V → M} (ha : ∀ x, a x ∈ K) {L : ℝ} (hl : 0 ≤ L)
    (hlip : ∀ x y, ‖a x - a y‖ ≤ L * ‖x - y‖) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (s : ℝ), 0 < s → ∀ x b : V, ‖b‖ ≤ L →
      Integrable (fun y => residual (a y) (a x) b s x y) ∧
      (∫ y, |residual (a y) (a x) b s x y|) ≤ D / s ∧
      Integrable (fun y => density (a y) s x y - density (a x) s x y) ∧
      (∫ y, |density (a y) s x y - density (a x) s x y|) ≤ D * s := by
  obtain ⟨c, C, h⟩ := coeff_bounds hK ⟨a 0, ha 0⟩ hp
  have hc := h.size
  let G := fun z : V => L * C * (n * C * ‖z‖ + (n : ℝ) ^ 2 / 2 * ‖z‖ *
    ((C * ‖z‖) ^ 2 + C)) * exp (-c * ‖z‖ ^ 2)
  let H := fun z : V => L * ‖z‖ * (C + n * C ^ 3 * ‖z‖ ^ 2) * exp (-c * ‖z‖ ^ 2)
  have hi := moment (ι := ι) h.pos 1
  have hj := moment (ι := ι) h.pos 3
  have hg : Integrable G := by
    refine ((hi.const_mul (L * C * (n * C + (n : ℝ) ^ 2 / 2 * C))).add
      (hj.const_mul (L * C ^ 3 * (n : ℝ) ^ 2 / 2))).congr (.of_forall fun z => ?_)
    dsimp [G]
    ring
  have hh : Integrable H := by
    refine ((hi.const_mul (L * C)).add (hj.const_mul (L * n * C ^ 3))).congr
      (.of_forall fun z => ?_)
    dsimp [H]
    ring
  let D := max 0 (max (∫ z, G z) (∫ z, H z))
  have ca : Continuous a := by
    apply (LipschitzWith.of_dist_le_mul (K := ⟨L, hl⟩) _).continuous
    intro x y
    rw [dist_eq_norm, dist_eq_norm]
    exact hlip x y
  have ci : Continuous (fun y => (a y)⁻¹) := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    have hinv : ContinuousAt (fun T : M => T⁻¹) (a y) := by
      simp only [nonsing_inv_eq_ringInverse]
      exact (show ContDiffAt ℝ 1 Ring.inverse (a y) from
        contDiffAt_ringInverse ℝ (h.pd _ (ha y)).isUnit.unit).continuousAt
    exact hinv.comp ca.continuousAt
  have cp : Continuous (fun y => prefactor (a y)) := by
    exact continuous_const.mul (ca.matrix_det.sqrt.inv₀ fun y =>
      (sqrt_pos.mpr (h.pd _ (ha y)).det_pos).ne')
  refine ⟨D, le_max_left _ _, ?_⟩
  intro s hs x b hb
  have ck : Continuous fun y => density (a y) s x y := by
    simp only [formula, mulVec, dotProduct]
    fun_prop
  have cr : Continuous fun y => residual (a y) (a x) b s x y := by
    simp only [residual_eq (h.pd _ (ha _)) _ _ hs, mulVec, dotProduct]
    fun_prop
  have cd : Continuous fun y => density (a y) s x y - density (a x) s x y := by
    refine ck.sub (g := fun y => density (a x) s x y) ?_
    simp only [formula, mulVec, dotProduct]
    fun_prop
  have hd (z : V) : ‖a (x + s • z) - a x‖ ≤ L * (s * ‖z‖) := by
    simpa only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hs] using
      hlip (x + s • z) x
  have e := scaled cr (hg.div_const s) hs x fun z => h.error (ha _) hs hl hb x z
    (by rw [norm_sub_rev]; exact hd z)
  have f := scaled cd (hh.mul_const s) hs x (by
    intro z
    simp only [density, add_sub_cancel_left, inv_smul_smul₀ hs.ne', ← mul_sub, abs_mul,
      abs_of_pos (by positivity : 0 < (s ^ n)⁻¹), ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero n hs.ne'), one_mul]
    refine (h.replacement (ha _) (ha x) z).trans ?_
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hd z)
      (by positivity : 0 ≤ C + n * C ^ 3 * ‖z‖ ^ 2)) (exp_pos _).le).trans_eq ?_
    unfold H
    ring)
  refine ⟨e.1, e.2.trans ?_, f.1, f.2.trans ?_⟩
  · rw [integral_div]
    exact div_le_div_of_nonneg_right (le_max_of_le_right (le_max_left _ _)) hs.le
  · rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_right _ _)) hs.le

section Parameters

variable {X : Type*} [TopologicalSpace X] {S : Set X}
  {a B : X → Matrix ι ι ℝ} {x y b : X → ι → ℝ} {s : X → ℝ}

omit [Nonempty ι] in
/-- The scaled density depends continuously on continuously varying parameters on a set
where the covariance is positive definite and the scale is positive. -/
public theorem continuous_density (ca : ContinuousOn a S) (ha : ∀ p ∈ S, (a p).PosDef)
    (cs : ContinuousOn s S) (hs : ∀ p ∈ S, 0 < s p) (cx : ContinuousOn x S)
    (cy : ContinuousOn y S) : ContinuousOn (fun p => density (a p) (s p) (x p) (y p)) S := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hA := ca.domRestrict
  have hX : Continuous fun p : S => x p := cx.domRestrict
  have hY : Continuous fun p : S => y p := cy.domRestrict
  have hS : Continuous fun p : S => s p := cs.domRestrict
  have hi : Continuous fun p : S => (a p)⁻¹ := by
    refine continuous_iff_continuousAt.mpr fun p => ?_
    have h : ContinuousAt (fun T : M => T⁻¹) (a p) := by
      simp only [nonsing_inv_eq_ringInverse]
      exact (show ContDiffAt ℝ 1 Ring.inverse (a p) from
        contDiffAt_ringInverse ℝ (ha p p.property).isUnit.unit).continuousAt
    exact h.comp (f := S.domRestrict a) (hA.continuousAt (x := p))
  have hp : Continuous fun p : S => prefactor (a p) :=
    continuous_const.mul (hA.matrix_det.sqrt.inv₀ fun p =>
      (sqrt_pos.mpr (ha p p.property).det_pos).ne')
  have hn (p : S) := (hs p p.property).ne'
  have hinv : Continuous fun p : S => (s p ^ n)⁻¹ :=
    (hS.pow n).inv₀ fun p => pow_ne_zero _ (hn p)
  have hden : Continuous fun p : S => (2 * s p ^ 2)⁻¹ :=
    (continuous_const.mul (hS.pow 2)).inv₀ fun p => mul_ne_zero two_ne_zero (pow_ne_zero _ (hn p))
  change Continuous fun p : S => density (a p) (s p) (x p) (y p)
  simp only [formula, div_eq_mul_inv]
  have hv := hY.sub hX
  exact (hinv.mul hp).mul (((hv.dotProduct (hi.matrix_mulVec hv)).neg.mul hden).rexp)

/-- In positive finite dimension, the generator error depends continuously on continuously
varying parameters where the frozen covariance is positive definite and the scale positive. -/
public theorem continuous_residual (ca : ContinuousOn a S) (ha : ∀ p ∈ S, (a p).PosDef)
    (cs : ContinuousOn s S) (hs : ∀ p ∈ S, 0 < s p) (cx : ContinuousOn x S)
    (cy : ContinuousOn y S) (cB : ContinuousOn B S) (cb : ContinuousOn b S) :
    ContinuousOn (fun p => residual (a p) (B p) (b p) (s p) (x p) (y p)) S := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hA := ca.domRestrict
  have hB : Continuous fun p : S => B p := cB.domRestrict
  have hX : Continuous fun p : S => x p := cx.domRestrict
  have hY : Continuous fun p : S => y p := cy.domRestrict
  have hS : Continuous fun p : S => s p := cs.domRestrict
  have hb : Continuous fun p : S => b p := cb.domRestrict
  have hk : Continuous fun p : S => density (a p) (s p) (x p) (y p) :=
    (continuous_density ca ha cs hs cx cy).domRestrict
  have hi : Continuous fun p : S => (a p)⁻¹ := by
    refine continuous_iff_continuousAt.mpr fun p => ?_
    have h : ContinuousAt (fun T : M => T⁻¹) (a p) := by
      simp only [nonsing_inv_eq_ringInverse]
      exact (show ContDiffAt ℝ 1 Ring.inverse (a p) from
        contDiffAt_ringInverse ℝ (ha p p.property).isUnit.unit).continuousAt
    exact h.comp (f := S.domRestrict a) (hA.continuousAt (x := p))
  have hn (p : S) := (hs p p.property).ne'
  have hr (p : S) := residual_eq (ha p p.property) (B p) (b p) (hs p p.property) (x p) (y p)
  change Continuous fun p : S => residual (a p) (B p) (b p) (s p) (x p) (y p)
  have hden : Continuous fun p : S => (s p ^ 2)⁻¹ :=
    (hS.pow 2).inv₀ fun p => pow_ne_zero _ (hn p)
  simp only [hr, div_eq_mul_inv]
  have H (u v : S → V) (T U W : S → M) (t : S → ℝ) (hu : Continuous u) (hv : Continuous v)
      (ht : Continuous T) (hU : Continuous U) (hW : Continuous W) (hq : Continuous t) :
      Continuous fun p => (∑ i, v p i * (T p *ᵥ u p) i) + (1 * (2 : ℝ)⁻¹) *
        ∑ i, ∑ j, (U p i j - W p i j) *
          ((T p *ᵥ u p) i * (T p *ᵥ u p) j * t p - T p i j) := by
    simp only [mulVec, dotProduct]
    fun_prop
  exact (hk.mul hden).mul (H _ _ _ _ _ _ (hY.sub hX) hb hi hB hA hden)

end Parameters

end MathlibExt.Probability.Diffusion.Frozen
