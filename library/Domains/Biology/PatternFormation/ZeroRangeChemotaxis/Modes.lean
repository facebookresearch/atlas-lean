/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Domains.Biology.PatternFormation.ZeroRangeChemotaxis.Lattice

import Mathlib.Tactic

/-!
# Real Fourier modes on the torus

Real Fourier modes on `Torus d`, their Laplacian, their increments and sums on the lattice, and an
induction principle for the continuous functions on the torus.
-/

@[expose] public section

namespace WantedExt.Biology.ZeroRangeChemotaxisWanted.Internal

open MeasureTheory Set Filter Topology UnitAddTorus
open scoped ENNReal Real ComplexConjugate

variable {d N : ℕ}

/-- The volume of the circle of circumference `1` is a probability measure. -/
theorem isProbabilityMeasure_circle : IsProbabilityMeasure (volume : Measure (AddCircle (1 : ℝ))) :=
  ⟨UnitAddCircle.measure_univ⟩

/-- The volume of the torus is a probability measure. -/
instance instIsProbabilityMeasureTorusVolume (d : ℕ) : IsProbabilityMeasure (torusVolume d) := by
  have := isProbabilityMeasure_circle
  unfold torusVolume
  infer_instance

private instance instIsAddRightInvariantTorusVolume (d : ℕ) :
    (torusVolume d).IsAddRightInvariant := by
  unfold torusVolume
  infer_instance

section Circle

/-- The characters of the circle are multiplicative in the variable. -/
theorem fourier_add_var (n : ℤ) (x y : AddCircle (1 : ℝ)) :
    fourier n (x + y) = fourier n x * fourier n y := by
  simp [fourier_apply, smul_add, AddCircle.toCircle_add]

/-- The characters of the circle have modulus `1`. -/
theorem norm_fourier_apply (n : ℤ) (x : AddCircle (1 : ℝ)) : ‖fourier n x‖ = 1 := by
  simp [fourier_apply]

/-- The value of a character at `-x` is the conjugate of its value at `x`. -/
theorem fourier_neg_var (n : ℤ) (x : AddCircle (1 : ℝ)) :
    fourier n (-x) = conj (fourier n x) := by
  rw [← fourier_neg, fourier_apply, fourier_apply, smul_neg, neg_smul]

/-- The character of index `n : ℕ` is the `n`th power of the character of index `1`. -/
theorem fourier_natCast_eq_pow (n : ℕ) (x : AddCircle (1 : ℝ)) :
    fourier (n : ℤ) x = fourier 1 x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, fourier_add, ih, pow_succ]

/-- The distance of `fourier 1 t` to `1` is at least `4 ‖t‖`. -/
theorem norm_fourier_one_sub_one_ge (t : AddCircle (1 : ℝ)) : 4 * ‖t‖ ≤ ‖1 - fourier 1 t‖ := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective t
  have h0 : ((x : ℝ) : AddCircle (1 : ℝ)) = ((x - round x : ℝ) : AddCircle (1 : ℝ)) := by
    rw [AddCircle.coe_sub, eq_comm, sub_eq_self, AddCircle.coe_eq_zero_iff]
    exact ⟨round x, by simp⟩
  have h1 : ‖((x : ℝ) : AddCircle (1 : ℝ))‖ = |x - round x| := UnitAddCircle.norm_eq
  change 4 * ‖((x : ℝ) : AddCircle (1 : ℝ))‖ ≤ ‖1 - fourier 1 ((x : ℝ) : AddCircle (1 : ℝ))‖
  rw [h1, h0]
  set r := x - round x
  have hr : |r| ≤ 1 / 2 := abs_sub_round x
  have h2 : fourier 1 ((r : ℝ) : AddCircle (1 : ℝ)) =
      Complex.exp (Complex.I * (2 * π * r : ℝ)) := by
    rw [fourier_coe_apply]
    congr 1
    push_cast
    ring
  rw [h2, ← norm_neg, neg_sub, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_two, show 2 * π * r / 2 = π * r by ring]
  have h3 : |π * r| ≤ π / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  have h4 := Real.mul_abs_le_abs_sin h3
  rw [abs_mul, abs_of_pos Real.pi_pos] at h4
  have h5 : 2 / π * (π * |r|) = 2 * |r| := by field_simp
  linarith

/-- For real `x`, the distance of `fourier n x` to `1` is at most `2 π |n| |x|`. -/
theorem norm_fourier_coe_sub_one_le (n : ℤ) (x : ℝ) :
    ‖fourier n (x : AddCircle (1 : ℝ)) - 1‖ ≤ 2 * π * |(n : ℝ)| * |x| := by
  have h2 : fourier n ((x : ℝ) : AddCircle (1 : ℝ)) =
      Complex.exp (Complex.I * (2 * π * n * x : ℝ)) := by
    rw [fourier_coe_apply]
    congr 1
    push_cast
    ring
  rw [h2]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos Real.pi_pos]

private theorem fourier_coe_re (n : ℤ) (x : ℝ) :
    (fourier n (x : AddCircle (1 : ℝ))).re = Real.cos (2 * π * n * x) := by
  have h2 : fourier n ((x : ℝ) : AddCircle (1 : ℝ)) =
      Complex.exp ((2 * π * n * x : ℝ) * Complex.I) := by
    rw [fourier_coe_apply]
    congr 1
    push_cast
    ring
  rw [h2, Complex.exp_ofReal_mul_I_re]

private theorem fourier_coe_im (n : ℤ) (x : ℝ) :
    (fourier n (x : AddCircle (1 : ℝ))).im = Real.sin (2 * π * n * x) := by
  have h2 : fourier n ((x : ℝ) : AddCircle (1 : ℝ)) =
      Complex.exp ((2 * π * n * x : ℝ) * Complex.I) := by
    rw [fourier_coe_apply]
    congr 1
    push_cast
    ring
  rw [h2, Complex.exp_ofReal_mul_I_im]

end Circle

section Torus

private theorem mFourier_add_var (k : Fin d → ℤ) (u w : Torus d) :
    mFourier k (u + w) = mFourier k u * mFourier k w := by
  simp only [mFourier, ContinuousMap.coe_mk, ← Finset.prod_mul_distrib, Pi.add_apply]
  exact Finset.prod_congr rfl fun i _ => fourier_add_var _ _ _

private theorem norm_mFourier_apply (k : Fin d → ℤ) (u : Torus d) : ‖mFourier k u‖ = 1 := by
  simp only [mFourier, ContinuousMap.coe_mk, norm_prod]
  exact Finset.prod_eq_one fun i _ => norm_fourier_apply _ _

private theorem mFourier_neg_var (k : Fin d → ℤ) (u : Torus d) :
    mFourier k (-u) = conj (mFourier k u) := by
  simp only [mFourier, ContinuousMap.coe_mk, map_prod, Pi.neg_apply]
  exact Finset.prod_congr rfl fun i _ => fourier_neg_var _ _

private theorem mFourier_sub_var (k : Fin d → ℤ) (u w : Torus d) :
    mFourier k (u - w) = mFourier k u * conj (mFourier k w) := by
  rw [sub_eq_add_neg, mFourier_add_var, mFourier_neg_var]

/-- At a point supported on the coordinate `i`, `mFourier k` is the character of index `k i`. -/
theorem mFourier_single_var (k : Fin d → ℤ) (i : Fin d) (t : AddCircle (1 : ℝ)) :
    mFourier k (Pi.single i t : Torus d) = fourier (k i) t := by
  simp only [mFourier, ContinuousMap.coe_mk]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, fourier_eval_zero]
  · simp

/-- The integral of `mFourier k` over the torus is `0` for `k ≠ 0`. -/
theorem integral_mFourier {k : Fin d → ℤ} (hk : k ≠ 0) :
    ∫ u, mFourier k u ∂torusVolume d = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hk
  set s : Torus d := Pi.single i ((1 / 2 / (k i : ℝ) : ℝ) : AddCircle (1 : ℝ))
  have h1 : mFourier k s = -1 := by
    rw [mFourier_single_var]
    have := fourier_add_half_inv_index (T := 1) hi one_pos 0
    rwa [zero_add, fourier_eval_zero] at this
  have h2 := integral_add_right_eq_self (μ := torusVolume d) (fun u => mFourier k u) s
  simp only [mFourier_add_var, h1, mul_neg, mul_one, integral_neg] at h2
  exact self_eq_neg.1 h2.symm

/-- Real Fourier modes on the torus: the real part (`σ = true`) and the imaginary part (`σ = false`)
of the exponential monomial `mFourier k`. -/
noncomputable def mode (k : Fin d → ℤ) (σ : Bool) : C(Torus d, ℝ) where
  toFun u := if σ then (mFourier k u).re else (mFourier k u).im
  continuous_toFun := by
    cases σ
    · exact Complex.continuous_im.comp (mFourier k).continuous
    · exact Complex.continuous_re.comp (mFourier k).continuous

/-- The mode with `σ = true` is the real part of `mFourier k`. -/
theorem mode_true (k : Fin d → ℤ) (u : Torus d) : mode k true u = (mFourier k u).re := rfl

/-- The mode with `σ = false` is the imaginary part of `mFourier k`. -/
theorem mode_false (k : Fin d → ℤ) (u : Torus d) : mode k false u = (mFourier k u).im := rfl

/-- The real Fourier modes are bounded by `1` in absolute value. -/
theorem abs_mode_le (k : Fin d → ℤ) (σ : Bool) (u : Torus d) : |mode k σ u| ≤ 1 := by
  cases σ
  · exact (Complex.abs_im_le_norm _).trans (norm_mFourier_apply k u).le
  · exact (Complex.abs_re_le_norm _).trans (norm_mFourier_apply k u).le

/-- The sum over `σ` of `mode k σ u * mode k σ w` is the real part of `mFourier k (u - w)`. -/
theorem sum_mode_mul_mode (k : Fin d → ℤ) (u w : Torus d) :
    ∑ σ, mode k σ u * mode k σ w = (mFourier k (u - w)).re := by
  rw [Fintype.sum_bool, mode_true, mode_true, mode_false, mode_false, mFourier_sub_var]
  simp

/-- The values of a mode at `u ± s` add up to `2 * (mFourier k s).re` times its value at `u`. -/
theorem mode_add_add_mode_sub (k : Fin d → ℤ) (σ : Bool) (u s : Torus d) :
    mode k σ (u + s) + mode k σ (u - s) = 2 * (mFourier k s).re * mode k σ u := by
  cases σ
  · simp only [mode_false, mFourier_sub_var, mFourier_add_var, Complex.mul_im, Complex.conj_re,
      Complex.conj_im]
    ring
  · simp only [mode_true, mFourier_sub_var, mFourier_add_var, Complex.mul_re, Complex.conj_re,
      Complex.conj_im]
    ring

/-- A translation by `s` changes a mode by at most `‖mFourier k s - 1‖`. -/
theorem abs_mode_add_sub_le (k : Fin d → ℤ) (σ : Bool) (u s : Torus d) :
    |mode k σ (u + s) - mode k σ u| ≤ ‖mFourier k s - 1‖ := by
  have h1 : ‖mFourier k (u + s) - mFourier k u‖ = ‖mFourier k s - 1‖ := by
    rw [mFourier_add_var, ← mul_sub_one, norm_mul, norm_mFourier_apply, one_mul]
  rw [← h1]
  cases σ
  · rw [mode_false, mode_false, ← Complex.sub_im]; exact Complex.abs_im_le_norm _
  · rw [mode_true, mode_true, ← Complex.sub_re]; exact Complex.abs_re_le_norm _

/-- Eigenvalue `∑_i (2 π k_i)²` of minus the Laplacian at the Fourier modes of index `k`. -/
noncomputable def symb (k : Fin d → ℤ) : ℝ := ∑ i, (2 * π * k i) ^ 2

/-- For `N ≥ 3`, the eigenvalue `N² ∑_i 2 (1 - cos (2 π k_i / N))` of minus the nearest-neighbour
Laplacian, scaled by `N²`, at the Fourier modes of index `k`. -/
noncomputable def symbN (N : ℕ) (k : Fin d → ℤ) : ℝ :=
  (N : ℝ) ^ 2 * ∑ i, 2 * (1 - Real.cos (2 * π * k i / N))

/-- The eigenvalue `symb k` is nonnegative. -/
theorem symb_nonneg (k : Fin d → ℤ) : 0 ≤ symb k := Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The eigenvalue `symb 0` is `0`. -/
theorem symb_zero : symb (0 : Fin d → ℤ) = 0 := by simp [symb]

/-- The eigenvalue `symb k` is at least `1` for `k ≠ 0`. -/
theorem one_le_symb {k : Fin d → ℤ} (hk : k ≠ 0) : 1 ≤ symb k := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hk
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => (2 * π * (k i : ℝ)) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  have h1 : (1 : ℝ) ≤ (k i : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ (k i) ^ 2 := Int.one_le_abs (pow_ne_zero 2 hi) |>.trans_eq (abs_sq _)
    exact_mod_cast this
  have h2 : (1 : ℝ) ≤ (2 * π) ^ 2 := by nlinarith [Real.pi_gt_three]
  rw [mul_pow]
  exact one_le_mul_of_one_le_of_one_le h2 h1

/-- The eigenvalue `symb k` is positive for `k ≠ 0`. -/
theorem symb_pos {k : Fin d → ℤ} (hk : k ≠ 0) : 0 < symb k := one_pos.trans_le (one_le_symb hk)

/-- The lattice eigenvalues `symbN N k` converge to `symb k` as `N → ∞`. -/
theorem tendsto_symbN (k : Fin d → ℤ) :
    Tendsto (fun N : ℕ => symbN N k) atTop (𝓝 (symb k)) := by
  simp only [symbN, Finset.mul_sum, symb]
  refine tendsto_finsetSum _ fun i _ => ?_
  set θ : ℝ := 2 * π * k i
  have h0 : Tendsto (fun N : ℕ => θ / N) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat θ
  have h1 : Tendsto (fun N : ℕ => θ ^ 2 * (θ / N) ^ 2 * (5 / 48)) atTop (𝓝 0) := by
    simpa using ((h0.pow 2).const_mul (θ ^ 2)).mul_const (5 / 48)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1
  filter_upwards [h0.eventually (Metric.ball_mem_nhds 0 one_pos),
    eventually_gt_atTop 0] with N hN hN0
  have hN1 : (0 : ℝ) < N := Nat.cast_pos.2 hN0
  have h2 : |θ / N| ≤ 1 := by
    rw [← Real.norm_eq_abs, ← dist_zero_right]
    exact (Metric.mem_ball.1 hN).le
  have h3 := Real.cos_bound h2
  rw [Real.norm_eq_abs]
  have h4 : (N : ℝ) ^ 2 * (2 * (1 - Real.cos (θ / N))) - θ ^ 2 =
      -(2 * (N : ℝ) ^ 2) * (Real.cos (θ / N) - (1 - (θ / N) ^ 2 / 2)) := by
    field_simp
    ring
  rw [h4, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
  calc 2 * (N : ℝ) ^ 2 * |Real.cos (θ / N) - (1 - (θ / N) ^ 2 / 2)|
      ≤ 2 * (N : ℝ) ^ 2 * (|θ / N| ^ 4 * (5 / 96)) := by gcongr
    _ = θ ^ 2 * (θ / N) ^ 2 * (5 / 48) := by
        rw [show |θ / N| ^ 4 = (θ / N) ^ 4 by rw [← abs_pow]; exact abs_of_nonneg (by positivity)]
        field_simp
        ring

section Lift

private theorem torusLift_mode_add (k : Fin d → ℤ) (σ : Bool) (x : Fin d → ℝ) (i : Fin d) (s : ℝ) :
    torusLift (mode k σ) (x + s • Pi.single i (1 : ℝ)) =
      if σ then
        (mFourier k fun j => ((x j : ℝ) : AddCircle (1 : ℝ))).re * Real.cos (2 * π * k i * s) -
          (mFourier k fun j => ((x j : ℝ) : AddCircle (1 : ℝ))).im * Real.sin (2 * π * k i * s)
      else
        (mFourier k fun j => ((x j : ℝ) : AddCircle (1 : ℝ))).re * Real.sin (2 * π * k i * s) +
          (mFourier k fun j => ((x j : ℝ) : AddCircle (1 : ℝ))).im *
            Real.cos (2 * π * k i * s) := by
  have h1 : (fun j => (((x + s • (Pi.single i (1 : ℝ) : Fin d → ℝ)) j : ℝ) :
      AddCircle (1 : ℝ))) =
      (fun j => ((x j : ℝ) : AddCircle (1 : ℝ))) + Pi.single i ((s : ℝ) : AddCircle (1 : ℝ)) := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Pi.single_eq_of_ne hj]
  have h2 : mFourier k (fun j => (((x + s • (Pi.single i (1 : ℝ) : Fin d → ℝ)) j : ℝ) :
      AddCircle (1 : ℝ))) = mFourier k (fun j => ((x j : ℝ) : AddCircle (1 : ℝ))) *
        fourier (k i) (s : AddCircle (1 : ℝ)) := by
    rw [h1, mFourier_add_var, mFourier_single_var]
  cases σ
  · simp only [torusLift, mode_false, h2, Complex.mul_im, fourier_coe_re, fourier_coe_im,
      Bool.false_eq_true, ite_false]
  · simp only [torusLift, mode_true, h2, Complex.mul_re, fourier_coe_re, fourier_coe_im, ite_true]

/-- The periodic lift of a real Fourier mode is `C^n` for every `n`. -/
theorem contDiff_torusLift_mode (k : Fin d → ℤ) (σ : Bool) {n : WithTop ℕ∞} :
    ContDiff ℝ n (torusLift (mode k σ)) := by
  have h1 : ContDiff ℝ n fun x : Fin d → ℝ =>
      ∏ i, Complex.exp (2 * π * Complex.I * k i * (x i : ℝ)) := by
    refine contDiff_prod fun i _ => ?_
    refine ContDiff.cexp (contDiff_const.mul ?_)
    exact Complex.ofRealCLM.contDiff.comp (by fun_prop)
  have h2 : ∀ x : Fin d → ℝ, mFourier k (fun i => ((x i : ℝ) : AddCircle (1 : ℝ))) =
      ∏ i, Complex.exp (2 * π * Complex.I * k i * (x i : ℝ)) := by
    intro x
    simp only [mFourier, ContinuousMap.coe_mk]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [fourier_coe_apply]
    simp
  cases σ
  · have : torusLift (mode k false) = fun x : Fin d → ℝ =>
        Complex.imCLM (∏ i, Complex.exp (2 * π * Complex.I * k i * (x i : ℝ))) := by
      funext x
      rw [← h2]; rfl
    rw [this]
    exact Complex.imCLM.contDiff.comp h1
  · have : torusLift (mode k true) = fun x : Fin d → ℝ =>
        Complex.reCLM (∏ i, Complex.exp (2 * π * Complex.I * k i * (x i : ℝ))) := by
      funext x
      rw [← h2]; rfl
    rw [this]
    exact Complex.reCLM.contDiff.comp h1

private theorem deriv_deriv_cos_add_sin (A B c : ℝ) :
    deriv (fun t : ℝ => deriv (fun s : ℝ => A * Real.cos (c * s) + B * Real.sin (c * s)) t) 0 =
      -c ^ 2 * A := by
  have h1 : ∀ t : ℝ, HasDerivAt (fun s : ℝ => A * Real.cos (c * s) + B * Real.sin (c * s))
      (A * (-Real.sin (c * t) * c) + B * (Real.cos (c * t) * c)) t := by
    intro t
    have h2 : HasDerivAt (fun s : ℝ => c * s) c t := by simpa using (hasDerivAt_id t).const_mul c
    exact (h2.cos.const_mul A).add (h2.sin.const_mul B)
  have h3 : (fun t : ℝ => deriv (fun s : ℝ => A * Real.cos (c * s) + B * Real.sin (c * s)) t) =
      fun t => A * (-Real.sin (c * t) * c) + B * (Real.cos (c * t) * c) :=
    funext fun t => (h1 t).deriv
  rw [h3]
  have h2 : HasDerivAt (fun s : ℝ => c * s) c 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul c
  have h4 : HasDerivAt (fun t : ℝ => A * (-Real.sin (c * t) * c) + B * (Real.cos (c * t) * c))
      (A * (-(Real.cos (c * 0) * c) * c) + B * (-Real.sin (c * 0) * c * c)) 0 :=
    ((h2.sin.neg.mul_const c).const_mul A).add ((h2.cos.mul_const c).const_mul B)
  rw [h4.deriv]
  simp
  ring

/-- The Laplacian multiplies the real Fourier modes of index `k` by `-symb k`. -/
theorem torusLaplacian_mode (k : Fin d → ℤ) (σ : Bool) (u : Torus d) :
    torusLaplacian (mode k σ) u = -symb k * mode k σ u := by
  have hu : (fun j => ((torusRep u j : ℝ) : AddCircle (1 : ℝ))) = u := by
    funext j
    exact AddCircle.coe_equivIco
  have h1 : ∀ i, secondPartial (torusLift (mode k σ)) (torusRep u) i =
      -(2 * π * k i) ^ 2 * mode k σ u := by
    intro i
    simp only [secondPartial, torusLift_mode_add, hu]
    cases σ
    · simp only [Bool.false_eq_true, ite_false, mode_false]
      have := deriv_deriv_cos_add_sin (mFourier k u).im (mFourier k u).re (2 * π * k i)
      rw [← this]
      simp only [add_comm]
    · simp only [ite_true, mode_true]
      have := deriv_deriv_cos_add_sin (mFourier k u).re (-(mFourier k u).im) (2 * π * k i)
      rw [← this]
      simp only [neg_mul, sub_eq_add_neg]
  simp only [torusLaplacian, h1, symb, neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]

end Lift

section Lattice

variable [NeZero N]

private theorem natCast_mod_div_coe (m : ℕ) :
    (((m % N : ℕ) : ℝ) / N : ℝ) = (((m : ℝ) / N : ℝ) : AddCircle (1 : ℝ)) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  refine ⟨-((m / N : ℕ) : ℤ), ?_⟩
  have h1 : (m : ℝ) = N * ((m / N : ℕ) : ℝ) + ((m % N : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod m N).symm
  rw [zsmul_one, Int.cast_neg, Int.cast_natCast, eq_sub_iff_add_eq, eq_div_iff hN]
  rw [add_mul, div_mul_cancel₀ _ hN]
  linarith

/-- The embedding of the discrete torus into the torus is additive. -/
theorem siteEmbed_add (x y : Site d N) : siteEmbed (x + y) = siteEmbed x + siteEmbed y := by
  funext i
  simp only [siteEmbed, Pi.add_apply, Fin.val_add]
  rw [natCast_mod_div_coe, ← AddCircle.coe_add]
  push_cast
  rw [add_div]

private theorem siteEmbed_zero : siteEmbed (0 : Site d N) = 0 := by
  have := siteEmbed_add (0 : Site d N) 0
  rw [add_zero] at this
  exact left_eq_add.1 this

/-- The embedding of the discrete torus into the torus commutes with negation. -/
theorem siteEmbed_neg (x : Site d N) : siteEmbed (-x) = -siteEmbed x := by
  rw [eq_neg_iff_add_eq_zero, ← siteEmbed_add, neg_add_cancel, siteEmbed_zero]

/-- The embedding of the discrete torus into the torus commutes with subtraction. -/
theorem siteEmbed_sub (x y : Site d N) : siteEmbed (x - y) = siteEmbed x - siteEmbed y := by
  rw [sub_eq_add_neg, siteEmbed_add, siteEmbed_neg, sub_eq_add_neg]

private theorem siteEmbed_single (i : Fin d) :
    siteEmbed (Pi.single i 1 : Site d N) =
      Pi.single i (((1 : ℝ) / N : ℝ) : AddCircle (1 : ℝ)) := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp only [siteEmbed, Pi.single_eq_same, Fin.val_one']
    rw [natCast_mod_div_coe]
    simp
  · simp [siteEmbed, Pi.single_eq_of_ne hj]

/-- The sum of `mFourier k` over the lattice is `0` if some `k i` is not a multiple of `N`. -/
theorem sum_mFourier_siteEmbed {k : Fin d → ℤ} {i : Fin d} (hi : ¬ (N : ℤ) ∣ k i) :
    ∑ x : Site d N, mFourier k (siteEmbed x) = 0 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  set c := mFourier k (siteEmbed (Pi.single i 1 : Site d N))
  have h1 : ∑ x : Site d N, mFourier k (siteEmbed x) =
      (∑ x : Site d N, mFourier k (siteEmbed x)) * c := by
    conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight (Pi.single i 1 : Site d N))]
    simp only [Equiv.coe_addRight, siteEmbed_add, mFourier_add_var, ← Finset.sum_mul]
    rfl
  have h2 : c ≠ 1 := by
    simp only [c, siteEmbed_single, mFourier_single_var, fourier_coe_apply]
    intro h
    rw [Complex.exp_eq_one_iff] at h
    obtain ⟨n, hn⟩ := h
    refine hi ⟨n, ?_⟩
    have hπ : (2 * π * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
    have h3 : (2 * π * Complex.I : ℂ) * (k i / N) = (2 * π * Complex.I : ℂ) * n := by
      rw [mul_comm _ (n : ℂ), ← hn]
      push_cast
      ring
    have h4 := mul_left_cancel₀ hπ h3
    have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
    rw [div_eq_iff hN'] at h4
    have h5 : (k i : ℂ) = ((N * n : ℤ) : ℂ) := by rw [h4]; push_cast; ring
    exact_mod_cast h5
  have h3 : (∑ x : Site d N, mFourier k (siteEmbed x)) * (c - 1) = 0 := by
    rw [mul_sub_one, ← h1, sub_self]
  exact (mul_eq_zero.1 h3).resolve_right (sub_ne_zero.2 h2)

/-- The real part of `mFourier k` at `e_i / N` is `cos (2 π k_i / N)`. -/
theorem mFourier_siteEmbed_single_re (k : Fin d → ℤ) (i : Fin d) :
    (mFourier k (siteEmbed (Pi.single i 1 : Site d N))).re = Real.cos (2 * π * k i / N) := by
  rw [siteEmbed_single, mFourier_single_var, fourier_coe_re]
  congr 1
  ring

/-- The distance of `mFourier k` at `e_i / N` to `1` is at most `2 π |k_i| / N`. -/
theorem norm_mFourier_siteEmbed_single_sub_one_le (k : Fin d → ℤ) (i : Fin d) :
    ‖mFourier k (siteEmbed (Pi.single i 1 : Site d N)) - 1‖ ≤ 2 * π * |(k i : ℝ)| / N := by
  rw [siteEmbed_single, mFourier_single_var]
  refine (norm_fourier_coe_sub_one_le _ _).trans (le_of_eq ?_)
  rw [abs_of_nonneg (show (0 : ℝ) ≤ 1 / N by positivity)]
  ring

omit [NeZero N] in
/-- On the circle, the norm of `x_i / N` is `min x_i (N - x_i) / N`. -/
theorem norm_siteEmbed_apply (x : Site d N) (i : Fin d) :
    ‖siteEmbed x i‖ = (min (x i).val (N - (x i).val) : ℕ) / (N : ℝ) := by
  have h1 := AddCircle.norm_div_natCast (p := (1 : ℝ)) (m := (x i).val) (n := N)
  rw [Nat.mod_eq_of_lt (x i).isLt, mul_one, one_mul] at h1
  exact h1

end Lattice

/-- Induction for continuous functions on the torus: modes, linear combinations, uniform limits. -/
theorem mode_induction {P : C(Torus d, ℝ) → Prop} (hmode : ∀ k σ, P (mode k σ))
    (hlin : ∀ (α β : ℝ) (G G' : C(Torus d, ℝ)), P G → P G' → P (α • G + β • G'))
    (hlim : ∀ G : C(Torus d, ℝ), (∀ e : ℝ, 0 < e → ∃ G' : C(Torus d, ℝ), P G' ∧
      ∀ u, |G u - G' u| ≤ e) → P G) (G : C(Torus d, ℝ)) : P G := by
  let re : C(ℂ, ℝ) := ⟨Complex.re, Complex.continuous_re⟩
  let im : C(ℂ, ℝ) := ⟨Complex.im, Complex.continuous_im⟩
  have h0 : P 0 := by simpa using hlin 0 0 _ _ (hmode 0 true) (hmode 0 true)
  let V : Submodule ℂ C(UnitAddTorus (Fin d), ℂ) :=
    { carrier := {H | P (re.comp H) ∧ P (im.comp H)}
      zero_mem' := by
        have e1 : re.comp (0 : C(UnitAddTorus (Fin d), ℂ)) = 0 := by ext u; simp [re]
        have e2 : im.comp (0 : C(UnitAddTorus (Fin d), ℂ)) = 0 := by ext u; simp [im]
        exact ⟨e1 ▸ h0, e2 ▸ h0⟩
      add_mem' := by
        rintro H H' ⟨h1, h2⟩ ⟨h3, h4⟩
        have e1 : re.comp (H + H') = (1 : ℝ) • re.comp H + (1 : ℝ) • re.comp H' := by
          ext u; simp [re]
        have e2 : im.comp (H + H') = (1 : ℝ) • im.comp H + (1 : ℝ) • im.comp H' := by
          ext u; simp [im]
        exact ⟨e1 ▸ hlin _ _ _ _ h1 h3, e2 ▸ hlin _ _ _ _ h2 h4⟩
      smul_mem' := by
        rintro c H ⟨h1, h2⟩
        have e1 : re.comp (c • H) = c.re • re.comp H + (-c.im) • im.comp H := by
          ext u; simp [re, im, Complex.mul_re, sub_eq_add_neg]
        have e2 : im.comp (c • H) = c.re • im.comp H + c.im • re.comp H := by
          ext u; simp [re, im, Complex.mul_im]
        exact ⟨e1 ▸ hlin _ _ _ _ h1 h2, e2 ▸ hlin _ _ _ _ h2 h1⟩ }
  have hVc : IsClosed (V : Set C(UnitAddTorus (Fin d), ℂ)) := by
    refine isClosed_of_closure_subset fun H hH => ⟨hlim _ fun e he => ?_, hlim _ fun e he => ?_⟩
    all_goals
      obtain ⟨H', hH', hd⟩ := Metric.mem_closure_iff.1 hH e he
      have h1 : ∀ u, ‖H u - H' u‖ ≤ e := fun u => by
        rw [← dist_eq_norm]; exact (ContinuousMap.dist_apply_le_dist u).trans hd.le
    · exact ⟨_, hH'.1, fun u => by
        simpa [re] using (Complex.abs_re_le_norm (H u - H' u)).trans (h1 u)⟩
    · exact ⟨_, hH'.2, fun u => by
        simpa [im] using (Complex.abs_im_le_norm (H u - H' u)).trans (h1 u)⟩
  have hVt : V = ⊤ := by
    rw [eq_top_iff, ← span_mFourier_closure_eq_top (d := Fin d)]
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) hVc
    rintro _ ⟨k, rfl⟩
    have e1 : re.comp (mFourier k) = mode k true := by ext u; simp [re, mode_true]
    have e2 : im.comp (mFourier k) = mode k false := by ext u; simp [im, mode_false]
    exact ⟨e1 ▸ hmode k true, e2 ▸ hmode k false⟩
  let H : C(UnitAddTorus (Fin d), ℂ) := (⟨(↑), Complex.continuous_ofReal⟩ : C(ℝ, ℂ)).comp G
  have hH : H ∈ V := by rw [hVt]; trivial
  have e : re.comp H = G := by ext u; simp [re, H]
  exact e ▸ hH.1

end Torus

end WantedExt.Biology.ZeroRangeChemotaxisWanted.Internal
