/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import MathlibExt.NumberTheory.LogDistribution
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-!
# Logarithms modulo one have no weak limit

For the first Fourier character the difference between each summand and a telescoping
increment has Cesàro mean zero. Thus convergence of the empirical measures would force
convergence of the individual phases. Doubling the integer rotates every phase by the
same nontrivial angle, which rules this out.
-/

namespace MetaMathlibExt
noncomputable section
open Complex Real Filter Finset MeasureTheory
open scoped Topology

private def freq : ℂ := 2 * Real.pi * I
private lemma freq_re : freq.re = 0 := by simp [freq]
private lemma freq1 : freq+1 ≠ 0 := by intro h; have := congrArg Complex.re h; simp [freq] at this
private def phase (n : ℕ) : ℂ := (n:ℂ)^freq
private lemma unitPhase {n : ℕ} (h : 0 < n) : ‖phase n‖ = 1 := by
  change ‖((n:ℝ):ℂ)^freq‖ = _
  rw [norm_cpow_eq_rpow_re_of_pos (by positivity),freq_re,Real.rpow_zero]

private lemma phase_diverges (a : ℂ) : ¬ Tendsto phase atTop (𝓝 a) := by
  intro H
  have na : ‖a‖ = 1 := tendsto_nhds_unique H.norm (tendsto_const_nhds.congr' (by
    filter_upwards [eventually_gt_atTop 0] with n hn using (unitPhase hn).symm))
  have twice := H.comp (show Tendsto (fun n : ℕ ↦ 2*n) atTop atTop from
    tendsto_atTop.mpr (fun b ↦ eventually_atTop.mpr ⟨b,fun n h ↦ by omega⟩))
  have mult : Tendsto (fun n ↦ phase (2*n)) atTop (𝓝 (phase 2*a)) := by
    apply (tendsto_const_nhds.mul H).congr'; filter_upwards with n
    simp only [phase,Nat.cast_mul,Nat.cast_ofNat]
    exact (mul_cpow_ofReal_nonneg (by norm_num) (by positivity) _).symm
  have e : phase 2 = 1 := by
    have := tendsto_nhds_unique mult twice
    exact mul_right_cancel₀ (show a≠0 by intro h; simp [h] at na) (this.trans (one_mul a).symm)
  have log2 : (0:ℝ)<Real.log 2 := Real.log_pos (by norm_num)
  have below : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith [Real.add_one_lt_exp (show (1:ℝ)≠0 by norm_num)]
  change (2:ℂ)^freq=1 at e; rw [cpow_def_of_ne_zero (by norm_num)] at e
  obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp e
  have im := congrArg Complex.im hk
  simp [freq,Complex.log_re] at im
  have : (k:ℝ)=Real.log 2 := by nlinarith [Real.pi_pos]
  have : (0:ℤ)<k := by exact_mod_cast (this ▸ log2)
  have : k<(1:ℤ) := by exact_mod_cast (show (k:ℝ)<1 by linarith)
  omega

private def primitive (n : ℕ) : ℂ := (n:ℂ)^(freq+1)
private lemma primitive_eq (n : ℕ) (hn : n ≠ 0) : primitive n = phase n*n := by
  simp [primitive,phase,Complex.cpow_add _ _ (show (n:ℂ)≠0 by exact_mod_cast hn)]

private lemma increments : Tendsto (fun i : ℕ ↦
    primitive (i+2) - primitive (i+1) - (freq+1)*phase (i+1)) atTop (𝓝 0) := by
  let h (i : ℕ) := ((i:ℝ)+1)⁻¹
  have ht : Tendsto h atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨by simpa [h,one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)),
      by filter_upwards with i using (show 0<h i by dsimp [h]; positivity)⟩
  have der := hasDerivAt_ofReal_cpow_const (x:=(1:ℝ)) (by norm_num) freq1
  have sl := der.tendsto_slope_zero_right.comp ht
  let d (i : ℕ) : ℂ := ((i:ℂ)+1)*((1+(h i:ℂ))^(freq+1)-1) - (freq+1)
  have dz : Tendsto d atTop (𝓝 0) := by
    simpa [d,h,Function.comp_def,Complex.real_smul,inv_inv] using sl.sub_const (freq+1)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have dn : Tendsto (fun n ↦ ‖d n‖) atTop (𝓝 0) := by simpa using dz.norm
  apply dn.congr'; filter_upwards with i
  let n : ℕ := i+1
  have hn : 0 < (n:ℝ) := by dsimp [n]; positivity
  have mult := mul_cpow_ofReal_nonneg hn.le (show 0≤1+(n:ℝ)⁻¹ by positivity) (freq+1)
  have e : (n:ℝ)*(1+(n:ℝ)⁻¹)=n+1 := by field_simp
  rw [← Complex.ofReal_mul,e] at mult
  have eq : primitive (i+2) - primitive (i+1) - (freq+1)*phase (i+1) = phase n * d i := by
    change (((n+1:ℕ):ℂ)^(freq+1)) - primitive n - (freq+1)*phase n = _
    rw [Nat.cast_add,Nat.cast_one]
    have H : ((n:ℂ)+1)^(freq+1) = (n:ℂ)^(freq+1) * (1+(n:ℂ)⁻¹)^(freq+1) := by
      push_cast at mult; exact mult
    rw [H]; change primitive n * _ - _ - _ = _
    rw [primitive_eq n (by omega)]; dsimp [d,h,n]; push_cast; ring
  rw [eq,norm_mul,unitPhase (show 0<n by omega),one_mul]

private lemma means_diverge (l : ℂ) : ¬ Tendsto (fun n : ℕ ↦
    ((n:ℝ)⁻¹) • ∑ k ∈ range n, phase (k+1)) atTop (𝓝 l) := by
  intro H
  have E := increments.cesaro_smul
  let sum (n : ℕ) := ∑ k ∈ range n, phase (k+1)
  have tel (n : ℕ) : (∑ k ∈ range n, (primitive (k+2)-primitive (k+1))) =
      primitive (n+1)-primitive 1 := by induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,ih]; abel
  have combine := E.add (H.const_mul (freq+1))
  have A : Tendsto (fun n : ℕ ↦ ((n:ℂ)⁻¹) * (primitive (n+1)-1)) atTop (𝓝 ((freq+1)*l)) := by
    rw [zero_add] at combine; apply combine.congr'
    filter_upwards with n
    rw [Finset.sum_sub_distrib,tel,←mul_sum]
    have one : primitive 1=1 := by simp [primitive]
    simp only [one,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast]; ring
  have ni : Tendsto (fun n : ℕ ↦ (n:ℂ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have B := A.add ni
  have C : Tendsto (fun n : ℕ ↦ (1+(n:ℂ)⁻¹)*phase (n+1)) atTop (𝓝 ((freq+1)*l)) := by
    simpa only [add_zero] using B.congr' (by
      filter_upwards [eventually_gt_atTop 0] with n hn
      rw [primitive_eq _ (by omega)]; push_cast
      have hn' : (n:ℂ)≠0 := by exact_mod_cast hn.ne'
      field_simp; ring)
  apply phase_diverges ((freq+1)*l)
  apply (tendsto_add_atTop_iff_nat 1).mp
  have r := C.div (tendsto_const_nhds.add ni) (show (1:ℂ)+0≠0 by norm_num)
  simpa only [add_zero,div_one] using r.congr' (by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have u : (1:ℂ)+(n:ℂ)⁻¹ ≠ 0 := by
      have : ((1+(n:ℝ)⁻¹):ℝ) ≠ 0 := by positivity
      simpa only [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_inv,
        Complex.ofReal_natCast, Complex.ofReal_zero] using
        mt Complex.ofReal_injective.eq_iff.mp this
    exact mul_div_cancel_left₀ _ u)

/-- **Logarithms of the positive integers have no limiting probability measure modulo one.**
Weak convergence on the compact circle is expressed by testing continuous functions against
the candidate probability measure. In particular the limit is not Haar measure.

Source: posed as an exercise in Kiran S. Kedlaya, *The Sato–Tate distribution*, MIT 18.785,
Spring 2007, optional Exercise 2, p. 3, <https://kskedlaya.org/18.785/sato-tate.pdf#page=3>.
The first Fourier-character proof is derived here. The Haar case is taken as known. -/
public theorem logarithms_mod_one_have_no_limiting_measure :
    (¬∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → Tendsto (fun N : ℕ ↦
      ((range N).filter fun n ↦ a ≤ Int.fract (Real.log (n+1 : ℕ)) ∧
        Int.fract (Real.log (n+1 : ℕ)) < b).card / (N : ℝ)) atTop (𝓝 (b-a))) ∧
    ¬∃ μ : ProbabilityMeasure (AddCircle (1:ℝ)), ∀ f : C(AddCircle (1:ℝ), ℂ),
      Tendsto (fun n : ℕ ↦ (n⁻¹ : ℝ) • ∑ k ∈ range n,
        f (Real.log (k+1 : ℕ) : AddCircle (1:ℝ))) atTop (𝓝 (∫ x, f x ∂(μ : Measure _))) := by
  refine ⟨Real.log_nat_not_uniformly_distributed,?_⟩; rintro ⟨μ,h⟩
  have H := h (AddCircle.fourier 1); apply means_diverge _; apply H.congr'; filter_upwards with n
  congr 1; apply sum_congr rfl; intro k _
  have pos : (0:ℝ)<(k+1:ℕ) := by positivity
  rw [AddCircle.fourier_coe_apply,phase,Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (by omega))]
  rw [Complex.ofReal_log pos.le]; push_cast; simp [freq]; ring

end
end MetaMathlibExt
