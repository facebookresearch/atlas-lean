/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith

/-! # Iterating averages of dilations on the unit interval -/

@[expose] public section

open Set MeasureTheory Filter
open scoped unitInterval Topology

namespace unitInterval

/-- **Dilation averaging on the unit interval.** For a finite Borel measure $\mu$ on $[0,1]$,
the dilation average of a continuous real function $f$ is the continuous function
$T_\mu f(x)=\int_{[0,1]} f(ux)\,d\mu(u)$.

Source: defined here. -/
noncomputable def dilationAverage (μ : Measure I) [IsFiniteMeasure μ] (f : C(I, ℝ)) : C(I, ℝ) :=
  ⟨fun x => ∫ u, f (u * x) ∂μ, by
    simpa only [Measure.restrict_univ] using continuous_parametric_integral_of_continuous
      (μ := μ) (f := fun x u => f (u * x)) (f.continuous.comp (continuous_snd.mul continuous_fst))
      (isCompact_univ : IsCompact (univ : Set I))⟩

variable (μ : Measure I) [IsProbabilityMeasure μ]

private lemma int_of_cont {g : I → ℝ} (hg : Continuous g) : Integrable g μ :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma avg_bound (F : C(I, ℝ)) (c : ℝ) (x : I) (G : I → ℝ) (hi : Integrable G μ)
    (h : ∀ u, |F (u * x) - c| ≤ G u) : |dilationAverage μ F x - c| ≤ ∫ u, G u ∂μ := by
  have hiF : Integrable (fun u : I => F (u * x)) μ := int_of_cont μ (by fun_prop)
  change |(∫ u, F (u * x) ∂μ) - c| ≤ _
  rw [← show (∫ _ : I, c ∂μ) = c by simp, ← integral_sub hiF (integrable_const _)]
  exact (abs_integral_le_integral_abs).trans (integral_mono (hiF.sub (integrable_const c)).abs hi h)

private lemma at_zero (f : C(I, ℝ)) (n : ℕ) : (dilationAverage μ)^[n] f 0 = f 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply']; simpa [dilationAverage] using ih

private lemma affine_power (a A B : ℝ) (ha : 0 < a) (f : C(I, ℝ))
    (hf : ∀ x : I, f x = A + B * (x : ℝ)^a) (n : ℕ) (x : I) :
    (dilationAverage μ)^[n] f x = A + B * (∫ u : I, (u : ℝ)^a ∂μ)^n * (x : ℝ)^a := by
  induction n generalizing x with
  | zero => simpa using hf x
  | succ n ih =>
    rw [Function.iterate_succ_apply']; change (∫ u : I, _ ∂μ) = _
    have hpow (u : I) : ((u * x : I) : ℝ)^a = (u : ℝ)^a * (x : ℝ)^a :=
      Real.mul_rpow u.2.1 x.2.1
    simp_rw [ih, hpow]
    have hi : Integrable (fun u : I => (u : ℝ)^a) μ := int_of_cont μ
      ((Real.continuous_rpow_const ha.le).comp continuous_subtype_val)
    rw [integral_add (integrable_const _) (by apply Integrable.const_mul; exact hi.mul_const _),
      integral_const_mul, integral_mul_const, integral_const]; simp; ring

private lemma lin_bound (f : C(I, ℝ)) (e K : ℝ) (h : ∀ x : I, |f x - f 0| ≤ e + K*x)
    (n : ℕ) (x : I) : |(dilationAverage μ)^[n] f x - f 0| ≤ e + K*(∫ u : I, (u : ℝ) ∂μ)^n*x := by
  induction n generalizing x with
  | zero => simpa using h x
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine (avg_bound μ _ _ x (fun u => e + (K*(∫ v : I, (v : ℝ) ∂μ)^n*x) * (u : ℝ))
      (int_of_cont μ (by fun_prop)) (fun u => ?_)).trans_eq ?_
    · convert ih (u*x) using 1; change _ = e + K * _ ^ n * ((u : ℝ) * x); ring
    · rw [integral_add (integrable_const _) (int_of_cont μ (by fun_prop)), integral_const_mul]
      simp; ring

/-- **Strong convergence of iterated dilation averages.** Let $\mu$ be a Borel probability measure
on $[0,1]$ and put $T f(x)=\int f(ux)\,d\mu(u)$. The iterates $T^n f$ converge uniformly to the
constant $f(0)$ for every continuous real $f$ if and only if $\int u\,d\mu(u)<1$.

Source: proved here. -/
theorem tendsto_iterate_dilationAverage_iff :
    (∀ f : C(I, ℝ), Tendsto (fun n : ℕ => (dilationAverage μ)^[n] f) atTop
      (𝓝 (ContinuousMap.const I (f 0)))) ↔ (∫ u : I, (u : ℝ) ∂μ) < 1 := by
  let m := ∫ u : I, (u : ℝ) ∂μ
  have hm : 0 ≤ m := integral_nonneg fun u => u.2.1
  constructor
  · intro h
    let f : C(I, ℝ) := ⟨fun u => (u : ℝ), continuous_subtype_val⟩
    have ht := ((continuous_eval_const (F := C(I, ℝ)) (1 : I)).tendsto _).comp (h f)
    have he (n : ℕ) : (dilationAverage μ)^[n] f 1 = m^n := by
      simpa [m] using affine_power μ 1 0 1 zero_lt_one f (by intro u; simp [f]) n 1
    apply lt_of_abs_lt
    apply tendsto_pow_atTop_nhds_zero_iff.mp
    change Tendsto (fun n : ℕ => (dilationAverage μ)^[n] f 1) atTop (𝓝 (0 : ℝ)) at ht
    simpa only [he] using ht
  · intro h f
    apply Metric.tendsto_atTop.mpr; intro ε hε
    obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp (f.continuous.continuousAt (x := 0))
      (ε/2) (by positivity)
    let K := 2*‖f‖/δ
    have hK : 0 ≤ K := by dsimp [K]; positivity
    have hb (x : I) : |f x - f 0| ≤ ε/2 + K*x := by
      by_cases hx : (x : ℝ) < δ
      · have hx' : dist x 0 < δ := by
          simpa [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg x.2.1] using hx
        have hf' := hd hx'; rw [Real.dist_eq] at hf'; linarith [mul_nonneg hK x.2.1]
      · have hg : 2*‖f‖ ≤ K*x := by
          calc
            _ = K * δ := by dsimp [K]; field_simp
            _ ≤ _ := mul_le_mul_of_nonneg_left (le_of_not_gt hx) hK
        have hh := norm_sub_le (f x) (f 0)
        rw [Real.norm_eq_abs] at hh; linarith [f.norm_coe_le_norm x, f.norm_coe_le_norm 0]
    have ht : Tendsto (fun n : ℕ => K*m^n) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hm h).const_mul K
    obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually_lt_const (show (0 : ℝ)<ε/2 by positivity))
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm]; apply lt_of_le_of_lt _ (show ε/2 + K*m^n < ε by linarith [hN n hn])
    apply (ContinuousMap.norm_le _ (by positivity)).mpr; intro x
    change |(dilationAverage μ)^[n] f x - f 0| ≤ _
    exact (lin_bound μ f (ε/2) K hb n x).trans (add_le_add le_rfl
      (mul_le_of_le_one_right (mul_nonneg hK (pow_nonneg hm n)) x.2.2))

private lemma small_moment_limit :
    Tendsto (fun k : ℕ => ∫ u : I, (u : ℝ) ^ (1 / ((k : ℝ) + 1)) ∂μ) atTop
      (𝓝 (μ.real ({0}ᶜ : Set I))) := by
  let a (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have ha (k : ℕ) : 0 < a k := by dsimp [a]; positivity
  let G := ({0}ᶜ : Set I).indicator (fun _ => (1 : ℝ))
  have hl (u : I) : Tendsto (fun k => (u : ℝ) ^ a k) atTop (𝓝 (G u)) := by
    by_cases hu : u = 0
    · subst u; simp [G, Real.zero_rpow (ha _).ne']
    · have hz : (u : ℝ) ≠ 0 := fun he => hu (Subtype.ext he)
      have ht := (Real.continuousAt_const_rpow (b := 0) hz).tendsto.comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa [G, hu, Function.comp_def, a] using ht
  have h := tendsto_integral_of_dominated_convergence (μ := μ) (fun _ => (1 : ℝ))
    (fun k => ((Real.continuous_rpow_const (ha k).le).comp continuous_subtype_val)
      |>.aestronglyMeasurable)
    (integrable_const 1) (fun k => Eventually.of_forall fun u : I => by
      change ‖(u : ℝ)^a k‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg u.2.1 _)]
      exact Real.rpow_le_one u.2.1 u.2.2 (ha k).le) (Eventually.of_forall hl)
  simpa [G, a, integral_indicator (measurableSet_singleton (0 : I)).compl] using h

/-- **Sharp uniform error for iterated dilation averages.** For a Borel probability measure
$\mu$ on $[0,1]$, put $Tf(x)=\int f(ux)\,d\mu(u)$ and $m=\mu((0,1])$. For every nonnegative
integer $n$ and real $B$, the inequality $|T^n f(x)-f(0)|\le B$ holds for all continuous real
$f$ of supremum norm at most one and all $x\in[0,1]$ if and only if $2m^n\le B$.

Source: proved here. -/
theorem iterate_dilationAverage_bound_iff (n : ℕ) (B : ℝ) :
    (∀ f : C(I, ℝ), ‖f‖ ≤ 1 → ∀ x : I, |(dilationAverage μ)^[n] f x - f 0| ≤ B) ↔
      2 * (μ.real ({0}ᶜ : Set I)) ^ n ≤ B := by
  let m := μ.real ({0}ᶜ : Set I)
  constructor
  · intro h
    apply le_of_tendsto' (((small_moment_limit μ).pow n).const_mul 2); intro k
    let a : ℝ := 1 / ((k : ℝ) + 1)
    have ha : 0 < a := by dsimp [a]; positivity
    let f : C(I, ℝ) := ⟨fun x => -1 + 2 * (x : ℝ)^a, continuous_const.add
      (continuous_const.mul ((Real.continuous_rpow_const ha.le).comp continuous_subtype_val))⟩
    have hf : ‖f‖ ≤ 1 := by
      apply (f.norm_le zero_le_one).mpr; intro x
      change |-1 + 2 * (x : ℝ)^a| ≤ 1
      exact abs_le.mpr ⟨by linarith [Real.rpow_nonneg x.2.1 a],
        by linarith [Real.rpow_le_one x.2.1 x.2.2 ha.le]⟩
    have hh := h f hf 1
    rw [affine_power μ a (-1) 2 ha f (fun _ => rfl) n 1] at hh
    have hf₀ : f 0 = -1 := by simp [f, Real.zero_rpow ha.ne']
    rw [show ((1 : I) : ℝ) = 1 from rfl, Real.one_rpow, mul_one, hf₀] at hh
    change 2 * (∫ u : I, (u : ℝ)^a ∂μ)^n ≤ B
    linarith [le_abs_self (-1 + 2 * (∫ u : I, (u : ℝ)^a ∂μ)^n - -1)]
  · intro h f hf x
    apply le_trans _ h
    clear h
    induction n generalizing x with
    | zero =>
      change |f x - f 0| ≤ 2 * m^0
      rw [pow_zero, mul_one]
      have hx : |f x| ≤ 1 := (f.norm_coe_le_norm x).trans hf
      have hz : |f 0| ≤ 1 := (f.norm_coe_le_norm 0).trans hf
      exact (abs_sub _ _).trans (by linarith)
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      let G := ({0}ᶜ : Set I).indicator (fun _ => 2*m^n)
      have hi := (integrable_const (μ := μ) (2*m^n)).indicator
        (measurableSet_singleton (0 : I)).compl
      refine (avg_bound μ _ _ x G hi ?_).trans_eq ?_
      · intro u; by_cases hu : u = 0
        · simp [hu, at_zero, G]
        · simpa [G, hu, m] using ih (u*x)
      · dsimp only [G]; rw [integral_indicator (measurableSet_singleton (0 : I)).compl,
          setIntegral_const]
        change m * (2 * m^n) = 2 * m^(n+1); ring

end unitInterval
