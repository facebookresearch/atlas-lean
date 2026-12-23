/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Process.JumpFlow.Basic
public import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The Markov semigroup of a jump flow

The expected values `expect h t z` of a bounded measurable function `h` along a jump flow form a
Markov semigroup, whose generator is the derivative along the flow plus the jump operator
`rate * (h ∘ jump - h)`.

## Main results

* `ProbabilityTheory.JumpFlow.eq_of_renewal`: bounded solutions of the renewal equation are unique.
* `ProbabilityTheory.JumpFlow.instIsMarkovKernelTransition`: the transition kernel is Markov;
  `ProbabilityTheory.JumpFlow.kernelAt` is the resulting Markov kernel at a fixed time.
* `ProbabilityTheory.JumpFlow.expect_add`: the Chapman–Kolmogorov equation.
* `ProbabilityTheory.JumpFlow.expect_eq_add_integral`: the Dynkin formula.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory.JumpFlow

variable {E : Type*} [MeasurableSpace E] (F : JumpFlow E)

/-! ### Uniqueness for the renewal equation -/

private lemma one_sub_exp_hazard_le_of_le (z : E) {t T : ℝ} (ht : 0 ≤ t) (hT : t ≤ T) :
    1 - Real.exp (-F.hazard z t) ≤ 1 - Real.exp (-(F.bound * T)) := by
  have h : F.hazard z t ≤ F.bound * T :=
    (F.hazard_le z ht).trans (mul_le_mul_of_nonneg_left hT (F.bound_nonneg z))
  linarith [Real.exp_le_exp.2 (neg_le_neg h)]

/-- A bounded function dominated by its average over the first jump vanishes. -/
private lemma eq_zero_of_abs_le_integral {d : ℝ → E → ℝ} {T M : ℝ}
    (hM : ∀ t ∈ Icc 0 T, ∀ z, |d t z| ≤ M)
    (hd : ∀ t ∈ Icc 0 T, ∀ z, |d t z| ≤
      ∫ s in Ioc 0 t, F.density z s * |d (t - s) (F.jump (F.flow s z))|) :
    ∀ t ∈ Icc 0 T, ∀ z, d t z = 0 := by
  intro t ht z
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM t ht z)
  obtain ⟨q, hq⟩ : ∃ q, q = 1 - Real.exp (-(F.bound * T)) := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by
    rw [hq]
    simpa using mul_nonneg (F.bound_nonneg z) (ht.1.trans ht.2)
  have hq1 : q < 1 := by
    rw [hq]
    linarith [Real.exp_pos (-(F.bound * T))]
  have key : ∀ n : ℕ, ∀ t ∈ Icc 0 T, ∀ z, |d t z| ≤ q ^ n * M := by
    intro n
    induction n with
    | zero => simpa using hM
    | succ n ih =>
      intro t ht z
      calc |d t z| ≤ ∫ s in Ioc 0 t, F.density z s * |d (t - s) (F.jump (F.flow s z))| := hd t ht z
        _ ≤ ∫ s in Ioc 0 t, F.density z s * (q ^ n * M) := by
            refine integral_mono_of_nonneg
              (ae_of_all _ fun s => mul_nonneg (F.density_nonneg _ _) (abs_nonneg _))
              ((F.integrableOn_density z (by simp)).mul_const _) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
            exact mul_le_mul_of_nonneg_left
              (ih _ ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩ _) (F.density_nonneg _ _)
        _ = (1 - Real.exp (-F.hazard z t)) * (q ^ n * M) := by
            rw [integral_mul_const, F.integral_density]
        _ ≤ q * (q ^ n * M) := by
            rw [hq]
            exact mul_le_mul_of_nonneg_right (F.one_sub_exp_hazard_le_of_le z ht.1 ht.2)
              (by rw [← hq]; positivity)
        _ = q ^ (n + 1) * M := by ring
  have hlim : Tendsto (fun n : ℕ => q ^ n * M) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const M
  exact abs_nonpos_iff.1 (ge_of_tendsto' hlim fun n => key n t ht z)

private lemma integrableOn_density_mul {u : ℝ → E → ℝ} {t M : ℝ}
    (hu : Measurable (Function.uncurry u)) (hM : ∀ s ∈ Icc 0 t, ∀ z, |u s z| ≤ M) (z : E) :
    IntegrableOn (fun s => F.density z s * u (t - s) (F.jump (F.flow s z))) (Ioc 0 t) := by
  have hm : Measurable fun s => u (t - s) (F.jump (F.flow s z)) :=
    hu.comp (f := fun s => (t - s, F.jump (F.flow s z))) (by fun_prop)
  refine Integrable.mul_bdd (c := M) (F.integrableOn_density z (by simp))
    hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact hM _ ⟨by linarith [hs.2], by linarith [hs.1]⟩ _

/-- **Uniqueness for the renewal equation.** Two measurable functions of the time and the state that
are bounded on the times in `[0, T]`, and satisfy there the renewal equation of a jump flow with the
same inhomogeneous term, agree on these times. -/
theorem eq_of_renewal {g u v : ℝ → E → ℝ} {T M : ℝ} (hu : Measurable (Function.uncurry u))
    (hv : Measurable (Function.uncurry v)) (huM : ∀ t ∈ Icc 0 T, ∀ z, |u t z| ≤ M)
    (hvM : ∀ t ∈ Icc 0 T, ∀ z, |v t z| ≤ M)
    (hu' : ∀ t ∈ Icc 0 T, ∀ z, u t z = g t z +
      ∫ s in Ioc 0 t, F.density z s * u (t - s) (F.jump (F.flow s z)))
    (hv' : ∀ t ∈ Icc 0 T, ∀ z, v t z = g t z +
      ∫ s in Ioc 0 t, F.density z s * v (t - s) (F.jump (F.flow s z))) :
    ∀ t ∈ Icc 0 T, ∀ z, u t z = v t z := by
  have h := F.eq_zero_of_abs_le_integral (d := fun t z => u t z - v t z) (T := T) (M := M + M)
    (fun t ht z => (abs_sub _ _).trans (add_le_add (huM t ht z) (hvM t ht z)))
    (fun t ht z => by
      have h1 := F.integrableOn_density_mul hu (fun s hs => huM s ⟨hs.1, hs.2.trans ht.2⟩) z
      have h2 := F.integrableOn_density_mul hv (fun s hs => hvM s ⟨hs.1, hs.2.trans ht.2⟩) z
      rw [hu' t ht z, hv' t ht z, add_sub_add_left_eq_sub, ← integral_sub h1 h2]
      refine (abs_integral_le_integral_abs).trans_eq (integral_congr_ae (ae_of_all _ fun s => ?_))
      simp only
      rw [← mul_sub, abs_mul, abs_of_nonneg (F.density_nonneg _ _)])
  exact fun t ht z => sub_eq_zero.1 (h t ht z)

/-! ### The semigroup -/

instance instIsMarkovKernelTransition : IsMarkovKernel F.transition := by
  have h1 : ∀ s y, F.expect (fun _ => 1) s y = Real.exp (-F.hazard y s) +
      ∫ x in Ioc 0 s, F.density y x * F.expect (fun _ => 1) (s - x) (F.jump (F.flow x y)) :=
    fun s y => by
      simpa using F.expect_eq (h := fun _ => 1) measurable_const (M := 1) (fun _ => by simp) s y
  refine ⟨fun p => ⟨?_⟩⟩
  have h2 : F.expect (fun _ => 1) p.1 p.2 = 1 := by
    rcases le_total 0 p.1 with ht | ht
    · exact F.eq_of_renewal (T := p.1) (M := 1) (g := fun t z => Real.exp (-F.hazard z t))
        (u := F.expect fun _ => 1) (v := fun _ _ => 1)
        (F.measurable_expect measurable_const measurable_fst measurable_snd) measurable_const
        (fun s _ y => F.abs_expect_le (M := 1) (fun _ => by simp) s y) (fun _ _ _ => by simp)
        (fun s _ y => h1 s y) (fun s _ y => by simp [F.integral_density]) p.1 ⟨ht, le_rfl⟩ p.2
    · rw [h1, Ioc_eq_empty_of_le ht, F.hazard_of_nonpos _ ht]
      simp
  rw [expect, integral_const, smul_eq_mul, mul_one, measureReal_def] at h2
  rw [← ENNReal.ofReal_toReal (measure_ne_top (F.transition p) univ), h2, ENNReal.ofReal_one]

/-- **Transition kernel at a fixed time.** The law at time `t` of the jump flow started at `z`, as a
Markov kernel in `z`. -/
noncomputable def kernelAt (t : ℝ) : Kernel E E :=
  F.transition.comap (fun z => (t, z)) (by fun_prop)

instance instIsMarkovKernelKernelAt (t : ℝ) : IsMarkovKernel (F.kernelAt t) := by
  unfold kernelAt
  infer_instance

lemma expect_zero {h : E → ℝ} (hh : Measurable h) {M : ℝ} (hM : ∀ z, |h z| ≤ M) (z : E) :
    F.expect h 0 z = h z := by
  rw [F.expect_eq hh hM]
  simp [F.flow_zero]

private lemma density_add (z : E) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    F.density z (s + t) = Real.exp (-F.hazard z s) * F.density (F.flow s z) t := by
  rw [density, density, F.hazard_add z hs ht, add_comm s t, F.flow_add t s ht hs, neg_add,
    Real.exp_add]
  ring

/-- **Chapman–Kolmogorov equation.** The expected value at time `s + t` of a bounded measurable
function `h` is the expected value at time `s` of its expected value at time `t`. -/
theorem expect_add {h : E → ℝ} (hh : Measurable h) {M : ℝ} (hM : ∀ z, |h z| ≤ M) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (z : E) :
    F.expect h (s + t) z = F.expect (F.expect h t) s z := by
  have hm : Measurable (F.expect h t) := F.measurable_expect hh measurable_const measurable_id
  refine F.eq_of_renewal (T := s) (M := M)
    (g := fun s z => Real.exp (-F.hazard z s) * F.expect h t (F.flow s z))
    (u := fun s z => F.expect h (s + t) z) (v := F.expect (F.expect h t))
    (F.measurable_expect hh (by fun_prop) measurable_snd)
    (F.measurable_expect hm measurable_fst measurable_snd)
    (fun s _ y => F.abs_expect_le hM _ y)
    (fun s _ y => F.abs_expect_le (F.abs_expect_le hM t) s y) ?_
    (fun s _ y => F.expect_eq hm (F.abs_expect_le hM t) s y) s ⟨hs, le_rfl⟩ z
  intro r hr y
  have hr0 : 0 ≤ r := hr.1
  have hint : ∀ a b : ℝ, IntervalIntegrable
      (fun x => F.density y x * F.expect h (r + t - x) (F.jump (F.flow x y))) volume a b := by
    intro a b
    rw [intervalIntegrable_iff]
    have hm' : Measurable fun x => F.expect h (r + t - x) (F.jump (F.flow x y)) :=
      F.measurable_expect hh (by fun_prop) (by fun_prop)
    exact Integrable.mul_bdd (c := M) (F.integrableOn_density y (by simp [uIoc]))
      hm'.aestronglyMeasurable (ae_of_all _ fun x => F.abs_expect_le hM _ _)
  -- the first jump after time `r` is the first jump of the orbit restarted at time `r`
  have h1 : ∫ x in r..(r + t), F.density y x * F.expect h (r + t - x) (F.jump (F.flow x y)) =
      Real.exp (-F.hazard y r) * ∫ x in Ioc 0 t, F.density (F.flow r y) x *
        F.expect h (t - x) (F.jump (F.flow x (F.flow r y))) := by
    have h2 := intervalIntegral.integral_comp_add_left (a := 0) (b := t)
      (fun x => F.density y x * F.expect h (r + t - x) (F.jump (F.flow x y))) r
    rw [add_zero] at h2
    rw [← h2, intervalIntegral.integral_of_le ht, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    have hx0 : 0 ≤ x := hx.1.le
    rw [F.density_add y hr0 hx0, add_comm r x, F.flow_add x r hx0 hr0 y,
      show r + t - (x + r) = t - x by ring]
    ring
  rw [F.expect_eq hh hM, ← intervalIntegral.integral_of_le (add_nonneg hr0 ht),
    ← intervalIntegral.integral_add_adjacent_intervals (hint 0 r) (hint r (r + t)), h1,
    F.expect_eq hh hM t (F.flow r y), intervalIntegral.integral_of_le hr0, F.hazard_add y hr0 ht,
    neg_add, Real.exp_add, add_comm r t, F.flow_add t r ht hr0 y]
  simp_rw [show ∀ x : ℝ, t + r - x = r - x + t from fun x => by ring]
  ring

-- For short times, the expected value is close to the value along the flow.
theorem abs_expect_sub_le {h : E → ℝ} (hh : Measurable h) {M : ℝ} (hM : ∀ z, |h z| ≤ M) {t : ℝ}
    (ht : 0 ≤ t) (z : E) : |F.expect h t z - h (F.flow t z)| ≤ 2 * M * (F.bound * t) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM z)
  have h0 : 0 ≤ 1 - Real.exp (-F.hazard z t) := by simpa using F.hazard_nonneg z t
  have h1 : |∫ s in Ioc 0 t, F.density z s * F.expect h (t - s) (F.jump (F.flow s z))| ≤
      (1 - Real.exp (-F.hazard z t)) * M := by
    rw [← F.integral_density, ← integral_mul_const]
    refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
      (ae_of_all _ fun s => abs_nonneg _)
      ((F.integrableOn_density z (by simp)).mul_const _) (ae_of_all _ fun s => ?_))
    simp only
    rw [abs_mul, abs_of_nonneg (F.density_nonneg _ _)]
    exact mul_le_mul_of_nonneg_left (F.abs_expect_le hM _ _) (F.density_nonneg _ _)
  have h2 : |(Real.exp (-F.hazard z t) - 1) * h (F.flow t z)| ≤
      (1 - Real.exp (-F.hazard z t)) * M := by
    rw [abs_mul, abs_sub_comm, abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_left (hM _) h0
  have h3 : F.expect h t z - h (F.flow t z) = (Real.exp (-F.hazard z t) - 1) * h (F.flow t z) +
      ∫ s in Ioc 0 t, F.density z s * F.expect h (t - s) (F.jump (F.flow s z)) := by
    rw [F.expect_eq hh hM]
    ring
  rw [h3]
  refine (abs_add_le _ _).trans ((add_le_add h2 h1).trans ?_)
  have h4 : 1 - Real.exp (-F.hazard z t) ≤ F.bound * t := by
    linarith [Real.add_one_le_exp (-F.hazard z t), F.hazard_le z ht]
  linarith [mul_le_mul_of_nonneg_right h4 hM0]

/-! ### The Dynkin formula -/

/-- Exchange of the integrations over the triangle `s + y ≤ t`. -/
private lemma integral_triangle {G : ℝ → ℝ → ℝ} (hG : Measurable (Function.uncurry G)) {M : ℝ}
    (hM : ∀ y s, |G y s| ≤ M) (t : ℝ) :
    ∫ y in Ioc 0 t, ∫ s in Ioc 0 y, G (y - s) s = ∫ s in Ioc 0 t, ∫ y in Ioc 0 (t - s), G y s := by
  have hset : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
    measurableSet_le measurable_snd measurable_fst
  have hG' : Measurable fun p : ℝ × ℝ => G (p.1 - p.2) p.2 :=
    hG.comp (f := fun p : ℝ × ℝ => (p.1 - p.2, p.2)) (by fun_prop)
  have hint : Integrable (Function.uncurry fun y s => {p : ℝ × ℝ | p.2 ≤ p.1}.indicator
      (fun p => G (p.1 - p.2) p.2) (y, s))
      ((volume.restrict (Ioc 0 t)).prod (volume.restrict (Ioc 0 t))) := by
    refine Integrable.of_bound (hG'.indicator hset).aestronglyMeasurable M
      (ae_of_all _ fun p => ?_)
    simp only [Function.uncurry, indicator]
    split_ifs
    · exact hM _ _
    · simpa using (abs_nonneg _).trans (hM 0 0)
  have h1 : ∀ y ∈ Ioc 0 t, ∫ s in Ioc 0 y, G (y - s) s = ∫ s in Ioc 0 t,
      {p : ℝ × ℝ | p.2 ≤ p.1}.indicator (fun p => G (p.1 - p.2) p.2) (y, s) := by
    intro y hy
    rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    by_cases h0 : 0 < s
    · by_cases h1 : s ≤ y
      · simp [indicator, h0, h1, h1.trans hy.2]
      · simp [indicator, h1]
    · simp [indicator, h0]
  have h2 : ∀ s ∈ Ioc 0 t, ∫ y in Ioc 0 t,
      {p : ℝ × ℝ | p.2 ≤ p.1}.indicator (fun p => G (p.1 - p.2) p.2) (y, s) =
      ∫ y in Ioc 0 (t - s), G y s := by
    intro s hs
    have h3 := intervalIntegral.integral_comp_sub_right (a := s) (b := t) (fun y => G y s) s
    rw [sub_self, intervalIntegral.integral_of_le hs.2,
      intervalIntegral.integral_of_le (sub_nonneg.2 hs.2)] at h3
    have h4 : ∫ y in Ioc s t, G (y - s) s = ∫ y in Icc s t, G (y - s) s :=
      integral_Icc_eq_integral_Ioc.symm
    rw [← h3, h4, ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    by_cases h0 : s ≤ y
    · by_cases h1 : y ≤ t
      · simp [indicator, h0, h1, hs.1.trans_le h0]
      · simp [indicator, h1]
    · simp [indicator, h0]
  rw [setIntegral_congr_fun measurableSet_Ioc h1, integral_integral_swap hint]
  exact setIntegral_congr_fun measurableSet_Ioc h2

/-- **Dynkin formula.** Let `φ` be a bounded measurable function that is continuous along each
forward orbit and has there the derivative `D` at positive times, with `D` bounded and measurable.
For `t ≥ 0`, the expected value of `φ` at time `t` is its initial value plus the integral over
`(0, t]` of the expected value of `D + rate * (φ ∘ jump - φ)`. -/
theorem expect_eq_add_integral {φ D : E → ℝ} (hφ : Measurable φ) (hD : Measurable D) {M : ℝ}
    (hφM : ∀ z, |φ z| ≤ M) (hDM : ∀ z, |D z| ≤ M)
    (hcont : ∀ z, ContinuousOn (fun s => φ (F.flow s z)) (Ici 0))
    (hderiv : ∀ z, ∀ t, 0 < t → HasDerivAt (fun s => φ (F.flow s z)) (D (F.flow t z)) t)
    {t : ℝ} (ht : 0 ≤ t) (z : E) :
    F.expect φ t z = φ z +
      ∫ s in Ioc 0 t, F.expect (fun y => D y + F.rate y * (φ (F.jump y) - φ y)) s z := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hφM z)
  have hC : 0 ≤ F.bound := F.bound_nonneg z
  obtain ⟨ψ, hψdef⟩ : ∃ ψ : E → ℝ, ψ = fun y => D y + F.rate y * (φ (F.jump y) - φ y) := ⟨_, rfl⟩
  obtain ⟨M', hM'⟩ : ∃ M', M' = M + F.bound * (M + M) := ⟨_, rfl⟩
  have hM'0 : 0 ≤ M' := by rw [hM']; positivity
  have hψ : Measurable ψ := by
    have := hφ.comp F.measurable_jump
    have := F.measurable_rate
    rw [hψdef]
    fun_prop
  have hψM : ∀ y, |ψ y| ≤ M' := fun y => by
    rw [hψdef, hM']
    refine (abs_add_le _ _).trans (add_le_add (hDM y) ?_)
    rw [abs_mul, abs_of_nonneg (F.rate_nonneg y)]
    exact mul_le_mul (F.rate_le y) ((abs_sub _ _).trans (add_le_add (hφM _) (hφM _)))
      (abs_nonneg _) hC
  rw [← hψdef, ← intervalIntegral.integral_of_le ht]
  have hbdd : ∀ (f : ℝ → ℝ) (K r : ℝ), Measurable f → (∀ s, |f s| ≤ K) →
      IntegrableOn f (Ioc 0 r) := fun f K r hf hK =>
    Measure.integrableOn_of_bounded (M := K) (by simp) hf.aestronglyMeasurable (ae_of_all _ hK)
  -- the primitive of the expected value of `ψ`
  have hprim : Measurable fun p : ℝ × E => ∫ s in (0 : ℝ)..p.1, F.expect ψ s p.2 :=
    intervalIntegral.measurable_primitive (F.measurable_expect hψ measurable_fst measurable_snd)
  have hprimM : ∀ s, 0 ≤ s → ∀ y, |∫ x in (0 : ℝ)..s, F.expect ψ x y| ≤ s * M' := fun s hs y => by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := s) (C := M')
      (f := fun x => F.expect ψ x y) fun x _ => F.abs_expect_le hψM x y
    rwa [Real.norm_eq_abs, sub_zero, abs_of_nonneg hs, mul_comm] at h1
  refine F.eq_of_renewal (T := t) (M := M + t * M')
    (g := fun t z => Real.exp (-F.hazard z t) * φ (F.flow t z)) (u := F.expect φ)
    (v := fun t z => φ z + ∫ s in (0 : ℝ)..t, F.expect ψ s z)
    (F.measurable_expect hφ measurable_fst measurable_snd) ((hφ.comp measurable_snd).add hprim)
    (fun s hs y => (F.abs_expect_le hφM s y).trans
      (le_add_of_nonneg_right (mul_nonneg (hs.1.trans hs.2) hM'0)))
    (fun s hs y => (abs_add_le _ _).trans (add_le_add (hφM y)
      ((hprimM s hs.1 y).trans (mul_le_mul_of_nonneg_right hs.2 hM'0))))
    (fun s _ y => F.expect_eq hφ hφM s y) ?_ t ⟨ht, le_rfl⟩ z
  intro r hr y
  have hr0 : 0 ≤ r := hr.1
  have hd1 : Measurable fun s => φ (F.jump (F.flow s y)) := hφ.comp (by fun_prop)
  have hd2 : Measurable fun s => ψ (F.flow s y) := hψ.comp (by fun_prop)
  have hd3 : Measurable fun s => D (F.flow s y) := hD.comp (by fun_prop)
  have hd4 : Measurable fun s => φ (F.flow s y) := hφ.comp (by fun_prop)
  have hexp : ∀ s, |Real.exp (-F.hazard y s)| ≤ 1 := fun s => by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    simpa using F.hazard_nonneg y s
  have i1 : IntegrableOn (fun s => F.density y s * φ (F.jump (F.flow s y))) (Ioc 0 r) :=
    hbdd _ (F.bound * M) r (by fun_prop) fun s => by
      rw [abs_mul, abs_of_nonneg (F.density_nonneg _ _)]
      exact mul_le_mul (F.density_le _ _) (hφM _) (abs_nonneg _) hC
  have i2 : IntegrableOn (fun s => F.density y s * ∫ x in (0 : ℝ)..(r - s),
      F.expect ψ x (F.jump (F.flow s y))) (Ioc 0 r) := by
    have hm : Measurable fun s => ∫ x in (0 : ℝ)..(r - s), F.expect ψ x (F.jump (F.flow s y)) :=
      hprim.comp (f := fun s => (r - s, F.jump (F.flow s y))) (by fun_prop)
    refine Integrable.mul_bdd (c := r * M') (F.integrableOn_density y (by simp))
      hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact (hprimM _ (by linarith [hs.2]) _).trans
      (mul_le_mul_of_nonneg_right (by linarith [hs.1]) hM'0)
  have i3 : IntegrableOn (fun s => F.expect ψ s y) (Ioc 0 r) :=
    hbdd _ M' r (by fun_prop) fun s => F.abs_expect_le hψM _ _
  have i4 : IntegrableOn (fun s => Real.exp (-F.hazard y s) * ψ (F.flow s y)) (Ioc 0 r) :=
    hbdd _ (1 * M') r (by fun_prop) fun s => by
      rw [abs_mul]
      exact mul_le_mul (hexp s) (hψM _) (abs_nonneg _) zero_le_one
  -- averaging the primitive over the first jump gives the primitive of the average
  have e1 : ∫ s in Ioc 0 r, F.density y s * ∫ x in (0 : ℝ)..(r - s),
      F.expect ψ x (F.jump (F.flow s y)) =
      ∫ x in Ioc 0 r, (F.expect ψ x y - Real.exp (-F.hazard y x) * ψ (F.flow x y)) := by
    have h1 := integral_triangle (G := fun x s => F.density y s *
      F.expect ψ x (F.jump (F.flow s y))) (M := F.bound * M') (by
        change Measurable fun p : ℝ × ℝ => F.density y p.2 * F.expect ψ p.1 (F.jump (F.flow p.2 y))
        have := F.measurable_expect hψ (measurable_fst (α := ℝ) (β := ℝ))
          (g := fun p : ℝ × ℝ => F.jump (F.flow p.2 y)) (by fun_prop)
        fun_prop) (fun x s => by
        rw [abs_mul, abs_of_nonneg (F.density_nonneg _ _)]
        exact mul_le_mul (F.density_le _ _) (F.abs_expect_le hψM _ _) (abs_nonneg _) hC) r
    simp_rw [integral_const_mul] at h1
    refine (setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_).trans (h1.symm.trans ?_)
    · rw [intervalIntegral.integral_of_le (sub_nonneg.2 hs.2)]
    · refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only
      rw [F.expect_eq hψ hψM x y]
      ring
  -- the fundamental theorem of calculus along the orbit, weighted by the survival probability
  have e2 : ∫ x in Ioc 0 r, Real.exp (-F.hazard y x) * (D (F.flow x y) -
      F.rate (F.flow x y) * φ (F.flow x y)) = Real.exp (-F.hazard y r) * φ (F.flow r y) - φ y := by
    rw [← intervalIntegral.integral_of_le hr0,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr0
        (f := fun s => Real.exp (-F.hazard y s) * φ (F.flow s y))
        (((F.continuous_hazard y).neg.rexp).continuousOn.mul ((hcont y).mono Icc_subset_Ici_self))
        (fun s hs => ?_) ?_]
    · simp [F.flow_zero]
    · rw [intervalIntegrable_iff, uIoc_of_le hr0]
      refine hbdd _ (1 * (M + F.bound * M)) r (by fun_prop) fun s => ?_
      rw [abs_mul]
      refine mul_le_mul (hexp s) ((abs_sub _ _).trans (add_le_add (hDM _) ?_)) (abs_nonneg _)
        zero_le_one
      rw [abs_mul, abs_of_nonneg (F.rate_nonneg _)]
      exact mul_le_mul (F.rate_le _) (hφM _) (abs_nonneg _) hC
    · refine (((F.hasDerivAt_hazard y hs.1).neg.exp).mul (hderiv y s hs.1)).congr_deriv ?_
      simp only [Pi.neg_apply]
      ring
  have e3 : ∫ s in Ioc 0 r, Real.exp (-F.hazard y s) * ψ (F.flow s y) =
      (∫ s in Ioc 0 r, F.density y s * φ (F.jump (F.flow s y))) +
      ∫ x in Ioc 0 r, Real.exp (-F.hazard y x) * (D (F.flow x y) -
        F.rate (F.flow x y) * φ (F.flow x y)) := by
    rw [← sub_eq_iff_eq_add', ← integral_sub i4 i1]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    simp only [density, hψdef]
    ring
  simp_rw [mul_add]
  rw [integral_add i1 i2, e1, integral_sub i3 i4, e3, e2, intervalIntegral.integral_of_le hr0]
  ring

end ProbabilityTheory.JumpFlow
