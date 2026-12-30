/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.LogisticTwoType.Localization

/-!
# Moment bounds for localized frequency increments

For positive capacity in a scaling regime, use the stopped expectation identity for each
monomial with a multiplier bounded on the unit cube, depending on the initial observation of
the increment and finitely many earlier observations. A finite sum then centers the powers at
that initial observation. The generator bounds for the second and fourth powers use uniform
convergence on the shrinking tube.
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace MathlibExt.Probability.LogisticBranching.Regime

noncomputable section

variable (R : Regime) {K : ℕ} {s t : ℝ} {ι : Type*} [Finite ι]
  {r : ι → ℝ} {G : (ι → ℝ) → ℝ} {A : ℝ}

/-- A function with values in `[0,1]` of finitely many localized observations at or before
time `s`. The range constraint on the multiplier applies only on the unit cube. -/
def PastWeight (K : ℕ) (s : ℝ) (W : Sample (ℕ × ℕ) → ℝ) : Prop :=
  ∃ (n : ℕ) (r : Fin n → ℝ) (G : (Fin n → ℝ) → ℝ), (∀ i, r i ≤ s) ∧
    (∀ z, (∀ i, z i ∈ Set.Icc (0 : ℝ) 1) → G z ∈ Set.Icc (0 : ℝ) 1) ∧ W = R.past K r G

variable {R} {W : Sample (ℕ × ℕ) → ℝ}

/-- For a regime `R` and natural `K`, if the finitely many real times `r i` are at most `s` and
`G` maps the unit cube into `[0, 1]`, then `R.past K r G` is a past weight at `s`. -/
lemma pastWeight_of_finite (hr : ∀ i, r i ≤ s)
    (hG : ∀ z, (∀ i, z i ∈ Set.Icc (0 : ℝ) 1) → G z ∈ Set.Icc (0 : ℝ) 1) :
    R.PastWeight K s (R.past K r G) := by
  let e := Finite.equivFin ι
  refine ⟨_, r ∘ e.symm, fun z => G (z ∘ e), fun i => hr _, fun z hz => hG _ fun i => hz _, ?_⟩
  funext ω
  simp [past, Function.comp_def]

/-- For every regime `R`, natural `K`, and real `s`, the constant function one is a past weight
at `s`. -/
lemma pastWeight_one (R : Regime) (K : ℕ) (s : ℝ) :
    R.PastWeight K s (fun _ => 1) :=
  ⟨0, fun _ => s, fun _ => 1, fun _ => le_rfl, fun _ _ => ⟨zero_le_one, le_rfl⟩, rfl⟩

private lemma PastWeight.measurable (hw : R.PastWeight K s W) : Measurable W := by
  obtain ⟨_, _, _, _, _, rfl⟩ := hw
  exact R.measurable_past _ _ _

private lemma PastWeight.mem (hw : R.PastWeight K s W) (ω) : W ω ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨_, _, _, _, hg, rfl⟩ := hw
  exact hg _ fun i => R.localized_mem ..

private lemma PastWeight.integrable (hw : R.PastWeight K s W) : Integrable W (R.inputs K) :=
  Integrable.of_bound hw.measurable.aestronglyMeasurable 1 (.of_forall fun ω => by
    rw [Real.norm_of_nonneg (hw.mem ω).1]; exact (hw.mem ω).2)

private lemma weighted_compensation (hw : R.PastWeight K s W) (hK : 0 < K) (hs : 0 ≤ s)
    (hst : s ≤ t) {a f : ℝ → ℝ} (ha : Continuous a) (hf : Continuous f) :
    (∫ ω, W ω * a (R.localized K s ω) * (f (R.localized K t ω) - f (R.localized K s ω))
      ∂R.inputs K) =
    ∫ u in Set.Ioc s t, ∫ ω, W ω * a (R.localized K s ω) * R.active K f u ω ∂R.inputs K := by
  obtain ⟨n, r, G, hr, hG, rfl⟩ := hw
  obtain ⟨B, hb⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    ha.continuousOn
  refine R.localized_compensation (r := fun i => Option.elim i s r)
    (G := fun z => G (fun i => z (some i)) * a (z none)) hK hf (C := B) ?_ hs hst ?_
  · intro z hz
    have h := hG (fun i => z (some i)) (fun i => hz _)
    rw [norm_mul, Real.norm_of_nonneg h.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) h.2).trans (hb _ (hz _))
  · rintro (_ | i)
    · exact le_rfl
    · exact hr i

private lemma bound_active (R : Regime) (K : ℕ) (f : ℝ → ℝ) :
    ∃ C, ∀ t ω, ‖R.active K f t ω‖ ≤ C := by
  obtain ⟨C, hC⟩ := ((finite_tube K (R.radius_le K)).image
    fun a => ‖R.discreteGenerator K f a‖).bddAbove
  refine ⟨|C|, fun t ω => ?_⟩
  unfold active activeValue
  split
  next h => exact (hC (Set.mem_image_of_mem _ h.2)).trans (le_abs_self _)
  next => simp

private lemma weighted_integrable (hw : R.PastWeight K s W) {a f : ℝ → ℝ}
    (ha : Continuous a) (hf : Continuous f) (t : ℝ) :
    Integrable (fun ω => W ω * a (R.localized K s ω) *
        (f (R.localized K t ω) - f (R.localized K s ω))) (R.inputs K) ∧
      (∀ u, Integrable (fun ω => W ω * a (R.localized K s ω) * R.active K f u ω)
        (R.inputs K)) ∧
      IntegrableOn (fun u => ∫ ω, W ω * a (R.localized K s ω) * R.active K f u ω ∂R.inputs K)
        (Set.Ioc s t) := by
  obtain ⟨B, hb⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    ha.continuousOn
  obtain ⟨D, hd⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuousOn
  obtain ⟨C, hc⟩ := R.bound_active K f
  let H ω := W ω * a (R.localized K s ω)
  have hH : Measurable H := hw.measurable.mul (ha.measurable.comp (R.measurable_localized K s))
  have hb' (ω) : ‖H ω‖ ≤ B := by
    unfold H
    rw [norm_mul, Real.norm_of_nonneg (hw.mem ω).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hw.mem ω).2).trans (hb _ (R.localized_mem ..))
  have hB := (norm_nonneg _).trans (hb 0 ⟨le_rfl, zero_le_one⟩)
  have he (u ω) : ‖H ω * R.active K f u ω‖ ≤ B * C := by
    rw [norm_mul]
    exact mul_le_mul (hb' ω) (hc u ω) (norm_nonneg _) hB
  have hm (v) := hf.measurable.comp (R.measurable_localized K v)
  refine ⟨Integrable.of_bound (hH.mul ((hm t).sub (hm s))).aestronglyMeasurable (B * (D + D))
    (.of_forall fun ω => ?_), fun u => Integrable.of_bound
      (hH.mul (R.measurable_active K f).of_uncurry_left).aestronglyMeasurable (B * C)
      (.of_forall (he u)), ?_⟩
  · rw [norm_mul]
    exact mul_le_mul (hb' ω) ((norm_sub_le _ _).trans
      (add_le_add (hd _ (R.localized_mem ..)) (hd _ (R.localized_mem ..)))) (norm_nonneg _) hB
  · have h : Integrable (Function.uncurry fun u ω => H ω * R.active K f u ω)
        ((volume.restrict (Set.Ioc s t)).prod (R.inputs K)) :=
      Integrable.of_bound ((hH.comp measurable_snd).mul
        (R.measurable_active K f)).aestronglyMeasurable (B * C) (.of_forall fun p => he p.1 p.2)
    exact h.integral_prod_left

private lemma centered_bound {n p : ℕ} (hw : R.PastWeight K s W) (hK : 0 < K) (hs : 0 ≤ s)
    (hst : s ≤ t) {a f : Fin n → ℝ → ℝ} (ha : ∀ i, Continuous (a i))
    (hf : ∀ i, Continuous (f i))
    (hpow : ∀ w z : ℝ, ∑ i, a i z * (f i w - f i z) = (w - z) ^ p)
    {D : ℝ → ℝ} (hact : ∀ u ω, ∑ i, a i (R.localized K s ω) * R.active K (f i) u ω ≤
      D (R.localized K u ω - R.localized K s ω))
    (hi : ∀ u, Integrable (fun ω => W ω * D (R.localized K u ω - R.localized K s ω)) (R.inputs K))
    (hD : ∀ u ∈ Set.Ioc s t, (∫ ω, W ω * D (R.localized K u ω - R.localized K s ω)
      ∂R.inputs K) ≤ A) :
    (∫ ω, W ω * (R.localized K t ω - R.localized K s ω) ^ p ∂R.inputs K) ≤ (t - s) * A := by
  let X := R.localized K
  let F i ω := W ω * a i (X s ω) * (f i (X t ω) - f i (X s ω))
  let H i u ω := W ω * a i (X s ω) * R.active K (f i) u ω
  have he (i) := weighted_integrable hw (ha i) (hf i) t
  have h₁ (i) : Integrable (F i) (R.inputs K) := (he i).1
  have h₂ (i u) : Integrable (H i u) (R.inputs K) := (he i).2.1 u
  have h₃ (i) : IntegrableOn (fun u => ∫ ω, H i u ω ∂R.inputs K) (Set.Ioc s t) := (he i).2.2
  calc
    _ = ∫ ω, ∑ i, F i ω ∂R.inputs K := by
      apply integral_congr_ae
      exact .of_forall fun ω => by simp only [F, mul_assoc, ← Finset.mul_sum, hpow, X]
    _ = ∑ i, ∫ u in Set.Ioc s t, ∫ ω, H i u ω ∂R.inputs K := by
      rw [integral_finsetSum _ fun i _ => h₁ i]
      exact Finset.sum_congr rfl fun i _ => weighted_compensation hw hK hs hst (ha i) (hf i)
    _ = ∫ u in Set.Ioc s t, ∑ i, ∫ ω, H i u ω ∂R.inputs K :=
      (integral_finsetSum _ fun i _ => h₃ i).symm
    _ ≤ ∫ _u in Set.Ioc s t, A := by
      refine integral_mono_ae (integrable_finsetSum _ fun i _ => h₃ i) (integrable_const A) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      rw [← integral_finsetSum _ fun i _ => h₂ i u]
      refine le_trans (integral_mono (integrable_finsetSum _ fun i _ => h₂ i u) (hi u) ?_)
        (hD u hu)
      intro ω
      simp only [H, mul_assoc, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hact u ω) (hw.mem ω).1
    _ = _ := by rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hst]

private lemma uniform_centered {n : ℕ} (R : Regime) {a f : Fin n → ℝ → ℝ}
    (ha : ∀ i, Continuous (a i)) (hf : ∀ i, ContDiff ℝ 2 (f i)) {D : ℝ → ℝ}
    (hD : ∀ x, 0 ≤ D x)
    (hg : ∀ w ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ Set.Icc (0 : ℝ) 1,
      ∑ i, a i z * R.generator (f i) w ≤ D (w - z)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ K in atTop, ∀ s u ω, ∑ i, a i (R.localized K s ω) * R.active K (f i) u ω ≤
      D (R.localized K u ω - R.localized K s ω) + ε := by
  have hb (i) := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (ha i).continuousOn
  choose B hB using hb
  let C := ∑ i, |B i|
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let δ := ε / (C + 1)
  have hd : 0 < δ := by unfold δ; positivity
  have he := eventually_all.mpr fun i =>
    R.eventually_discreteGenerator (hf i) R.radius_le R.radius_limit hd
  filter_upwards [he] with K hK
  intro s u ω
  let z := R.localized K s ω
  have hz := R.localized_mem K s ω
  let x := stoppedState (R.rates K) K (tube K (R.radius K)) (R.budget K) u ω
  by_cases h : stoppedIndex (R.rates K) K (tube K (R.radius K)) u ω (R.budget K) < R.budget K ∧
      x ∈ tube K (R.radius K)
  · have hh (i) : R.active K (f i) u ω = R.discreteGenerator K (f i) x :=
      ite_eq_left h
    simp only [hh]
    refine le_trans ?_ (add_le_add (hg (fraction x) (fraction_mem x) z hz) le_rfl)
    rw [← sub_le_iff_le_add', ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i, |B i| * δ := Finset.sum_le_sum fun i _ => by
        rw [← mul_sub]
        exact (le_abs_self _).trans (by
          rw [abs_mul, ← Real.norm_eq_abs]
          exact mul_le_mul ((hB i z hz).trans (le_abs_self _)) (hK i x h.2)
            (abs_nonneg _) (abs_nonneg _))
      _ = C * δ := (Finset.sum_mul ..).symm
      _ ≤ ε := by
        have h₀ : (C + 1) * δ = ε := mul_div_cancel₀ _ (by positivity)
        linarith
  · have hh (i) : R.active K (f i) u ω = 0 := ite_eq_right h
    simp only [hh, mul_zero, Finset.sum_const_zero]
    exact add_nonneg (hD _) hε.le

private def power {n : ℕ} (i : Fin n) (w : ℝ) := w ^ (i.val + 1)

private def squareCoeff (i : Fin 2) (z : ℝ) := if i = 0 then -2 * z else 1

private def fourthCoeff (i : Fin 4) (z : ℝ) :=
  if i = 0 then -4 * z ^ 3 else if i = 1 then 6 * z ^ 2 else if i = 2 then -4 * z else 1

private lemma continuous_power {n : ℕ} (i : Fin n) : ContDiff ℝ 2 (power i) := by
  unfold power
  fun_prop

private lemma fourth_identity (R : Regime) (w z : ℝ) :
    ∑ i : Fin 4, fourthCoeff i z * R.generator (power i) w =
      (4 * (w - z) * R.generator id w +
        6 * (R.generator (fun y => y ^ 2) w - 2 * w * R.generator id w)) * (w - z) ^ 2 := by
  have hd (n : ℕ) : deriv (fun y : ℝ => y ^ n) = fun y => (n : ℝ) * y ^ (n - 1) := by
    funext y
    simp
  rw [Fin.sum_univ_four]
  unfold power
  norm_num [fourthCoeff, generator, gillespieWrightFisherGenerator, hd]
  ring

private lemma common_bound (R : Regime) :
    ∃ C : ℝ, 0 < C ∧ (∀ w ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ Set.Icc (0 : ℝ) 1,
      ∑ i : Fin 2, squareCoeff i z * R.generator (power i) w ≤ C) ∧
      (∀ w ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ Set.Icc (0 : ℝ) 1,
      ∑ i : Fin 4, fourthCoeff i z * R.generator (power i) w ≤ C * (w - z) ^ 2) := by
  let f (p : ℝ × ℝ) := -2 * p.2 * R.generator id p.1 + R.generator (fun y => y ^ 2) p.1
  let g (p : ℝ × ℝ) := 4 * (p.1 - p.2) * R.generator id p.1 +
    6 * (R.generator (fun y => y ^ 2) p.1 - 2 * p.1 * R.generator id p.1)
  have h₁ := R.continuous_generator (φ := id) contDiff_id
  have h₂ := R.continuous_generator (φ := fun y => y ^ 2) (by fun_prop)
  have hc := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))
  obtain ⟨B, hb⟩ := hc.exists_bound_of_continuousOn (show Continuous f by unfold f; fun_prop
    ).continuousOn
  obtain ⟨D, hd⟩ := hc.exists_bound_of_continuousOn (show Continuous g by unfold g; fun_prop
    ).continuousOn
  refine ⟨|B| + |D| + 1, by positivity, ?_, ?_⟩
  · intro w hw z hz
    have hf : f (w, z) ≤ B := (le_abs_self _).trans (hb (w, z) ⟨hw, hz⟩)
    refine le_trans ?_ (hf.trans (by linarith [le_abs_self B, abs_nonneg D]))
    unfold power
    norm_num [f, Fin.sum_univ_two, squareCoeff, show (fun w : ℝ => w) = id from rfl]
  · intro w hw z hz
    rw [fourth_identity]
    have hg : g (w, z) ≤ D := (le_abs_self _).trans (hd (w, z) ⟨hw, hz⟩)
    exact mul_le_mul_of_nonneg_right (hg.trans (by linarith [le_abs_self D, abs_nonneg B]))
      (sq_nonneg _)

private lemma square_pow (w z : ℝ) :
    ∑ i : Fin 2, squareCoeff i z * (power i w - power i z) = (w - z) ^ 2 := by
  norm_num [Fin.sum_univ_two, squareCoeff, power]
  ring

private lemma fourth_pow (w z : ℝ) :
    ∑ i : Fin 4, fourthCoeff i z * (power i w - power i z) = (w - z) ^ 4 := by
  norm_num [Fin.sum_univ_four, fourthCoeff, power]
  ring

private lemma increment_le_one (R : Regime) (K : ℕ) (s t : ℝ) (ω) :
    |R.localized K t ω - R.localized K s ω| ≤ 1 := by
  obtain ⟨h₁, h₂⟩ := R.localized_mem K s ω
  obtain ⟨h₃, h₄⟩ := R.localized_mem K t ω
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- For every regime `R`, natural `K`, real times `s` and `t`, and natural exponent `p`, the
`p`th power of the increment `R.localized K t ω - R.localized K s ω` is integrable under
`R.inputs K`. -/
lemma integrable_increment (R : Regime) (K : ℕ) (s t : ℝ) (p : ℕ) :
    Integrable (fun ω => (R.localized K t ω - R.localized K s ω) ^ p) (R.inputs K) := by
  refine Integrable.of_bound (((R.measurable_localized K t).sub
    (R.measurable_localized K s)).pow_const p).aestronglyMeasurable 1 (.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (R.increment_le_one K s t ω)

/-- There exists a constant `C > 0` depending only on the regime such that for all sufficiently
large capacities the second moment of a localized increment on `[s,t]`, with `0 ≤ s ≤ t`,
weighted by a past weight at `s`, is bounded by `C` times
the interval length and the expected weight. For each positive tolerance, eventually the
unweighted fourth moment is at most the same constant times the squared length plus the
tolerance times the length. Both estimates are uniform in the times. -/
theorem increment_moments (R : Regime) :
    ∃ C : ℝ, 0 < C ∧
      (∀ᶠ K in atTop, ∀ s t W, R.PastWeight K s W → 0 ≤ s → s ≤ t →
        (∫ ω, W ω * (R.localized K t ω - R.localized K s ω) ^ 2 ∂R.inputs K) ≤
          (t - s) * C * ∫ ω, W ω ∂R.inputs K) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ K in atTop, ∀ s t, 0 ≤ s → s ≤ t →
        (∫ ω, (R.localized K t ω - R.localized K s ω) ^ 4 ∂R.inputs K) ≤
          (t - s) * (C * (t - s) + ε) := by
  obtain ⟨B, hb, h₂, h₄⟩ := R.common_bound
  have hc₂ (i) : Continuous (squareCoeff i) := by
    unfold squareCoeff
    fin_cases i <;> norm_num <;> fun_prop
  have hc₄ (i) : Continuous (fourthCoeff i) := by
    unfold fourthCoeff
    fin_cases i <;> norm_num <;> fun_prop
  have hsquare : ∀ᶠ K in atTop, ∀ s t W, R.PastWeight K s W → 0 ≤ s → s ≤ t →
      (∫ ω, W ω * (R.localized K t ω - R.localized K s ω) ^ 2 ∂R.inputs K) ≤
        (t - s) * (B + 1) * ∫ ω, W ω ∂R.inputs K := by
    filter_upwards [eventually_gt_atTop 0, R.uniform_centered hc₂ continuous_power
      (D := fun _ => B) (fun _ => hb.le) h₂ zero_lt_one] with K hK hk
    intro s t W hW hs hst
    rw [mul_assoc, mul_comm (B + 1)]
    exact centered_bound hW hK hs hst hc₂ (fun i => (continuous_power i).continuous)
      square_pow (D := fun _ => B + 1) (hk s) (fun _ => hW.integrable.mul_const _)
      (fun _ _ => (integral_mul_const ..).le)
  let C := (B + 1) ^ 2
  have hC : B + 1 ≤ C := by unfold C; nlinarith
  refine ⟨C, by positivity, ?_, fun ε hε => ?_⟩
  · filter_upwards [hsquare] with K hk
    intro s t W hw hs hst
    have hw₀ : 0 ≤ ∫ ω, W ω ∂R.inputs K := integral_nonneg fun ω => (hw.mem ω).1
    exact (hk s t W hw hs hst).trans (by gcongr)
  filter_upwards [eventually_gt_atTop 0, hsquare, R.uniform_centered hc₄ continuous_power
    (D := fun y => B * y ^ 2) (fun _ => by positivity) h₄ hε] with K hK h₂' hk
  intro s t hs hst
  have hi (u) := ((R.integrable_increment K s u 2).const_mul B).add (integrable_const ε)
  have hh (u) (hu : u ∈ Set.Ioc s t) :
      (∫ ω, (1 : ℝ) * (B * (R.localized K u ω - R.localized K s ω) ^ 2 + ε) ∂R.inputs K) ≤
        C * (t - s) + ε := by
    simp only [one_mul]
    rw [integral_add ((R.integrable_increment K s u 2).const_mul B) (integrable_const ε),
      integral_const_mul, integral_const, probReal_univ, one_smul]
    have h := h₂' s u _ (R.pastWeight_one K s) hs hu.1.le
    simp only [one_mul, integral_const, probReal_univ, one_smul, mul_one] at h
    refine add_le_add_left ?_ _
    calc
      _ ≤ B * ((t - s) * (B + 1)) := mul_le_mul_of_nonneg_left
        (h.trans (by gcongr; exact hu.2)) hb.le
      _ = B * (B + 1) * (t - s) := by ring
      _ ≤ C * (t - s) := by unfold C; gcongr; nlinarith
  simpa only [one_mul] using centered_bound (R.pastWeight_one K s) hK hs hst hc₄
    (fun i => (continuous_power i).continuous) fourth_pow (D := fun y => B * y ^ 2 + ε)
    (hk s) (fun u => by simp only [one_mul]; exact hi u) hh

end

end MathlibExt.Probability.LogisticBranching.Regime
