/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ZeckendorfOdometer
public import MathlibExt.NumberTheory.ZeckendorfNewInformationZone
public import MathlibExt.NumberTheory.ZeckendorfRenewal
public import MathlibExt.NumberTheory.ZeckendorfVariationOne
public import MathlibExt.Probability.MixingCoefficients
public import Mathlib.Data.Nat.Fib.Zeckendorf
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import MathlibExt.Data.Set.Density
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic
public import MathlibExt.NumberTheory.ZeckendorfDigitSumVariationZeckOdometerInvariantMeasureCondZeros
public import MathlibExt.NumberTheory.ZeckendorfDigitSumVariationZeckAdicVariationCountLe
public import MathlibExt.NumberTheory.ZeckendorfDigitSumVariationZeckOdometerInvariantMeasureCylinder
public import MathlibExt.NumberTheory.ZeckendorfDigitSumVariationZeckendorfVariationDensityTail
public import MathlibExt.NumberTheory.ZeckendorfDigitSumVariationZeckOdometerUniquelyErgodic
public import MathlibExt.NumberTheory.ZeckendorfDigitSumVariationZeckOdometerIterateBlockDigits
public import MathlibExt.NumberTheory.ZeckendorfDigitSumVariationZeckOdometerStoppingBlockOne

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Dynamics.Ergodic.EmpiricalMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Ergodic averages of the Zeckendorf variation for functions of polynomial growth

This file proves `zeckAdicVariation_ergodic_average_of_growth`, Proposition 23 of Yohan Hosten,
*On the Variation of the Sum of Digits in the Zeckendorf Representation: An Algorithm to Compute
the Distribution and Mixing Properties*, Journal of Integer Sequences 27 (2024), Article 24.3.2.

* For a Zeckendorf-adic integer `x` with two zero digits at `K, K + 1` (`K` large enough
  compared with `r`), the truncated variations `Δ_k^{(r)}(x)` are constant for `k ≥ K` and
  bounded by `K` in absolute value. The cylinder masses `φ^{-ℓ}` show that the first such `K`
  has an exponentially small tail, which gives an integrable function dominating every
  `f ∘ Δ_k^{(r)}` and `f ∘ Δ^{(r)}`. Integrability and the convergence of
  `∫ f ∘ Δ_k^{(r)}` follow by dominated convergence.
* The odometer is continuous on the compact space of binary sequences and has a unique invariant
  probability measure carried by the Zeckendorf-adic integers. Hence the empirical measures of
  the orbit of `0` converge weakly to `ℙ`, and the averages of the bounded continuous function
  `f ∘ Δ_k^{(r)}` along `n ↦ i(n)` converge to `∫ f ∘ Δ_k^{(r)}`.
* The counting bound `zeckAdicVariation_count_le` controls the averages of
  `|f(Δ^{(r)}) - f(Δ_k^{(r)})|` along the integers by `r φ³ ∫ |f ∘ Δ^{(r)} - f ∘ Δ_k^{(r)}|`,
  uniformly in `N`; letting `k → ∞` gives the ergodic average along the integers.
-/

namespace MetaMathlibExt

@[expose] public section

open MeasureTheory

section Helpers

private lemma continuous_odometer : Continuous zeckOdometer := by
  have bit (i : ℕ) (b : Bool) : IsClopen {x : ℕ → Bool | x i = b} :=
    (isClopen_discrete {b}).preimage (continuous_apply i)
  have stop (i : ℕ) : IsClopen {x : ℕ → Bool | 2 ≤ i ∧ x i = false ∧ x (i + 1) = false} := by
    by_cases h : 2 ≤ i
    · simpa [h, Set.ofPred_and] using (bit i false).inter (bit (i + 1) false)
    · simpa [h] using (isClopen_empty : IsClopen (∅ : Set (ℕ → Bool)))
  apply continuous_pi
  intro k
  rw [continuous_bool_rng true]
  change IsClopen {x : ℕ → Bool | zeckOdometer x k = true}
  simp_rw [zeckOdometer_apply_eq_true_iff]
  have hn : IsClopen {x : ℕ → Bool | ∀ i < k, ¬(2 ≤ i ∧ x i = false ∧ x (i + 1) = false)} := by
    convert (isClopen_biInter_finset (s := Finset.range k) fun i _ => (stop i).compl) using 1
    ext x
    simp
  have he : IsClopen {x : ℕ → Bool | ∃ i < k, 2 ≤ i ∧ x i = false ∧ x (i + 1) = false} := by
    convert (isClopen_biUnion_finset (s := Finset.range k) fun i _ => stop i) using 1
    ext x
    simp [and_assoc, and_left_comm, and_comm]
  exact ((stop k).inter hn).union ((bit k true).inter he)

private lemma closed_adic : IsClosed zeckAdic := by
  have bit (i : ℕ) : IsClosed {x : ℕ → Bool | x i = false} :=
    isClosed_eq (continuous_apply i) continuous_const
  have h : IsClosed {x : ℕ → Bool | ∀ k, x k = false ∨ x (k + 1) = false} := by
    convert (isClosed_iInter fun k => (bit k).union (bit (k + 1))) using 1
    ext x
    simp
  simpa [zeckAdic, Set.ofPred_and, Set.inter_assoc] using ((bit 0).inter (bit 1)).inter h

private lemma continuous_truncVariation (r k : ℕ) :
    Continuous (zeckAdicTruncVariation r k) := by
  have h (g : (ℕ → Bool) → ℕ → Bool) (hg : Continuous g) :
      Continuous fun x => ∑ i ∈ Finset.Icc 2 k, ((g x i).toNat : ℤ) :=
    continuous_finsetSum _ fun i _ =>
      (continuous_of_discreteTopology (f := fun b : Bool => (b.toNat : ℤ))).comp
        ((continuous_apply i).comp hg)
  exact (h _ (continuous_odometer.iterate r)).sub (h _ continuous_id)

private lemma measurable_truncVariation (r k : ℕ) :
    Measurable (zeckAdicTruncVariation r k) :=
  (continuous_truncVariation r k).measurable

private lemma measurable_stabilization (r : ℕ) (d : ℤ) :
    MeasurableSet {x | ∀ᶠ k in Filter.atTop, zeckAdicTruncVariation r k x = d} := by
  simp only [Filter.eventually_atTop]
  have he : {x | ∃ K, ∀ k, K ≤ k → zeckAdicTruncVariation r k x = d} =
      ⋃ K : ℕ, ⋂ k : ℕ, ⋂ (_ : K ≤ k), {x | zeckAdicTruncVariation r k x = d} := by
    ext x
    simp
  rw [he]
  exact MeasurableSet.iUnion fun K => MeasurableSet.iInter fun k =>
    MeasurableSet.iInter fun (_ : K ≤ k) =>
      measurableSet_eq_fun (measurable_truncVariation r k)
        (measurable_const : Measurable (fun _ : ℕ → Bool => d))

private lemma variation_eq_iff (r : ℕ) (x : ℕ → Bool) {d : ℤ} (hd : d ≠ 0) :
    zeckAdicVariation r x = d ↔
      ∀ᶠ k in Filter.atTop, zeckAdicTruncVariation r k x = d := by
  constructor
  · intro h
    unfold zeckAdicVariation at h
    split at h
    · rename_i hex
      simpa only [h] using hex.choose_spec
    · exact (hd h.symm).elim
  · exact zeckAdicVariation_eq_of_eventually

private lemma measurable_variation (r : ℕ) : Measurable (zeckAdicVariation r) := by
  apply measurable_to_countable'
  intro d
  by_cases hd : d = 0
  · subst d
    have he : (zeckAdicVariation r) ⁻¹' {0} =
        (⋃ d : ℤ, ⋃ (_ : d ≠ 0),
          {x | ∀ᶠ k in Filter.atTop, zeckAdicTruncVariation r k x = d})ᶜ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff,
        Set.mem_iUnion, Set.mem_ofPred_eq]
      constructor
      · rintro h ⟨d, hd, he⟩
        exact hd ((zeckAdicVariation_eq_of_eventually he).symm.trans h)
      · intro h
        by_contra hn
        exact h ⟨zeckAdicVariation r x, hn, (variation_eq_iff r x hn).mp rfl⟩
    rw [he]
    exact (MeasurableSet.iUnion fun d => MeasurableSet.iUnion fun _ =>
      measurable_stabilization r d).compl
  · have he : (zeckAdicVariation r) ⁻¹' {d} =
        {x | ∀ᶠ k in Filter.atTop, zeckAdicTruncVariation r k x = d} := by
      ext x
      exact variation_eq_iff r x hd
    rw [he]
    exact measurable_stabilization r d

private lemma measurable_comp_variation (r : ℕ) (f : ℤ → ℂ) :
    Measurable (fun x => f (zeckAdicVariation r x)) :=
  (measurable_of_countable f).comp (measurable_variation r)

private lemma truncVariation_bounds (r k : ℕ) (x : ℕ → Bool) :
    -(k : ℤ) ≤ zeckAdicTruncVariation r k x ∧ zeckAdicTruncVariation r k x ≤ k := by
  have bounds (y : ℕ → Bool) :
      0 ≤ ∑ i ∈ Finset.Icc 2 k, ((y i).toNat : ℤ) ∧
        (∑ i ∈ Finset.Icc 2 k, ((y i).toNat : ℤ)) ≤ k := by
    constructor
    · exact Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
    · calc
        (∑ i ∈ Finset.Icc 2 k, ((y i).toNat : ℤ)) ≤
            ∑ _i ∈ Finset.Icc 2 k, (1 : ℤ) := by
          apply Finset.sum_le_sum
          intro i _
          cases y i <;> simp
        _ ≤ k := by simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]; omega
  have h₁ := bounds (zeckOdometer^[r] x)
  have h₂ := bounds x
  unfold zeckAdicTruncVariation
  omega

private lemma tendsto_comp_truncVariation (r : ℕ) (f : ℤ → ℂ) (x : ℕ → Bool)
    (hx : ∃ d, ∀ᶠ k in Filter.atTop, zeckAdicTruncVariation r k x = d) :
    Filter.Tendsto (fun k => f (zeckAdicTruncVariation r k x)) Filter.atTop
      (nhds (f (zeckAdicVariation r x))) := by
  obtain ⟨d, hd⟩ := hx
  have he := zeckAdicVariation_eq_of_eventually hd
  apply Filter.Tendsto.congr' _ tendsto_const_nhds
  filter_upwards [hd] with k hk
  rw [hk, he]

private lemma exists_fib_gt (r : ℕ) : ∃ L, r < Nat.fib L := by
  have ht : Filter.Tendsto Nat.fib Filter.atTop Filter.atTop := by
    apply Filter.tendsto_atTop_atTop.mpr
    intro b
    exact ⟨max b 5, fun n hn => (le_max_left b 5).trans
      ((Nat.le_fib_self (le_max_right b 5)).trans (Nat.fib_mono hn))⟩
  exact (ht.eventually (Filter.eventually_gt_atTop r)).exists

private lemma truncVariation_const_of_high_digits (r : ℕ) (x : ℕ → Bool) (M : ℕ)
    (hM : 1 ≤ M) (hdigits : ∀ i, M + 1 ≤ i → zeckOdometer^[r] x i = x i) :
    ∀ k, M ≤ k → zeckAdicTruncVariation r k x = zeckAdicTruncVariation r M x := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [zeckAdicTruncVariation_succ r x (by omega), hdigits (k + 1) (by omega), ih]
    omega

/-- Two zero digits at `K, K + 1` freeze and bound the truncated variations. -/
private lemma stop_facts (r : ℕ) {L : ℕ} (hL : r < Nat.fib L) {x : ℕ → Bool}
    (hx : x ∈ zeckAdic) {K : ℕ} (hK : max (L + 2) 4 ≤ K) (h0 : x K = false)
    (h1 : x (K + 1) = false) :
    (∀ k, K ≤ k → zeckAdicTruncVariation r k x = zeckAdicTruncVariation r K x) ∧
      ∀ k, |zeckAdicTruncVariation r k x| ≤ K := by
  have hℓ : 2 ≤ K - 2 := by omega
  have hr : r < Nat.fib (K - 2 + 1) := hL.trans_le (Nat.fib_mono (by omega))
  have hconst := truncVariation_const_of_high_digits r x K (by omega) fun i hi => by
    rw [zeckOdometer_iterate_eq_of_two_zeros hx hℓ hr
      (by rwa [show K - 2 + 2 = K by omega]) (by rwa [show K - 2 + 3 = K + 1 by omega]) i,
      ite_eq_right_iff]
    exact fun h => absurd h (by omega)
  refine ⟨hconst, fun k => ?_⟩
  rcases le_total k K with hk | hk
  · have := truncVariation_bounds r k x
    rw [abs_le]
    exact ⟨by omega, by omega⟩
  · have := truncVariation_bounds r K x
    rw [hconst k hk, abs_le]
    exact ⟨by omega, by omega⟩

/-- Zeckendorf-adic integers without two consecutive zero digits at indices in `[L, m)`. -/
private abbrev NoStop (L m : ℕ) : Set (ℕ → Bool) :=
  {x | x ∈ zeckAdic ∧ ∀ j, L ≤ j → j < m → ¬(x j = false ∧ x (j + 1) = false)}

/-- The first two consecutive zero digits from index `L` on sit at `m, m + 1`. -/
private abbrev FirstStop (L m : ℕ) : Set (ℕ → Bool) :=
  {x | x m = false ∧ x (m + 1) = false} ∩ NoStop L m

private lemma measurable_digit (i : ℕ) (b : Bool) : Measurable fun x : ℕ → Bool => x i = b :=
  measurableSet_setOfPred.mp (measurableSet_eq_fun (measurable_pi_apply i) measurable_const)

private lemma measurableSet_noStop (L m : ℕ) : MeasurableSet (NoStop L m) := by
  refine measurableSet_setOfPred.mpr (Measurable.and ?_ ?_)
  · exact (measurable_digit 0 false).and ((measurable_digit 1 false).and
      (Measurable.forall fun k => (measurable_digit k false).or (measurable_digit (k + 1) false)))
  · exact Measurable.forall fun j => measurable_const.imp (measurable_const.imp
      ((measurable_digit j false).and (measurable_digit (j + 1) false)).not)

private lemma measurableSet_firstStop (L m : ℕ) : MeasurableSet (FirstStop L m) :=
  (measurableSet_setOfPred.mpr ((measurable_digit m false).and
    (measurable_digit (m + 1) false))).inter (measurableSet_noStop L m)

private lemma noStop_agree {L m : ℕ} {x y : ℕ → Bool} (hx : x ∈ NoStop L m)
    (hy : y ∈ NoStop L m) (he : ∀ i ≤ L, x i = y i) : ∀ i ≤ m, x i = y i := by
  have next (z : ℕ → Bool) (hz : z ∈ NoStop L m) (k : ℕ) (hk : L ≤ k) (hkm : k < m) :
      z (k + 1) = !z k := by
    cases hd : z k
    · exact Bool.eq_true_of_not_eq_false fun hf => hz.2 k hk hkm ⟨hd, hf⟩
    · exact (hz.1.2.2 k).resolve_left (by simp [hd])
  intro i
  induction i with
  | zero => exact fun _ => he 0 (Nat.zero_le _)
  | succ j ih =>
    intro hj
    by_cases hjL : j + 1 ≤ L
    · exact he _ hjL
    · rw [next x hx j (by omega) (by omega), next y hy j (by omega) (by omega), ih (by omega)]

/-- Exponential tail of the absence of two consecutive zero digits. -/
private lemma measure_noStop_le (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ]
    (hX : μ zeckAdicᶜ = 0) (hT : MeasurePreserving zeckOdometer μ μ) {L : ℕ} (hL : 2 ≤ L)
    (m : ℕ) :
    μ (NoStop L m) ≤ ENNReal.ofReal (2 ^ (L + 1) * Real.goldenRatio ^ (L + 3) *
      Real.goldenRatio⁻¹ ^ m) := by
  have hφ0 := Real.goldenRatio_pos
  have hφ1 := Real.one_lt_goldenRatio
  by_cases hm : m < L + 2
  · refine prob_le_one.trans ?_
    rw [ENNReal.one_le_ofReal]
    have h1 : 1 ≤ (2 : ℝ) ^ (L + 1) := one_le_pow₀ (by norm_num)
    have h2 : 1 ≤ Real.goldenRatio ^ (L + 3) * Real.goldenRatio⁻¹ ^ m := by
      rw [inv_pow, ← div_eq_mul_inv, one_le_div (by positivity)]
      exact pow_le_pow_right₀ hφ1.le (by omega)
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ 2 ^ (L + 1) * (Real.goldenRatio ^ (L + 3) * Real.goldenRatio⁻¹ ^ m) :=
        mul_le_mul h1 h2 zero_le_one (by positivity)
      _ = _ := by ring
  · rw [not_lt] at hm
    let pre : (ℕ → Bool) → (Fin (L + 1) → Bool) := fun x i => x i
    let S : (Fin (L + 1) → Bool) → Set (ℕ → Bool) := fun w => NoStop L m ∩ {x | pre x = w}
    have hcover : NoStop L m ⊆ ⋃ w, S w := fun x hx => Set.mem_iUnion.mpr ⟨pre x, hx, rfl⟩
    have hS (w : Fin (L + 1) → Bool) :
        μ (S w) ≤ ENNReal.ofReal (Real.goldenRatio⁻¹ ^ (m - 1)) := by
      rcases (S w).eq_empty_or_nonempty with he | ⟨y, hy⟩
      · simp [he]
      · have hsub : S w ⊆ {x | ∀ i, 2 ≤ i → i ≤ m → x i = y i} := by
          intro x hx i _ hi
          refine noStop_agree hx.1 hy.1 (fun i hi => ?_) i hi
          have := congrFun (hx.2.trans hy.2.symm) ⟨i, by omega⟩
          simpa [pre] using this
        refine (measure_mono hsub).trans ?_
        rw [zeckOdometer_invariant_measure_cylinder μ hX hT (by omega) hy.1.1, one_div,
          ← inv_pow]
        apply ENNReal.ofReal_le_ofReal
        apply pow_le_pow_of_le_one (inv_nonneg.mpr hφ0.le) (inv_lt_one_of_one_lt₀ hφ1).le
        split_ifs <;> omega
    calc μ (NoStop L m) ≤ μ (⋃ w, S w) := measure_mono hcover
      _ ≤ ∑ w, μ (S w) := measure_iUnion_fintype_le μ S
      _ ≤ ∑ _w : Fin (L + 1) → Bool, ENNReal.ofReal (Real.goldenRatio⁻¹ ^ (m - 1)) :=
        Finset.sum_le_sum fun w _ => hS w
      _ = ENNReal.ofReal (2 ^ (L + 1) * Real.goldenRatio⁻¹ ^ (m - 1)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity)]
        congr 1
        simp [ENNReal.ofReal_pow]
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        rw [show m' + 1 - 1 = m' by omega, pow_succ]
        have h1 : 1 ≤ Real.goldenRatio ^ (L + 3) * Real.goldenRatio⁻¹ := by
          rw [← div_eq_mul_inv, one_le_div hφ0]
          exact le_self_pow₀ hφ1.le (by omega)
        have h2 : 0 ≤ (2 : ℝ) ^ (L + 1) * Real.goldenRatio⁻¹ ^ m' := by positivity
        calc (2 : ℝ) ^ (L + 1) * Real.goldenRatio⁻¹ ^ m' =
            2 ^ (L + 1) * Real.goldenRatio⁻¹ ^ m' * 1 := by ring
          _ ≤ 2 ^ (L + 1) * Real.goldenRatio⁻¹ ^ m' *
              (Real.goldenRatio ^ (L + 3) * Real.goldenRatio⁻¹) :=
            mul_le_mul_of_nonneg_left h1 h2
          _ = _ := by ring

private lemma ae_arbitrarily_late_stops (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ]
    (hX : μ zeckAdicᶜ = 0) (hT : MeasurePreserving zeckOdometer μ μ) :
    ∀ᵐ x ∂μ, x ∈ zeckAdic ∧ ∀ K, ∃ k, K ≤ k ∧ x k = false ∧ x (k + 1) = false := by
  have hK (K : ℕ) : ∀ᵐ x ∂μ, x ∈ zeckAdic →
      ∃ k, K ≤ k ∧ x k = false ∧ x (k + 1) = false := by
    have hnull : μ {x | x ∈ zeckAdic ∧
        ∀ k, max K 2 ≤ k → ¬(x k = false ∧ x (k + 1) = false)} = 0 := by
      have hρ0 : 0 ≤ Real.goldenRatio⁻¹ := inv_nonneg.mpr Real.goldenRatio_pos.le
      have hρ1 : Real.goldenRatio⁻¹ < 1 := inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio
      have htend : Filter.Tendsto (fun m : ℕ => ENNReal.ofReal
          (2 ^ (max K 2 + 1) * Real.goldenRatio ^ (max K 2 + 3) * Real.goldenRatio⁻¹ ^ m))
          Filter.atTop (nhds 0) := by
        rw [← ENNReal.ofReal_zero]
        apply ENNReal.tendsto_ofReal
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul
          (2 ^ (max K 2 + 1) * Real.goldenRatio ^ (max K 2 + 3))
      refine le_antisymm (ge_of_tendsto' htend fun m => ?_) zero_le
      refine (measure_mono fun x hx => ?_).trans
        (measure_noStop_le μ hX hT (le_max_right K 2) m)
      exact ⟨hx.1, fun j hj _ => hx.2 j hj⟩
    have hae : ∀ᵐ x ∂μ, ¬(x ∈ zeckAdic ∧ ∀ k, max K 2 ≤ k →
        ¬(x k = false ∧ x (k + 1) = false)) := ae_iff.mpr (by simp only [not_not]; exact hnull)
    filter_upwards [hae] with x hx hxx
    by_contra hc
    apply hx
    refine ⟨hxx, fun k hk hstop => ?_⟩
    exact hc ⟨k, (le_max_left K 2).trans hk, hstop⟩
  filter_upwards [mem_ae_iff.mpr hX, ae_all_iff.mpr hK] with x hx hst
  exact ⟨hx, fun K => hst K hx⟩

private lemma ae_stabilization (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ]
    (hX : μ zeckAdicᶜ = 0) (hT : MeasurePreserving zeckOdometer μ μ) (r : ℕ) :
    ∀ᵐ x ∂μ, ∃ d, ∀ᶠ k in Filter.atTop, zeckAdicTruncVariation r k x = d := by
  obtain ⟨L, hL⟩ := exists_fib_gt r
  filter_upwards [ae_arbitrarily_late_stops μ hX hT] with x hx
  obtain ⟨K, hK, hK0, hK1⟩ := hx.2 (max (L + 2) 4)
  exact ⟨_, Filter.eventually_atTop.mpr ⟨K, (stop_facts r hL hx.1 hK hK0 hK1).1⟩⟩

private lemma norm_le_beta (f : ℤ → ℂ) {α C : ℝ} (hα : 0 ≤ α) (hC : 0 ≤ C)
    (hf : ∀ n : ℤ, ‖f n‖ ≤ C * |(n : ℝ)| ^ α + ‖f 0‖) {d : ℤ} {m : ℕ} (hd : |d| ≤ m) :
    ‖f d‖ ≤ C * ((m : ℝ) ^ ⌈α⌉₊ + 1) + ‖f 0‖ := by
  refine (hf d).trans ?_
  have hdm : |(d : ℝ)| ≤ m := by exact_mod_cast hd
  have hpow : |(d : ℝ)| ^ α ≤ (m : ℝ) ^ ⌈α⌉₊ + 1 := by
    rcases lt_or_ge |(d : ℝ)| 1 with h1 | h1
    · calc |(d : ℝ)| ^ α ≤ 1 := Real.rpow_le_one (abs_nonneg _) h1.le hα
        _ ≤ (m : ℝ) ^ ⌈α⌉₊ + 1 := by
          linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) m) ⌈α⌉₊]
    · calc |(d : ℝ)| ^ α ≤ |(d : ℝ)| ^ (⌈α⌉₊ : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h1 (Nat.le_ceil α)
        _ = |(d : ℝ)| ^ ⌈α⌉₊ := Real.rpow_natCast _ _
        _ ≤ (m : ℝ) ^ ⌈α⌉₊ := pow_le_pow_left₀ (abs_nonneg _) hdm _
        _ ≤ (m : ℝ) ^ ⌈α⌉₊ + 1 := by linarith
  gcongr

/-- An integrable function dominating `f ∘ Δ_k^{(r)}` for every `k` and `f ∘ Δ^{(r)}`. -/
private lemma dominate (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ]
    (hX : μ zeckAdicᶜ = 0) (hT : MeasurePreserving zeckOdometer μ μ) (r : ℕ) (f : ℤ → ℂ)
    (β : ℕ → ℝ) (hβ0 : ∀ m, 0 ≤ β m) (hβ : ∀ (d : ℤ) (m : ℕ), |d| ≤ m → ‖f d‖ ≤ β m)
    (hsum : ∀ c : ℝ, Summable fun m => β m * (c * Real.goldenRatio⁻¹ ^ m)) :
    ∃ g : (ℕ → Bool) → ℝ, Integrable g μ ∧
      ∀ᵐ x ∂μ, (∀ k, ‖f (zeckAdicTruncVariation r k x)‖ ≤ g x) ∧
        ‖f (zeckAdicVariation r x)‖ ≤ g x := by
  classical
  obtain ⟨L, hL⟩ := exists_fib_gt r
  set L0 := max (L + 2) 4 with hL0
  have hL02 : 2 ≤ L0 := by omega
  set c : ℝ := 2 ^ (L0 + 1) * Real.goldenRatio ^ (L0 + 3) with hc
  let G : (ℕ → Bool) → ENNReal := fun x =>
    ∑' m, (FirstStop L0 m).indicator (fun _ => ENNReal.ofReal (β m)) x
  have hGm : Measurable G := by
    change Measurable fun x => ∑' m, (FirstStop L0 m).indicator (fun _ => ENNReal.ofReal (β m)) x
    simp_rw [tsum_eq_iSup_sum]
    exact Measurable.iSup fun s => Finset.measurable_fun_sum s fun m _ =>
      measurable_const.indicator (measurableSet_firstStop L0 m)
  have hGint : ∫⁻ x, G x ∂μ ≠ ⊤ := by
    have hterm (m : ℕ) : ∫⁻ x, (FirstStop L0 m).indicator (fun _ => ENNReal.ofReal (β m)) x ∂μ =
        ENNReal.ofReal (β m) * μ (FirstStop L0 m) :=
      lintegral_indicator_const (measurableSet_firstStop L0 m) _
    have hle (m : ℕ) : ENNReal.ofReal (β m) * μ (FirstStop L0 m) ≤
        ENNReal.ofReal (β m * (c * Real.goldenRatio⁻¹ ^ m)) := by
      rw [ENNReal.ofReal_mul (hβ0 m)]
      gcongr
      exact (measure_mono Set.inter_subset_right).trans (measure_noStop_le μ hX hT hL02 m)
    have hnn (m : ℕ) : 0 ≤ β m * (c * Real.goldenRatio⁻¹ ^ m) := by
      have := hβ0 m
      positivity
    rw [lintegral_tsum fun m =>
      (measurable_const.indicator (measurableSet_firstStop L0 m)).aemeasurable]
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum fun m => (hterm m).le.trans (hle m))
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn (hsum c)]
    exact ENNReal.ofReal_ne_top
  refine ⟨fun x => (G x).toReal, integrable_toReal_of_lintegral_ne_top hGm.aemeasurable hGint, ?_⟩
  filter_upwards [ae_lt_top hGm hGint, ae_arbitrarily_late_stops μ hX hT] with x hxG hx
  have hex : ∃ K, L0 ≤ K ∧ x K = false ∧ x (K + 1) = false := hx.2 L0
  have hK := Nat.find_spec hex
  have hmin : ∀ j, L0 ≤ j → j < Nat.find hex → ¬(x j = false ∧ x (j + 1) = false) :=
    fun j hj hjK hs => Nat.find_min hex hjK ⟨hj, hs⟩
  have hmem : x ∈ FirstStop L0 (Nat.find hex) := ⟨⟨hK.2.1, hK.2.2⟩, hx.1, hmin⟩
  have hGK : ENNReal.ofReal (β (Nat.find hex)) ≤ G x := by
    refine le_trans ?_ (le_tsum _ (Nat.find hex))
    rw [Set.indicator_of_mem hmem]
  have hβg : β (Nat.find hex) ≤ (G x).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hxG.ne).mp hGK
  obtain ⟨hconst, hbound⟩ := stop_facts r hL hx.1 hK.1 hK.2.1 hK.2.2
  refine ⟨fun k => (hβ _ _ (hbound k)).trans hβg, ?_⟩
  rw [zeckAdicVariation_eq_of_eventually (Filter.eventually_atTop.mpr ⟨_, hconst⟩)]
  exact (hβ _ _ (hbound _)).trans hβg

/-- The empirical measures of the orbit of `0` converge to the invariant measure. -/
private lemma tendsto_empirical (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ]
    (hX : μ zeckAdicᶜ = 0) (hT : MeasurePreserving zeckOdometer μ μ) :
    Filter.Tendsto
      (fun n => (empiricalMeasure zeckOdometer (zeckAdicOfNat 0) n).toProbabilityMeasure)
      Filter.atTop (nhds (⟨μ, inferInstance⟩ : ProbabilityMeasure (ℕ → Bool))) := by
  obtain ⟨μ₀, -, huniq⟩ := zeckOdometer_uniquely_ergodic
  have hcompl (n : ℕ) : empiricalMeasure zeckOdometer (zeckAdicOfNat 0) n zeckAdicᶜ = 0 := by
    have h : ∫ y, zeckAdicᶜ.indicator 1 y ∂(empiricalMeasure zeckOdometer (zeckAdicOfNat 0) n)
        = (0 : ℝ) := by
      rw [integral_empiricalMeasure_eq_birkhoffaverage]
      simp [birkhoffAverage, birkhoffSum, zeckOdometer_iterate_zeckAdicOfNat,
        zeckAdicOfNat_mem_zeckAdic]
    rw [integral_indicator_one closed_adic.measurableSet.compl] at h
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp h
  apply tendsto_nhds_of_unique_mapClusterPt
  intro ν hν
  have hνX : (ν : Measure (ℕ → Bool)) zeckAdicᶜ = 0 := by
    obtain ⟨U, -, hUν⟩ := mapClusterPt_iff_ultrafilter.mp hν
    have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hUν closed_adic
    have hone (n : ℕ) : ((empiricalMeasure zeckOdometer (zeckAdicOfNat 0) n).toProbabilityMeasure :
        Measure (ℕ → Bool)) zeckAdic = 1 :=
      (prob_compl_eq_zero_iff closed_adic.measurableSet).mp (hcompl n)
    simp only [hone, Filter.limsup_const] at hlim
    exact (prob_compl_eq_zero_iff closed_adic.measurableSet).mpr (le_antisymm prob_le_one hlim)
  have hνT : MeasurePreserving zeckOdometer ν ν := by
    refine ⟨continuous_odometer.measurable, ?_⟩
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro g
    rw [integral_map continuous_odometer.aemeasurable g.continuous.aestronglyMeasurable]
    exact ProbabilityMeasure.integral_comp_eq_integral_of_mapClusterPt continuous_odometer hν
      (tendsto_integral_comp_sub_integral_empiricalMeasure_of_isBoundedUnder _ _ g
        (g.isBounded_range.subset (Set.range_comp_subset_range _ _)))
  have h1 := huniq ν ⟨inferInstance, hνX, hνT⟩
  have h2 := huniq μ ⟨inferInstance, hX, hT⟩
  exact Subtype.ext (h1.trans h2.symm)

/-- Averages of a bounded continuous function along the Zeckendorf digits of the integers. -/
private lemma tendsto_average (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ]
    (hX : μ zeckAdicᶜ = 0) (hT : MeasurePreserving zeckOdometer μ μ)
    (φ : BoundedContinuousFunction (ℕ → Bool) ℂ) :
    Filter.Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, φ (zeckAdicOfNat n))
      Filter.atTop (nhds (∫ x, φ x ∂μ)) := by
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp
    (tendsto_empirical μ hX hT) φ
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  refine h.congr fun n => ?_
  rw [Measure.coe_toProbabilityMeasure, integral_empiricalMeasure_eq_birkhoffaverage]
  simp [birkhoffAverage, birkhoffSum, zeckOdometer_iterate_zeckAdicOfNat, NNReal.smul_def,
    Complex.real_smul]

/-- The counting bound of the variation, summed against `|f(d) - f(d')|`. -/
private lemma count_bound (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ]
    (hX : μ zeckAdicᶜ = 0) (hT : MeasurePreserving zeckOdometer μ μ) {r : ℕ} (hr : 1 ≤ r)
    (f : ℤ → ℂ) {k N : ℕ} (hk : 2 ≤ k) (hN : 1 ≤ N)
    (he : ∫⁻ x, ENNReal.ofReal ‖f (zeckAdicTruncVariation r k x) - f (zeckAdicVariation r x)‖ ∂μ
      ≠ ⊤) :
    ∑ n ∈ Finset.range N, ‖f (zeckAdicVariation r (zeckAdicOfNat n)) -
        f (zeckAdicTruncVariation r k (zeckAdicOfNat n))‖ ≤
      N * (r * Real.goldenRatio ^ 3 * (∫⁻ x, ENNReal.ofReal
        ‖f (zeckAdicTruncVariation r k x) - f (zeckAdicVariation r x)‖ ∂μ).toReal) := by
  classical
  set P : (ℕ → Bool) → ℤ × ℤ := fun x => (zeckAdicVariation r x, zeckAdicTruncVariation r k x)
    with hP
  set H : ℤ × ℤ → ℝ := fun q => ‖f q.1 - f q.2‖ with hH
  set S := (Finset.range N).image (fun n => P (zeckAdicOfNat n))
  have hPm : Measurable P := (measurable_variation r).prodMk (measurable_truncVariation r k)
  have hA (q : ℤ × ℤ) : MeasurableSet (P ⁻¹' {q}) := hPm (measurableSet_singleton q)
  have hcount (q : ℤ × ℤ) : ((Finset.range N).filter (fun n => P (zeckAdicOfNat n) = q)).card
      ≤ (N : ℝ) * (r * Real.goldenRatio ^ 3 * μ.real (P ⁻¹' {q})) := by
    have h := (zeckAdicVariation_count_le μ hX hT (k := k) hr hN q.1 q.2).1
    have hset : (Finset.range N).filter (fun n => P (zeckAdicOfNat n) = q) =
        {n ∈ Finset.range N |
          ((Nat.zeckendorf (n + r)).length : ℤ) - (Nat.zeckendorf n).length = q.1 ∧
            zeckAdicTruncVariation r k (zeckAdicOfNat n) = q.2} := by
      apply Finset.filter_congr
      intro n _
      simp [P, Prod.ext_iff, zeckAdicVariation_zeckAdicOfNat]
    have hmeas : P ⁻¹' {q} =
        {x | zeckAdicVariation r x = q.1 ∧ zeckAdicTruncVariation r k x = q.2} := by
      ext x
      simp [P, Prod.ext_iff]
    rw [hset, hmeas]
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    rw [div_le_iff₀ hN0] at h
    simp only [Measure.real]
    linarith
  have hsum : ∑ n ∈ Finset.range N, ‖f (zeckAdicVariation r (zeckAdicOfNat n)) -
      f (zeckAdicTruncVariation r k (zeckAdicOfNat n))‖ =
      ∑ q ∈ S, ((Finset.range N).filter (fun n => P (zeckAdicOfNat n) = q)).card • H q :=
    Finset.sum_comp H (fun n => P (zeckAdicOfNat n))
  have hint : ∑ q ∈ S, H q * μ.real (P ⁻¹' {q}) ≤ (∫⁻ x, ENNReal.ofReal
      ‖f (zeckAdicTruncVariation r k x) - f (zeckAdicVariation r x)‖ ∂μ).toReal := by
    have hle : ∑ q ∈ S, ENNReal.ofReal (H q) * μ (P ⁻¹' {q}) ≤ ∫⁻ x, ENNReal.ofReal
        ‖f (zeckAdicTruncVariation r k x) - f (zeckAdicVariation r x)‖ ∂μ := by
      calc ∑ q ∈ S, ENNReal.ofReal (H q) * μ (P ⁻¹' {q})
          = ∫⁻ x, ∑ q ∈ S, (P ⁻¹' {q}).indicator (fun _ => ENNReal.ofReal (H q)) x ∂μ := by
            rw [lintegral_finsetSum _ fun q _ => measurable_const.indicator (hA q)]
            exact Finset.sum_congr rfl fun q _ => (lintegral_indicator_const (hA q) _).symm
        _ ≤ _ := by
            apply lintegral_mono
            intro x
            have hq : ∀ q ∈ S, (P ⁻¹' {q}).indicator (fun _ => ENNReal.ofReal (H q)) x =
                if P x = q then ENNReal.ofReal (H q) else 0 := by
              intro q _
              by_cases h : P x = q <;> simp [h]
            dsimp only
            rw [Finset.sum_congr rfl hq, Finset.sum_ite_eq]
            split_ifs
            · simp [H, P, norm_sub_rev]
            · exact zero_le
    have h := ENNReal.toReal_mono he hle
    rw [ENNReal.toReal_sum fun q _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (measure_ne_top _ _)] at h
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun q _ => ?_)) h
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _), Measure.real]
  rw [hsum]
  calc ∑ q ∈ S, ((Finset.range N).filter (fun n => P (zeckAdicOfNat n) = q)).card • H q
      ≤ ∑ q ∈ S, ((N : ℝ) * (r * Real.goldenRatio ^ 3 * μ.real (P ⁻¹' {q}))) * H q := by
        refine Finset.sum_le_sum fun q _ => ?_
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hcount q) (norm_nonneg _)
    _ = N * (r * Real.goldenRatio ^ 3 * ∑ q ∈ S, H q * μ.real (P ⁻¹' {q})) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ _ := by gcongr

end Helpers

/-- **Ergodic averages of the variation for functions of polynomial growth.** Let $\mathbb{X}$ be
the set of Zeckendorf-adic integers, $T$ the Zeckendorf odometer, and $\mathbb{P}$ a
$T$-invariant probability measure on binary sequences with $\mathbb{P}(\mathbb{X}^c) = 0$. Let
$s(n)$ be the number of terms in the Zeckendorf representation of $n \in \mathbb{N}$, let
$r \ge 1$, and let $\Delta^{(r)}$ and $\Delta_k^{(r)}$ be the variation and the truncated
variation on binary sequences. Let $f : \mathbb{Z} \to \mathbb{C}$ and let $\alpha \ge 1$ and
$C > 0$ be reals with $|f(n)| \le C|n|^\alpha + |f(0)|$ for all $n \in \mathbb{Z}$. Then
$f \circ \Delta^{(r)}$ is $\mathbb{P}$-integrable,
$$\frac{1}{N} \sum_{n=0}^{N-1} f\bigl(s(n + r) - s(n)\bigr)
\to \int f \circ \Delta^{(r)}\,d\mathbb{P}$$
as $N \to \infty$, and
$\int f \circ \Delta_k^{(r)}\,d\mathbb{P} \to \int f \circ \Delta^{(r)}\,d\mathbb{P}$
as $k \to \infty$.

Source: Yohan Hosten, *On the Variation of the Sum of Digits in the Zeckendorf Representation:
An Algorithm to Compute the Distribution and Mixing Properties*, Journal of Integer Sequences 27
(2024), Article 24.3.2, Proposition 23 (`jis-2024-24.3.2-prop-23`). -/
public theorem zeckAdicVariation_ergodic_average_of_growth (μ : Measure (ℕ → Bool))
    [IsProbabilityMeasure μ] (hX : μ zeckAdicᶜ = 0) (hT : MeasurePreserving zeckOdometer μ μ)
    {r : ℕ} (hr : 1 ≤ r) (f : ℤ → ℂ) {α C : ℝ} (hα : 1 ≤ α) (hC : 0 < C)
    (hf : ∀ n : ℤ, ‖f n‖ ≤ C * |(n : ℝ)| ^ α + ‖f 0‖) :
    Integrable (fun x => f (zeckAdicVariation r x)) μ ∧
      Filter.Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N,
          f (((Nat.zeckendorf (n + r)).length : ℤ) - (Nat.zeckendorf n).length))
        Filter.atTop (nhds (∫ x, f (zeckAdicVariation r x) ∂μ)) ∧
      Filter.Tendsto (fun k => ∫ x, f (zeckAdicTruncVariation r k x) ∂μ) Filter.atTop
        (nhds (∫ x, f (zeckAdicVariation r x) ∂μ))
    := by
  have hα0 : 0 ≤ α := by linarith
  have hρ0 : 0 ≤ Real.goldenRatio⁻¹ := inv_nonneg.mpr Real.goldenRatio_pos.le
  have hρ1 : Real.goldenRatio⁻¹ < 1 := inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio
  have hsum (c : ℝ) : Summable fun m : ℕ =>
      (C * ((m : ℝ) ^ ⌈α⌉₊ + 1) + ‖f 0‖) * (c * Real.goldenRatio⁻¹ ^ m) := by
    have hs1 := (summable_pow_mul_geometric_of_norm_lt_one ⌈α⌉₊
      (by rwa [Real.norm_eq_abs, abs_of_nonneg hρ0])).mul_left (C * c)
    have hs2 := (summable_geometric_of_lt_one hρ0 hρ1).mul_left ((C + ‖f 0‖) * c)
    exact (hs1.add hs2).congr fun m => by ring
  obtain ⟨g, hg, hgb⟩ := dominate μ hX hT r f (fun m => C * ((m : ℝ) ^ ⌈α⌉₊ + 1) + ‖f 0‖)
    (fun m => add_nonneg (mul_nonneg hC.le (by positivity)) (norm_nonneg _))
    (fun _ _ hd => norm_le_beta f hα0 hC.le hf hd) hsum
  have hmeas (k : ℕ) : AEStronglyMeasurable (fun x => f (zeckAdicTruncVariation r k x)) μ :=
    ((measurable_of_countable f).comp (measurable_truncVariation r k)).aestronglyMeasurable
  have hlim : ∀ᵐ x ∂μ, Filter.Tendsto (fun k => f (zeckAdicTruncVariation r k x))
      Filter.atTop (nhds (f (zeckAdicVariation r x))) :=
    (ae_stabilization μ hX hT r).mono fun x hx => tendsto_comp_truncVariation r f x hx
  have hbound (k : ℕ) : ∀ᵐ x ∂μ, ‖f (zeckAdicTruncVariation r k x)‖ ≤ g x :=
    hgb.mono fun x hx => hx.1 k
  have hthird := tendsto_integral_of_dominated_convergence g hmeas hg hbound hlim
  refine ⟨hg.mono' (measurable_comp_variation r f).aestronglyMeasurable
    (hgb.mono fun x hx => hx.2), ?_, hthird⟩
  set I := ∫ x, f (zeckAdicVariation r x) ∂μ
  set e : ℕ → ENNReal := fun k => ∫⁻ x, ENNReal.ofReal
    ‖f (zeckAdicTruncVariation r k x) - f (zeckAdicVariation r x)‖ ∂μ with he_def
  have he : Filter.Tendsto e Filter.atTop (nhds 0) :=
    tendsto_lintegral_norm_of_dominated_convergence hmeas hg.hasFiniteIntegral hbound hlim
  have he' : Filter.Tendsto (fun k => r * Real.goldenRatio ^ 3 * (e k).toReal) Filter.atTop
      (nhds 0) := by
    simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp he).const_mul
      (r * Real.goldenRatio ^ 3)
  have hb (k : ℕ) : Filter.Tendsto (fun N : ℕ => (N : ℂ)⁻¹ *
      ∑ n ∈ Finset.range N, f (zeckAdicTruncVariation r k (zeckAdicOfNat n))) Filter.atTop
      (nhds (∫ x, f (zeckAdicTruncVariation r k x) ∂μ)) :=
    tendsto_average μ hX hT (BoundedContinuousFunction.mkOfCompact
      ⟨fun x => f (zeckAdicTruncVariation r k x),
        continuous_of_discreteTopology.comp (continuous_truncVariation r k)⟩)
  have ha : (fun N : ℕ => (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N,
      f (((Nat.zeckendorf (n + r)).length : ℤ) - (Nat.zeckendorf n).length)) =
      fun N : ℕ => (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N,
        f (zeckAdicVariation r (zeckAdicOfNat n)) := by
    simp only [zeckAdicVariation_zeckAdicOfNat]
  rw [ha, Metric.tendsto_atTop]
  intro ε hε
  have hev : ∀ᶠ k in Filter.atTop, 2 ≤ k ∧ e k < ⊤ ∧
      r * Real.goldenRatio ^ 3 * (e k).toReal < ε / 3 ∧
      dist (∫ x, f (zeckAdicTruncVariation r k x) ∂μ) I < ε / 3 :=
    (Filter.eventually_ge_atTop 2).and ((he.eventually (gt_mem_nhds ENNReal.zero_lt_top)).and
      ((he'.eventually (gt_mem_nhds (by positivity))).and
        (hthird.eventually (Metric.ball_mem_nhds _ (by positivity)))))
  obtain ⟨k, hk2, hkt, hke, hkI⟩ := hev.exists
  obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.mp (hb k) (ε / 3) (by positivity)
  refine ⟨max N0 1, fun N hN => ?_⟩
  have h1 := hN0 N (le_of_max_le_left hN)
  have hN1 : 1 ≤ N := le_of_max_le_right hN
  have h2 : dist ((N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, f (zeckAdicVariation r (zeckAdicOfNat n)))
      ((N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, f (zeckAdicTruncVariation r k (zeckAdicOfNat n))) ≤
      r * Real.goldenRatio ^ 3 * (e k).toReal := by
    rw [dist_eq_norm, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv,
      Complex.norm_natCast]
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
    rw [inv_mul_le_iff₀ hNpos]
    exact (norm_sum_le _ _).trans (count_bound μ hX hT hr f hk2 hN1 hkt.ne)
  calc dist ((N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, f (zeckAdicVariation r (zeckAdicOfNat n))) I
      ≤ dist ((N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, f (zeckAdicVariation r (zeckAdicOfNat n)))
          ((N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, f (zeckAdicTruncVariation r k (zeckAdicOfNat n))) +
        dist ((N : ℂ)⁻¹ * ∑ n ∈ Finset.range N,
          f (zeckAdicTruncVariation r k (zeckAdicOfNat n)))
          (∫ x, f (zeckAdicTruncVariation r k x) ∂μ) +
        dist (∫ x, f (zeckAdicTruncVariation r k x) ∂μ) I := dist_triangle4 _ _ _ _
    _ < ε := by linarith

end

end MetaMathlibExt
