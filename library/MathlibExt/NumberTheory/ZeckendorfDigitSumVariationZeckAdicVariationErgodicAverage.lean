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
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Dynamics.Ergodic.EmpiricalMeasure
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Ergodic theorem for the Zeckendorf digit-sum variation

This file proves `zeckAdicVariation_ergodic_average`, Proposition 28 of Yohan Hosten, *On the
Variation of the Sum of Digits in the Zeckendorf Representation: An Algorithm to Compute the
Distribution and Mixing Properties*, Journal of Integer Sequences 27 (2024), Article 24.3.2.
Let `ℙ` be a `T`-invariant probability measure on `ℕ → Bool` carried by the Zeckendorf-adic
integers `𝕏`, let `r ≥ 1`, and let `f : ℤ → ℂ` with `f ∘ Δ^{(r)}` integrable. Then the averages
`N⁻¹ ∑_{n < N} f(s(n + r) - s(n))` converge to `∫ f(Δ^{(r)}) dℙ`.

The proof has four steps.

* The empirical measures of the orbit of `0` under the odometer `T` converge to `ℙ`. The space
  of probability measures on `ℕ → Bool` is compact. Every cluster point is `T`-invariant, and it
  vanishes off `𝕏` because the complement of `𝕏` is a union of clopen sets that miss the orbit.
  By unique ergodicity the cluster point is `ℙ`. So the proportion of `n < N` with `i(n)` in a
  clopen set `C` tends to `ℙ(C)`.
* The truncated variation `Δ_k^{(r)}` depends only on finitely many digits. If `x ∈ 𝕏` has two
  zeros at indices `ℓ + 2` and `ℓ + 3`, where `r < F_{ℓ+1}`, then `Δ^{(r)}(x) = Δ_k^{(r)}(x)` for
  every `k ≥ ℓ + 2`. The points of `𝕏` with no such pair of zeros up to a given index form a
  clopen set. Its measure tends to `0` because `ℙ` has no atoms, which follows from the cylinder
  masses.
* Together these give, for every `d`, that the density of `{n : s(n + r) - s(n) = d}` is
  `ℙ(Δ^{(r)} = d)`.
* By `zeckAdicVariation_count_le` the proportions are at most `r φ³ ℙ(Δ^{(r)} = d)`. Since
  `f ∘ Δ^{(r)}` is integrable, this bound is summable against `|f|`, and dominated convergence
  for series gives the result.
-/

namespace MetaMathlibExt

@[expose] public section

section Helpers

open MeasureTheory Filter Topology
open scoped Finset BoundedContinuousFunction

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

/-- Digit `k` of `T x` depends only on the digits of `x` up to index `k + 1`. -/
private lemma odometer_local {x y : ℕ → Bool} {k : ℕ} (h : ∀ j ≤ k + 1, x j = y j) :
    zeckOdometer x k = zeckOdometer y k := by
  have hs (i : ℕ) (hi : i ≤ k) : (2 ≤ i ∧ x i = false ∧ x (i + 1) = false) ↔
      (2 ≤ i ∧ y i = false ∧ y (i + 1) = false) := by
    rw [h i (by omega), h (i + 1) (by omega)]
  apply Bool.eq_iff_iff.mpr
  rw [zeckOdometer_apply_eq_true_iff, zeckOdometer_apply_eq_true_iff, hs k le_rfl, h k (by omega)]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, i, hi, h2⟩)
    · exact Or.inl ⟨h1, fun i hi => (hs i hi.le).not.mp (h2 i hi)⟩
    · exact Or.inr ⟨h1, i, hi, (hs i hi.le).mp h2⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, i, hi, h2⟩)
    · exact Or.inl ⟨h1, fun i hi => (hs i hi.le).not.mpr (h2 i hi)⟩
    · exact Or.inr ⟨h1, i, hi, (hs i hi.le).mpr h2⟩

/-- Digit `k` of `T^r x` depends only on the digits of `x` up to index `k + r`. -/
private lemma iterate_local (r : ℕ) {x y : ℕ → Bool} {k : ℕ} (h : ∀ j ≤ k + r, x j = y j) :
    zeckOdometer^[r] x k = zeckOdometer^[r] y k := by
  induction r generalizing x y with
  | zero => exact h k (by omega)
  | succ r ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih fun j hj => odometer_local fun i hi => h i (by omega)

/-- The truncated variation of order `k` depends only on the digits up to index `k + r`. -/
private lemma trunc_local {r k : ℕ} {x y : ℕ → Bool} (h : ∀ j < k + r + 1, x j = y j) :
    zeckAdicTruncVariation r k x = zeckAdicTruncVariation r k y := by
  unfold zeckAdicTruncVariation
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_Icc] at hi
    rw [iterate_local r fun j hj => h j (by omega)]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_Icc] at hi
    rw [h i (by omega)]

/-- A set of digit sequences that depends only on the digits below `M` is clopen. -/
private lemma isClopen_of_local {S : Set (ℕ → Bool)} (M : ℕ)
    (h : ∀ x y : ℕ → Bool, (∀ i < M, x i = y i) → x ∈ S → y ∈ S) : IsClopen S := by
  let p : (ℕ → Bool) → Fin M → Bool := fun x i => x i
  have hS : S = p ⁻¹' (p '' S) := by
    ext y
    constructor
    · intro hy
      exact ⟨y, hy, rfl⟩
    · rintro ⟨x, hx, hxy⟩
      exact h x y (fun i hi => congrFun hxy ⟨i, hi⟩) hx
  rw [hS]
  exact (isClopen_discrete _).preimage (continuous_pi fun i => continuous_apply _)

private lemma isClopen_trunc (r k : ℕ) (d : ℤ) :
    IsClopen {x : ℕ → Bool | zeckAdicTruncVariation r k x = d} :=
  isClopen_of_local (k + r + 1) fun _ _ h hx => (trunc_local h).symm.trans hx

/-- Two zeros above the carries of `r` fix the variation at every later order. -/
private lemma variation_eq_trunc {r ℓ m : ℕ} {x : ℕ → Bool} (hx : x ∈ zeckAdic) (hℓ : 2 ≤ ℓ)
    (hr : r < Nat.fib (ℓ + 1)) (h2 : x (ℓ + 2) = false) (h3 : x (ℓ + 3) = false)
    (hm : ℓ + 2 ≤ m) : zeckAdicVariation r x = zeckAdicTruncVariation r m x := by
  have hstab : ∀ k, ℓ + 2 ≤ k →
      zeckAdicTruncVariation r k x = zeckAdicTruncVariation r (ℓ + 2) x := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      rw [zeckAdicTruncVariation_succ r x (by omega),
        zeckOdometer_iterate_high_digits hx hℓ hr h2 h3 (k + 1) (by omega), ih]
      ring
  apply zeckAdicVariation_eq_of_eventually
  rw [Filter.eventually_atTop]
  exact ⟨m, fun k hk => (hstab k (by omega)).trans (hstab m hm).symm⟩

private lemma measurable_variation (r : ℕ) : Measurable (zeckAdicVariation r) := by
  refine measurable_to_countable' fun d => ?_
  have hev (e : ℤ) :
      MeasurableSet {x : ℕ → Bool | ∀ᶠ k in atTop, zeckAdicTruncVariation r k x = e} := by
    have : {x : ℕ → Bool | ∀ᶠ k in atTop, zeckAdicTruncVariation r k x = e} =
        ⋃ K : ℕ, ⋂ k : ℕ, ⋂ (_ : K ≤ k), {x | zeckAdicTruncVariation r k x = e} := by
      ext x
      simp [Filter.eventually_atTop]
    rw [this]
    exact MeasurableSet.iUnion fun K => MeasurableSet.iInter fun k =>
      MeasurableSet.iInter fun _ => (isClopen_trunc r k e).isOpen.measurableSet
  have hex : MeasurableSet
      {x : ℕ → Bool | ∃ e, ∀ᶠ k in atTop, zeckAdicTruncVariation r k x = e} := by
    have : {x : ℕ → Bool | ∃ e, ∀ᶠ k in atTop, zeckAdicTruncVariation r k x = e} =
        ⋃ e : ℤ, {x | ∀ᶠ k in atTop, zeckAdicTruncVariation r k x = e} := by
      ext x
      simp
    rw [this]
    exact MeasurableSet.iUnion hev
  have heq : zeckAdicVariation r ⁻¹' {d} =
      {x | ∀ᶠ k in atTop, zeckAdicTruncVariation r k x = d} ∪
        ({x | ∃ e, ∀ᶠ k in atTop, zeckAdicTruncVariation r k x = e}ᶜ ∩ {_x | d = 0}) := by
    ext x
    change zeckAdicVariation r x = d ↔ (∀ᶠ k in atTop, zeckAdicTruncVariation r k x = d) ∨
      ((¬∃ e, ∀ᶠ k in atTop, zeckAdicTruncVariation r k x = e) ∧ d = 0)
    by_cases h : ∃ e, ∀ᶠ k in atTop, zeckAdicTruncVariation r k x = e
    · obtain ⟨e, he⟩ := h
      rw [zeckAdicVariation_eq_of_eventually he]
      constructor
      · rintro rfl
        exact Or.inl he
      · rintro (h' | ⟨h', -⟩)
        · obtain ⟨k, hk1, hk2⟩ := (he.and h').exists
          exact hk1.symm.trans hk2
        · exact absurd ⟨e, he⟩ h'
    · have h0 : zeckAdicVariation r x = 0 := by
        unfold zeckAdicVariation
        split
        · next h' => exact absurd h' h
        · rfl
      rw [h0]
      constructor
      · rintro rfl
        exact Or.inr ⟨h, rfl⟩
      · rintro (h' | ⟨-, h'⟩)
        · exact absurd ⟨d, h'⟩ h
        · exact h'.symm
  rw [heq]
  exact (hev d).union (hex.compl.inter (MeasurableSet.const _))

/-- The digit sequences without two zeros at indices `ℓ + 2`, `ℓ + 3` for `ℓ₀ ≤ ℓ ≤ m`. -/
private def bad (ℓ₀ m : ℕ) : Set (ℕ → Bool) :=
  {x | ∀ ℓ, ℓ₀ ≤ ℓ → ℓ ≤ m → ¬(x (ℓ + 2) = false ∧ x (ℓ + 3) = false)}

private lemma isClopen_bad (ℓ₀ m : ℕ) : IsClopen (bad ℓ₀ m) :=
  isClopen_of_local (m + 4) fun x y h hx ℓ h1 h2 => by
    rw [← h (ℓ + 2) (by omega), ← h (ℓ + 3) (by omega)]
    exact hx ℓ h1 h2

/-- An invariant measure carried by `𝕏` has no atoms. -/
private lemma measure_singleton_eq_zero (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ]
    (hX : μ zeckAdicᶜ = 0) (hT : MeasurePreserving zeckOdometer μ μ) (y : ℕ → Bool) :
    μ {y} = 0 := by
  by_cases hy : y ∈ zeckAdic
  · have hle (n : ℕ) : μ {y} ≤ ENNReal.ofReal (Real.goldenRatio⁻¹ ^ n) := by
      have hc := zeckOdometer_invariant_measure_cylinder μ hX hT (ℓ := n + 2) (by omega) hy
      calc μ {y} ≤ μ {x | ∀ i, 2 ≤ i → i ≤ n + 2 → x i = y i} :=
            measure_mono fun x hx _ _ _ => by rw [Set.mem_singleton_iff.mp hx]
        _ = _ := hc
        _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          rw [one_div, ← inv_pow]
          apply pow_le_pow_of_le_one (inv_pos.mpr Real.goldenRatio_pos).le
            (inv_le_one_of_one_le₀ Real.one_lt_goldenRatio.le)
          split_ifs <;> omega
    have ht : Tendsto (fun n : ℕ => ENNReal.ofReal (Real.goldenRatio⁻¹ ^ n)) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one
        (inv_pos.mpr Real.goldenRatio_pos).le (inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio))
    exact le_antisymm (ge_of_tendsto' ht hle) zero_le
  · exact measure_mono_null (Set.singleton_subset_iff.mpr hy) hX

private lemma tendsto_bad (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ]
    (hX : μ zeckAdicᶜ = 0) (hT : MeasurePreserving zeckOdometer μ μ) (ℓ₀ : ℕ) :
    Tendsto (fun m => μ.real (bad ℓ₀ m)) atTop (𝓝 0) := by
  have : NullSingletonClass μ := ⟨measure_singleton_eq_zero μ hX hT⟩
  have hanti : Antitone (bad ℓ₀) := fun _ _ hmm' _ hx ℓ h1 h2 => hx ℓ h1 (h2.trans hmm')
  have hlim := tendsto_measure_iInter_atTop (μ := μ)
    (fun m => (isClopen_bad ℓ₀ m).isOpen.measurableSet.nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  have alt : ∀ z ∈ zeckAdic, z ∈ (⋂ m, bad ℓ₀ m) → ∀ i, ℓ₀ + 2 ≤ i → z (i + 1) = !z i := by
    intro z hz hzb i hi
    cases hzi : z i
    · have h := Set.mem_iInter.mp hzb i (i - 2) (by omega) (by omega)
      rw [show i - 2 + 2 = i by omega, show i - 2 + 3 = i + 1 by omega, hzi] at h
      simpa using h
    · have h := (hz.2.2 i).resolve_left (by simp [hzi])
      simpa using h
  have hfin : (zeckAdic ∩ ⋂ m, bad ℓ₀ m).Finite := by
    let p : (ℕ → Bool) → Fin (ℓ₀ + 3) → Bool := fun x i => x i
    refine Set.Finite.of_finite_image (f := p) (Set.toFinite _) ?_
    rintro x ⟨hx, hxb⟩ y ⟨hy, hyb⟩ hxy
    funext j
    induction j with
    | zero => exact congrFun hxy ⟨0, by omega⟩
    | succ j ih =>
      by_cases hj : j + 1 < ℓ₀ + 3
      · exact congrFun hxy ⟨j + 1, hj⟩
      · rw [alt x hx hxb j (by omega), alt y hy hyb j (by omega), ih]
  have hnull : μ (⋂ m, bad ℓ₀ m) = 0 := by
    apply measure_mono_null (t := zeckAdicᶜ ∪ (zeckAdic ∩ ⋂ m, bad ℓ₀ m))
    · intro x hx
      by_cases h : x ∈ zeckAdic
      · exact Or.inr ⟨h, hx⟩
      · exact Or.inl h
    · exact measure_union_null hX (hfin.measure_zero μ)
  rw [hnull] at hlim
  have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
  rw [ENNReal.toReal_zero] at h
  exact h.congr fun m => rfl

/-- **Equidistribution of the orbit of `0`.** The proportion of `n < N` whose digit sequence lies
in a clopen set `C` tends to the invariant measure of `C`. -/
private lemma tendsto_freq (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ]
    (hX : μ zeckAdicᶜ = 0) (hT : MeasurePreserving zeckOdometer μ μ)
    {C : Set (ℕ → Bool)} [DecidablePred (· ∈ C)] (hC : IsClopen C) :
    Tendsto (fun N : ℕ => (#{n ∈ Finset.range N | zeckAdicOfNat n ∈ C} : ℝ) / N) atTop
      (𝓝 (μ.real C)) := by
  have hcont := continuous_odometer
  let u : ℕ → ProbabilityMeasure (ℕ → Bool) := fun n =>
    ⟨empiricalMeasure zeckOdometer (zeckAdicOfNat 0) n, inferInstance⟩
  let P : ProbabilityMeasure (ℕ → Bool) := ⟨μ, inferInstance⟩
  have hint (g : (ℕ → Bool) →ᵇ ℝ) (n : ℕ) : ∫ y, g y ∂(u n : Measure (ℕ → Bool)) =
      ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), g (zeckAdicOfNat k) := by
    change ∫ y, g y ∂(empiricalMeasure zeckOdometer (zeckAdicOfNat 0) n) = _
    rw [integral_empiricalMeasure_eq_birkhoffaverage]
    simp [birkhoffAverage, birkhoffSum, zeckOdometer_iterate_zeckAdicOfNat, NNReal.smul_def]
  have hnull (ν : ProbabilityMeasure (ℕ → Bool)) (hν : MapClusterPt ν atTop u)
      (O : Set (ℕ → Bool)) (hO : IsClopen O) (hn : ∀ n, zeckAdicOfNat n ∉ O) :
      (ν : Measure (ℕ → Bool)) O = 0 := by
    obtain ⟨U, -, hU⟩ := mapClusterPt_iff_ultrafilter.mp hν
    have h1 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hU
      (BoundedContinuousFunction.indicator O hO)
    have h2 (t : ℕ) : ∫ y, BoundedContinuousFunction.indicator O hO y
        ∂(u t : Measure (ℕ → Bool)) = 0 := by
      rw [hint]
      simp [hn]
    simp only [h2] at h1
    have h3 := tendsto_nhds_unique h1 tendsto_const_nhds
    simp only [BoundedContinuousFunction.indicator_apply] at h3
    rw [integral_indicator_one hO.isOpen.measurableSet, measureReal_def,
      ENNReal.toReal_eq_zero_iff] at h3
    exact h3.resolve_right (measure_ne_top _ _)
  have hlim : Tendsto u atTop (𝓝 P) := by
    apply tendsto_nhds_of_unique_mapClusterPt
    intro ν hν
    have hmap : (ν : Measure (ℕ → Bool)).map zeckOdometer = ν := by
      apply ext_of_forall_integral_eq_of_IsFiniteMeasure
      intro g
      rw [integral_map hcont.measurable.aemeasurable g.continuous.aestronglyMeasurable]
      exact ProbabilityMeasure.integral_comp_eq_integral_of_mapClusterPt hcont hν (g := g)
        (tendsto_integral_comp_sub_integral_empiricalMeasure_of_isBoundedUnder zeckOdometer
          (zeckAdicOfNat 0) g (g.isBounded_range.subset (Set.range_comp_subset_range _ _)))
    have hbit (i : ℕ) : IsClopen {x : ℕ → Bool | x i = true} :=
      (isClopen_discrete {true}).preimage (continuous_apply i)
    have hsub : zeckAdicᶜ ⊆ {x | x 0 = true} ∪ {x | x 1 = true} ∪
        ⋃ k, {x | x k = true} ∩ {x | x (k + 1) = true} := by
      intro x hx
      by_cases h0 : x 0 = true
      · exact Or.inl (Or.inl h0)
      by_cases h1 : x 1 = true
      · exact Or.inl (Or.inr h1)
      have : ∃ k, x k = true ∧ x (k + 1) = true := by
        by_contra hne
        apply hx
        refine ⟨by simpa using h0, by simpa using h1, fun k => ?_⟩
        cases hk : x k
        · exact Or.inl rfl
        · cases hk1 : x (k + 1)
          · exact Or.inr rfl
          · exact absurd ⟨k, hk, hk1⟩ hne
      obtain ⟨k, hk⟩ := this
      exact Or.inr (Set.mem_iUnion.mpr ⟨k, hk⟩)
    have hXν : (ν : Measure (ℕ → Bool)) zeckAdicᶜ = 0 := by
      refine measure_mono_null hsub (measure_union_null (measure_union_null ?_ ?_)
        (measure_iUnion_null fun k => ?_))
      · refine hnull ν hν _ (hbit 0) fun n h => ?_
        change zeckAdicOfNat n 0 = true at h
        simp [(zeckAdicOfNat_mem_zeckAdic n).1] at h
      · refine hnull ν hν _ (hbit 1) fun n h => ?_
        change zeckAdicOfNat n 1 = true at h
        simp [(zeckAdicOfNat_mem_zeckAdic n).2.1] at h
      · refine hnull ν hν _ ((hbit k).inter (hbit (k + 1))) fun n h => ?_
        obtain ⟨h1, h2⟩ := h
        change zeckAdicOfNat n k = true at h1
        change zeckAdicOfNat n (k + 1) = true at h2
        rcases (zeckAdicOfNat_mem_zeckAdic n).2.2 k with h' | h'
        · simp [h'] at h1
        · simp [h'] at h2
    have hmp : MeasurePreserving zeckOdometer (ν : Measure (ℕ → Bool)) ν :=
      ⟨hcont.measurable, hmap⟩
    exact Subtype.ext (zeckOdometer_uniquely_ergodic.unique ⟨ν.2, hXν, hmp⟩
      ⟨inferInstance, hX, hT⟩)
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim
    (BoundedContinuousFunction.indicator C hC)
  have hP : ∫ y, BoundedContinuousFunction.indicator C hC y ∂(P : Measure (ℕ → Bool)) =
      μ.real C := by
    simp only [BoundedContinuousFunction.indicator_apply]
    exact integral_indicator_one hC.isOpen.measurableSet
  rw [hP] at h
  refine (tendsto_add_atTop_iff_nat 1).mp (h.congr fun n => ?_)
  rw [hint, Finset.natCast_card_filter, div_eq_inv_mul]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [BoundedContinuousFunction.indicator_apply, Set.indicator_apply, Pi.one_apply]

private lemma measureReal_le_add_of_subset (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ]
    (hX : μ zeckAdicᶜ = 0) {S T U : Set (ℕ → Bool)} (h : S ⊆ T ∪ U ∪ zeckAdicᶜ) :
    μ.real S ≤ μ.real T + μ.real U := by
  have h0 : μ.real zeckAdicᶜ = 0 := by simp [measureReal_def, hX]
  calc μ.real S ≤ μ.real (T ∪ U ∪ zeckAdicᶜ) := measureReal_mono h
    _ ≤ μ.real (T ∪ U) + μ.real zeckAdicᶜ := measureReal_union_le _ _
    _ ≤ μ.real T + μ.real U := by
      rw [h0, add_zero]
      exact measureReal_union_le _ _

/-- **Densities of the variation.** The density of `{n : s(n + r) - s(n) = d}` is the invariant
measure of `{Δ^{(r)} = d}`. -/
private lemma tendsto_density (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ]
    (hX : μ zeckAdicᶜ = 0) (hT : MeasurePreserving zeckOdometer μ μ) (r : ℕ) (d : ℤ) :
    Tendsto (fun N : ℕ => (#{n ∈ Finset.range N |
        ((Nat.zeckendorf (n + r)).length : ℤ) - (Nat.zeckendorf n).length = d} : ℝ) / N)
      atTop (𝓝 (μ.real {x | zeckAdicVariation r x = d})) := by
  classical
  have hℓ₀ : r < Nat.fib (r + 2 + 1) := by
    have := Nat.le_fib_add_one (r + 2 + 1)
    omega
  have hgood (m : ℕ) (x : ℕ → Bool) (hx : x ∈ zeckAdic) (hb : x ∉ bad (r + 2) m) :
      zeckAdicVariation r x = zeckAdicTruncVariation r (m + 2) x := by
    have hb' : ∃ ℓ, r + 2 ≤ ℓ ∧ ℓ ≤ m ∧ x (ℓ + 2) = false ∧ x (ℓ + 3) = false := by
      by_contra hne
      exact hb fun ℓ h1 h2 h => hne ⟨ℓ, h1, h2, h⟩
    obtain ⟨ℓ, h1, h2, h3, h4⟩ := hb'
    exact variation_eq_trunc hx (by omega) (hℓ₀.trans_le (Nat.fib_mono (by omega))) h3 h4
      (by omega)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := ((tendsto_bad μ hX hT (r + 2)).eventually
    (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 4))).exists
  change μ.real (bad (r + 2) m) < ε / 4 at hm
  have hD := tendsto_freq μ hX hT (isClopen_trunc r (m + 2) d)
  have hE := tendsto_freq μ hX hT (isClopen_bad (r + 2) m)
  rw [Metric.tendsto_atTop] at hD hE
  obtain ⟨N₁, hN₁⟩ := hD (ε / 4) (by linarith)
  obtain ⟨N₂, hN₂⟩ := hE (ε / 4) (by linarith)
  refine ⟨max 1 (max N₁ N₂), fun N hN => ?_⟩
  have hNpos : (0 : ℝ) < N := by
    have : 1 ≤ N := le_of_max_le_left hN
    exact_mod_cast this
  have h1 := hN₁ N (le_trans (le_max_left _ _) (le_of_max_le_right hN))
  have h2 := hN₂ N (le_trans (le_max_right _ _) (le_of_max_le_right hN))
  have hAD : ((#{n ∈ Finset.range N |
        ((Nat.zeckendorf (n + r)).length : ℤ) - (Nat.zeckendorf n).length = d} : ℕ) : ℝ) ≤
      (#{n ∈ Finset.range N |
        zeckAdicOfNat n ∈ {x | zeckAdicTruncVariation r (m + 2) x = d}} : ℕ) +
      (#{n ∈ Finset.range N | zeckAdicOfNat n ∈ bad (r + 2) m} : ℕ) := by
    rw [← Nat.cast_add, Nat.cast_le]
    refine (Finset.card_le_card fun n hn => ?_).trans (Finset.card_union_le _ _)
    rw [Finset.mem_filter] at hn
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases hb : zeckAdicOfNat n ∈ bad (r + 2) m
    · exact Or.inr ⟨hn.1, hb⟩
    · refine Or.inl ⟨hn.1, ?_⟩
      change zeckAdicTruncVariation r (m + 2) (zeckAdicOfNat n) = d
      rw [← hgood m _ (zeckAdicOfNat_mem_zeckAdic n) hb, zeckAdicVariation_zeckAdicOfNat]
      exact hn.2
  have hDA : ((#{n ∈ Finset.range N |
        zeckAdicOfNat n ∈ {x | zeckAdicTruncVariation r (m + 2) x = d}} : ℕ) : ℝ) ≤
      (#{n ∈ Finset.range N |
        ((Nat.zeckendorf (n + r)).length : ℤ) - (Nat.zeckendorf n).length = d} : ℕ) +
      (#{n ∈ Finset.range N | zeckAdicOfNat n ∈ bad (r + 2) m} : ℕ) := by
    rw [← Nat.cast_add, Nat.cast_le]
    refine (Finset.card_le_card fun n hn => ?_).trans (Finset.card_union_le _ _)
    rw [Finset.mem_filter] at hn
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases hb : zeckAdicOfNat n ∈ bad (r + 2) m
    · exact Or.inr ⟨hn.1, hb⟩
    · refine Or.inl ⟨hn.1, ?_⟩
      have h' : zeckAdicTruncVariation r (m + 2) (zeckAdicOfNat n) = d := hn.2
      rw [← hgood m _ (zeckAdicOfNat_mem_zeckAdic n) hb, zeckAdicVariation_zeckAdicOfNat] at h'
      exact h'
  have hAD' := (div_le_div_iff_of_pos_right hNpos).mpr hAD
  have hDA' := (div_le_div_iff_of_pos_right hNpos).mpr hDA
  rw [add_div] at hAD' hDA'
  have hmA : μ.real {x | zeckAdicVariation r x = d} ≤
      μ.real {x | zeckAdicTruncVariation r (m + 2) x = d} + μ.real (bad (r + 2) m) := by
    refine measureReal_le_add_of_subset μ hX fun x hx => ?_
    by_cases hxX : x ∈ zeckAdic
    · by_cases hb : x ∈ bad (r + 2) m
      · exact Or.inl (Or.inr hb)
      · refine Or.inl (Or.inl ?_)
        change zeckAdicTruncVariation r (m + 2) x = d
        rw [← hgood m x hxX hb]
        exact hx
    · exact Or.inr hxX
  have hmD : μ.real {x | zeckAdicTruncVariation r (m + 2) x = d} ≤
      μ.real {x | zeckAdicVariation r x = d} + μ.real (bad (r + 2) m) := by
    refine measureReal_le_add_of_subset μ hX fun x hx => ?_
    by_cases hxX : x ∈ zeckAdic
    · by_cases hb : x ∈ bad (r + 2) m
      · exact Or.inl (Or.inr hb)
      · refine Or.inl (Or.inl ?_)
        change zeckAdicVariation r x = d
        rw [hgood m x hxX hb]
        exact hx
    · exact Or.inr hxX
  have hE0 : 0 ≤ μ.real (bad (r + 2) m) := measureReal_nonneg
  rw [Real.dist_eq, abs_lt] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end Helpers

open MeasureTheory

/-- **Ergodic theorem for the Zeckendorf digit-sum variation.** Let $\mu$ be a probability
measure on the digit sequences $x : \mathbb{N} \to \{0, 1\}$ that gives the complement of the
Zeckendorf-adic integers $\mathbb{X}$ measure zero and is preserved by the odometer $T$. Let
$r \ge 1$ and let $f : \mathbb{Z} \to \mathbb{C}$ be such that $f \circ \Delta^{(r)}$ is
$\mu$-integrable, where $\Delta^{(r)}$ is the variation on $\mathbb{X}$. Write $s(n)$ for the
number of terms in the Zeckendorf representation of $n$. Then
$$\frac{1}{N} \sum_{n=0}^{N-1} f\bigl(s(n + r) - s(n)\bigr) \to \int f(\Delta^{(r)}(x))\, d\mu(x)$$
as $N \to \infty$.

Source: Yohan Hosten, *On the Variation of the Sum of Digits in the Zeckendorf Representation:
An Algorithm to Compute the Distribution and Mixing Properties*, Journal of Integer Sequences 27
(2024), Article 24.3.2, Proposition 28 (`jis-2024-24.3.2-prop-28`). -/
public theorem zeckAdicVariation_ergodic_average (μ : Measure (ℕ → Bool))
    [IsProbabilityMeasure μ] (hX : μ zeckAdicᶜ = 0) (hT : MeasurePreserving zeckOdometer μ μ)
    {r : ℕ} (hr : 1 ≤ r) (f : ℤ → ℂ) (hf : Integrable (fun x => f (zeckAdicVariation r x)) μ) :
    Filter.Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N,
        f (((Nat.zeckendorf (n + r)).length : ℤ) - (Nat.zeckendorf n).length))
      Filter.atTop (nhds (∫ x, f (zeckAdicVariation r x) ∂μ))
    := by
  have hΔ := measurable_variation r
  have hfm : AEStronglyMeasurable f (μ.map (zeckAdicVariation r)) :=
    (measurable_of_countable f).aestronglyMeasurable
  have hfν : Integrable f (μ.map (zeckAdicVariation r)) :=
    (integrable_map_measure hfm hΔ.aemeasurable).mpr hf
  have hI : ∫ x, f (zeckAdicVariation r x) ∂μ =
      ∑' d, ((μ.real {x | zeckAdicVariation r x = d} : ℝ) : ℂ) * f d := by
    rw [← integral_map hΔ.aemeasurable hfm, integral_countable hfν]
    refine tsum_congr fun d => ?_
    rw [map_measureReal_apply hΔ (measurableSet_singleton d), Complex.real_smul]
    rfl
  have hsum : Summable fun d : ℤ => μ.real {x | zeckAdicVariation r x = d} * ‖f d‖ := by
    have h1 := hfν.2
    unfold HasFiniteIntegral at h1
    rw [lintegral_countable'] at h1
    refine (ENNReal.summable_toReal h1.ne).congr fun d => ?_
    rw [ENNReal.toReal_mul, toReal_eNorm, Measure.map_apply hΔ (measurableSet_singleton d),
      mul_comm]
    rfl
  have hA (N : ℕ) : (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N,
      f (((Nat.zeckendorf (n + r)).length : ℤ) - (Nat.zeckendorf n).length) =
      ∑' d, ((({n ∈ Finset.range N |
        ((Nat.zeckendorf (n + r)).length : ℤ) - (Nat.zeckendorf n).length = d}.card : ℝ) / N :
          ℝ) : ℂ) * f d := by
    rw [Finset.sum_comp (s := Finset.range N) f
      (fun n => ((Nat.zeckendorf (n + r)).length : ℤ) - (Nat.zeckendorf n).length),
      Finset.mul_sum, tsum_eq_sum (s := (Finset.range N).image
        fun n => ((Nat.zeckendorf (n + r)).length : ℤ) - (Nat.zeckendorf n).length)]
    · refine Finset.sum_congr rfl fun d _ => ?_
      rw [nsmul_eq_mul]
      push_cast
      ring
    · intro d hd
      have hc : {n ∈ Finset.range N |
          ((Nat.zeckendorf (n + r)).length : ℤ) - (Nat.zeckendorf n).length = d}.card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro n hn hnd
        exact hd (Finset.mem_image.mpr ⟨n, hn, hnd⟩)
      simp [hc]
  rw [hI]
  refine (tendsto_tsum_of_dominated_convergence
    (bound := fun d => (r : ℝ) * Real.goldenRatio ^ 3 *
      (μ.real {x | zeckAdicVariation r x = d} * ‖f d‖))
    (hsum.mul_left _) (fun d => ?_) ?_).congr fun N => (hA N).symm
  · exact ((Complex.continuous_ofReal.tendsto _).comp
      (tendsto_density μ hX hT r d)).mul_const (f d)
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN d
    rw [norm_mul, Complex.norm_of_nonneg (by positivity)]
    have hc := (zeckAdicVariation_count_le μ hX hT (N := N) (k := 2) hr hN le_rfl d 0).2
    calc _ ≤ (r : ℝ) * Real.goldenRatio ^ 3 * (μ {x | zeckAdicVariation r x = d}).toReal *
          ‖f d‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg _)
      _ = _ := by
        rw [measureReal_def]
        ring

end

end MetaMathlibExt
