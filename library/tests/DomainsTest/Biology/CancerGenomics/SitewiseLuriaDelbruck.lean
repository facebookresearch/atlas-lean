/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.SitewiseLuriaDelbruck
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Data.Fintype.Vector

/-!
# Tests for site-wise mutant cell counts in a Yule population

Concrete checks of `Domains.Biology.CancerGenomics.SitewiseLuriaDelbruck`: the masses of the
mutation shifts, the law of one shift coordinate under `shiftLaw` and `yuleLaw`, genomes with a
back mutation, a sample in which every cell lives for time `1` (so `2 ^ k` cells are alive during
`[k, k + 1)`), the first times with `n` cells and the mutant counts at those times, the
Luria–Delbrück masses and generating function, the site frequency spectrum, and the mutation-free
case of the site-wise limit.
-/

@[expose] public section

namespace DomainsTest.Biology.CancerGenomics.SitewiseLuriaDelbruck

open MeasureTheory ProbabilityTheory Filter Topology
open scoped unitInterval NNReal ENNReal BoundedContinuousFunction
open Domains.Biology.CancerGenomics.BirthDeathTumourTree
open Domains.Biology.CancerGenomics.SitewiseLuriaDelbruck
open MathlibExt.Biology.PopulationGenetics.LuriaDelbruck
open MathlibExt.Probability.SampleEmpiricalMeasure

/-! ### Mutation shifts -/

/-- The mutation probability `3 / 10`. -/
noncomputable def μ₀ : I := ⟨3 / 10, by norm_num, by norm_num⟩

example : shiftPMF μ₀ 0 = ENNReal.ofReal (7 / 10) := by
  rw [shiftPMF_apply]
  norm_num [μ₀]

example : shiftPMF μ₀ 2 = ENNReal.ofReal (1 / 10) := by
  rw [shiftPMF_apply]
  norm_num [μ₀]

example : shiftPMF μ₀ 1 ≠ ENNReal.ofReal (3 / 10) := by
  rw [shiftPMF_apply]
  norm_num [μ₀, ENNReal.ofReal_eq_ofReal_iff]

example : shiftPMF 0 1 = 0 := by
  rw [shiftPMF_apply]
  norm_num

/-- A daughter of a mother with nucleotide `1` gets nucleotide `3` with probability `μ / 3`. -/
example : (shiftPMF μ₀).map (fun ξ => (1 : Nucleotide) + ξ) 3 = ENNReal.ofReal (1 / 10) := by
  rw [map_add_shiftPMF_apply]
  norm_num [μ₀]

example : (shiftPMF μ₀).map (fun ξ => (1 : Nucleotide) + ξ) 1 = ENNReal.ofReal (7 / 10) := by
  rw [map_add_shiftPMF_apply]
  norm_num [μ₀]

/-- One coordinate of the genome shifts has law `shiftPMF μ`. -/
theorem shiftLaw_coord (μ : I) (p : List Bool) (i : Fin 2) (k : Nucleotide) :
    shiftLaw (Fin 2) μ {ξ | ξ p i = k} = shiftPMF μ k := by
  have h1 := measurePreserving_eval_infinitePi
    (fun _ : List Bool => Measure.pi fun _ : Fin 2 => (shiftPMF μ).toMeasure) p
  have h2 := measurePreserving_eval (fun _ : Fin 2 => (shiftPMF μ).toMeasure) i
  have hm : Measurable fun y : Fin 2 → Nucleotide => y i := measurable_pi_apply i
  have hs : MeasurableSet ((Function.eval i) ⁻¹' ({k} : Set Nucleotide)) :=
    hm (measurableSet_singleton k)
  have e : {ξ : GenomeShifts (Fin 2) | ξ p i = k} =
      (Function.eval p) ⁻¹' ((Function.eval i) ⁻¹' {k}) := rfl
  rw [shiftLaw, e, h1.measure_preimage hs.nullMeasurableSet,
    h2.measure_preimage (measurableSet_singleton k).nullMeasurableSet,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton k)]

/-- Under `yuleLaw`, one shift coordinate has law `shiftPMF μ`. -/
theorem yuleLaw_coord (μ : I) (p : List Bool) (i : Fin 2) (k : Nucleotide) :
    yuleLaw (Fin 2) μ {ω | ω.2 p i = k} = shiftPMF μ k := by
  have hm : Measurable fun ξ : GenomeShifts (Fin 2) => ξ p i :=
    (measurable_pi_apply i).comp (measurable_pi_apply p)
  have hs : MeasurableSet {ξ : GenomeShifts (Fin 2) | ξ p i = k} :=
    hm (measurableSet_singleton k)
  have e : {ω : Sample (Fin 2) | ω.2 p i = k} = Prod.snd ⁻¹' {ξ | ξ p i = k} := rfl
  rw [e, ← Measure.map_apply measurable_snd hs, yuleLaw, Measure.map_snd_prod, measure_univ,
    one_smul, shiftLaw_coord]

example : shiftLaw (Fin 2) μ₀ {ξ | ξ [true] 0 = 0} = ENNReal.ofReal (7 / 10) := by
  rw [shiftLaw_coord, shiftPMF_apply]
  norm_num [μ₀]

example : shiftLaw (Fin 2) μ₀ {ξ | ξ [true] 0 = 0} ≠ 1 := by
  rw [shiftLaw_coord, shiftPMF_apply]
  norm_num [μ₀, ENNReal.ofReal_eq_one]

example : yuleLaw (Fin 2) μ₀ {ω | ω.2 [false, true] 1 = 2} = ENNReal.ofReal (1 / 10) := by
  rw [yuleLaw_coord, shiftPMF_apply]
  norm_num [μ₀]

example : yuleLaw (Fin 2) μ₀ {ω | ω.2 [true] 0 = 0} ≠ 1 := by
  rw [yuleLaw_coord, shiftPMF_apply]
  norm_num [μ₀, ENNReal.ofReal_eq_one]

example : yuleLaw (Fin 2) μ₀ Set.univ = 1 := measure_univ

/-! ### Genomes -/

/-- Shifts with a single mutation, `0 ↦ 1` at site `0` of the cell `[true]`. -/
def ξ₁ : GenomeShifts (Fin 2) := fun p i => if p = [true] ∧ i = 0 then 1 else 0

/-- Shifts with a mutation at site `0` of the cell `[true]` and a back mutation at site `0` of
its daughter `[false, true]`. -/
def ξ₂ : GenomeShifts (Fin 2) := fun p i =>
  if i = 0 then (if p = [true] then 1 else if p = [false, true] then 3 else 0) else 0

example : genome 0 ξ₁ [true] 0 = 1 := by decide

example : genome 0 ξ₁ [false, true] 0 = 1 := by decide

example : genome 0 ξ₁ [false, true] 1 = 0 := by decide

example : genome 0 ξ₁ [false] 0 ≠ 1 := by decide

example : genome 0 ξ₂ [false, true] 0 = 0 := by decide

example : genome 0 ξ₂ [true, true] 0 = 1 := by decide

example : genome (fun _ => 2) ξ₁ [true] = ![3, 2] := by decide

/-! ### A sample in which every cell lives for time `1` -/

/-- Every potential cell has clock coordinate `U = e^{-1}` (lifetime `1`) and division
coordinate `V = 0` (it divides). -/
noncomputable def ω₀ : Noise := fun _ =>
  (⟨Real.exp (-1), (Real.exp_pos _).le, Real.exp_le_one_iff.2 (by norm_num)⟩, 0, 0)

theorem lifetime_ω₀ (c : Cell) : lifetime 1 0 ω₀ c = 1 := by
  simp [lifetime, ω₀]

theorem divides_ω₀ (c : Cell) : Divides 1 0 ω₀ c := by
  simp [Divides, ω₀]

theorem isBorn_ω₀ (p : List Bool) : IsBorn 1 1 0 ω₀ 0 p := by
  induction p with
  | nil => simp [IsBorn]
  | cons x p ih => exact ⟨ih, divides_ω₀ _⟩

theorem founder_of_isBorn {i : ℕ} {p : List Bool} (h : IsBorn 1 1 0 ω₀ i p) : i = 0 := by
  induction p with
  | nil => simpa [IsBorn] using h
  | cons x p ih => exact ih h.1

theorem birthTime_ω₀ (p : List Bool) : birthTime 1 0 ω₀ 0 p = p.length := by
  induction p with
  | nil => simp [birthTime]
  | cons x p ih =>
    simp only [birthTime, ih, lifetime_ω₀, List.length_cons]
    push_cast
    ring

theorem isAlive_ω₀ {t : ℝ} (ht : 0 ≤ t) (c : Cell) :
    IsAlive 1 1 0 ω₀ t c ↔ c.1 = 0 ∧ c.2.length = ⌊t⌋₊ := by
  obtain ⟨i, p⟩ := c
  simp only [IsAlive, BornBy]
  constructor
  · rintro ⟨⟨hb, h1⟩, h2⟩
    obtain rfl := founder_of_isBorn hb
    rw [birthTime_ω₀] at h1 h2
    rw [lifetime_ω₀] at h2
    exact ⟨rfl, ((Nat.floor_eq_iff ht).2 ⟨h1, h2⟩).symm⟩
  · rintro ⟨hi, hp⟩
    obtain rfl : i = 0 := hi
    have h := (Nat.floor_eq_iff ht).1 hp.symm
    refine ⟨⟨isBorn_ω₀ p, ?_⟩, ?_⟩
    · rw [birthTime_ω₀]
      exact h.1
    · rw [birthTime_ω₀, lifetime_ω₀]
      exact h.2

theorem ncard_length (k : ℕ) : {p : List Bool | p.length = k}.ncard = 2 ^ k := by
  rw [← Nat.card_coe_set_eq]
  change Nat.card (List.Vector Bool k) = 2 ^ k
  rw [Nat.card_eq_fintype_card, card_vector, Fintype.card_bool]

theorem popSize_ω₀ {t : ℝ} (ht : 0 ≤ t) : popSize 1 1 0 t ω₀ = 2 ^ ⌊t⌋₊ := by
  have e : {c | IsAlive 1 1 0 ω₀ t c} =
      (fun p => ((0 : ℕ), p)) '' {p : List Bool | p.length = ⌊t⌋₊} := by
    ext ⟨i, p⟩
    rw [Set.mem_image]
    change IsAlive 1 1 0 ω₀ t (i, p) ↔ _
    rw [isAlive_ω₀ ht]
    constructor
    · rintro ⟨hi, hp⟩
      exact ⟨p, hp, Prod.ext hi.symm rfl⟩
    · rintro ⟨q, hq, hqp⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hqp
      exact ⟨rfl, hq⟩
  rw [popSize, e, Set.ncard_image_of_injective _ fun a b h => (Prod.mk.inj h).2, ncard_length]

theorem popSize_ω₀_eq_iff {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    popSize 1 1 0 t ω₀ = 2 ^ k ↔ ⌊t⌋₊ = k := by
  rw [popSize_ω₀ ht]
  exact (Nat.pow_right_injective le_rfl).eq_iff

theorem floor_five_halves : ⌊(5 / 2 : ℝ)⌋₊ = 2 :=
  (Nat.floor_eq_iff (by norm_num)).2 ⟨by norm_num, by norm_num⟩

example : popSize 1 1 0 (5 / 2) ω₀ = 4 := by
  rw [popSize_ω₀ (by norm_num), floor_five_halves]
  norm_num

example : popSize 1 1 0 (5 / 2) ω₀ ≠ 2 := by
  rw [popSize_ω₀ (by norm_num), floor_five_halves]
  norm_num

theorem setOf_popSize_ω₀ (k : ℕ) :
    {t : ℝ | 0 ≤ t ∧ popSize 1 1 0 t ω₀ = 2 ^ k} = Set.Ico (k : ℝ) (k + 1) := by
  ext t
  change 0 ≤ t ∧ popSize 1 1 0 t ω₀ = 2 ^ k ↔ t ∈ Set.Ico (k : ℝ) (k + 1)
  rw [Set.mem_Ico]
  constructor
  · rintro ⟨ht, h⟩
    exact (Nat.floor_eq_iff ht).1 ((popSize_ω₀_eq_iff ht k).1 h)
  · rintro ⟨h1, h2⟩
    have ht : (0 : ℝ) ≤ t := le_trans (Nat.cast_nonneg k) h1
    exact ⟨ht, (popSize_ω₀_eq_iff ht k).2 ((Nat.floor_eq_iff ht).2 ⟨h1, h2⟩)⟩

/-- In the sample `ω₀` the population first has `2 ^ k` cells at time `k`. -/
theorem hitTime_ω₀ (k : ℕ) : hitTime (2 ^ k) ω₀ = k := by
  rw [hitTime, setOf_popSize_ω₀, csInf_Ico (by linarith)]

example : hitTime 1 ω₀ = 0 := by simpa using hitTime_ω₀ 0

example : hitTime 2 ω₀ = 1 := by simpa using hitTime_ω₀ 1

example : hitTime 4 ω₀ = 2 := by simpa using hitTime_ω₀ 2

/-- The population of `ω₀` never has exactly `3` cells, so `hitTime 3 ω₀` is `sInf ∅ = 0`. -/
example : hitTime 3 ω₀ = 0 := by
  have e : {t : ℝ | 0 ≤ t ∧ popSize 1 1 0 t ω₀ = 3} = ∅ := by
    ext t
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨ht, h⟩
    rw [popSize_ω₀ ht] at h
    rcases Nat.eq_zero_or_pos ⌊t⌋₊ with h0 | h0
    · rw [h0] at h
      norm_num at h
    · exact absurd (h ▸ dvd_pow_self 2 h0.ne') (by norm_num)
  rw [hitTime, e, Real.sInf_empty]

example : hitTime 3 ω₀ ≠ 1 := by
  have e : {t : ℝ | 0 ≤ t ∧ popSize 1 1 0 t ω₀ = 3} = ∅ := by
    ext t
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨ht, h⟩
    rw [popSize_ω₀ ht] at h
    rcases Nat.eq_zero_or_pos ⌊t⌋₊ with h0 | h0
    · rw [h0] at h
      norm_num at h
    · exact absurd (h ▸ dvd_pow_self 2 h0.ne') (by norm_num)
  rw [hitTime, e, Real.sInf_empty]
  norm_num

/-! ### Mutant counts -/

/-- At the first time with `2` cells, the cell `[true]` carries the mutation at site `0`. -/
example : mutantCount 0 2 (ω₀, ξ₁) 0 = 1 := by
  have h2 : hitTime 2 ω₀ = 1 := by simpa using hitTime_ω₀ 1
  unfold mutantCount
  rw [show hitTime 2 (ω₀, ξ₁).1 = 1 from h2]
  convert Set.ncard_singleton [true] using 2
  ext p
  change IsAlive 1 1 0 ω₀ 1 (0, p) ∧ genome 0 ξ₁ p 0 ≠ (0 : Fin 2 → Nucleotide) 0 ↔ p = [true]
  rw [isAlive_ω₀ zero_le_one, Nat.floor_one]
  constructor
  · rintro ⟨⟨-, hlen⟩, hg⟩
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 hlen
    cases x
    · exact absurd hg (by decide)
    · rfl
  · rintro rfl
    exact ⟨⟨rfl, rfl⟩, by decide⟩

/-- No cell is mutant at site `1`. -/
example : mutantCount 0 2 (ω₀, ξ₁) 1 = 0 := by
  have h2 : hitTime 2 ω₀ = 1 := by simpa using hitTime_ω₀ 1
  unfold mutantCount
  rw [show hitTime 2 (ω₀, ξ₁).1 = 1 from h2]
  convert Set.ncard_empty (List Bool) using 2
  ext p
  change IsAlive 1 1 0 ω₀ 1 (0, p) ∧ genome 0 ξ₁ p 1 ≠ (0 : Fin 2 → Nucleotide) 1 ↔ False
  rw [isAlive_ω₀ zero_le_one, Nat.floor_one, iff_false]
  rintro ⟨⟨-, hlen⟩, hg⟩
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 hlen
  cases x <;> exact absurd hg (by decide)

/-- At the first time with `4` cells, `[true, true]` is mutant at site `0`, while
`[false, true]` carries a back mutation and is not counted. -/
theorem mutantCount_backMutation : mutantCount 0 4 (ω₀, ξ₂) 0 = 1 := by
  have h4 : hitTime 4 ω₀ = 2 := by simpa using hitTime_ω₀ 2
  unfold mutantCount
  rw [show hitTime 4 (ω₀, ξ₂).1 = 2 from h4]
  convert Set.ncard_singleton [true, true] using 2
  ext p
  change IsAlive 1 1 0 ω₀ 2 (0, p) ∧ genome 0 ξ₂ p 0 ≠ (0 : Fin 2 → Nucleotide) 0 ↔
    p = [true, true]
  rw [isAlive_ω₀ zero_le_two, show ⌊(2 : ℝ)⌋₊ = 2 by norm_num]
  constructor
  · rintro ⟨⟨-, hlen⟩, hg⟩
    obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 hlen
    cases x <;> cases y
    · exact absurd hg (by decide)
    · exact absurd hg (by decide)
    · exact absurd hg (by decide)
    · rfl
  · rintro rfl
    exact ⟨⟨rfl, rfl⟩, by decide⟩

example : mutantCount 0 4 (ω₀, ξ₂) 0 ≠ 2 := by
  rw [mutantCount_backMutation]
  norm_num

/-! ### The Luria–Delbrück distribution -/

example (c : ℝ≥0) : luriaDelbruckPMF c 0 = ENNReal.ofReal (Real.exp (-c)) := by
  change ENNReal.ofReal (ldPmf c 0) = _
  rw [ldPmf_zero]

example : luriaDelbruckPMF 1 0 ≠ 1 := by
  change ENNReal.ofReal (ldPmf ((1 : ℝ≥0) : ℝ) 0) ≠ 1
  rw [ldPmf_zero, Ne, ENNReal.ofReal_eq_one]
  norm_num

/-- `P[B = 1] = c e^{-c} / 2`, here `e^{-2}` for `c = 2`. -/
example : (luriaDelbruck 2 : Measure ℕ).real {1} = Real.exp (-2) := by
  rw [luriaDelbruck_real_singleton, ldPmf_recursion _ le_rfl]
  norm_num [ldPmf_zero]
  ring

example : (luriaDelbruck 1 : Measure ℕ) {0} ≠ 1 := by
  rw [luriaDelbruck_singleton, ldPmf_zero, Ne, ENNReal.ofReal_eq_one]
  norm_num

example : (luriaDelbruck 0 : Measure ℕ) {0} = 1 := by
  rw [luriaDelbruck_zero]
  simp

example : (luriaDelbruck 0 : Measure ℕ) {1} = 0 := by
  rw [luriaDelbruck_zero]
  simp

/-- The generating function at `z = 1/2` for `c = 2`: `(1 - 1/2)^{2 (2 - 1)} = 1/4`. -/
example : HasSum (fun n : ℕ => (luriaDelbruck 2 : Measure ℕ).real {n} * (1 / 2 : ℝ) ^ n)
    (1 / 4) := by
  convert hasSum_luriaDelbruck_pgf 2 (z := 1 / 2) (by norm_num) (by norm_num) using 1
  rw [show ((2 : ℝ≥0) : ℝ) * ((1 / 2 : ℝ)⁻¹ - 1) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  norm_num

/-! ### The site frequency spectrum -/

example : (siteFrequencySpectrum ![0, 0, 3] : Measure ℕ) {0} = 3⁻¹ * 2 := by
  rw [siteFrequencySpectrum, toMeasure_sampleEmpiricalMeasure _ (by norm_num)]
  simp [Finset.sum_range_succ, Measure.dirac_apply']
  ring

example : (siteFrequencySpectrum ![0, 0, 3] : Measure ℕ) {3} = 3⁻¹ := by
  rw [siteFrequencySpectrum, toMeasure_sampleEmpiricalMeasure _ (by norm_num)]
  simp [Finset.sum_range_succ, Measure.dirac_apply']

example : (siteFrequencySpectrum ![0, 0, 3] : Measure ℕ) {1} = 0 := by
  rw [siteFrequencySpectrum, toMeasure_sampleEmpiricalMeasure _ (by norm_num)]
  simp [Finset.sum_range_succ, Measure.dirac_apply']

example : (siteFrequencySpectrum (s := 0) Fin.elim0 : Measure ℕ) = Measure.dirac 0 := by
  simp [siteFrequencySpectrum, sampleEmpiricalMeasure]

/-! ### The mutation-free case of the site-wise limit -/

/-- The constant mutation probability `0` satisfies `n μ n → 0`. -/
example : Tendsto (fun n : ℕ => (n : ℝ) * ((fun _ : ℕ => (0 : I)) n : ℝ)) atTop
    (𝓝 ((0 : ℝ≥0) : ℝ)) := by
  simp

/-- For `μ = 0` the conclusion of the site-wise limit holds, with constant integrals. -/
example (u : Fin 2 → Nucleotide) (f : (Fin 2 → ℕ) →ᵇ ℝ) :
    Tendsto (fun n : ℕ => ∫ ω, f (mutantCount u n ω) ∂yuleLaw (Fin 2) ((fun _ : ℕ => (0 : I)) n))
      atTop (𝓝 (∫ b, f b ∂Measure.pi fun _ : Fin 2 => (luriaDelbruck (2 * 0) : Measure ℕ))) := by
  simp only [mul_zero, integral_mutantCount_zero]
  exact tendsto_const_nhds

example (u : Fin 3 → Nucleotide) (n : ℕ) : ∀ᵐ ω ∂yuleLaw (Fin 3) 0, mutantCount u n ω 1 = 0 :=
  (mutantCount_ae_eq_zero u n).mono fun ω h => by rw [h]; rfl

end DomainsTest.Biology.CancerGenomics.SitewiseLuriaDelbruck
