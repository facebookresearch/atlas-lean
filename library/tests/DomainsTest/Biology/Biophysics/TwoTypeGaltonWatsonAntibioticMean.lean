/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Biophysics.TwoTypeGaltonWatsonAntibioticMean
import Mathlib.Probability.HasLawExists
import Mathlib.Tactic.NormNum

/-!
# Mean total cell count regression checks

The hypotheses of `mean_total_cell_count` can be met: there is a model in which every cell dies.
Applied to it, the theorem shows that at every offspring mean `m ∈ [0, 2]` the bounds are the least
and the greatest expected total count from one live cell over all models. The other checks are a
concrete law with probabilities `1/4`, `1/4` and `1/2`, the convention `0 ^ 0 = 1` when every cell
dies, and inverses to which clause 3 applies.
-/

namespace DomainsTest.Biology.Biophysics.TwoTypeGaltonWatsonAntibioticMean

open MeasureTheory ProbabilityTheory Set
open Domains.Biology.Biophysics.TwoTypeGaltonWatsonAntibiotic
open WantedExt.Biology.TwoTypeGaltonWatsonAntibioticWanted

/-- The law of an offspring pair. -/
private noncomputable abbrev pairLaw (p₀ p₁ p₂ : ℝ) : Measure (ℕ × ℕ) :=
  ENNReal.ofReal p₀ • Measure.dirac (0, 1) +
    ENNReal.ofReal p₁ • Measure.dirac (1, 0) +
    ENNReal.ofReal p₂ • Measure.dirac (2, 0)

-- Independent offspring pairs under which every cell dies.
private theorem exists_offspring :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (offspring : ℕ → ℕ → Ω → ℕ × ℕ),
      (∀ n i, HasLaw (offspring n i) (pairLaw 1 0 0) P) ∧
        iIndepFun (fun j : ℕ × ℕ => offspring j.1 j.2) P := by
  have : IsProbabilityMeasure (pairLaw 1 0 0) := ⟨by simp⟩
  obtain ⟨Ω, _, P, ξ, -, hlaw, hind, hP⟩ := exists_iid (ℕ × ℕ) (pairLaw 1 0 0)
  exact ⟨Ω, _, P, hP, fun n i => ξ (n, i), fun n i => hlaw (n, i), hind⟩

/-- Some model with probabilities `p₀`, `p₁` and `p₂` has expected total count `a n` after `n`
generations from one live cell, for every `n`. -/
private def Attained (p₀ p₁ p₂ : ℝ) (a : ℕ → ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (offspring : ℕ → ℕ → Ω → ℕ × ℕ)
    (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hsum : p₀ + p₁ + p₂ = 1)
    (hlaw : ∀ n i, HasLaw (offspring n i) (pairLaw p₀ p₁ p₂) P)
    (hind : iIndepFun (fun j : ℕ × ℕ => offspring j.1 j.2) P),
    ∀ n, ∫ ω, ((two_type_galton_watson_antibiotic_model P 0 p₀ p₁ p₂ le_rfl hp₀ hp₁ hp₂ hsum
      offspring hlaw hind 1 le_rfl 1 1 one_pos one_pos).totalCount n ω : ℝ) ∂P = a n

/-- The expected total counts after `n` generations from one live cell, over all models with
offspring mean `m`. -/
private def expectedTotals (m : ℝ) (n : ℕ) : Set ℝ :=
  {x | ∃ p₀ p₁ p₂ a, p₁ + 2 * p₂ = m ∧ Attained p₀ p₁ p₂ a ∧ a n = x}

-- The bounds hold in every model.
private theorem bounds {m x : ℝ} {n : ℕ} (hx : x ∈ expectedTotals m n) :
    (1 < m → m ^ n ≤ x ∧ x ≤ 1 + m * (m ^ n - 1) / (2 * (m - 1))) ∧
      (m = 1 → 1 ≤ x ∧ x ≤ 1 + n / 2) ∧
      (m < 1 → 1 ≤ x ∧ x ≤ 1 + m * (1 - m ^ n) / (2 * (1 - m))) := by
  obtain ⟨_, _, _, a, rfl, ⟨_, _, P, _, offspring, hp₀, hp₁, hp₂, hsum, hlaw, hind, ha⟩, rfl⟩ := hx
  rw [← ha n]
  exact (mean_total_cell_count P 0 _ _ _ le_rfl hp₀ hp₁ hp₂ hsum offspring hlaw hind 1 1 one_pos
    one_pos).2.1 n

-- The bounds are attained at every offspring mean `m ∈ [0, 2]`.
private theorem mem_expectedTotals {m : ℝ} (hm : m ∈ Icc 0 2) (n : ℕ) :
    (1 < m → 1 + m * (m ^ n - 1) / (2 * (m - 1)) ∈ expectedTotals m n) ∧
      (m = 1 → 1 + (n : ℝ) / 2 ∈ expectedTotals m n) ∧
      (m < 1 → 1 + m * (1 - m ^ n) / (2 * (1 - m)) ∈ expectedTotals m n) ∧
      (1 ≤ m → m ^ n ∈ expectedTotals m n) ∧ (m ≤ 1 → 1 ∈ expectedTotals m n) := by
  obtain ⟨Ω, _, P, _, offspring, hlaw, hind⟩ := exists_offspring
  obtain ⟨hgt, hat, hlt, hge, hle⟩ := (mean_total_cell_count P 0 1 0 0 le_rfl zero_le_one le_rfl
    le_rfl (by norm_num) offspring hlaw hind 1 1 one_pos one_pos).2.2.1 m hm
  exact ⟨fun h => ⟨_, _, _, _, by ring, hgt h, rfl⟩, fun h => ⟨_, _, _, _, by ring, hat h, rfl⟩,
    fun h => ⟨_, _, _, _, by ring, hlt h, rfl⟩, fun h => ⟨_, _, _, _, by ring, hge h, rfl⟩,
    fun h => ⟨_, _, _, _, by ring, hle h, rfl⟩⟩

-- The bounds are sharp at every offspring mean `m ∈ (1, 2]`, at `m = 1` and at every `m ∈ [0, 1)`.
example {m : ℝ} (h1 : 1 < m) (h2 : m ≤ 2) (n : ℕ) :
    IsLeast (expectedTotals m n) (m ^ n) ∧
      IsGreatest (expectedTotals m n) (1 + m * (m ^ n - 1) / (2 * (m - 1))) :=
  have h := mem_expectedTotals ⟨by linarith, h2⟩ n
  ⟨⟨h.2.2.2.1 h1.le, fun _ hx => ((bounds hx).1 h1).1⟩, ⟨h.1 h1, fun _ hx => ((bounds hx).1 h1).2⟩⟩

example (n : ℕ) :
    IsLeast (expectedTotals 1 n) 1 ∧ IsGreatest (expectedTotals 1 n) (1 + n / 2) :=
  have h := mem_expectedTotals ⟨zero_le_one, one_le_two⟩ n
  ⟨⟨h.2.2.2.2 le_rfl, fun _ hx => ((bounds hx).2.1 rfl).1⟩,
    ⟨h.2.1 rfl, fun _ hx => ((bounds hx).2.1 rfl).2⟩⟩

example {m : ℝ} (h0 : 0 ≤ m) (h1 : m < 1) (n : ℕ) :
    IsLeast (expectedTotals m n) 1 ∧
      IsGreatest (expectedTotals m n) (1 + m * (1 - m ^ n) / (2 * (1 - m))) :=
  have h := mem_expectedTotals ⟨h0, by linarith⟩ n
  ⟨⟨h.2.2.2.2 h1.le, fun _ hx => ((bounds hx).2.2 h1).1⟩,
    ⟨h.2.2.1 h1, fun _ hx => ((bounds hx).2.2 h1).2⟩⟩

section Laws

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (offspring : ℕ → ℕ → Ω → ℕ × ℕ)
  (hind : iIndepFun (fun j : ℕ × ℕ => offspring j.1 j.2) P)

-- With probabilities `1/4`, `1/4` and `1/2` the offspring mean is `5/4`. Two generations take one
-- live cell to `17/8` cells on average, and three live cells to `51/8`.
example (hlaw : ∀ n i, HasLaw (offspring n i) (pairLaw (1 / 4) (1 / 4) (1 / 2)) P) :
    ∫ ω, ((two_type_galton_watson_antibiotic_model P 0 (1 / 4) (1 / 4) (1 / 2) le_rfl
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) offspring hlaw hind 3 (by norm_num)
      4 2 (by norm_num) (by norm_num)).totalCount 2 ω : ℝ) ∂P = 51 / 8 := by
  have h := (mean_total_cell_count P 0 (1 / 4) (1 / 4) (1 / 2) le_rfl (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) offspring hlaw hind 4 2 (by norm_num) (by norm_num)).1 2
  rw [(h.2.2.1 3 (by norm_num)).2, h.2.2.2.1, ModelData.mean_eq]
  norm_num [Finset.sum_range_succ]

-- When every cell dies, `m = 0`: the first cell is alive at the start, as `0 ^ 0 = 1`, and dead
-- after any later number of generations.
example (hlaw : ∀ n i, HasLaw (offspring n i) (pairLaw 1 0 0) P) (n : ℕ) :
    let D := two_type_galton_watson_antibiotic_model P 0 1 0 0 le_rfl zero_le_one le_rfl le_rfl
      (by norm_num) offspring hlaw hind 1 le_rfl 1 1 one_pos one_pos
    ∫ ω, ((D.population 0 ω).1 : ℝ) ∂P = 1 ∧ ∫ ω, ((D.population (n + 1) ω).1 : ℝ) ∂P = 0 ∧
      ∫ ω, ((D.population (n + 1) ω).2 : ℝ) ∂P = 1 := by
  intro D
  have h := (mean_total_cell_count P 0 1 0 0 le_rfl zero_le_one le_rfl le_rfl (by norm_num)
    offspring hlaw hind 1 1 one_pos one_pos).1
  have hD : D.offspringMean = 0 := by rw [D.mean_eq]; norm_num
  refine ⟨(h 0).1.2.trans (pow_zero _), (h (n + 1)).1.2.trans ?_, (h (n + 1)).2.1.2.trans ?_⟩
  · exact (congrArg (· ^ (n + 1)) hD).trans (zero_pow n.succ_ne_zero)
  · refine (congrArg (fun m => 1 * ∑ k ∈ Finset.range (n + 1), m ^ k) hD).trans ?_
    simp [Finset.sum_range_succ']

end Laws

-- Clause 3 applies to Mathlib's `Function.invFunOn`.
example {n : ℕ} (hn : 1 ≤ n) :
    let ν : ℝ → ℝ := fun x => 1 + 1 / 2 * ∑ k ∈ Finset.Icc 1 n, x ^ k
    let ψ := Function.invFunOn ν (Icc 0 2)
    StrictMonoOn ψ (Icc 1 (2 ^ n)) ∧ ContDiffOn ℝ 1 ψ (Ioo 1 (2 ^ n)) := by
  intro ν ψ
  obtain ⟨Ω, _, P, _, offspring, hlaw, hind⟩ := exists_offspring
  have h := (mean_total_cell_count P 0 1 0 0 le_rfl zero_le_one le_rfl le_rfl (by norm_num)
    offspring hlaw hind 1 1 one_pos one_pos).2.2.2.2.2 n hn
  have hψ := h.2.2.2.2.2 ψ h.1.invOn_invFunOn
  exact ⟨hψ.2.2.1, hψ.2.2.2.1⟩

-- For `p₁ = 0` the expected total count after one generation from one live cell is `1 + m / 2`,
-- with inverse `u ↦ 2 (u - 1)`, whose derivative is `2`.
example {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 2) :
    HasDerivAt (fun u : ℝ => 2 * (u - 1)) 2 (1 + 1 / 2 * x) := by
  obtain ⟨Ω, _, P, _, offspring, hlaw, hind⟩ := exists_offspring
  have h := (mean_total_cell_count P 0 1 0 0 le_rfl zero_le_one le_rfl le_rfl (by norm_num)
    offspring hlaw hind 1 1 one_pos one_pos).2.2.2.2.2 1 le_rfl
  have hψ := (h.2.2.2.2.2 (fun u => 2 * (u - 1))
    ⟨fun y _ => by simp, fun y _ => by simp⟩).2.2.2.2 x hx
  simpa using hψ

end DomainsTest.Biology.Biophysics.TwoTypeGaltonWatsonAntibioticMean
