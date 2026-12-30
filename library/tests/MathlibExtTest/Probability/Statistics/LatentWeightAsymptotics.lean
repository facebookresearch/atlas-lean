/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.LatentWeightAsymptotics
import Mathlib.Probability.HasLawExists
import Mathlib.Tactic.NormNum

/-! # Tests for the asymptotics of the plug-in exchangeable weight

The empirical distribution of a short sequence of letters, the minimizers of the point mass at
the word `01` in the orbits of the binary words of length `2` (unique in every orbit), and a
non-vacuity check: the hypotheses of the asymptotic theorem hold for an independent identically
distributed sequence with any law `P`, which Mathlib's `exists_iid` provides. -/

namespace MathlibExtTest.Probability.Statistics.LatentWeightAsymptotics

open Convexity MeasureTheory ProbabilityTheory MathlibExt.Probability.Statistics.LatentWeight

/-! ### Empirical distributions -/

/-- The sequence `false, true, false, false, …`. -/
abbrev seq : ℕ → Bool := fun k => k == 1

/-- Of the first two letters `false, true`, half are `true`. -/
example : (empiricalDistribution seq 2).weights true = 1 / 2 := by
  rw [weights_empiricalDistribution (by norm_num)]
  have : (Finset.filter (fun k => seq k = true) (Finset.range 2)) = {1} := by decide
  rw [this]
  norm_num

/-- Of the first three letters `false, true, false`, two thirds are `false`. -/
example : (empiricalDistribution seq 3).weights false = 2 / 3 := by
  rw [weights_empiricalDistribution (by norm_num)]
  have : (Finset.filter (fun k => seq k = false) (Finset.range 3)) = {0, 2} := by decide
  rw [this]
  norm_num

/-- With no observation, the empirical distribution is the point mass at the first letter. -/
example : (empiricalDistribution seq 0).weights false = 1 := by
  simp [empiricalDistribution]
  decide

/-! ### Minimizers in the orbits -/

/-- The word `01`. -/
abbrev w01 : Fin 2 → Bool := ![false, true]

/-- The word `10`. -/
abbrev w10 : Fin 2 → Bool := ![true, false]

/-- The point mass at `01`. -/
noncomputable abbrev δ01 : StdSimplex ℝ (Fin 2 → Bool) := StdSimplex.single w01

/-- In the orbit `{01, 10}`, the point mass at `01` is minimal only at `10`. -/
private theorem orbitMinimizers_δ01_pair : orbitMinimizers δ01 {w01, w10} = {w10} := by
  have : Nonempty ({w01, w10} : Finset (Fin 2 → Bool)) := ⟨⟨w10, by decide⟩⟩
  have hmin : ⨅ y : ({w01, w10} : Finset (Fin 2 → Bool)), δ01.weights y = 0 :=
    le_antisymm ((ciInf_le (Finite.bddBelow_range fun y : ({w01, w10} : Finset _) =>
      δ01.weights y) ⟨w10, by decide⟩).trans (by simp)) (le_ciInf fun y => δ01.weights_nonneg y)
  ext y
  simp only [mem_orbitMinimizers, hmin, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | rfl, h⟩
    · simp at h
    · rfl
  · rintro rfl
    exact ⟨Or.inr rfl, by simp⟩

/-! ### Non-vacuity -/

/-- The law with weights `P` on a finite type with measurable singletons. -/
noncomputable def lawOf {α : Type*} [Fintype α] [MeasurableSpace α] (P : StdSimplex ℝ α) :
    Measure α :=
  ∑ x, ENNReal.ofReal (P.weights x) • Measure.dirac x

theorem lawOf_apply {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (P : StdSimplex ℝ α) (s : Set α) :
    lawOf P s = ∑ x, ENNReal.ofReal (P.weights x) * s.indicator 1 x := by
  simp [lawOf, Measure.dirac_apply]

theorem lawOf_singleton {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (P : StdSimplex ℝ α) (x : α) : (lawOf P).real {x} = P.weights x := by
  classical
  rw [measureReal_def, lawOf_apply, Finset.sum_eq_single x (fun y _ hy => by simp [hy]) (by simp)]
  simp [P.weights_nonneg x]

local instance {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (P : StdSimplex ℝ α) : IsProbabilityMeasure (lawOf P) := by
  constructor
  rw [lawOf_apply]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => P.weights_nonneg x, P.total_of_fintype,
    ENNReal.ofReal_one]

/-- For every distribution `P` on the binary words of length `2`, an independent identically
distributed sequence with law `P` exists, so the hypotheses of
`latentWeight_empiricalDistribution_asymptotics` can be met. -/
example (P : StdSimplex ℝ (Fin 2 → Bool)) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (X : ℕ → Ω → Fin 2 → Bool), (∀ x, μ.real {ω | X 0 ω = x} = P.weights x) ∧
        iIndepFun X μ ∧ ∀ n, IdentDistrib (X n) (X 0) μ μ := by
  obtain ⟨Ω, mΩ, μ, X, hXm, hlaw, hind, hprob⟩ := exists_iid ℕ (lawOf P)
  refine ⟨Ω, mΩ, μ, hprob, X, fun x => ?_, hind, fun n =>
    ⟨(hXm n).aemeasurable, (hXm 0).aemeasurable, (hlaw n).map_eq.trans (hlaw 0).map_eq.symm⟩⟩
  rw [← lawOf_singleton P x, ← (hlaw 0).map_eq,
    map_measureReal_apply (hXm 0) (measurableSet_singleton x)]
  rfl

/-! ### The jump at zero -/

private abbrev w00 : Fin 2 → Bool := ![false, false]
private abbrev w11 : Fin 2 → Bool := ![true, true]

private theorem binary_orbits :
    (Finset.univ : Finset (Fin 2 → Bool)).image coordOrbit = {{w00}, {w11}, {w01, w10}} := by
  decide

private theorem inf_singleton {α : Type*} [DecidableEq α] (p : α → ℝ) (a : α) :
    (⨅ x : ({a} : Finset α), p x) = p a := by
  have : Nonempty ({a} : Finset α) := ⟨⟨a, by simp⟩⟩
  exact le_antisymm (ciInf_le (Finite.bddBelow_range fun x : ({a} : Finset α) => p x) ⟨a, by simp⟩)
    (le_ciInf fun x => by rw [Finset.mem_singleton.1 x.2])

private theorem singleton_orbitMinimizers {ι 𝒳 : Type*} [DecidableEq (ι → 𝒳)]
    (P : StdSimplex ℝ (ι → 𝒳)) (a : ι → 𝒳) : orbitMinimizers P {a} = {a} := by
  ext y
  simp only [mem_orbitMinimizers, Finset.mem_singleton, inf_singleton]
  exact ⟨And.left, fun h => ⟨h, congrArg P.weights h⟩⟩

private theorem inf_δ01_eq_zero {z : Finset (Fin 2 → Bool)} {a : Fin 2 → Bool}
    (ha : a ∈ z) (hne : a ≠ w01) : (⨅ x : z, δ01.weights x) = 0 := by
  have : Nonempty z := ⟨⟨a, ha⟩⟩
  exact le_antisymm ((ciInf_le (Finite.bddBelow_range fun x : z => δ01.weights x)
    ⟨a, ha⟩).trans (by simp [hne])) (le_ciInf fun x => δ01.weights_nonneg x)

/-- A point mass at the nonconstant word `01` has zero variance and unique orbit minima.
With repeated observations of that law, the resampled and sampling CDFs are exactly `1`
at the jump `t = 0`, at every sample size. -/
example :
    let μ := lawOf δ01
    let ℰ := exchangeableDistributions (Fin 2) Bool
    ∀ᵐ ω ∂μ, ∀ n : ℕ,
      (bootstrapMeasure (fun _ => ω)).real {y | Real.sqrt (n : ℝ) *
        (latentWeight ℰ (empiricalDistribution (y n) n) -
          latentWeight ℰ (empiricalDistribution (fun _ => ω) n)) ≤ 0} = 1 ∧
      μ.real {x | Real.sqrt (n : ℝ) *
        (latentWeight ℰ (empiricalDistribution (fun _ => x) n) - latentWeight ℰ δ01) ≤ 0} = 1 := by
  intro μ ℰ
  have hU : ∀ z ∈ (Finset.univ : Finset (Fin 2 → Bool)).image coordOrbit,
      (orbitMinimizers δ01 z).card = 1 := by
    intro z hz
    rw [binary_orbits] at hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · simp [singleton_orbitMinimizers]
    · simp [singleton_orbitMinimizers]
    · simp [orbitMinimizers_δ01_pair]
  have hmin (z : Finset (Fin 2 → Bool))
      (hz : z ∈ (Finset.univ : Finset (Fin 2 → Bool)).image coordOrbit) :
      (⨅ y : z, δ01.weights y) = 0 := by
    rw [binary_orbits] at hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact inf_δ01_eq_zero (a := w00) (by decide) (by decide)
    · exact inf_δ01_eq_zero (a := w11) (by decide) (by decide)
    · exact inf_δ01_eq_zero (a := w10) (by decide) (by decide)
  have hweight : latentWeight ℰ δ01 = 0 := by
    rw [(latentWeight_exchangeableDistributions δ01).2.1]
    exact Finset.sum_eq_zero fun z hz => by rw [hmin z hz, mul_zero]
  have hV : (∑ z ∈ (Finset.univ : Finset (Fin 2 → Bool)).image coordOrbit,
      (z.card : ℝ) ^ 2 * (⨅ y : z, δ01.weights y)) - latentWeight ℰ δ01 ^ 2 = 0 := by
    rw [Finset.sum_eq_zero (fun z hz => by rw [hmin z hz, mul_zero]), hweight]
    norm_num
  have h := latentWeight_bootstrap_cdf_of_variance_zero (μ := μ) δ01 (fun _ => id)
    (lawOf_singleton δ01)
    (fun _ => ⟨measurable_id.aemeasurable, measurable_id.aemeasurable, rfl⟩) hU hV
  filter_upwards [h] with ω hω n
  simpa using hω n 0

private abbrev u0 : Fin 1 → Bool := fun _ => false
private abbrev u1 : Fin 1 → Bool := fun _ => true

/-- For a point mass on a one-coordinate word the weight is one and the variance is zero.
The bootstrap CDF is zero below the jump, including with the empty-sample convention. -/
example :
    let P : StdSimplex ℝ (Fin 1 → Bool) := StdSimplex.single u0
    let ℰ := exchangeableDistributions (Fin 1) Bool
    ∀ᵐ ω ∂lawOf P, ∀ n : ℕ, (bootstrapMeasure (fun _ => ω)).real {y | Real.sqrt (n : ℝ) *
      (latentWeight ℰ (empiricalDistribution (y n) n) -
        latentWeight ℰ (empiricalDistribution (fun _ => ω) n)) ≤ -1} = 0 := by
  intro P ℰ
  have horbits : (Finset.univ : Finset (Fin 1 → Bool)).image coordOrbit = {{u0}, {u1}} := by
    decide
  have hU : ∀ z ∈ (Finset.univ : Finset (Fin 1 → Bool)).image coordOrbit,
      (orbitMinimizers P z).card = 1 := by
    intro z hz
    rw [horbits] at hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp [singleton_orbitMinimizers]
  have hne : ({u0} : Finset (Fin 1 → Bool)) ∉ ({{u1}} : Finset (Finset (Fin 1 → Bool))) := by
    decide
  have h01 : u1 ≠ u0 := by decide
  have hweight : latentWeight ℰ P = 1 := by
    rw [(latentWeight_exchangeableDistributions P).2.1, horbits, Finset.sum_insert hne]
    simp [P, h01]
  have hV : (∑ z ∈ (Finset.univ : Finset (Fin 1 → Bool)).image coordOrbit,
      (z.card : ℝ) ^ 2 * (⨅ y : z, P.weights y)) - latentWeight ℰ P ^ 2 = 0 := by
    rw [horbits, Finset.sum_insert hne, hweight]
    simp [P, h01]
  have h := latentWeight_bootstrap_cdf_of_variance_zero (μ := lawOf P) P (fun _ => id)
    (lawOf_singleton P)
    (fun _ => ⟨measurable_id.aemeasurable, measurable_id.aemeasurable, rfl⟩) hU hV
  filter_upwards [h] with ω hω n
  have hneg : ¬ (0 : ℝ) ≤ -1 := by norm_num
  simpa only [id_eq, hneg, ↓reduceIte, ℰ] using (hω n (-1)).1

end MathlibExtTest.Probability.Statistics.LatentWeightAsymptotics
