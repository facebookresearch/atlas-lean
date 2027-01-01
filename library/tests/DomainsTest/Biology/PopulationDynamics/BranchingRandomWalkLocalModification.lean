/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationDynamics.BranchingRandomWalkLocalModification
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# A two-site modification

Initially neither site has children. The modified law gives each particle at `true` two
children at `true`. Extinction there is equivalent in probability to global extinction.
-/

noncomputable section

open BranchingRandomWalk MeasureTheory Set
open scoped unitInterval ENNReal

local instance configSpace : MeasurableSpace (Bool →₀ ℕ) := ⊤
local instance configSingletons : MeasurableSingletonClass (Bool →₀ ℕ) := ⟨fun _ => trivial⟩

private def law (n : ℕ) (x : Bool) : Measure (Bool →₀ ℕ) :=
  Measure.dirac (if x then Finsupp.single true n else 0)

local instance lawProbability (n : ℕ) (x : Bool) : IsProbabilityMeasure (law n x) := by
  unfold law
  infer_instance

private def q (n : ℕ) (S : Set Bool) : Bool → I :=
  let G (z : Bool → I) (x : Bool) := ∫ f, ((f.toMultiset.map z).prod : ℝ) ∂law n x
  let q₀ := sSup {z : Bool → I | (∀ x ∈ S, z x = 0) ∧ ∀ x, (z x : ℝ) ≤ G z x}
  sInf {z : Bool → I | q₀ ≤ z ∧ ∀ x, G z x ≤ (z x : ℝ)}

private lemma q_zero (S : Set Bool) : q 0 S = ⊤ := by
  apply top_unique
  refine le_sInf fun z hz x => ?_
  have h := hz.2 x
  change (1 : ℝ) ≤ (z x : ℝ)
  simpa [law] using h

example : q 2 {true} = q 2 univ := by
  have h := localModification (law 0) (law 2) (by
    rintro ρ (rfl | hρ)
    · constructor
      · simp [law, tsum_fintype]
      · intro x
        refine ⟨x, ⟨.refl, .refl⟩, ?_⟩
        simp [law]
    · rw [mem_singleton_iff] at hρ
      subst ρ
      constructor
      · apply lt_top_iff_ne_top.mpr
        apply iSup_ne_top
        intro x
        cases x <;> simp [law, tsum_fintype]
      · intro x
        refine ⟨x, ⟨.refl, .refl⟩, ?_⟩
        rw [law, Measure.dirac_apply, indicator_of_notMem]
        · exact zero_lt_one
        · cases x
          · simp
          · simp [Finsupp.sum, Relation.ReflTransGen.refl])
    {true} (by rintro (_ | _) hx <;> simp_all [law])
  apply ((h.2 univ).2 (fun _ hx => (hx (mem_univ _)).elim)).mp
  change q 0 {true} = q 0 univ
  rw [q_zero, q_zero]
