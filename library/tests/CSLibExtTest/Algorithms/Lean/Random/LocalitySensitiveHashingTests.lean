/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Random.LocalitySensitiveHashing
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.NormNum

/-!
# Tests for locality-sensitive hash families

The Boolean PMF fixtures test both inclusive thresholds, the open gap, and strict threshold
ordering. An independent enumeration of the permutations of `Fin 3` checks the MinHash
example's collision counts. The actual collision mass is checked against `1 / 3` for a
partially overlapping pair, and separate clients apply the near and far bounds at equality.
A random cut on the real unit interval tests a continuous seed law on an infinite input type.
-/

open Cslib.Algorithms.Lean.LocalitySensitiveHashing
open Cslib.Bioinformatics.Sketching.MinHash (minHash uniformOn_minHash_collision)
open Finset MeasureTheory ProbabilityTheory

private noncomputable def boolDist (x y : Bool) : ℝ := if x = y then 0 else 1

private abbrev pmfSensitive {X Y : Type*} [Finite Y] (d : X → X → ℝ) (H : PMF (X → Y))
    (d₁ d₂ p₁ p₂ : ℝ) : Prop :=
  letI : MeasurableSpace (X → Y) := ⊤
  IsLocalitySensitive d H.toMeasure id d₁ d₂ p₁ p₂

-- The deterministic identity hash collides exactly on the diagonal.
example : pmfSensitive boolDist (PMF.pure id) 0 1 1 0 := by
  rw [pmfSensitive, isLocalitySensitive_pmf_iff]
  refine ⟨zero_lt_one, ?_, ?_⟩ <;> intro x y <;> cases x <;> cases y <;>
    norm_num [boolDist, PMF.pure_map, PMF.pure_apply]

-- A pair at exactly the near threshold must satisfy the lower bound.
example : ¬ pmfSensitive boolDist (PMF.pure id) 1 2 1 0 := by
  intro hs
  have h := ((isLocalitySensitive_pmf_iff _ _ _ _ _ _).mp hs).2.1 false true
    (by norm_num [boolDist])
  norm_num [PMF.pure_map, PMF.pure_apply] at h

-- A pair at exactly the far threshold must satisfy the upper bound.
example : ¬ pmfSensitive boolDist (PMF.pure (fun _ => false)) 0 1 1 0 := by
  intro hs
  have h := ((isLocalitySensitive_pmf_iff _ _ _ _ _ _).mp hs).2.2 false true
    (by norm_num [boolDist])
  norm_num [PMF.pure_map, PMF.pure_apply] at h

-- The same certain collision is allowed when the pair lies strictly between the thresholds.
example : pmfSensitive boolDist (PMF.pure (fun _ => false)) 0 2 1 0 := by
  rw [pmfSensitive, isLocalitySensitive_pmf_iff]
  refine ⟨by norm_num, ?_, ?_⟩ <;> intro x y <;> cases x <;> cases y <;>
    norm_num [boolDist, PMF.pure_map, PMF.pure_apply]

-- The bounds are vacuous on an empty input, but threshold ordering is not.
example : pmfSensitive (fun _ _ : Empty => 0) (PMF.pure (fun _ => false)) 0 1 1 0 := by
  rw [pmfSensitive, isLocalitySensitive_pmf_iff]
  exact ⟨zero_lt_one, fun x => x.elim, fun x => x.elim⟩

example : ¬ pmfSensitive (fun _ _ : Empty => 0) (PMF.pure (fun _ => false)) 0 0 1 0 := by
  intro hs
  exact (lt_irrefl _) ((isLocalitySensitive_pmf_iff _ _ _ _ _ _).mp hs).1

section MinHash

-- Compute the reference outcomes by taking the minimum of each permuted image; no library
-- MinHash definition or collision theorem is used in these counts.
private def countCollisions (A B : Finset (Fin 3)) : ℕ :=
  (univ.filter fun π : Equiv.Perm (Fin 3) => (A.image π).min = (B.image π).min).card

example : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by decide
example : countCollisions {0, 1} {0, 1} = 6 := by decide
example : countCollisions {0, 1} {2} = 0 := by decide
example : countCollisions {0, 1} {1, 2} = 2 := by decide

local instance : MeasurableSpace (Equiv.Perm (Fin 3)) := ⊤
local instance : MeasurableSingletonClass (Equiv.Perm (Fin 3)) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

private abbrev NonemptySubset := {A : Finset (Fin 3) // A.Nonempty}
private def leftSet : NonemptySubset := ⟨{0, 1}, ⟨0, by decide⟩⟩
private def rightSet : NonemptySubset := ⟨{1, 2}, ⟨1, by decide⟩⟩

private theorem inter_card : (leftSet.val ∩ rightSet.val).card = 1 := by decide
private theorem union_card : (leftSet.val ∪ rightSet.val).card = 3 := by decide

private theorem overlap_dist : (1 : ℝ) - ((leftSet.val ∩ rightSet.val).card : ℝ) /
    (leftSet.val ∪ rightSet.val).card = 2 / 3 := by
  norm_num [inter_card, union_card]

private noncomputable def collisionMass : ℝ :=
  (uniformOn Set.univ {π : Equiv.Perm (Fin 3) | minHash π leftSet.val = minHash π rightSet.val}).toReal

-- Check the actual hash law without the sensitivity theorem: two of the six orders collide.
example : collisionMass = 1 / 3 := by
  unfold collisionMass
  rw [uniformOn_minHash_collision _ _ (leftSet.property.mono subset_union_left)]
  norm_num [inter_card, union_card, ENNReal.toReal_div]

-- Client: the pair at distance `2 / 3` is included in the near bound.
example : (1 / 3 : ℝ) ≤ collisionMass := by
  have hs := isLocalitySensitive_minHash (U := Fin 3) (d₁ := 2 / 3) (d₂ := 1)
    (by norm_num) (by norm_num) le_rfl
  have h := ((isLocalitySensitive_iff _ _ _ _ _ _ _).mp hs).2.2.1 leftSet rightSet
  convert h (by rw [overlap_dist]) using 1 <;> norm_num [collisionMass]

-- Client: the same pair is included in the far bound when `d₂ = 2 / 3`.
example : collisionMass ≤ (1 / 3 : ℝ) := by
  have hs := isLocalitySensitive_minHash (U := Fin 3) (d₁ := 0) (d₂ := 2 / 3)
    le_rfl (by norm_num) (by norm_num)
  have h := ((isLocalitySensitive_iff _ _ _ _ _ _ _).mp hs).2.2.2 leftSet rightSet
  convert h (by rw [overlap_dist]) using 1 <;> norm_num [collisionMass]

end MinHash

section Continuous

private abbrev UnitInput := ↥(Set.Icc (0 : ℝ) 1)
private noncomputable def unitSeed : Measure ℝ := volume.restrict (Set.Icc 0 1)

local instance : IsProbabilityMeasure unitSeed := by
  rw [isProbabilityMeasure_iff, unitSeed, Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

private noncomputable def cutHash (ω : ℝ) (x : UnitInput) : Bool := decide (ω ≤ (x : ℝ))

-- A cut separates two inputs exactly when it lies in the half-open interval between them.
private theorem cutCollision_compl (x y : UnitInput) :
    ({ω | cutHash ω x = cutHash ω y} : Set ℝ)ᶜ = Set.uIoc (x : ℝ) (y : ℝ) := by
  ext ω
  simp only [Set.mem_compl_iff, Set.mem_ofPred, Set.mem_uIoc, cutHash, ← not_le]
  by_cases hx : ω ≤ (x : ℝ) <;> by_cases hy : ω ≤ (y : ℝ) <;> simp [hx, hy]

private theorem cutCollision_measurable (x y : UnitInput) :
    MeasurableSet {ω | cutHash ω x = cutHash ω y} := by
  have h : MeasurableSet ({ω | cutHash ω x = cutHash ω y} : Set ℝ)ᶜ := by
    rw [cutCollision_compl]
    exact measurableSet_uIoc
  simpa only [compl_compl] using h.compl

private theorem cutCollision_mass (x y : UnitInput) :
    (unitSeed {ω | cutHash ω x = cutHash ω y}).toReal = 1 - |(y : ℝ) - (x : ℝ)| := by
  have hsub : Set.uIoc (x : ℝ) (y : ℝ) ⊆ Set.Icc 0 1 := by
    intro ω hω
    rcases Set.mem_uIoc.mp hω with ⟨hx, hy⟩ | ⟨hy, hx⟩
    · exact ⟨x.property.1.trans hx.le, hy.trans y.property.2⟩
    · exact ⟨y.property.1.trans hy.le, hx.trans x.property.2⟩
  have hsep : (unitSeed (Set.uIoc (x : ℝ) (y : ℝ))).toReal = |(y : ℝ) - (x : ℝ)| := by
    rw [unitSeed, Measure.restrict_apply measurableSet_uIoc, Set.inter_eq_left.mpr hsub,
      Real.volume_uIoc, ENNReal.toReal_ofReal (abs_nonneg _)]
  have htotal := probReal_add_probReal_compl (μ := unitSeed) (cutCollision_measurable x y)
  change (unitSeed {ω | cutHash ω x = cutHash ω y}).toReal +
    (unitSeed ({ω | cutHash ω x = cutHash ω y} : Set ℝ)ᶜ).toReal = 1 at htotal
  rw [cutCollision_compl, hsep] at htotal
  linarith only [htotal]

-- The seed law is nonatomic, so this is not a test via the discrete specialization.
example (ω : ℝ) : unitSeed {ω} = 0 := by
  apply le_antisymm _ bot_le
  simp [unitSeed]

example : IsLocalitySensitive (fun x y : UnitInput => |(y : ℝ) - (x : ℝ)|)
    unitSeed cutHash (1 / 4) (3 / 4) (3 / 4) (1 / 4) := by
  rw [isLocalitySensitive_iff]
  refine ⟨by norm_num, cutCollision_measurable, ?_, ?_⟩
  · intro x y hd
    rw [cutCollision_mass]
    linarith only [hd]
  · intro x y hd
    rw [cutCollision_mass]
    linarith only [hd]

end Continuous

#print axioms Cslib.Algorithms.Lean.LocalitySensitiveHashing.IsLocalitySensitive
#print axioms Cslib.Algorithms.Lean.LocalitySensitiveHashing.isLocalitySensitive_iff
#print axioms Cslib.Algorithms.Lean.LocalitySensitiveHashing.isLocalitySensitive_pmf_iff
#print axioms Cslib.Algorithms.Lean.LocalitySensitiveHashing.isLocalitySensitive_minHash
