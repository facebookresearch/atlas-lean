/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.WeightedZeroSumCoprimeLift

/-! # Examples of lifting weighted zero sums across coprime factors -/

open MetaMathlibExt

-- The two nonzero even terms cancel modulo three, with weight one at each position.
example : HasWeightedZeroSum ({1} : Set (ZMod 6)) ![2, 4] := by
  refine weighted_zero_sum_of_image 2 3 2 (by decide) _ ?_ _ {1} ?_ ?_
  · intro i
    fin_cases i
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  · exact Set.singleton_subset_iff.mpr ⟨1, rfl, map_one _⟩
  · exact ⟨fun _ => 1, fun _ => rfl, by decide⟩

-- The image modulo nine contains 3, 6 and 2. Only the nonunits 3 and 6 are used downstairs,
-- and the two equal terms cannot cancel with any constant weight from the set upstairs.
example : HasWeightedZeroSum ({12, 6, 2} : Set (ZMod 18)) ![2, 2] := by
  refine weighted_zero_sum_of_image 2 9 2 (by decide) _ ?_ _ {3, 6} ?_ ?_
  · intro i
    fin_cases i <;> exact ⟨1, rfl⟩
  · rintro z (rfl | hz)
    · exact ⟨12, by decide, by decide⟩
    · obtain rfl := Set.mem_singleton_iff.mp hz
      exact ⟨6, by decide, by decide⟩
  · exact ⟨![3, 6], by decide, by decide⟩

-- No coefficient needs to exist for an empty sequence, even if both weight sets are empty.
example (d n' : ℕ) (hc : d.Coprime n') (x : Fin 0 → ZMod (d * n')) :
    HasWeightedZeroSum ∅ x := by
  refine weighted_zero_sum_of_image d n' 0 hc x (fun i => i.elim0) ∅ ∅ (Set.empty_subset _) ?_
  exact ⟨Fin.elim0, fun i => i.elim0, by simp⟩

-- With d = 0 the divisibility assumption forces the integer term to be zero. Even a negative
-- coefficient above the unique residue modulo one is allowed.
example : HasWeightedZeroSum ({-7} : Set (ZMod 0)) ![0] := by
  refine weighted_zero_sum_of_image 0 1 1 (by decide) _ ?_ _ {0} ?_ ?_
  · intro i
    fin_cases i
    exact dvd_zero _
  · exact Set.singleton_subset_iff.mpr ⟨-7, rfl, Subsingleton.elim _ _⟩
  · exact ⟨fun _ => 0, fun _ => rfl, by simp⟩

-- With n' = 0 the lower equation is an equality of integers, not a congruence modulo one.
example : HasWeightedZeroSum ({2} : Set (ZMod 0)) ![-5, 5] := by
  refine weighted_zero_sum_of_image 1 0 2 (by decide) _ (fun _ => one_dvd _) _ {2} ?_ ?_
  · exact Set.singleton_subset_iff.mpr ⟨2, rfl, by decide⟩
  · exact ⟨fun _ => 2, fun _ => rfl, by decide⟩

-- A singleton with weight one is a zero sum exactly when its sole term vanishes.
private theorem singleton_one {n : ℕ} (x : ZMod n) :
    HasWeightedZeroSum {1} ![x] ↔ x = 0 := by
  constructor
  · rintro ⟨a, ha, hsum⟩
    have h1 : a 0 = 1 := ha 0
    simpa [h1] using hsum
  · rintro rfl
    exact ⟨fun _ => 1, fun _ => rfl, by simp⟩

-- Drop divisibility by two: 3 reduces to zero modulo three, yet is not zero modulo six.
example :
    HasWeightedZeroSum {1} ![ZMod.castHom (dvd_mul_left 3 2) (ZMod 3) (3 : ZMod 6)] ∧
      ¬ HasWeightedZeroSum {1} ![(3 : ZMod 6)] := by
  simp only [singleton_one]
  decide

-- Drop coprimality: 2 is divisible by two and reduces to zero modulo two, but not modulo four.
example :
    HasWeightedZeroSum {1} ![ZMod.castHom (dvd_mul_left 2 2) (ZMod 2) (2 : ZMod 4)] ∧
      ¬ HasWeightedZeroSum {1} ![(2 : ZMod 4)] := by
  simp only [singleton_one]
  decide

-- Reverse image inclusion does not suffice: zero is a reduced weight but has no permitted lift.
example :
    ZMod.castHom (dvd_mul_left 3 2) (ZMod 3) '' {1} ⊆ ({0, 1} : Set (ZMod 3)) ∧
      HasWeightedZeroSum {0, 1} ![ZMod.castHom (dvd_mul_left 3 2) (ZMod 3) (2 : ZMod 6)] ∧
      ¬ HasWeightedZeroSum {1} ![(2 : ZMod 6)] := by
  refine ⟨?_, ⟨fun _ => 0, fun _ => Set.mem_insert _ _, by simp⟩, ?_⟩
  · simp
  · simpa only [singleton_one] using (by decide : (2 : ZMod 6) ≠ 0)
