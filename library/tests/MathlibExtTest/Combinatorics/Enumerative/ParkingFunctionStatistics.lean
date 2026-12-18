/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fin.VecNotation
import MathlibExt.Combinatorics.Enumerative.DyckWordYoungTableau
import MathlibExt.Combinatorics.Enumerative.ParkingFunctionStatistics

/-! # Tests for ascent and descent sets of parking functions -/

namespace MetaMathlibExt.parkingFunction_descentSet_card_eq_ascentSet

private def countWith (n : ℕ) (r : Fin n → Fin n → Prop) [DecidableRel r] (I : Finset ℕ) : ℕ :=
  ((Finset.univ.filter (IsParkingFunction n)).filter fun f =>
    (Finset.univ.filter (fun i => ∃ j, j.val = i.val + 1 ∧ r (f i) (f j))).image
      (fun i => i.val + 1) = I).card

-- The empty word contributes one parking function on each side.
example : countWith 0 (· > ·) ∅ = 1 ∧ countWith 0 (· < ·) ∅ = 1 := by decide

-- Prescribe two separated descents, then use equidistribution for the same ascent positions.
example : countWith 4 (· < ·) {1, 3} = 19 := by
  calc
    _ = countWith 4 (· > ·) {1, 3} :=
      (parkingFunction_descentSet_card_eq_ascentSet 4 {1, 3} (by decide)).symm
    _ = 19 := by decide

end MetaMathlibExt.parkingFunction_descentSet_card_eq_ascentSet

namespace MetaMathlibExt.parkingFunction_descentSet_card_eq_ascentSet_reflect

open parkingFunction_descentSet_card_eq_ascentSet

example : countWith 0 (· > ·) ∅ = countWith 0 (· < ·) ∅ := by
  exact parkingFunction_descentSet_card_eq_ascentSet_reflect 0 ∅ (by simp)

-- Reversal sends the first two descent positions to the last two ascent positions.
example : countWith 4 (· < ·) {2, 3} = 9 := by
  have h : ({1, 2} : Finset ℕ).image (fun i => 4 - i) = {2, 3} := by decide
  calc
    _ = countWith 4 (· > ·) {1, 2} := by
      rw [← h]
      exact (parkingFunction_descentSet_card_eq_ascentSet_reflect 4 {1, 2} (by decide)).symm
    _ = 9 := by decide

end MetaMathlibExt.parkingFunction_descentSet_card_eq_ascentSet_reflect

namespace MetaMathlibExt.parkingFunction_descentSet_card_reflect

open parkingFunction_descentSet_card_eq_ascentSet

-- A descent only at position 2 is as frequent as a descent only at position 1.
example : countWith 3 (· > ·) {2} = 5 := by
  have h : ({1} : Finset ℕ).image (fun i => 3 - i) = {2} := by decide
  calc
    _ = countWith 3 (· > ·) {1} := by
      rw [← h]
      exact (parkingFunction_descentSet_card_reflect 3 {1} (by decide)).symm
    _ = 5 := by decide

end MetaMathlibExt.parkingFunction_descentSet_card_reflect

namespace MetaMathlibExt.sum_ndpf_multisetDescent_eq

private def fiberCount {n : ℕ} (β : Fin n → Fin n) (I : Finset ℕ) : ℕ :=
  (Finset.univ.filter fun w : Fin n → Fin n =>
    Finset.univ.val.map w = Finset.univ.val.map β ∧
      (Finset.univ.filter (fun i => ∃ j, j.val = i.val + 1 ∧ w j < w i)).image
        (fun i => i.val + 1) = I).card

-- The empty content has exactly one rearrangement with no descents.
example : fiberCount (id : Fin 0 → Fin 0) ∅ = 1 := by decide

-- With descent set {1}, content (0,1,1) contributes once and (0,1,2) contributes twice.
example : fiberCount (fun i : Fin 3 => min i 1) {1} = 1 ∧
    fiberCount (id : Fin 3 → Fin 3) {1} = 2 := by decide

open Classical parkingFunction_descentSet_card_eq_ascentSet in
example :
    ∑ β ∈ Finset.univ.filter (fun β : Fin 3 → Fin 3 => IsParkingFunction 3 β ∧ Monotone β),
      fiberCount β {1} = 5 := by
  calc
    _ = countWith 3 (· > ·) {1} := sum_ndpf_multisetDescent_eq 3 {1} (by decide)
    _ = 5 := by decide

end MetaMathlibExt.sum_ndpf_multisetDescent_eq

namespace MetaMathlibExt

private def threeComparisons (f : Fin 4 → Fin 4) : Fin 3 → Ordering :=
  fun i => compare (f i.castSucc) (f i.succ)

-- The sorted zero-based preferences are 0, 1, 2, 2. The four lower-tail counts are 1, 2, 4, 4.
-- In the original order the adjacent pairs give an ascent, a tie and a descent, respectively.
example : IsParkingFunction 4 ![1, 2, 2, 0] ∧
    threeComparisons ![1, 2, 2, 0] = ![.lt, .eq, .gt] := by
  exact ⟨(isParkingFunction_iff_card_filter_le _ _).2 (by decide), by decide⟩

-- There are no thresholds to check for the empty parking function.
example : IsParkingFunction 0 id :=
  (isParkingFunction_iff_card_filter_le _ _).2 (fun k => k.elim0)

example (w : Fin 3 → Ordering) :
    ∃ f : Fin 4 → Fin 4, IsParkingFunction 4 f ∧ threeComparisons f = w :=
  exists_parkingFunction_statEnc 4 w

end MetaMathlibExt

namespace MetaMathlibExt.card_peakless_parkingFunction_max_ties

-- The words of `s` with no peaks and `n - 1` ties.
private def peaklessMaxTies (n : ℕ) (s : Finset (Fin n → Fin n)) : Finset (Fin n → Fin n) :=
  s.filter fun f =>
    (∀ i j k : Fin n, j.val = i.val + 1 → k.val = j.val + 1 → ¬ (f i < f j ∧ f k < f j)) ∧
      (Finset.univ.filter (fun i => ∃ j, j.val = i.val + 1 ∧ f i = f j)).card = n - 1

private abbrev parking (n : ℕ) : Finset (Fin n → Fin n) :=
  Finset.univ.filter fun f => IsParkingFunction n f

-- The three constant words qualify; the parking condition keeps only the all-ones word `1 1 1`.
example : (peaklessMaxTies 3 Finset.univ).card = 3 ∧
    peaklessMaxTies 3 (parking 3) = {fun _ => 0} := by
  decide

-- The count is also `1` for the empty word, which the theorem excludes.
example : (peaklessMaxTies 0 (parking 0)).card = 1 := by decide

example : (peaklessMaxTies 5 (parking 5)).card = 1 :=
  card_peakless_parkingFunction_max_ties 5 (by omega)

end MetaMathlibExt.card_peakless_parkingFunction_max_ties

namespace MetaMathlibExt.valleyless_tieless_prepend_one_bijOn

private def words (n : ℕ) : Finset (Fin n → Fin n) :=
  Finset.univ.filter fun f => IsParkingFunction n f ∧
    (∀ i j : Fin n, j.val = i.val + 1 → f i ≠ f j) ∧
    ∀ i j k : Fin n, j.val = i.val + 1 → k.val = j.val + 1 → ¬ (f j < f i ∧ f j < f k)

private abbrev images (n : ℕ) : Set (Fin (n + 1) → Fin (n + 1)) :=
  (fun f : Fin n → Fin n => Fin.cons (0 : Fin (n + 1)) fun i => (f i).succ) '' (words n : Set _)

-- At the smallest allowed length the sole image is (1, 2) in one-based preferences.
example : images 1 = {![0, 1]} := by
  unfold images words
  rw [(valleyless_tieless_prepend_one_bijOn 1 (by decide)).image_eq]
  ext g
  revert g
  decide

-- Both orders of the two tail entries occur. The word (1, 2, 1) fails the endpoint condition.
example : images 2 = {![0, 1, 2], ![0, 2, 1]} := by
  unfold images words
  rw [(valleyless_tieless_prepend_one_bijOn 2 (by decide)).image_eq]
  ext g
  revert g
  decide

end MetaMathlibExt.valleyless_tieless_prepend_one_bijOn

namespace MetaMathlibExt

private def uudd : DyckWord := (0 : DyckWord).nest.nest

private def udud : DyckWord := (0 : DyckWord).nest + (0 : DyckWord).nest

-- The nested word fills the top row with 1,2 and the bottom row with 3,4.
example (i : ℕ) :
    let T := dyckWordToTwoRowTableau (n := 2) uudd (by simp [uudd])
    ((∃ j < 2, T 0 j = i + 1) ↔ i = 0 ∨ i = 1) ∧
      ((∃ j < 2, T 1 j = i + 1) ↔ i = 2 ∨ i = 3) := by
  dsimp only
  have h := dyckWordToTwoRowTableau_row_entries uudd (n := 2) (by simp [uudd]) i
  have hu : uudd.toList[i]? = some DyckStep.U ↔ i = 0 ∨ i = 1 := by
    change [DyckStep.U, .U, .D, .D][i]? = some DyckStep.U ↔ _
    rcases i with _ | _ | _ | _ | i <;> simp
  have hd : uudd.toList[i]? = some DyckStep.D ↔ i = 2 ∨ i = 3 := by
    change [DyckStep.U, .U, .D, .D][i]? = some DyckStep.D ↔ _
    rcases i with _ | _ | _ | _ | i <;> simp
  exact ⟨h.1.trans hu, h.2.trans hd⟩

-- The alternating word instead fills the top row with 1,3 and the bottom row with 2,4.
example (i : ℕ) :
    let T := dyckWordToTwoRowTableau (n := 2) udud (by simp [udud])
    ((∃ j < 2, T 0 j = i + 1) ↔ i = 0 ∨ i = 2) ∧
      ((∃ j < 2, T 1 j = i + 1) ↔ i = 1 ∨ i = 3) := by
  dsimp only
  have h := dyckWordToTwoRowTableau_row_entries udud (n := 2) (by simp [udud]) i
  have hu : udud.toList[i]? = some DyckStep.U ↔ i = 0 ∨ i = 2 := by
    change [DyckStep.U, .D, .U, .D][i]? = some DyckStep.U ↔ _
    rcases i with _ | _ | _ | _ | i <;> simp
  have hd : udud.toList[i]? = some DyckStep.D ↔ i = 1 ∨ i = 3 := by
    change [DyckStep.U, .D, .U, .D][i]? = some DyckStep.D ↔ _
    rcases i with _ | _ | _ | _ | i <;> simp
  exact ⟨h.1.trans hu, h.2.trans hd⟩

-- The size-zero shape has no cells, and every off-shape entry is zero.
example (i j : ℕ) : dyckWordToTwoRowTableau (n := 0) 0 (by simp) i j = 0 := by
  apply SemistandardYoungTableau.zeros
  rw [YoungDiagram.mem_ofRowLens]
  rintro ⟨hi, hj⟩
  have hi' : i = 0 ∨ i = 1 := by simp at hi; omega
  rcases hi' with rfl | rfl <;> simp at hj

-- A client can use the bijection's word-to-row property at a one-step position.
example : ∃ T : SemistandardYoungTableau
    (YoungDiagram.ofRowLens [2, 2] (by simp [List.sortedGE_cons, List.sortedGE_nil])),
    ∃ j < 2, T 1 j = 2 := by
  obtain ⟨f, hf, -⟩ := exists_dyckWord_standardYoungTableau_bijOn 2
  exact ⟨f udud, (hf udud (by simp [udud]) 1).2 (by decide +kernel)⟩

end MetaMathlibExt
