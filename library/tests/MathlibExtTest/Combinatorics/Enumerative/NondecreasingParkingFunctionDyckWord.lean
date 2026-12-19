/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fin.VecNotation
import MathlibExt.Combinatorics.Enumerative.NondecreasingParkingFunctionDyckWord

/-! # Regression tests for the Dyck word and nondecreasing parking function bijection -/

namespace MetaMathlibExt

open DyckStep

private def nested : DyckWord := (0 : DyckWord).nest.nest
private def alternating : DyckWord := (0 : DyckWord).nest + (0 : DyckWord).nest

-- At semilength two, the up-step positions are (0, 1) and (0, 2), respectively.
private def table (w : DyckWord) : Fin 2 → Fin 2 :=
  if w = nested then ![0, 0] else ![0, 1]

private lemma length_four {w : DyckWord} (hw : w.semilength = 2) : w.toList.length = 4 := by
  rw [← w.two_mul_semilength_eq_length, hw]

private lemma words_length_two {w : DyckWord} (hw : w.semilength = 2) :
    w = nested ∨ w = alternating := by
  obtain ⟨a, l, ha, hlen⟩ := List.length_eq_succ_iff.mp (length_four hw)
  obtain ⟨b, l, hb, hlen⟩ := List.length_eq_succ_iff.mp hlen
  obtain ⟨c, l, hc, hlen⟩ := List.length_eq_succ_iff.mp hlen
  obtain ⟨d, l, hd, hlen⟩ := List.length_eq_succ_iff.mp hlen
  have hl : w.toList = [a, b, c, d] := by
    rw [← ha, ← hb, ← hc, ← hd, List.length_eq_zero_iff.mp hlen]
  have hne : w.toList ≠ [] := by rw [hl]; simp
  have ha := w.head_eq_U hne
  have hd : w.toList.getLast? = some D := by
    rw [List.getLast?_eq_some_getLast hne, w.getLast_eq_D]
  simp only [hl, List.head_cons] at ha
  rw [hl] at hd
  change some d = some D at hd
  have hd := Option.some.inj hd
  subst a
  subst d
  have hcount := w.count_U_eq_count_D
  rw [hl] at hcount
  cases b <;> cases c <;> simp at hcount
  · exact Or.inl (DyckWord.ext hl)
  · exact Or.inr (DyckWord.ext hl)

private lemma parking_length_two (f : Fin 2 → Fin 2) :
    IsParkingFunction 2 f ∧ Monotone f ↔ f = ![0, 0] ∨ f = ![0, 1] := by
  rw [isParkingFunction_iff_card_filter_le]
  exact of_decide_eq_true (by revert f; decide)

-- Verify every step index of each word against the independent table.
example : ∀ w : DyckWord, w.semilength = 2 → ∀ (i : Fin 2) (k : ℕ),
    w.toList[k]? = some U → (w.toList.take k).count U = i.val →
    (table w i).val = (w.toList.take k).count D := by
  intro w hw i k hu hi
  have hk := (List.getElem?_eq_some_iff.mp hu).1
  rw [length_four hw] at hk
  let j : Fin 4 := ⟨k, hk⟩
  have check (v : DyckWord) (hv : v = nested ∨ v = alternating) :
      ∀ (i : Fin 2) (j : Fin 4), v.toList[j.val]? = some U →
        (v.toList.take j.val).count U = i.val →
        (table v i).val = (v.toList.take j.val).count D := by
    rcases hv with rfl | rfl <;> decide
  exact check w (words_length_two hw) i j hu hi

-- The independent table both separates the two words and covers exactly the target functions.
example : Set.BijOn table {w | w.semilength = 2} {f | IsParkingFunction 2 f ∧ Monotone f} := by
  have hn : table nested = ![0, 0] := by decide
  have ha : table alternating = ![0, 1] := by decide
  have hne : table nested ≠ table alternating := by decide
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    apply (parking_length_two _).mpr
    rcases words_length_two hw with rfl | rfl
    · exact Or.inl hn
    · exact Or.inr ha
  · intro w hw v hv he
    rcases words_length_two hw with rfl | rfl <;> rcases words_length_two hv with rfl | rfl
    · rfl
    · exact (hne he).elim
    · exact (hne he.symm).elim
    · rfl
  · intro f hf
    rcases (parking_length_two f).mp hf with rfl | rfl
    · exact ⟨nested, by decide, hn⟩
    · exact ⟨alternating, by decide, ha⟩

-- At semilength zero both sides consist of just their empty object.
example : Set.BijOn (fun _ : DyckWord => (Fin.elim0 : Fin 0 → Fin 0))
    {w | w.semilength = 0} {f | IsParkingFunction 0 f ∧ Monotone f} := by
  have emptyWord {w : DyckWord} (hw : w.semilength = 0) : w = 0 := by
    apply DyckWord.toList_eq_nil.mp (List.length_eq_zero_iff.mp ?_)
    simp [← w.two_mul_semilength_eq_length, hw]
  refine ⟨fun _ _ => ⟨(isParkingFunction_iff_card_filter_le _ _).mpr (fun i => i.elim0),
    fun i => i.elim0⟩, ?_, ?_⟩
  · intro w hw v hv _
    exact (emptyWord hw).trans (emptyWord hv).symm
  · intro f _
    exact ⟨0, DyckWord.semilength_zero, funext fun i => i.elim0⟩

-- Client check: the second up step of UDUD is at position 2 and has one down step before it.
example : ∃ g : DyckWord → Fin 2 → Fin 2, g alternating 1 = 1 := by
  obtain ⟨g, hcount, _⟩ := exists_dyckWord_nondecreasing_parkingFunction_bijOn 2
  exact ⟨g, Fin.ext (hcount alternating (by decide) 1 2 (by decide) (by decide))⟩

-- Use surjectivity and the count equation for the very same bijection.
example : ∃ g : DyckWord → Fin 2 → Fin 2,
    g alternating = ![0, 1] ∧ g nested = ![0, 0] := by
  obtain ⟨g, hcount, hbij⟩ := exists_dyckWord_nondecreasing_parkingFunction_bijOn 2
  have hn : g nested = ![0, 0] := by
    funext i
    have hi : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
    rcases hi i with rfl | rfl
    · exact Fin.ext (hcount nested (by decide) 0 0 (by decide) (by decide))
    · exact Fin.ext (hcount nested (by decide) 1 1 (by decide) (by decide))
  have hf := (parking_length_two ![0, 1]).mpr (Or.inr rfl)
  obtain ⟨w, hw, hgw⟩ := hbij.surjOn
    (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩))
  refine ⟨g, ?_, hn⟩
  rcases words_length_two hw with rfl | rfl
  · have hne : (![0, 0] : Fin 2 → Fin 2) ≠ ![0, 1] := by decide
    exact (hne (hn.symm.trans hgw)).elim
  · exact hgw

end MetaMathlibExt
