/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.GeneralLinearGroup.SplitElementaryWordLength
import Mathlib.Tactic.FinCases

/-! # A three-letter word whose length is sharp under split coefficients -/

open Matrix Matrix.GeneralLinearGroup

namespace MathlibExtTest.SplitElementaryWordLength

private abbrev G := GL (Fin 2) ℤ
private abbrev H := GL (Fin 2) (ℤ × ℤ)
private def U (a : ℤ) : G := elementary 0 1 (by decide) a
private def L (a : ℤ) : G := elementary 1 0 (by decide) a
private def w : List G := [U 1, L 1, U 2]
private def d (i : Fin 2) (g : G) : ℤ := g.val i i

private def diag : ℤ →+* ℤ × ℤ := (RingHom.id ℤ).prod (RingHom.id ℤ)
private def f : G →* H := mapRingHom diag
private def r : ℤ × ℤ →+* ℤ := RingHom.fst ℤ ℤ

private theorem rcomp : r.comp diag = RingHom.id ℤ := by
  ext x
  rfl

private theorem upper_or_lower {g : G} (hg : g ∈ elementarySet (Fin 2) ℤ) :
    (∃ a : ℤ, g = U a) ∨ (∃ a : ℤ, g = L a) := by
  rcases hg with ⟨i, j, hij, a, rfl⟩
  fin_cases i <;> fin_cases j <;>
    first | exact (hij rfl).elim | exact Or.inl ⟨a, rfl⟩ | exact Or.inr ⟨a, rfl⟩

private theorem short_has_unit_diagonal (xs : List G) (h : xs.length ≤ 2)
    (hw : ∀ g ∈ xs, g ∈ elementarySet (Fin 2) ℤ) : d 0 xs.prod = 1 ∨ d 1 xs.prod = 1 := by
  rcases xs with _ | ⟨x, xs⟩
  · exact Or.inl rfl
  rcases xs with _ | ⟨y, xs⟩
  · rcases upper_or_lower (hw x (by simp)) with ⟨a, rfl⟩ | ⟨a, rfl⟩
    all_goals left; simp [d, U, L, coe_elementary, Matrix.single]
  rcases xs with _ | ⟨z, xs⟩
  · have hx := upper_or_lower (hw x (by simp))
    have hy := upper_or_lower (hw y (by simp))
    rcases hx with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rcases hy with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · left
      simp [d, U, coe_elementary, Matrix.single]
    · right
      simp [d, U, L, coe_elementary, Matrix.one_apply, Matrix.single, Matrix.mul_apply]
    · left
      simp [d, U, L, coe_elementary, Matrix.one_apply, Matrix.single, Matrix.mul_apply]
    · left
      simp [d, L, coe_elementary, Matrix.single]
  · simp only [List.length_cons] at h
    omega

private theorem w_entries : d 0 w.prod = 2 ∧ d 1 w.prod = 3 := by decide

private theorem w_mem : ∀ g ∈ w, g ∈ elementarySet (Fin 2) ℤ := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · exact ⟨0, 1, by decide, 1, rfl⟩
  · exact ⟨1, 0, by decide, 1, rfl⟩
  · exact ⟨0, 1, by decide, 2, rfl⟩

/-- The two words differ in an actual matrix entry when their order is reversed. -/
example : d 0 w.reverse.prod = 3 ∧ d 0 w.prod = 2 := by decide

/-- The coefficient image retains the two different diagonal entries. -/
example : (f w.prod).val 0 0 = (2, 2) ∧ (f w.reverse.prod).val 0 0 = (3, 3) := by decide

/-- Over the product ring there is a word of length three, but no shorter word. -/
example :
    (∃ xs : List H, xs.length = 3 ∧
      (∀ g ∈ xs, g ∈ elementarySet (Fin 2) (ℤ × ℤ)) ∧ xs.prod = f w.prod) ∧
    ¬ ∃ xs : List H, xs.length ≤ 2 ∧
      (∀ g ∈ xs, g ∈ elementarySet (Fin 2) (ℤ × ℤ)) ∧ xs.prod = f w.prod := by
  constructor
  · exact (exists_elementary_list_length_eq_iff_of_split diag r rcomp w.prod 3).mp
      ⟨w, rfl, w_mem, rfl⟩
  · rintro ⟨xs, hlen, hw, hprod⟩
    obtain ⟨ys, hylen, hymem, hyprod⟩ :=
      (exists_elementary_list_length_eq_iff_of_split diag r rcomp w.prod xs.length).mpr
        ⟨xs, rfl, hw, hprod⟩
    have hDiag := short_has_unit_diagonal ys (hylen ▸ hlen) hymem
    rw [hyprod, w_entries.1, w_entries.2] at hDiag
    norm_num at hDiag

private abbrev Pair := {ij : Fin 2 × Fin 2 // ij.1 ≠ ij.2}
private def upPair : Pair := ⟨(0, 1), by decide⟩
private def loPair : Pair := ⟨(1, 0), by decide⟩
private def paddedProfile : List Pair := [upPair, loPair, upPair, loPair]

/-- The prescribed profile retains its repeated upper pair and its final zero slot. -/
example : ∃ ws : List (Pair × (ℤ × ℤ)), ws.map Prod.fst = paddedProfile ∧
    (ws.map fun x => elementary x.1.1.1 x.1.1.2 x.1.2 x.2).prod = f w.prod := by
  refine (exists_elementary_profile_iff_of_split diag r rcomp w.prod paddedProfile).mp ?_
  refine ⟨[(upPair, 1), (loPair, 1), (upPair, 2), (loPair, 0)], rfl, ?_⟩
  change U 1 * (L 1 * (U 2 * (L 0 * 1))) = w.prod
  have hz : L 0 = 1 := elementary_zero 1 0 _
  rw [hz, mul_one]
  rfl

/-- At rank zero the empty list works with no index witnesses. -/
example : ∃ ws : List (GL (Fin 0) (ℤ × ℤ)), ws.length = 0 ∧
    (∀ g ∈ ws, g ∈ elementarySet (Fin 0) (ℤ × ℤ)) ∧ ws.prod = 1 := by
  have h : ∃ ws : List (GL (Fin 0) ℤ), ws.length = 0 ∧
      (∀ g ∈ ws, g ∈ elementarySet (Fin 0) ℤ) ∧ ws.prod = 1 :=
    ⟨[], rfl, by simp, rfl⟩
  simpa only [map_one] using (exists_elementary_list_length_eq_iff_of_split diag r rcomp
    (1 : GL (Fin 0) ℤ) 0).mp h

/-- At rank one even the identity has no word of length one. -/
example : ¬ ∃ ws : List (GL (Fin 1) (ℤ × ℤ)), ws.length = 1 ∧
    (∀ g ∈ ws, g ∈ elementarySet (Fin 1) (ℤ × ℤ)) ∧ ws.prod = 1 := by
  intro h
  have ht : ∃ ws : List (GL (Fin 1) (ℤ × ℤ)), ws.length = 1 ∧
      (∀ g ∈ ws, g ∈ elementarySet (Fin 1) (ℤ × ℤ)) ∧ ws.prod = mapRingHom diag (1 : GL (Fin 1) ℤ) := by
    simpa only [map_one] using h
  obtain ⟨ws, hn, hw, _⟩ := (exists_elementary_list_length_eq_iff_of_split diag r rcomp
    (1 : GL (Fin 1) ℤ) 1).mpr ht
  rcases ws with _ | ⟨g, ws⟩
  · cases hn
  obtain ⟨i, j, hij, _, _⟩ := hw g (by simp)
  exact hij (Subsingleton.elim i j)

end MathlibExtTest.SplitElementaryWordLength
