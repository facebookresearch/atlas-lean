/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HPFolding.Score
import Mathlib.Tactic

/-!
# Disjoint odd runs across a rectangle
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HPFolding.Strips

open StatMech.Lattice Finset

abbrev Near (p q : Site 2) := (hypercubicLattice 2).Adj p q

theorem straight {ι : Type} [Fintype ι] (m n : ℕ) (hm : m % 2 = 0)
    (hn : Fintype.card ι = n) (f : ι → ℕ → Site 2)
    (hbox : ∀ i j, j ≤ m → 0 ≤ f i j 0 ∧ f i j 0 ≤ m ∧ 1 ≤ f i j 1 ∧ f i j 1 ≤ n)
    (hend : ∀ i j, j = 0 ∨ j = m → f i j 0 = 0 ∨ f i j 0 = m)
    (hs : ∀ i j, j < m → Near (f i j) (f i (j + 1)))
    (hinj : ∀ i j i' j', j ≤ m → j' ≤ m → f i j = f i' j' → i = i' ∧ j = j') :
    (∀ i, f i 0 1 = f i m 1) ∧ Function.Injective (fun i => f i 0 1) := by
  classical
  have peel (k : ℕ) (hk : 2 * k ≤ m) :
      (∀ i j, k ≤ j → j ≤ m - k → (k : ℤ) ≤ f i j 0 ∧ f i j 0 ≤ (m : ℤ) - k) ∧
      (∀ i j, j = k ∨ j = m - k → f i j 0 = k ∨ f i j 0 = (m : ℤ) - k) ∧
      (∀ i, f i k 1 = f i 0 1 ∧ f i (m - k) 1 = f i m 1) := by
    induction k with
    | zero =>
      simp only [Nat.cast_zero, sub_zero, Nat.zero_le, true_implies]
      exact ⟨fun i j hj => ⟨(hbox i j hj).1, (hbox i j hj).2.1⟩, hend, fun _ => ⟨trivial, rfl⟩⟩
    | succ k ih =>
      obtain ⟨bounds, ends, levels⟩ := ih (by omega)
      let edge (b : Bool) := if b then k else m - k
      let border : Finset (ℤ × ℤ) := ({(k : ℤ), (m : ℤ) - k} : Finset ℤ) ×ˢ Icc 1 (n : ℤ)
      let pos (p : ι × Bool) : ℤ × ℤ := (f p.1 (edge p.2) 0, f p.1 (edge p.2) 1)
      have endpt (b : Bool) : edge b = k ∨ edge b = m - k := by cases b <;> simp [edge]
      have ext (x y : Site 2) (h₀ : x 0 = y 0) (h₁ : x 1 = y 1) : x = y := by
        funext j; fin_cases j <;> assumption
      have ho : univ.image pos = border := by
        apply eq_of_subset_of_card_le
        · intro z hz
          obtain ⟨⟨i, b⟩, -, rfl⟩ := mem_image.mp hz
          apply mem_product.mpr
          refine ⟨?_, mem_Icc.mpr (hbox i (edge b) (by have := endpt b; omega)).2.2⟩
          exact mem_insert.mpr ((ends i _ (endpt b)).imp_right mem_singleton.mpr)
        · have hi : Function.Injective pos := by
            rintro ⟨i,b⟩ ⟨u,c⟩ h
            have hex := ext _ _ (congrArg Prod.fst h : f i (edge b) 0 = f u (edge c) 0)
              (congrArg Prod.snd h)
            obtain ⟨rfl, e⟩ := hinj i (edge b) u (edge c) (by have := endpt b; omega)
              (by have := endpt c; omega) hex
            cases b <;> cases c <;> simp [edge] at e ⊢ <;> omega
          rw [card_image_of_injective _ hi, card_univ, Fintype.card_prod, Fintype.card_bool, hn]
          have ne : (k : ℤ) ≠ (m : ℤ) - k := by omega
          simp only [border, card_product, card_insert_of_notMem (mt mem_singleton.mp ne),
            card_singleton, Int.card_Icc]
          rw [show (n : ℤ) + 1 - 1 = n by omega, Int.toNat_natCast]
          omega
      have interior (i : ι) (j : ℕ) (hl : k + 1 ≤ j) (hr : j ≤ m - (k + 1)) :
          ((k + 1 : ℕ) : ℤ) ≤ f i j 0 ∧ f i j 0 ≤ (m : ℤ) - (k + 1 : ℕ) := by
        have h := bounds i j (by omega) (by omega)
        by_contra! hx
        have hz : (f i j 0, f i j 1) ∈ border := by
          refine mem_product.mpr ⟨?_, mem_Icc.mpr (hbox i j (by omega)).2.2⟩
          rw [mem_insert, mem_singleton]
          dsimp only
          omega
        rw [← ho] at hz
        obtain ⟨⟨u,b⟩, -, he⟩ := mem_image.mp hz
        have hy := ext _ _ (congrArg Prod.fst he : f u (edge b) 0 = f i j 0) (congrArg Prod.snd he)
        have he' := endpt b
        have := (hinj u (edge b) i j (by omega) (by omega) hy).2
        omega
      have inward (i : ι) (j j' : ℕ) (hj : j = k ∨ j = m - k)
          (hj' : k + 1 ≤ j' ∧ j' ≤ m - (k + 1)) (ha : Near (f i j) (f i j')) :
          (f i j' 0 = (k + 1 : ℕ) ∨ f i j' 0 = (m : ℤ) - (k + 1 : ℕ)) ∧
            f i j' 1 = f i j 1 := by
        have h := interior i j' hj'.1 hj'.2
        have h' := ends i j hj
        simp only [Near, hypercubicLattice_adj, Fin.sum_univ_two] at ha
        omega
      have l (i) := inward i k (k + 1) (.inl rfl) (by omega) (hs i k (by omega))
      have r (i) := inward i (m - k) (m - (k + 1)) (.inr rfl) (by omega) (by
        have e := hs i (m - (k + 1)) (by omega)
        rw [show m - (k + 1) + 1 = m - k by omega] at e
        exact e.symm)
      refine ⟨interior, ?_, fun i => ⟨(l i).2.trans (levels i).1, (r i).2.trans (levels i).2⟩⟩
      rintro i _ (rfl | rfl)
      · exact (l i).1
      · exact (r i).1
  obtain ⟨h, -, hh⟩ := peel (m / 2) (by omega)
  have hmid : m - m / 2 = m / 2 := by omega
  rw [hmid] at h hh
  refine ⟨fun i => (hh i).1.symm.trans (hh i).2, fun i j he => ?_⟩
  apply (hinj i (m / 2) j (m / 2) (by omega) (by omega) ?_).1
  funext u
  fin_cases u
  · change f i (m / 2) 0 = f j (m / 2) 0
    have := h i _ le_rfl le_rfl
    have := h j _ le_rfl le_rfl
    omega
  · exact (hh i).1.trans (he.trans (hh j).1.symm)

end MetaMathlibExt.Complexity.NPComplete.HPFolding.Strips
