/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Gadgets.GridXorSpec

/-!
# The exclusive-or specification of the grid gadgets: entries into the gadget vertices
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Gadgets

open Grid Cslib.Complexity.DenseSAT

variable {R : Type*} [CommRing R]

section CellSpec

variable (φ : CNF) {m V k : ℕ} (r : Fin (m + 1)) (s : Fin (V + 1)) (b : Bool)

set_option linter.flexible false in
set_option maxHeartbeats 4000000 in
-- The case analysis runs over the offsets of the source and the gadget vertices.
theorem cell_inn (hr : (r : ℕ) ≠ 0) (hs : (s : ℕ) ≠ 0) (hb : cellSlot φ r s = some b)
    (s0 : Fin (V + 1)) (hs0 : ∀ x : Fin (V + 1), x = s0 ↔ (x : ℕ) + 1 = s)
    (w : Vtx m V k)
    (hw : ∀ x : Vtx m V k, x = w ↔ (x.2.1 = s ∧ (((r : ℕ) = 1 ∧ (x.1 : ℕ) = 0 ∧ x.2.2 = .inl 0) ∨
      ((r : ℕ) ≠ 1 ∧ (x.1 : ℕ) + 1 = r ∧ x.2.2 = .inl (if b then 1 else 2)))))
    (a : Fin 4) (i : Vtx m V k) (hi : ∀ a', cellG r s a' ≠ i) :
    (gridInt φ m V k : Matrix _ _ R) i (cellG r s a) =
      (if i = (r, s0, .inl 0) ∧ a = 0 then 1 else 0) + (if i = w ∧ a = 3 then 1 else 0) := by
  simp only [hw]
  clear hw
  obtain ⟨r', s', o'⟩ := i
  simp only [Prod.mk.injEq, hs0]
  clear hs0
  rcases o' with i' | ⟨ℓ, j'⟩
  · rw [gridInt_inl]
    fin_cases a <;> fin_cases i' <;> cases b <;>
      simp [gridMat, vadj, valRule, edgeRule, selfLoop, activeKind, offKind, offIdx, hb,
        Fin.val_inj] <;>
      first
      | (simp only [Fin.ext_iff, Fin.val_zero]; split_ifs <;> first | rfl | (exfalso; omega))
      | (intros; subst_vars
         first
         | exact (hi 0 rfl).elim | exact (hi 1 rfl).elim | exact (hi 2 rfl).elim
         | exact (hi 3 rfl).elim)
  · simp only [gridInt_inr_inl, reduceCtorEq, and_false, false_and, ↓reduceIte, zero_add,
      or_false]
    by_cases h : (cellSlot φ r' s').isSome = true
    · simp [h]
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      fin_cases a <;> fin_cases ℓ <;>
        simp [gridMat, vadj, valRule, edgeRule, selfLoop, activeKind, offKind, offIdx,
          Fin.val_inj] <;>
        (intro h1 h2; subst h1 h2; simp [hb] at h)

theorem cell_gad (hb : cellSlot φ r s = some b) (h2 : (2 : R) ^ k = 0) (a a' : Fin 4) :
    (gridInt φ m V k : Matrix _ _ R) (cellG r s a) (cellG r s a') = xorGadget a a' := by
  rw [gridInt_inl]
  fin_cases a <;> fin_cases a' <;>
    simp [gridMat, vadj, valRule, edgeRule, selfLoop, activeKind, offKind, offIdx, hb, xorGadget,
      h2]

theorem cell_uu (hb : cellSlot φ r s = some b) (s0 : Fin (V + 1)) (hs0 : (s0 : ℕ) + 1 = s) :
    (gridInt φ m V k : Matrix _ _ R) (r, s0, .inl 0) (r, s, .inl 0) = 0 := by
  rw [gridInt_inl]
  simp [gridMat, vadj, valRule, edgeRule, offKind, offIdx, hb, Fin.val_inj]
  omega

theorem cell_vv_top (hb : cellSlot φ r s = some b) (hr1 : (r : ℕ) = 1) :
    (gridInt φ m V k : Matrix _ _ R) (0, s, .inl 0) (r, s, .inl (if b then 1 else 2)) = 0 := by
  rw [gridInt_inl]
  rw [hr1] at hb
  cases b <;> simp [gridMat, vadj, valRule, edgeRule, offKind, offIdx, hb, hr1, Fin.val_inj]

theorem cell_vv_mid (hb : cellSlot φ r s = some b) (r0 : Fin (m + 1)) (hr0 : (r0 : ℕ) + 1 = r) :
    (gridInt φ m V k : Matrix _ _ R) (r0, s, .inl (if b then 1 else 2))
      (r, s, .inl (if b then 1 else 2)) = 0 := by
  rw [gridInt_inl]
  have : r ≠ r0 := fun h => by rw [h] at hr0; omega
  cases b <;> simp [gridMat, vadj, valRule, edgeRule, offKind, offIdx, hb, hr0, Fin.val_inj, this]

end CellSpec

end MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Gadgets
