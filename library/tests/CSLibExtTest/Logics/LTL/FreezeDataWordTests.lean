/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.LTL.FreezeDataWord
import Mathlib.Order.Hom.Set

/-! # Regression tests for freeze LTL on nonempty finite words -/

namespace CSLibExtTest.Logics.LTL.FreezeDataWord

open Cslib.LTL.Freeze

-- The word true, false, true has no data attributes at all.
private def letters (i : Fin 3) : Bool × (Fin 0 → ℕ) :=
  (if i = 1 then false else true, Fin.elim0)

-- At the last letter, next fails even though its operand holds both there and at the start.
example : ¬ SatisfiesAt letters (.next (.atom true)) 2 none := by
  rw [SatisfiesAt.next_iff]
  rintro ⟨j, hj, _⟩
  have h := j.isLt
  change j.val = 3 at hj
  omega

example : SatisfiesAt letters (.next (.atom false)) 0 none := by
  exact SatisfiesAt.next_iff.mpr ⟨1, rfl, SatisfiesAt.atom_iff.mpr rfl⟩

example : SatisfiesAt letters (.and (.atom false) (.not (.atom true))) 1 none := by
  refine SatisfiesAt.and_iff.mpr ⟨SatisfiesAt.atom_iff.mpr rfl, SatisfiesAt.not_iff.mpr ?_⟩
  intro h
  have heq := SatisfiesAt.atom_iff.mp h
  change false = true at heq
  cases heq

-- At the last letter, until can succeed right here, even with a false left operand.
example : SatisfiesAt letters (.until (.atom false) (.atom true)) 2 none := by
  apply SatisfiesAt.until_iff.mpr
  refine ⟨2, le_rfl, SatisfiesAt.atom_iff.mpr rfl, ?_⟩
  exact fun j hj hj' => (not_lt_of_ge hj hj').elim

-- From the middle letter, the left operand need not hold before the starting position.
example : SatisfiesAt letters (.until (.atom false) (.atom true)) 1 none := by
  apply SatisfiesAt.until_iff.mpr
  refine ⟨2, by decide, SatisfiesAt.atom_iff.mpr rfl, ?_⟩
  intro j hj hj'
  change 1 ≤ j.val at hj
  change j.val < 2 at hj'
  have he : j = 1 := Fin.ext (by change j.val = 1; omega)
  subst j
  exact SatisfiesAt.atom_iff.mpr rfl

-- Nor may until look back to find the false letter when started at the last letter.
example : ¬ SatisfiesAt letters (.until (.atom true) (.atom false)) 2 none := by
  rw [SatisfiesAt.until_iff]
  rintro ⟨k, hk, hf, _⟩
  change 2 ≤ k.val at hk
  have he : k = 2 := Fin.ext (by
    have := k.isLt
    change k.val = 2
    omega)
  subst k
  have heq := SatisfiesAt.atom_iff.mp hf
  change true = false at heq
  cases heq

-- Until fails at position 1 if the left operand is false there and the right only holds later.
example : ¬ SatisfiesAt letters (.until (.atom true) (.atom true)) 1 none := by
  rw [SatisfiesAt.until_iff]
  rintro ⟨k, hk, hr, hl⟩
  have hne : k ≠ 1 := by
    rintro rfl
    have heq := SatisfiesAt.atom_iff.mp hr
    change false = true at heq
    cases heq
  have heq := SatisfiesAt.atom_iff.mp (hl 1 le_rfl (lt_of_le_of_ne hk (Ne.symm hne)))
  change false = true at heq
  cases heq

private abbrev Grid := Fin 2 × Fin 2

private def west : Grid := (1, 0)
private def north : Grid := (0, 1)
private def origin : Grid := (0, 0)

-- The two adjacent roots have isomorphic two-element downsets, via swapping coordinates.
private def swapDownsets : Set.Iic west ≃o Set.Iic north :=
  (OrderIso.prodComm : Grid ≃o Grid).Iic west

private def gridWord (last : Grid → ℕ) (i : Fin 2) : Bool × (Grid → ℕ) :=
  if i = 0 then (false, fun a => a.1.val) else (true, last)

private def westRegister : PartialValuation Grid ℕ := ⟨west, fun a => a.val.1.val⟩

-- Truncate the stored downset {(0,0), (1,0)} to {(0,0)}, with the value 0.
example : SatisfiesAt (gridWord fun a => a.2.val) (.check origin) 1 (some westRegister) := by
  refine SatisfiesAt.check_some_iff.mpr ⟨origin, by decide, OrderIso.refl _, ?_⟩
  intro a
  have ha : a.val ≤ origin := a.property
  have hx : a.val.1 = 0 := le_antisymm ha.1 (Fin.zero_le _)
  have hy : a.val.2 = 0 := le_antisymm ha.2 (Fin.zero_le _)
  change a.val.1.val = a.val.2.val
  rw [hx, hy]

-- Across the different roots, the value sequence on the two-element downsets is 0, 1 in both.
example : SatisfiesAt (gridWord fun a => a.2.val) (.check north) 1 (some westRegister) := by
  exact SatisfiesAt.check_some_iff.mpr ⟨west, le_rfl, swapDownsets, fun _ => rfl⟩

-- Next keeps the register from position zero for a check at position one.
example : SatisfiesAt (gridWord fun a => a.2.val) (.freeze west (.next (.check north))) 0 none := by
  apply SatisfiesAt.freeze_iff.mpr
  refine SatisfiesAt.next_iff.mpr ⟨1, rfl, ?_⟩
  exact SatisfiesAt.check_some_iff.mpr ⟨west, le_rfl, swapDownsets, fun _ => rfl⟩

-- Reversing 0, 1 to 1, 0 gives an ordinary value-preserving bijection of the two chains but
-- not an order isomorphism: every permissible restriction contains the least element (0,0).
example : ¬ SatisfiesAt (gridWord fun a => 1 - a.2.val) (.check north) 1 (some westRegister) := by
  rw [SatisfiesAt.check_some_iff]
  rintro ⟨y, _, e, he⟩
  have hmin (a : Grid) : origin ≤ a := ⟨Fin.zero_le _, Fin.zero_le _⟩
  let lo : Set.Iic y := ⟨origin, hmin y⟩
  let lo' : Set.Iic north := ⟨origin, hmin north⟩
  have hmap : e lo = lo' := le_antisymm
    (by simpa using e.monotone (show lo ≤ e.symm lo' from hmin _)) (hmin _)
  have hval := he lo
  rw [hmap] at hval
  change (0 : ℕ) = 1 at hval
  cases hval

-- Both incomparable grid neighbours lie below (1,1).
example : ¬ IsTreeQuasiOrder Grid := by
  rw [isTreeQuasiOrder_iff_no_fork]
  exact fun h => h ⟨west, north, (1, 1), by decide, by decide, by decide, by decide⟩

section

private inductive Tag where
  | first | second
  deriving DecidableEq

local instance : Preorder Tag := Preorder.lift fun _ => (0 : ℕ)

-- Distinct order-equivalent attributes still have individually observable data values.
private def indiscreteWord (i : Fin 2) : Unit × (Tag → ℕ) :=
  ((), fun a => if i = 1 ∧ a = .second then 1 else 0)

example : ¬ SatisfiesAt indiscreteWord (.freeze .first (.next (.check .first))) 0 none := by
  rw [SatisfiesAt.freeze_iff, SatisfiesAt.next_iff]
  rintro ⟨j, hj, h⟩
  have hj' : j = 1 := Fin.ext hj
  subst j
  obtain ⟨_, _, e, he⟩ := SatisfiesAt.check_some_iff.mp h
  let a : Set.Iic Tag.first := ⟨.second, show (0 : ℕ) ≤ 0 from le_rfl⟩
  have hval := he (e.symm a)
  rw [e.apply_symm_apply] at hval
  change (0 : ℕ) = 1 at hval
  cases hval

end

private def chainWord (i : Fin 2) : Bool × (Fin 2 → ℕ) := (i != 0, Fin.val)

-- A freeze at 0 saves only the bottom of the chain. The two-value top downset cannot match it.
example : ¬ SatisfiesAt chainWord (.freeze 0 (.next (.check 1))) 0 none := by
  rw [SatisfiesAt.freeze_iff, SatisfiesAt.next_iff]
  rintro ⟨j, hj, h⟩
  have hj' : j = 1 := Fin.ext hj
  subst j
  obtain ⟨y, hy, e, he⟩ := SatisfiesAt.check_some_iff.mp h
  let one : Set.Iic (1 : Fin 2) := ⟨1, by
    change (1 : Fin 2) ≤ 1
    exact le_rfl⟩
  let a := e.symm one
  have ha : a.val ≤ (0 : Fin 2) := le_trans a.property hy
  have hz : a.val = 0 := le_antisymm ha (Fin.zero_le _)
  have hv := he a
  rw [show e a = one from e.apply_symm_apply one] at hv
  change a.val.val = 1 at hv
  rw [hz] at hv
  cases hv

-- Until first sees the true letter at 1. Its left operand reads the saved value at position 0.
example : SatisfiesAt chainWord (.freeze 0 (.until (.check 0) (.atom true))) 0 none := by
  apply SatisfiesAt.freeze_iff.mpr
  apply SatisfiesAt.until_iff.mpr
  refine ⟨1, Fin.zero_le _, SatisfiesAt.atom_iff.mpr rfl, ?_⟩
  intro j _ hj
  change j.val < 1 at hj
  have hj' : j = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj))
  subst j
  exact SatisfiesAt.check_some_iff.mpr ⟨0, le_rfl, OrderIso.refl _, fun _ => rfl⟩

private def sequenceWord (i : Fin 2) : Bool × (Fin 1 → ℕ) := (true, fun _ => i.val)

-- The second freeze replaces the previously stored 0 by 1. The new check therefore holds.
private theorem nested_freeze (r : Option (PartialValuation (Fin 1) ℕ)) :
    SatisfiesAt sequenceWord (.freeze 0 (.next (.freeze 0 (.check 0)))) 0 r := by
  apply SatisfiesAt.freeze_iff.mpr
  refine SatisfiesAt.next_iff.mpr ⟨1, rfl, SatisfiesAt.freeze_iff.mpr ?_⟩
  exact SatisfiesAt.check_some_iff.mpr ⟨0, le_rfl, OrderIso.refl _, fun _ => rfl⟩

-- Freeze is a binder, not a side effect shared between the conjuncts.
example : ¬ SatisfiesAt sequenceWord (.and (.freeze 0 (.check 0)) (.check 0)) 0 none :=
  fun h => SatisfiesAt.not_check_none 0 (SatisfiesAt.and_iff.mp h).2

example : ¬ (Formula.next (.check 0) : Formula Bool (Fin 1)).IsSentence :=
  fun h => Formula.not_isSentence_check 0 (Formula.isSentence_next_iff.mp h)

-- Client: use the independently checked nested-freeze instance to construct an actual model,
-- even if the initial register was filled with an unrelated value.
example : Satisfiable ℕ (.freeze 0 (.next (.freeze 0 (.check 0))) : Formula Bool (Fin 1)) := by
  have h := Formula.isSentence_freeze (Letter := Bool) (0 : Fin 1) (.next (.freeze 0 (.check 0)))
  let initial : PartialValuation (Fin 1) ℕ := ⟨0, fun _ => 99⟩
  have h' := (SatisfiesAt.iff_of_isSentence h (s := some initial)).mp (nested_freeze none)
  exact satisfiable_of_satisfies ((satisfies_iff_at h (some initial)).mpr h')

end CSLibExtTest.Logics.LTL.FreezeDataWord
