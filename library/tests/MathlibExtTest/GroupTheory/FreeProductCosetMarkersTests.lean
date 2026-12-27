/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import MathlibExt.GroupTheory.FreeProductCosetMarkers

open Monoid.CoprodI

private abbrev FType (G H : Type) [Group G] [Group H] : Bool → Type :=
  fun b => bif b then H else G × Multiplicative ℤ

private local instance instGroupF (G H : Type) [Group G] [Group H] :
    ∀ b, Group (FType G H b) :=
  Bool.rec (motive := fun b => Group (FType G H b))
    (inferInstance : Group (G × Multiplicative ℤ)) (inferInstance : Group H)

private theorem toList_single (G H : Type) [Group G] [Group H]
    (b : Bool) (x : FType G H b) (hx : x ≠ 1)
    [∀ i, DecidableEq (FType G H i)] :
    (Word.equiv (of (M := FType G H) (i := b) x)).toList = [⟨b, x⟩] := by
  change (of (M := FType G H) (i := b) x • (Word.empty : Word (FType G H))).toList = [⟨b, x⟩]
  rw [← Word.cons_eq_smul (h1 := by simp [Word.fstIdx, Word.empty]) (h2 := hx)]
  rfl

-- Non-abelian test with `H = Equiv.Perm (Fin 3)` and `G = Multiplicative ℤ`.
open Classical in
example :
    let a : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let b : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    let w : Monoid.CoprodI (FType (Multiplicative ℤ) (Equiv.Perm (Fin 3))) :=
      of (i := true) b
    let hgood : Equiv.Perm (Fin 3) := b⁻¹ * a
    let hbad : Equiv.Perm (Fin 3) := a * b⁻¹
    hgood ≠ hbad ∧
    (Word.equiv (w * of (i := true) hgood)).toList.getLast? = some ⟨true, a⟩ ∧
    (Word.equiv (w * of (i := true) hbad)).toList.getLast? ≠ some ⟨true, a⟩ := by
  dsimp only
  set a : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  set b : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have ha : a ≠ 1 := by decide
  have hne : b⁻¹ * a ≠ a * b⁻¹ := by decide
  have hgood : (Word.equiv
      (of (M := FType (Multiplicative ℤ) (Equiv.Perm (Fin 3))) (i := true) b *
       of (M := FType (Multiplicative ℤ) (Equiv.Perm (Fin 3))) (i := true)
         (b⁻¹ * a))).toList.getLast?
      = some ⟨true, a⟩ := by
    rw [← map_mul, mul_inv_cancel_left,
      toList_single (Multiplicative ℤ) (Equiv.Perm (Fin 3)) true a ha]
    rfl
  have huniq := (freeProduct_coset_markers (Multiplicative ℤ) (Equiv.Perm (Fin 3)) a ha
    (of (i := true) b)).1
  refine ⟨hne, hgood, fun hbad => hne ?_⟩
  exact huniq.unique hgood hbad

-- Concrete empty-word test: `1` is unmarked; `of a` is the unique marked element in `1 * H`;
-- and the coset `1 * K` contains zero marked elements (showing "at most one" is sharp).
open Classical in
example :
    let a : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
    let marked (x : Monoid.CoprodI (FType (Multiplicative ℤ) (Multiplicative (ZMod 2)))) :=
      (Word.equiv x).toList.getLast? = some ⟨true, a⟩
    ¬ marked 1 ∧
    marked (1 * of (i := true) a) ∧
    (∀ h : Multiplicative (ZMod 2), marked (1 * of (i := true) h) → h = a) ∧
    (∀ k : Multiplicative ℤ × Multiplicative ℤ, ¬ marked (1 * of (i := false) k)) := by
  dsimp only
  set a : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have ha : a ≠ 1 := by decide
  have h1 : (Word.equiv (1 : Monoid.CoprodI (FType (Multiplicative ℤ)
      (Multiplicative (ZMod 2))))).toList.getLast? ≠ some ⟨true, a⟩ := by
    change (Word.empty : Word (FType (Multiplicative ℤ)
      (Multiplicative (ZMod 2)))).toList.getLast? ≠ some ⟨true, a⟩
    simp
  have ha_mark : (Word.equiv ((1 : Monoid.CoprodI (FType (Multiplicative ℤ)
      (Multiplicative (ZMod 2)))) * of (i := true) a)).toList.getLast? = some ⟨true, a⟩ := by
    rw [one_mul, toList_single (Multiplicative ℤ) (Multiplicative (ZMod 2)) true a ha]
    rfl
  have huniq := (freeProduct_coset_markers (Multiplicative ℤ) (Multiplicative (ZMod 2)) a ha 1).1
  refine ⟨h1, ha_mark, fun h hh => huniq.unique hh ha_mark, fun k hk => ?_⟩
  rw [one_mul] at hk
  by_cases hk1 : k = 1
  · subst hk1
    rw [map_one] at hk
    exact h1 hk
  · rw [toList_single (Multiplicative ℤ) (Multiplicative (ZMod 2)) false k hk1] at hk
    simp at hk

-- Multi-letter word test with `H = Multiplicative (ZMod 3)`, `a = ofAdd 1`:
-- `w1 = of (false, k0) * of (true, ofAdd 2)` has unique marked `h = ofAdd 2` in `w1H`,
-- and `w2 = of (false, k0) * of (true, a)` has `k = 1` as the unique marked element in `w2K`.
open Classical in
example :
    let G := Multiplicative ℤ
    let H := Multiplicative (ZMod 3)
    let a : H := Multiplicative.ofAdd (1 : ZMod 3)
    let b : H := Multiplicative.ofAdd (2 : ZMod 3)
    let k0 : G × Multiplicative ℤ := (Multiplicative.ofAdd 1, Multiplicative.ofAdd (-1))
    let w1 : Monoid.CoprodI (FType G H) := of (i := false) k0 * of (i := true) b
    let w2 : Monoid.CoprodI (FType G H) := of (i := false) k0 * of (i := true) a
    (∃! h : H, (Word.equiv (w1 * of (i := true) h)).toList.getLast? = some ⟨true, a⟩) ∧
    (Word.equiv (w1 * of (i := true) b)).toList.getLast? = some ⟨true, a⟩ ∧
    (Word.equiv (w2 * of (i := false) 1)).toList.getLast? = some ⟨true, a⟩ ∧
    (∀ k : G × Multiplicative ℤ,
      (Word.equiv (w2 * of (i := false) k)).toList.getLast? = some ⟨true, a⟩ → k = 1) := by
  dsimp only
  let G := Multiplicative ℤ
  let H := Multiplicative (ZMod 3)
  set a : H := Multiplicative.ofAdd (1 : ZMod 3)
  set b : H := Multiplicative.ofAdd (2 : ZMod 3)
  set k0 : G × Multiplicative ℤ := (Multiplicative.ofAdd 1, Multiplicative.ofAdd (-1))
  have ha : a ≠ 1 := by decide
  have hk0 : k0 ≠ 1 := by
    intro h
    have := congrArg Prod.fst h
    exact absurd this (by decide)
  have hba : b * b = a := by decide
  have hw2_mark : (Word.equiv
      (of (M := FType G H) (i := false) k0 * of (M := FType G H) (i := true) a)).toList.getLast? =
      some ⟨true, a⟩ := by
    have hfst : (Word.equiv (of (M := FType G H) (i := true) a)).fstIdx ≠ some false := by
      rw [Word.fstIdx, toList_single G H true a ha]
      simp
    change ((of (M := FType G H) (i := false) k0 * of (M := FType G H) (i := true) a) •
      (Word.empty : Word (FType G H))).toList.getLast? = some ⟨true, a⟩
    rw [mul_smul]
    change (of (M := FType G H) (i := false) k0 •
      Word.equiv (of (M := FType G H) (i := true) a)).toList.getLast? = some ⟨true, a⟩
    rw [← Word.cons_eq_smul (h1 := hfst) (h2 := hk0), Word.cons_toList,
      toList_single G H true a ha]
    rfl
  have hw1_prod :
      of (M := FType G H) (i := false) k0 * of (M := FType G H) (i := true) b *
      of (M := FType G H) (i := true) b =
      of (M := FType G H) (i := false) k0 * of (M := FType G H) (i := true) a := by
    rw [mul_assoc, ← map_mul, hba]
  have hw1_mark : (Word.equiv
      (of (M := FType G H) (i := false) k0 * of (M := FType G H) (i := true) b *
       of (M := FType G H) (i := true) b)).toList.getLast? = some ⟨true, a⟩ := by
    rw [hw1_prod]
    exact hw2_mark
  have hw2_one_mark : (Word.equiv
      (of (M := FType G H) (i := false) k0 * of (M := FType G H) (i := true) a *
       of (M := FType G H) (i := false) 1)).toList.getLast? = some ⟨true, a⟩ := by
    simpa [map_one] using hw2_mark
  exact ⟨(freeProduct_coset_markers G H a ha _).1, hw1_mark, hw2_one_mark,
    fun k hk => (freeProduct_coset_markers G H a ha _).2 k 1 hk hw2_one_mark⟩

-- Sharpness of `a ≠ 1`: the marker rule with `a = 1` fails because no reduced word contains `1`.
open Classical in
example :
    ¬ ∃ h : Multiplicative (ZMod 2),
      (Word.equiv ((1 : Monoid.CoprodI (FType (Multiplicative ℤ)
        (Multiplicative (ZMod 2)))) * of (i := true) h)).toList.getLast? =
        some ⟨true, (1 : Multiplicative (ZMod 2))⟩ := by
  rintro ⟨h, hh⟩
  have hmem := List.mem_of_getLast? hh
  exact (Word.equiv _).ne_one _ hmem rfl
