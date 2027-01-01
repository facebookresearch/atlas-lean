/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Tactic.Abel
import Mathlib.Tactic.SplitIfs

/-!
# Syllable words and their upper unitriangular representations
-/

public section

namespace MathlibExt.GroupTheory.Internal.Freiheitssatz.Unipotent

open Matrix

variable {K : Type*} [Field K]

section Corner

variable {α : Type*} [DecidableEq α]

/-- Adjacent syllables have distinct generators. -/
@[expose] def SylDistinct (S : List (α × ℤ)) : Prop :=
  ∀ i (h : i + 1 < S.length), (S[i]'(by omega)).1 ≠ (S[i + 1]'h).1

-- The matrix recording the occurrences of one generator among the syllables.
def sylMat (S : List (α × ℤ)) (x : α) :
    Matrix (Fin (S.length + 1)) (Fin (S.length + 1)) K :=
  fun i j => if h : (j : ℕ) = i + 1 ∧ (i : ℕ) < S.length then
    (if (S[(i : ℕ)]'h.2).1 = x then 1 else 0) else 0

-- Entries outside the first superdiagonal vanish.
theorem sylMat_apply_ne {S : List (α × ℤ)} {x : α} {i j : Fin (S.length + 1)}
    (h : (j : ℕ) ≠ i + 1) : sylMat (K := K) S x i j = 0 := by
  simp [sylMat, h]

private theorem sylMat_sq (S : List (α × ℤ)) (hS : SylDistinct S) (x : α) :
    sylMat (K := K) S x * sylMat S x = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases hl : (l : ℕ) = i + 1
  · by_cases hj : (j : ℕ) = l + 1
    · have hi : (i : ℕ) + 1 < S.length := by omega
      have hc := hS i hi
      have hl' : S[(l : ℕ)]'(by omega) = S[(i : ℕ) + 1]'hi := by simp [hl]
      unfold sylMat
      rw [dite_eq_left_of_eq_true (eq_true ⟨hl, by omega⟩),
        dite_eq_left_of_eq_true (eq_true ⟨hj, by omega⟩), hl']
      by_cases h1 : (S[(i : ℕ)]'(by omega)).1 = x
      · have h2 : (S[(i : ℕ) + 1]'hi).1 ≠ x := fun h2 => hc (h1.trans h2.symm)
        simp [h1, h2]
      · simp [h1]
    · rw [sylMat_apply_ne hj, mul_zero]
  · rw [sylMat_apply_ne hl, zero_mul]

end Corner

section SqZero

variable {n : Type*} [Fintype n] [DecidableEq n]

private def sqUnit (A : Matrix n n K) (hA : A * A = 0) : (Matrix n n K)ˣ where
  val := 1 + A
  inv := 1 - A
  val_inv := by rw [add_mul, one_mul, mul_sub, mul_one, hA]; abel
  inv_val := by rw [sub_mul, one_mul, mul_add, mul_one, hA]; abel

private theorem sqUnit_zpow (A : Matrix n n K) (hA : A * A = 0) (e : ℤ) :
    ((sqUnit A hA) ^ e).val = 1 + (e : K) • A := by
  induction e using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [_root_.zpow_add_one, Units.val_mul, ih]
    change (1 + ((k : ℤ) : K) • A) * (1 + A) = _
    rw [add_mul, one_mul, mul_add, mul_one, smul_mul_assoc, hA, smul_zero, add_zero]
    push_cast
    rw [add_smul, one_smul]
    abel
  | pred k ih =>
    rw [_root_.zpow_sub_one, Units.val_mul, ih]
    change (1 + (((-(k : ℤ)) : ℤ) : K) • A) * (1 - A) = _
    rw [add_mul, one_mul, mul_sub, mul_one, smul_mul_assoc, hA, smul_zero, sub_zero]
    push_cast
    rw [sub_smul, one_smul]
    abel

end SqZero

section Rep

variable {α : Type*} [DecidableEq α]

private theorem mul_sylMat_apply (S : List (α × ℤ)) (x : α)
    (P : Matrix (Fin (S.length + 1)) (Fin (S.length + 1)) K) (i : Fin (S.length + 1))
    (j : ℕ) (hj : j < S.length) :
    (P * sylMat (K := K) S x) i ⟨j + 1, by omega⟩ =
      if (S[j]'hj).1 = x then P i ⟨j, by omega⟩ else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨j, by omega⟩]
  · simp [sylMat, hj]
  · intro l _ hl
    have : (j + 1 : ℕ) ≠ (l : ℕ) + 1 := fun h => hl (Fin.ext (by simp; omega))
    rw [sylMat_apply_ne (by simpa using this), mul_zero]
  · simp

/-- The unitriangular representation associated to a syllable list. -/
def sylRep (S : List (α × ℤ)) (hS : SylDistinct S) :
    FreeGroup α →* (Matrix (Fin (S.length + 1)) (Fin (S.length + 1)) K)ˣ :=
  FreeGroup.lift fun x => sqUnit (sylMat S x) (sylMat_sq S hS x)

-- Matrix formula for the image of a single integral power in the syllable representation.
theorem sylRep_syllable (S : List (α × ℤ)) (hS : SylDistinct S) (x : α) (e : ℤ) :
    (sylRep (K := K) S hS (FreeGroup.of x ^ e)).val = 1 + (e : K) • sylMat S x := by
  rw [map_zpow, sylRep, FreeGroup.lift_apply_of, sqUnit_zpow]

private theorem corner_prefix (S : List (α × ℤ)) (hS : SylDistinct S) (m : ℕ) (hm : m ≤ S.length) :
    (((S.take m).map fun a => sylRep (K := K) S hS (FreeGroup.of a.1 ^ a.2)).prod).val 0
        ⟨m, by omega⟩ = ((S.take m).map fun a => (a.2 : K)).prod ∧
    ∀ j : Fin (S.length + 1), m < (j : ℕ) →
      (((S.take m).map fun a => sylRep (K := K) S hS (FreeGroup.of a.1 ^ a.2)).prod).val 0 j
        = 0 := by
  induction m with
  | zero =>
    refine ⟨by simp, fun j hj => ?_⟩
    simp only [List.take_zero, List.map_nil, List.prod_nil, Units.val_one]
    rw [Matrix.one_apply_ne]
    intro h
    rw [← h] at hj
    simp at hj
  | succ m ih =>
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have hm' : m < S.length := by omega
    rw [List.take_succ_eq_append_getElem hm', List.map_append, List.map_append, List.prod_append,
      List.prod_append, List.map_singleton, List.map_singleton, List.prod_singleton,
      List.prod_singleton, Units.val_mul, sylRep_syllable, mul_add, mul_one, mul_smul_comm]
    set P := (((S.take m).map fun a => sylRep (K := K) S hS (FreeGroup.of a.1 ^ a.2)).prod).val
    constructor
    · rw [Matrix.add_apply, Matrix.smul_apply, mul_sylMat_apply S _ P 0 m hm',
        ite_eq_left_of_eq_true _ _ (eq_true rfl),
        smul_eq_mul, ih1, ih2 ⟨m + 1, by omega⟩ (by simp), zero_add, mul_comm]
    · intro j hj
      rw [Matrix.add_apply, Matrix.smul_apply, ih2 j (by omega), zero_add]
      obtain ⟨j', hj'⟩ : ∃ j' : ℕ, (j : ℕ) = j' + 1 := ⟨j - 1, by omega⟩
      have hj'l : j' < S.length := by omega
      rw [show j = ⟨j' + 1, by omega⟩ from Fin.ext hj', mul_sylMat_apply S _ P 0 j' hj'l]
      split_ifs
      · rw [ih2 ⟨j', by omega⟩ (by simp; omega), smul_zero]
      · rw [smul_zero]

end Rep

section Syllables

variable {α : Type*} [DecidableEq α]

omit [DecidableEq α] in
private theorem sylDistinct_nil : SylDistinct ([] : List (α × ℤ)) := fun i h => by simp at h

omit [DecidableEq α] in
private theorem sylDistinct_single (a : α × ℤ) : SylDistinct [a] := fun i h => by simp at h

omit [DecidableEq α] in
private theorem sylDistinct_cons_cons {a b : α × ℤ} {S : List (α × ℤ)} :
    SylDistinct (a :: b :: S) ↔ a.1 ≠ b.1 ∧ SylDistinct (b :: S) := by
  constructor
  · intro h
    refine ⟨h 0 (by simp), fun i hi => ?_⟩
    have := h (i + 1) (by simp at hi ⊢; omega)
    simpa using this
  · rintro ⟨hab, h⟩ i hi
    rcases i with _ | i
    · simpa using hab
    · have := h i (by simp at hi ⊢; omega)
      simpa using this

omit [DecidableEq α] in
private theorem SylDistinct.tail {a : α × ℤ} {S : List (α × ℤ)} (h : SylDistinct (a :: S)) :
    SylDistinct S := by
  rcases S with _ | ⟨b, S⟩
  · exact sylDistinct_nil
  · exact (sylDistinct_cons_cons.mp h).2

/-- The ordered product of the indicated integer powers of generators. -/
@[expose] def prodSyl (S : List (α × ℤ)) : FreeGroup α :=
  (S.map fun a => FreeGroup.of a.1 ^ a.2).prod

omit [DecidableEq α] in
/-- Every free word is a product of nonzero powers with adjacent generators distinct. -/
theorem exists_syllables (f : FreeGroup α) :
    ∃ S : List (α × ℤ), SylDistinct S ∧ (∀ a ∈ S, a.2 ≠ 0) ∧ prodSyl S = f := by
  classical
  rw [← FreeGroup.mk_toWord (x := f)]
  generalize f.toWord = L
  induction L with
  | nil => exact ⟨[], sylDistinct_nil, by simp, rfl⟩
  | cons p L ih =>
    obtain ⟨x, b⟩ := p
    obtain ⟨S, hS, hne, hprod⟩ := ih
    set s : ℤ := if b then 1 else -1 with hs
    have hs0 : s ≠ 0 := by rw [hs]; split_ifs <;> simp
    have hmk : FreeGroup.mk ((x, b) :: L) = FreeGroup.of x ^ s * FreeGroup.mk L := by
      rw [show FreeGroup.mk ((x, b) :: L) = FreeGroup.mk [(x, b)] * FreeGroup.mk L from
        (FreeGroup.mul_mk (L₁ := [(x, b)]) (L₂ := L)).symm]
      cases b <;> simp [hs, FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
    rw [hmk, ← hprod]
    rcases S with _ | ⟨⟨y, e⟩, S₀⟩
    · exact ⟨[(x, s)], sylDistinct_single _, by simp [hs0], by simp [prodSyl]⟩
    · by_cases hxy : x = y
      · subst hxy
        by_cases hes : s + e = 0
        · refine ⟨S₀, hS.tail, fun a ha => hne a (List.mem_cons_of_mem _ ha), ?_⟩
          simp only [prodSyl, List.map_cons, List.prod_cons]
          rw [← mul_assoc, ← _root_.zpow_add, hes, zpow_zero, one_mul]
        · refine ⟨(x, s + e) :: S₀, ?_, ?_, ?_⟩
          · rcases S₀ with _ | ⟨c, S₁⟩
            · exact sylDistinct_single _
            · exact sylDistinct_cons_cons.mpr ⟨(sylDistinct_cons_cons.mp hS).1,
                (sylDistinct_cons_cons.mp hS).2⟩
          · intro a ha
            rcases List.mem_cons.mp ha with rfl | ha
            · exact hes
            · exact hne a (List.mem_cons_of_mem _ ha)
          · simp only [prodSyl, List.map_cons, List.prod_cons]
            rw [← mul_assoc, ← _root_.zpow_add]
      · refine ⟨(x, s) :: (y, e) :: S₀, sylDistinct_cons_cons.mpr ⟨hxy, hS⟩, ?_, ?_⟩
        · intro a ha
          rcases List.mem_cons.mp ha with rfl | ha
          · exact hs0
          · exact hne a ha
        · simp [prodSyl]

end Syllables

section Main

variable {α : Type*} [DecidableEq α]

/-- In characteristic zero a nonempty reduced syllable word has nonidentity image. -/
theorem sylRep_prodSyl_ne_one [CharZero K] (S : List (α × ℤ)) (hS : SylDistinct S)
    (hne : ∀ a ∈ S, a.2 ≠ 0) (hS0 : S ≠ []) : sylRep (K := K) S hS (prodSyl S) ≠ 1 := by
  intro h
  have hc := (corner_prefix (K := K) S hS S.length le_rfl).1
  rw [List.take_length] at hc
  have hmap : (S.map fun a => sylRep (K := K) S hS (FreeGroup.of a.1 ^ a.2)).prod =
      sylRep (K := K) S hS (prodSyl S) := by
    rw [prodSyl, map_list_prod, List.map_map]
    rfl
  rw [hmap, h, Units.val_one, Matrix.one_apply_ne] at hc
  · refine List.prod_ne_zero ?_ hc.symm
    intro h0
    obtain ⟨a, ha, ha0⟩ := List.mem_map.mp h0
    exact hne a ha (by exact_mod_cast ha0)
  · intro h0
    have := congrArg Fin.val h0
    simp only [Fin.val_zero] at this
    exact hS0 (List.length_eq_zero_iff.mp this.symm)

end Main

end MathlibExt.GroupTheory.Internal.Freiheitssatz.Unipotent
