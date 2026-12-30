/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GapCover.ShiftParameters
import Mathlib.Tactic

/-!
# Intersections of shifted tuples

For a fixed step there are at most `k²` starts in `[1,y]` giving a tuple that
meets a specified tuple at this step. At distinct steps in a `BoxShape`, two
tuples with a common point have no other common point.
-/

open Finset

namespace MathlibExt.NumberTheory.GapCover

variable {P Q : Finset ℕ} {w k p q y n : ℕ}

/-- There are `k > 0` shifts. Every step `p ∈ P` is prime and exceeds `k` times the
primorial of `w`. The product of this bound with `p` is at most `y` and strictly below
every target in `Q`. All targets are at most `y`. -/
public structure BoxShape (P Q : Finset ℕ) (w k y : ℕ) : Prop where
  count : 0 < k
  steps : ∀ p ∈ P, p.Prime ∧ k * primorial w < p ∧ k * primorial w * p ≤ y
  targets : ∀ q ∈ Q, q ≤ y
  below : ∀ q ∈ Q, ∀ p ∈ P, k * primorial w * p < q

/-- The set of points with start `n` and step `p` at the `k` primorial offsets. -/
@[expose] public def shiftTuple (w k p n : ℕ) : Finset ℕ :=
  univ.image fun j => n + offsets w k j * p

private lemma offset_lt (j : Fin k) : offsets w k j < k * primorial w :=
  Nat.mul_lt_mul_of_pos_right j.isLt (primorial_pos _)

private lemma shift_injective (w k : ℕ) (hp : 0 < p) :
    Function.Injective (fun j => offsets w k j * p) := by
  intro i j h
  exact Fin.ext (Nat.eq_of_mul_eq_mul_right (primorial_pos w) (Nat.eq_of_mul_eq_mul_right hp h))

/-- A tuple with a positive step has exactly `k` points. -/
public lemma card_shiftTuple (w k n : ℕ) (hp : 0 < p) :
    (shiftTuple w k p n).card = k := by
  have h : Function.Injective (fun j => n + offsets w k j * p) :=
    fun _ _ he => shift_injective w k hp (Nat.add_left_cancel he)
  rw [shiftTuple, card_image_of_injective _ h, card_univ, Fintype.card_fin]

/-- Each tuple starting at most at `y` for a step in a `BoxShape` lies below
or at `2 y`. -/
public lemma BoxShape.upper (H : BoxShape P Q w k y) (hp : p ∈ P) (hn : n ≤ y) :
    ∀ x ∈ shiftTuple w k p n, x ≤ 2 * y := by
  intro x hx
  obtain ⟨j, -, rfl⟩ := mem_image.mp hx
  rw [two_mul]
  exact Nat.add_le_add hn ((Nat.mul_le_mul_right _ (offset_lt j).le).trans (H.steps p hp).2.2)

/-- For each target, step and index in a `BoxShape`, the start obtained by
subtraction lies in `[1,y]`, and adding the shift product recovers the target. -/
public lemma BoxShape.start (H : BoxShape P Q w k y) (hp : p ∈ P) (hq : q ∈ Q)
    (j : Fin k) :
    q - offsets w k j * p ∈ Icc 1 y ∧ q - offsets w k j * p + offsets w k j * p = q := by
  have h := (Nat.mul_le_mul_right p (offset_lt (w := w) j).le).trans_lt (H.below q hq p hp)
  exact ⟨mem_Icc.mpr ⟨Nat.sub_pos_of_lt h, (Nat.sub_le ..).trans (H.targets q hq)⟩,
    Nat.sub_add_cancel h.le⟩

/-- For a given target and step in a `BoxShape`, the starts for the various
shift indices are distinct. -/
public lemma BoxShape.starts_injective (H : BoxShape P Q w k y) (hp : p ∈ P) (hq : q ∈ Q) :
    Function.Injective (fun j => q - offsets w k j * p) := by
  intro i j h
  have hi := (H.start hp hq i).2
  have hj := (H.start hp hq j).2
  apply shift_injective w k (H.steps p hp).1.pos
  dsimp only at h ⊢
  omega

/-- For a given step and start, at most `k²` of the starts in `[1,y]` give a
tuple with a point in common. -/
public theorem card_intersecting_starts (w k p n y : ℕ) :
    #{m ∈ Icc 1 y | ¬ Disjoint (shiftTuple w k p n) (shiftTuple w k p m)} ≤ k ^ 2 := by
  let f (ij : Fin k × Fin k) := n + offsets w k ij.1 * p - offsets w k ij.2 * p
  refine le_trans (b := (univ.image f).card) (card_le_card ?_) (card_image_le.trans ?_)
  · intro m hm
    obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.mp (mem_filter.mp hm).2
    obtain ⟨i, -, hi⟩ := mem_image.mp hx
    obtain ⟨j, -, hj⟩ := mem_image.mp hx'
    exact mem_image.mpr ⟨(i, j), mem_univ _, by simp [f, hi, ← hj]⟩
  · simp [sq]

private lemma same_residue {p n x q : ℕ} (hx : x ∈ shiftTuple w k p n)
    (hq : q ∈ shiftTuple w k p n) : (x : ZMod p) = q := by
  obtain ⟨i, -, rfl⟩ := mem_image.mp hx
  obtain ⟨j, -, rfl⟩ := mem_image.mp hq
  simp

/-- At distinct steps from a `BoxShape`, two tuples containing the same
point `q` intersect in exactly that point. -/
public theorem BoxShape.inter_eq (H : BoxShape P Q w k y) {p' n' : ℕ}
    (hp : p ∈ P) (hp' : p' ∈ P) (hne : p ≠ p')
    (hq : q ∈ shiftTuple w k p n) (hq' : q ∈ shiftTuple w k p' n') :
    shiftTuple w k p n ∩ shiftTuple w k p' n' = {q} := by
  let : Fact p.Prime := ⟨(H.steps p hp).1⟩
  have hu := (ZMod.isUnit_iff_coprime p' p).mpr
    ((Nat.coprime_primes (H.steps p' hp').1 (H.steps p hp).1).mpr hne.symm)
  refine eq_singleton_iff_unique_mem.mpr ⟨mem_inter.mpr ⟨hq, hq'⟩, ?_⟩
  intro x hx
  have he := same_residue (mem_inter.mp hx).1 hq
  obtain ⟨i, -, hi⟩ := mem_image.mp (mem_inter.mp hx).2
  obtain ⟨j, -, hj⟩ := mem_image.mp hq'
  rw [← hi, ← hj] at he ⊢
  simp only [Nat.cast_add, Nat.cast_mul, add_right_inj] at he
  have h := congrArg ZMod.val (mul_right_cancel₀ hu.ne_zero he)
  have hlt (i : Fin k) := (offset_lt (w := w) i).trans (H.steps p hp).2.1
  rw [ZMod.val_natCast_of_lt (hlt i), ZMod.val_natCast_of_lt (hlt j)] at h
  rw [h]

end MathlibExt.NumberTheory.GapCover
