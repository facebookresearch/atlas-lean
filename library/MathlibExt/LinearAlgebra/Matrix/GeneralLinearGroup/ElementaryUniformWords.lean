/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Matrix.GeneralLinearGroup.ElementarySubgroup
public import Mathlib.Algebra.Ring.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Elementary matrices over dependent products

An invertible matrix over a product of rings is elementary exactly when its coordinate
matrices admit ordered elementary words with a common length bound. The number of factors
of the ring need not be finite. To assemble a product-ring word, allocate a block of all
off-diagonal pairs to each position in the coordinate words.
-/

@[expose] public section

namespace Matrix.GeneralLinearGroup

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {A B : Type*} [Ring A] [Ring B]

/-- A position at which an elementary transvection can have a nonzero off-diagonal entry. -/
abbrev OffDiagonalPair (n : Type*) := {p : n × n // p.1 ≠ p.2}

/-- One letter of an elementary word: an off-diagonal position and a coefficient. -/
abbrev ElementaryLetter (n A : Type*) := OffDiagonalPair n × A

/-- Evaluate a list of elementary letters from left to right, in the given multiplication order. -/
def elementaryWord (w : List (ElementaryLetter n A)) : GL n A :=
  (w.map fun ⟨p, a⟩ ↦ elementary p.val.1 p.val.2 p.property a).prod

private theorem elementaryWord_cons (p : OffDiagonalPair n) (a : A)
    (w : List (ElementaryLetter n A)) :
    elementaryWord ((p, a) :: w) = elementary p.val.1 p.val.2 p.property a * elementaryWord w :=
  rfl

private theorem elementaryWord_mem (w : List (ElementaryLetter n A)) :
    elementaryWord w ∈ elementarySubgroup n A := by
  induction w with
  | nil => exact one_mem _
  | cons x w ih =>
    rcases x with ⟨p, a⟩
    rw [elementaryWord_cons]
    exact mul_mem (elementary_mem_elementarySubgroup _ _ _ _) ih

private theorem elementaryWord_append (v w : List (ElementaryLetter n A)) :
    elementaryWord (v ++ w) = elementaryWord v * elementaryWord w := by
  simp only [elementaryWord, List.map_append, List.prod_append]

private theorem exists_elementaryWord {g : GL n A} (hg : g ∈ elementarySubgroup n A) :
    ∃ w : List (ElementaryLetter n A), elementaryWord w = g := by
  refine Subgroup.closure_induction (p := fun x _ ↦ ∃ w, elementaryWord w = x) ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨i, j, hij, a, rfl⟩
    exact ⟨[(⟨(i, j), hij⟩, a)], by simp [elementaryWord]⟩
  · exact ⟨[], rfl⟩
  · rintro _ _ _ _ ⟨v, rfl⟩ ⟨w, rfl⟩
    exact ⟨v ++ w, elementaryWord_append _ _⟩
  · rintro _ h ⟨w, rfl⟩
    clear h
    induction w with
    | nil => exact ⟨[], by simp [elementaryWord]⟩
    | cons x w ih =>
      rcases x with ⟨p, a⟩
      obtain ⟨v, hv⟩ := ih
      refine ⟨v ++ [(p, -a)], ?_⟩
      rw [elementaryWord_append, hv, elementaryWord_cons p a w,
        _root_.mul_inv_rev (elementary p.val.1 p.val.2 p.property a) (elementaryWord w),
        elementary_inv]
      simp [elementaryWord]

private theorem mapRingHom_elementaryWord (f : A →+* B) (w : List (ElementaryLetter n A)) :
    mapRingHom f (elementaryWord w) = elementaryWord (w.map fun x ↦ (x.1, f x.2)) := by
  induction w with
  | nil => exact map_one _
  | cons x w ih =>
    rcases x with ⟨p, a⟩
    simp only [List.map_cons, elementaryWord_cons, map_mul, mapRingHom_elementary, ih]

variable {ι : Type*} {R : ι → Type*} [∀ i, Ring (R i)]

private theorem eq_of_evalRingHom_eq {g h : GL n (∀ i, R i)}
    (he : ∀ i, mapRingHom (Pi.evalRingHom R i) g = mapRingHom (Pi.evalRingHom R i) h) : g = h := by
  apply Units.ext
  apply Matrix.ext
  intro a b
  funext i
  exact congrArg (fun x : GL n (R i) ↦ (x : Matrix n n (R i)) a b) (he i)

/-- The coefficient at a pair in a given slot. An exhausted word contributes zero everywhere. -/
private def slotCoeff (w : List (ElementaryLetter n A)) (p : OffDiagonalPair n) : A :=
  match w with
  | [] => 0
  | (q, a) :: _ => if p = q then a else 0

private theorem elementaryWord_slot_of_notMem (ps : List (OffDiagonalPair n))
    (q : OffDiagonalPair n) (hq : q ∉ ps) (a : A) (w : List (ElementaryLetter n A)) :
    elementaryWord (ps.map fun p ↦ (p, slotCoeff ((q, a) :: w) p)) = 1 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.mem_cons, not_or] at hq
    rw [List.map_cons, elementaryWord_cons, ih hq.2]
    simp [slotCoeff, Ne.symm hq.1]

private theorem elementaryWord_slot (ps : List (OffDiagonalPair n)) (hs : ps.Nodup)
    (w : List (ElementaryLetter n A)) (hw : ∀ x ∈ w.head?, x.1 ∈ ps) :
    elementaryWord (ps.map fun p ↦ (p, slotCoeff w p)) = elementaryWord (w.take 1) := by
  cases w with
  | nil =>
    clear hs hw
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      rw [List.map_cons, elementaryWord_cons, ih]
      simp [slotCoeff]
  | cons x w =>
    rcases x with ⟨q, a⟩
    have hq : q ∈ ps := hw (q, a) (by simp)
    clear hw
    induction ps with
    | nil => simp at hq
    | cons p ps ih =>
      obtain ⟨hp, hs⟩ := List.nodup_cons.mp hs
      rw [List.map_cons, elementaryWord_cons]
      by_cases hpq : p = q
      · subst p
        rw [elementaryWord_slot_of_notMem _ _ hp a w]
        simp [slotCoeff, elementaryWord]
      · have hq' : q ∈ ps := (List.mem_cons.mp hq).resolve_left (Ne.symm hpq)
        rw [ih hs hq']
        simp [slotCoeff, hpq]

/-- Assemble the first `k` slots, using the same ordered list of pairs in every slot. -/
private def assemble (ps : List (OffDiagonalPair n)) :
    ℕ → (∀ i, List (ElementaryLetter n (R i))) → List (ElementaryLetter n (∀ i, R i))
  | 0, _ => []
  | k + 1, w => (ps.map fun p ↦ (p, fun i ↦ slotCoeff (w i) p)) ++
      assemble ps k (fun i ↦ (w i).tail)

private theorem eval_assemble (ps : List (OffDiagonalPair n)) (hs : ps.Nodup)
    (hall : ∀ p, p ∈ ps) (k : ℕ) (w : ∀ i, List (ElementaryLetter n (R i)))
    (hw : ∀ i, (w i).length ≤ k) (i : ι) :
    mapRingHom (Pi.evalRingHom R i) (elementaryWord (assemble ps k w)) = elementaryWord (w i) := by
  induction k generalizing w with
  | zero =>
    have hz : w i = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (hw i))
    simp [assemble, elementaryWord, hz]
  | succ k ih =>
    have ht (j : ι) : (w j).tail.length ≤ k := by
      have hj := hw j
      cases h : w j with
      | nil => exact Nat.zero_le _
      | cons x xs =>
        rw [h] at hj
        exact Nat.le_of_succ_le_succ hj
    rw [assemble, elementaryWord_append, map_mul, ih _ ht, mapRingHom_elementaryWord]
    change elementaryWord (ps.map (fun p ↦ (p, fun j ↦ slotCoeff (w j) p)) |>.map
      (fun x ↦ (x.1, x.2 i))) * elementaryWord (w i).tail = elementaryWord (w i)
    rw [List.map_map]
    change elementaryWord (ps.map fun p ↦ (p, slotCoeff (w i) p)) *
      elementaryWord (w i).tail = elementaryWord (w i)
    rw [elementaryWord_slot ps hs _ (fun x _ ↦ hall x.1), ← elementaryWord_append]
    cases w i <;> rfl

/-- An actual invertible matrix over a dependent product is elementary if and only if its
coordinate evaluations are ordered elementary words whose lengths have a common finite bound.
No finiteness or nonemptiness of the coefficient index type is assumed. -/
theorem mem_elementarySubgroup_pi_iff_exists_length_le (g : GL n (∀ i, R i)) :
    g ∈ elementarySubgroup n (∀ i, R i) ↔
      ∃ k : ℕ, ∀ i, ∃ w : List (ElementaryLetter n (R i)),
        w.length ≤ k ∧ elementaryWord w = mapRingHom (Pi.evalRingHom R i) g := by
  constructor
  · intro hg
    obtain ⟨w, rfl⟩ := exists_elementaryWord hg
    refine ⟨w.length, fun i ↦ ⟨w.map (fun x ↦ (x.1, x.2 i)), by simp, ?_⟩⟩
    exact (mapRingHom_elementaryWord (Pi.evalRingHom R i) w).symm
  · rintro ⟨k, hk⟩
    classical
    choose w hw he using hk
    let pairs := (Finset.univ : Finset (OffDiagonalPair n)).toList
    have hG : elementaryWord (assemble pairs k w) = g := by
      apply eq_of_evalRingHom_eq
      intro i
      rw [eval_assemble pairs (Finset.nodup_toList _) (fun p ↦ by simp [pairs]) k w hw i, he i]
    rw [← hG]
    exact elementaryWord_mem _

end Matrix.GeneralLinearGroup
