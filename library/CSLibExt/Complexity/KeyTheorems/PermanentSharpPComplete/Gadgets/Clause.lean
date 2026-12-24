/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Gadgets.Toolkit
public import Mathlib.Order.Interval.Finset.Nat

/-!
# The clause gadget

The clause gadget is a row of vertices `0, 1, …, n`, vertex `0` being the head and vertex `s ≥ 1`
carrying slot `s` of a clause. Each slot is empty, or a literal whose external edge `s - 1 → s`
is used or unused. A used edge forces the vertex `s - 1` to continue to `s`; an unused edge is
absent; the ring edge into an empty slot is present. Every literal vertex and the head receive
back edges from every later vertex (and carry a self-loop), except that the last vertex has no
edge to the head when the gadget is *closed*. A closed gadget has permanent one if some literal
edge is unused and zero otherwise; an open gadget has permanent one.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Gadgets

open Equiv Finset Matrix

variable {R : Type*} [CommRing R]

/-- **Kind of a slot of the clause gadget.** A slot is empty (it holds no literal), used (it holds
a literal whose external edge is used) or unused (it holds a literal whose external edge is
unused). -/
inductive SlotKind
  | empty
  | used
  | unused

instance : DecidableEq SlotKind := fun a b => by
  cases a <;> cases b <;>
    first | exact isTrue rfl | exact isFalse (fun h => SlotKind.noConfusion h)

-- Entry (i, j) of the clause gadget of length n, slot kinds `kind` and open flag `op`; see
-- `chainMat`.
def chainEntry (n : ℕ) (kind : ℕ → SlotKind) (op : Bool) (i j : ℕ) : R :=
  if i + 1 ≤ n ∧ kind (i + 1) = .used then (if j = i + 1 then 1 else 0)
  else (if j = i + 1 ∧ kind (i + 1) = .empty then 1 else 0) +
    (if j ≤ i ∧ (j = 0 ∨ kind j ≠ .empty) ∧ (j ≠ 0 ∨ i ≠ n ∨ op = true) then 1 else 0)

/-- **The clause gadget.** For a length $n$, slot kinds $K(1), K(2), \dots$ (each empty, used or
unused) and a flag $o$ (open or closed), the clause gadget is the square matrix indexed by
$\{0, \dots, n\}$ whose entry $(i, j)$ is $[j = i + 1]$ if $i + 1 \le n$ and
$K(i + 1)$ is used, and otherwise
$[j = i + 1 \wedge K(i + 1) \text{ is empty}] + [j \le i \wedge (j = 0 \vee K(j) \text{ is not
empty}) \wedge (j \ne 0 \vee i \ne n \vee o \text{ is open})]$. Here $[P]$ is $1$ if $P$ holds
and $0$ otherwise. -/
def chainMat (n : ℕ) (kind : ℕ → SlotKind) (op : Bool) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j => chainEntry n kind op i.val j.val

theorem pm_chainMat_zero (kind : ℕ → SlotKind) (op : Bool) :
    pm (chainMat 0 kind op : Matrix (Fin 1) (Fin 1) R) = if op then 1 else 0 := by
  rw [pm_fin_expand, pm_fin_zero]
  simp [chainMat, chainEntry]

theorem pm_chainMat_succ (n : ℕ) (kind : ℕ → SlotKind) (op : Bool) :
    pm (chainMat (n + 1) kind op : Matrix _ _ R) =
      pm (chainMat n kind (op || decide (kind (n + 1) = .unused))) := by
  rw [← pm_reindex (finSuccEquivLast (n := n + 1)).symm, pm_option_elim_col _ (Fin.last n)]
  · congr 1
    ext i j
    simp only [Matrix.of_apply, Matrix.submatrix_apply, finSuccEquivLast_symm_none,
      finSuccEquivLast_symm_some, chainMat, chainEntry, Fin.val_castSucc, Fin.val_last]
    have hj := j.2
    by_cases hi : i = Fin.last n
    · subst hi
      simp only [Fin.val_last, ↓reduceIte]
      have hk : kind (n + 1) = .empty ∨ kind (n + 1) = .used ∨ kind (n + 1) = .unused := by
        cases kind (n + 1) <;> simp
      have hj1 : (j : ℕ) ≠ n + 1 + 1 := by omega
      have hj2 : (j : ℕ) ≠ n + 1 := by omega
      have hj3 : (j : ℕ) ≤ n := by omega
      rcases hk with hk | hk | hk <;> simp [hk, hj1, hj2, hj3]
    · rw [ite_eq_right hi]
      have : (i : ℕ) < n := lt_of_le_of_ne (Nat.lt_succ_iff.1 i.2) (fun e => hi (Fin.ext e))
      have h1 : (i : ℕ) + 1 ≤ n + 1 := by omega
      have h2 : (i : ℕ) + 1 ≤ n := by omega
      have h3 : (i : ℕ) ≠ n + 1 := by omega
      have h4 : (i : ℕ) ≠ n := by omega
      simp only [h1, h2, h3, h4, true_and, ne_eq, not_false_eq_true, true_or, or_true]
  · intro i hi
    simp only [Matrix.submatrix_apply, finSuccEquivLast_symm_none, finSuccEquivLast_symm_some,
      chainMat, Matrix.of_apply, chainEntry, Fin.val_castSucc, Fin.val_last]
    have : (i : ℕ) < n := lt_of_le_of_ne (Nat.lt_succ_iff.1 i.2) (fun e => hi (Fin.ext e))
    split_ifs <;> simp_all
    omega

/-- **The permanent of the clause gadget.** For every length $n$, slot kinds $K$ and flag $o$, the
permanent of the clause gadget of length $n$ with slot kinds $K$ and flag $o$ is $1$ if $o$ is
open or some slot $s$ with $1 \le s \le n$ is unused, and $0$ otherwise. -/
theorem pm_chainMat (n : ℕ) (kind : ℕ → SlotKind) (op : Bool) :
    pm (chainMat n kind op : Matrix _ _ R) =
      if op = true ∨ ∃ s : ℕ, s ≤ n ∧ 0 < s ∧ kind s = SlotKind.unused then 1 else 0 := by
  induction n generalizing op with
  | zero =>
    rw [pm_chainMat_zero]
    cases op <;> simp
  | succ n ih =>
    rw [pm_chainMat_succ, ih]
    congr 1
    apply propext
    constructor
    · rintro (h | ⟨s, h1, h2, h3⟩)
      · cases op
        · simp only [Bool.false_or, decide_eq_true_eq] at h
          exact Or.inr ⟨n + 1, le_rfl, by omega, h⟩
        · exact Or.inl rfl
      · exact Or.inr ⟨s, by omega, h2, h3⟩
    · rintro (h | ⟨s, h1, h2, h3⟩)
      · exact Or.inl (by simp [h])
      · rcases Nat.lt_or_ge s (n + 1) with h | h
        · exact Or.inr ⟨s, by omega, h2, h3⟩
        · left
          have : s = n + 1 := by omega
          subst this
          simp [h3]

end MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Gadgets
