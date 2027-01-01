/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.PolyTime.Fold
import CSLibExt.Computability.Complexity.PolyTime.Combinators
public import MathlibExt.Complexity.AffineHash
public import Mathlib.Algebra.BigOperators.Fin
public import MathlibExt.Computability.Complexity
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Tactic.Abel

/-!
# A polynomial-time verifier for an affine hash equation

A row carries its coefficients, its affine shift and its target bit. Folding exclusive-or
across a row computes the binary dot product; folding over all rows compares the full image to
the target. The two folds are polynomial-time on the canonical list encodings.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.GIInNPCoAM.Internal

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open PolyTime MathlibExt.Complexity.AffineHash

/-- The unconsumed input bits and the current parity. -/
abbrev RowState := List Bool × Bool
/-- A coefficient row together with its shift and target bits. -/
abbrev Row := List Bool × Bool × Bool

/-- Consume the next bit and update the row parity. -/
def addBit (z : Bool × RowState) : RowState :=
  (z.2.1.tail, z.2.2 ^^ (z.1 && z.2.1.headD false))

/-- Accumulate one binary dot product with an initial affine shift. -/
def hashRow (a v : List Bool) (b : Bool) :=
  (a.foldl (fun s u => addBit (u, s)) (v, b)).2

private theorem polyHashRow : IsPolyTime (fun z :
    List Bool × RowState => hashRow z.1 z.2.1 z.2.2) := by
  have hs : IsPolyTime addBit := pair ((snd.comp fst).comp tail)
    (comp2 (snd.comp snd) (comp2 fst ((snd.comp fst).comp (headD false)) band) bxor)
  have hg := foldl addBit hs 0 fun b s => by
    obtain ⟨v, c⟩ := s
    simp only [addBit, len_pair, len_bits, len_bool, List.length_tail]
    omega
  exact hg.comp snd

/-- Combine one row comparison with the previous verdict. -/
def rowCheck (p : Row × RowState) : RowState :=
  (p.2.1, p.2.2 && (hashRow p.1.1 p.2.1 p.1.2.1 == p.1.2.2))

/-- Test an affine hash equation row by row on lists of Boolean values. -/
def checkAffine (rows : List Row) (v : List Bool) :=
  (rows.foldl (fun s r => rowCheck (r, s)) (v, true)).2

/-- Checking all affine row equations is polynomial-time on encoded lists. -/
theorem polyCheckAffine : IsPolyTime (fun z : List Row × List Bool => checkAffine z.1 z.2) := by
  have eqBits : IsPolyTime (fun q : Bool × Bool => q.1 == q.2) :=
    of_eq (bxor.comp bnot) fun ⟨u, v⟩ => by cases u <;> cases v <;> rfl
  have ht : IsPolyTime (fun p : Row × RowState => hashRow p.1.1 p.2.1 p.1.2.1) :=
    comp2 (fst.comp fst) (pair (snd.comp fst) ((fst.comp snd).comp fst)) polyHashRow
  have hr : IsPolyTime rowCheck := pair (snd.comp fst)
    (comp2 (snd.comp snd) (comp2 ht ((fst.comp snd).comp snd) eqBits) band)
  have hg := foldl rowCheck hr 0 fun r s => by
    obtain ⟨v, c⟩ := s
    simp only [rowCheck, len_pair, len_bool]; omega
  exact ((pair fst (pair snd (const true))).comp hg).comp snd

/-- The bit representation of a scalar over the field of two elements. -/
def bitEquiv : ZMod 2 ≃ Bool := finTwoEquiv

/-- The Boolean word of a binary field vector in coordinate order. -/
def bools {n : ℕ} (z : Bits n) := List.ofFn fun i => bitEquiv (z i)

private theorem rowValue {n : ℕ} (a v : Bits n) (b : Bool) :
    hashRow (bools a) (bools v) b = bitEquiv (a ⬝ᵥ v + bitEquiv.symm b) := by
  induction n generalizing b with
  | zero => simp [hashRow, bools, dotProduct]
  | succ n ih =>
    have hr (x y : ZMod 2) (b : Bool) :
        bitEquiv.symm (b ^^ (bitEquiv x && bitEquiv y)) = x * y + bitEquiv.symm b :=
      (by decide : ∀ (x y : ZMod 2) (b : Bool),
        bitEquiv.symm (b ^^ (bitEquiv x && bitEquiv y)) = x * y + bitEquiv.symm b) x y b
    change hashRow (bools a) (bools v) b = _
    rw [show bools a = bitEquiv (a 0) :: bools (fun i => a i.succ) from List.ofFn_succ ..,
      show bools v = bitEquiv (v 0) :: bools (fun i => v i.succ) from List.ofFn_succ ..]
    change hashRow (bools fun i => a i.succ) (bools fun i => v i.succ)
      (b ^^ (bitEquiv (a 0) && bitEquiv (v 0))) = _
    rw [ih, hr]
    congr 1
    simp only [dotProduct, Fin.sum_univ_succ (n := n) (fun i => a i * v i)]
    abel

/-- Check one row against its target. -/
def rowOK (v : List Bool) (r : Row) := hashRow r.1 v r.2.1 == r.2.2

private theorem rows_fold (rs : List Row) (v : List Bool) (b : Bool) :
    rs.foldl (fun s r => rowCheck (r, s)) (v, b) = (v, b && rs.all (rowOK v)) := by
  induction rs generalizing b with
  | nil => simp
  | cons r rs ih =>
    rw [List.foldl_cons, List.all_cons]
    change rs.foldl _ (v, b && rowOK v r) = _
    rw [ih, Bool.and_assoc]

/-- Row-major verifier inputs for an affine seed and target. -/
def hashRows {d w : ℕ} (s : Seed d w) (y : Bits w) : List Row :=
  List.ofFn fun i => (bools (s.1 i), bitEquiv (s.2 i), bitEquiv (y i))

/-- The list verifier accepts exactly when the binary affine image is the target vector. -/
theorem checkAffine_correct {d w : ℕ} {s : Seed d w} {y : Bits w} {v : Bits d} :
    checkAffine (hashRows s y) (bools v) = true ↔ eval s v = y := by
  have value (i : Fin w) : eval s v i = s.1 i ⬝ᵥ v + s.2 i := rfl
  simp only [checkAffine, rows_fold, Bool.true_and, List.all_eq_true, hashRows]
  constructor
  · intro h
    funext i
    have hi := h _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
    simpa only [rowOK, rowValue, Equiv.symm_apply_apply, beq_iff_eq, Equiv.apply_eq_iff_eq,
        value] using hi
  · intro he r hr
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
    simpa only [rowOK, rowValue, Equiv.symm_apply_apply, beq_iff_eq, Equiv.apply_eq_iff_eq,
        value] using congrFun he i

end MetaMathlibExt.Complexity.KeyTheorems.GIInNPCoAM.Internal
