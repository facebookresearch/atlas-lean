/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.KFlowAndCompression.Layers
public import CSLibExt.Complexity.KFlowAndCompression.Checking
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Tactic

/-!
# Encoding a kernel query and its answer

A final one followed by zeros determines the original end of a bounded word. The
padded word encodes the *whole* answer, including the new parameter.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.FlowDecomposition.Kernel

open Cslib.Complexity AndCompression PolynomialEncoding
open MetaMathlibExt MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)

/-- Append a one to `x`, then truncate or zero-pad the result to `m` bits. -/
def pad (m : ℕ) (x : Tape) : Word m := fun i =>
  if h : i.val < x.length then x[i.val] else decide (i.val = x.length)

private theorem length_le_of_pad {m : ℕ} {x y : Tape} (hx : x.length < m)
    (h : pad m x = pad m y) : x.length ≤ y.length := by
  by_contra! hl
  have hh := congrFun h ⟨x.length, hx⟩
  simp [pad, not_lt.mpr hl.le, hl.ne'] at hh

/-- Padding is injective on words shorter than the output length. -/
theorem pad_inj {m : ℕ} {x y : Tape} (hx : x.length < m) (hy : y.length < m)
    (h : pad m x = pad m y) : x = y := by
  apply List.ext_getElem (le_antisymm (length_le_of_pad hx h) (length_le_of_pad hy h.symm))
  intro i hi hj
  simpa [pad, hi, hj] using congrFun h ⟨i, hi.trans hx⟩

/-- Raw implementation with an explicit unary width clock. -/
def padList (p : Tape × Tape) :=
  ((p.1 ++ true :: p.2).zip p.2).map Prod.fst

/-- A unary clock permits raw polynomial-time padding. -/
theorem raw_padList : PolyRaw padList := by
  have hz : PolyRaw (fun p : Tape × Tape => (p.1 ++ true :: p.2).zip p.2) :=
    ((PolyRaw.fst.append ((PolyRaw.const true).cons PolyRaw.snd)).pair PolyRaw.snd).comp PolyRaw.zip
  exact PolyRaw.listMap (f := fun _ => Prod.fst) hz (PolyRaw.snd.comp PolyRaw.fst)

/-- With a zero clock of length `m`, the implementation agrees with `pad`, even when
truncating a word that does not fit. -/
theorem padList_eq (m : ℕ) (x : Tape) :
    padList (x, List.replicate m false) = List.ofFn (pad m x) := by
  unfold padList
  apply List.ext_getElem
  · simp only [List.length_map, List.length_zip, List.length_append, List.length_cons,
      List.length_replicate, List.length_ofFn]
    omega
  · intro i hi hj
    rw [List.getElem_map, List.getElem_zip, List.getElem_ofFn]
    by_cases h : i < x.length
    · simp [List.getElem_append_left h, pad, h]
    · rw [List.getElem_append_right (le_of_not_gt h)]
      by_cases he : i = x.length
      · simp [pad, he]
      · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (show i - x.length ≠ 0 by omega)
        simp [pad, h, he, hj]

/-- Raw polynomial evaluation of the encoded serial network on the given sum and targets. -/
theorem raw_layers : PolyRaw (fun p : List ℕ × ℕ × List ℕ => layers p.1 p.2.1 p.2.2) := by
  have hw : PolyRaw (fun p : List ℕ × ℕ × List ℕ => p.1) := PolyRaw.fst
  have hs : PolyRaw (fun p : List ℕ × ℕ × List ℕ => p.2.1) := PolyRaw.snd.comp PolyRaw.fst
  have ht : PolyRaw (fun p : List ℕ × ℕ × List ℕ => p.2.2) := PolyRaw.snd.comp PolyRaw.snd
  have h1 := PolyRaw.listMap (f := fun _ w => (((0,1) : ℕ × ℕ), w)) hw
    ((PolyRaw.const _).pair PolyRaw.snd)
  have hu : PolyRaw (fun p : (List ℕ × ℕ × List ℕ) × (ℕ × ℕ) => p.2.2 + 1) :=
    (PolyRaw.snd.comp PolyRaw.snd).comp PolyRaw.succ
  have he := hu.pair (hu.comp PolyRaw.succ)
  have h2 := PolyRaw.listMapIdx (f := fun _ r => ((r.2 + 1, r.2 + 2), r.1)) ht
    (he.pair (PolyRaw.snd.comp PolyRaw.fst))
  have hsub : PolyRaw (fun p : ℕ × ℕ => p.1 - p.2) := BinaryNatArith.natSub_raw
  have h3 := PolyRaw.listMapIdx (f := fun p r => ((r.2 + 1, r.2 + 2), p.2.1 - r.1)) ht
    (he.pair (((PolyRaw.fst.comp hs).pair (PolyRaw.snd.comp PolyRaw.fst)).comp hsub))
  exact (PolyRaw.const 0).pair (((ht.comp PolyRaw.length).comp PolyRaw.succ).pair
    (h1.append (h2.append h3)))

/-- Apply `PHCollapse.polyEncode` to the canonical encoding itself. -/
theorem raw_encode {A : Type} [BitstringEncoding A] : PolyRaw (bitEncode (α := A)) :=
  ⟨fun x => bitEncode x, polyEncode, fun _ => rfl⟩

/-- Substitution at one coordinate, implemented by an indexed scan. -/
def replaceAt {A : Type} (p : ℕ × A × List A) : List A :=
  p.2.2.zipIdx.map fun z => if z.2 = p.1 then p.2.1 else z.1

/-- Indexed substitution is raw polynomial time on lists of encoded elements. -/
theorem raw_replaceAt {A : Type} [BitstringEncoding A] : PolyRaw (replaceAt (A := A)) := by
  have hs : PolyRaw (fun p : ℕ × A × List A => p.2.2) := PolyRaw.snd.comp PolyRaw.snd
  refine (PolyRaw.listMapIdx (f := fun p z => if decide (z.2 = p.1) then p.2.1 else z.1) hs
    ((((PolyRaw.snd.comp PolyRaw.snd).pair (PolyRaw.fst.comp PolyRaw.fst)).comp PolyRaw.natEq).ite
      ((PolyRaw.fst.comp PolyRaw.snd).comp PolyRaw.fst) (PolyRaw.snd.comp PolyRaw.fst))).congr ?_
  intro p
  simp [replaceAt]

/-- Substitution at an in-range index implements functional update. -/
theorem replaceAt_eq {A : Type} {t : ℕ} (r : Fin t → A) (i : Fin t) (x : A) :
    replaceAt (i.val, x, List.ofFn r) = List.ofFn (Function.update r i x) := by
  unfold replaceAt
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    rw [List.getElem_map, List.getElem_zipIdx, List.getElem_ofFn, List.getElem_ofFn]
    simp [Function.update_apply, Fin.ext_iff]

end Domains.Biology.ComputationalBiology.FlowDecomposition.Kernel
