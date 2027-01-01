/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.Norinori.Reduction
public import CSLibExt.Complexity.NPComplete.Norinori.Unary
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# From dense SAT to the matrix of switches

Add an extra column and pad missing rows by all-positive clauses. The extra variable
satisfies the padding, and does not occur in a real clause. A finite scan translates each
pair of input bits into part of a doubly framed table. Always closing a final extra row and
ignoring it on lookup implements the dense decoder's convention for unterminated clauses.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Norinori.Code

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.DenseSAT Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse renaming Bits → Word
open Reduction

def slots (w : Word) : Matrix := fun i j =>
  if i < (decodeCNF w).length then ((decodeCNF w).getD i []).getD j none else some true

private theorem count_clauses (w : Word) (c : Clause) : (decodeAux w c).length ≤ w.length := by
  induction w, c using decodeAux.induct with
  | case1 w c ih | case2 w c ih | case3 _ w c ih => simp [decodeAux]; omega
  | case4 w c e f g => simp [decodeAux.eq_4 w c e f g]

theorem slots_iff (w : Word) : Satisfied (w.length + 1) (slots w) ↔ SAT w := by
  constructor
  · rintro ⟨a, h⟩
    refine ⟨(List.range (w.length + 1)).map a, fun c hc => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    have bound : (decodeCNF w).length ≤ w.length := count_clauses w []
    obtain ⟨j, hj, e⟩ := h i (by omega)
    rw [slots, ite_eq_left hi, List.getD_eq_getElem _ _ hi] at e
    refine ⟨j, a j, ?_, by simp [hj]⟩
    by_cases he : j < (decodeCNF w)[i].length
    · rw [List.getD_eq_getElem _ _ he] at e
      rw [List.getElem?_eq_getElem he, e]
    · simp [he] at e
  · rintro ⟨a, h⟩
    refine ⟨fun j => if j = w.length then true else a.getD j true, fun i _ => ?_⟩
    by_cases hi : i < (decodeCNF w).length
    · have hc := List.getElem_mem hi
      obtain ⟨j, b, hj, hb⟩ := h _ hc
      obtain ⟨hj', ej⟩ := List.getElem?_eq_some_iff.mp hj
      obtain ⟨hb', eb⟩ := List.getElem?_eq_some_iff.mp hb
      have hl : (decodeCNF w)[i].length ≤ w.length := by
        simpa using length_le_of_mem_decodeAux w [] _ hc
      refine ⟨j, by omega, ?_⟩
      dsimp only
      rw [slots, ite_eq_left hi, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj',
        ite_eq_right (by omega : j ≠ w.length), List.getD_eq_getElem _ _ hb', ej, eb]
    · exact ⟨w.length, by omega, by simp [slots, hi]⟩

private def frames (l : List Word) := (l.map delimit).flatten

private def clause (c : Clause) := frames (c.map Option.toList)

private def liftBits (x : Word) := x.flatMap fun b => [true, b]

private theorem lifted (x : Word) : liftBits x ++ [false] = delimit x := by
  induction x with
  | nil => rfl
  | cons b x ih => simpa [liftBits, delimit] using ih

private def transition : Option Bool → Bool → Option Bool × Word
  | none, b => (some b, [])
  | some false, false => (none, [false])
  | some false, true => (none, liftBits (delimit []))
  | some true, b => (none, liftBits (delimit [!b]))

private def scanRows := scan transition (fun _ => [false]) none

private theorem scan_spec (w : Word) (c : Clause) :
    ∃ extra, liftBits (clause c.reverse) ++ scanRows w =
      frames ((decodeAux w c).map clause ++ [extra]) := by
  induction w, c using decodeAux.induct with
  | case1 w c ih =>
    obtain ⟨z, hz⟩ := ih
    change [] ++ scanRows w = _ at hz
    rw [List.nil_append] at hz
    refine ⟨z, ?_⟩
    rw [decodeAux, show scanRows (false :: false :: w) = [false] ++ scanRows w from rfl,
      ← List.append_assoc, lifted, hz]
    simp [frames]
  | case2 w c ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨z, ?_⟩
    rw [decodeAux, show scanRows (false :: true :: w) =
      liftBits (delimit []) ++ scanRows w from rfl]
    simpa [clause, frames, Option.toList, liftBits] using hz
  | case3 b w c ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨z, ?_⟩
    rw [decodeAux, show scanRows (true :: b :: w) =
      liftBits (delimit [!b]) ++ scanRows w from rfl]
    simpa [clause, frames, Option.toList, liftBits] using hz
  | case4 w c e f g =>
    refine ⟨clause c.reverse, ?_⟩
    rw [decodeAux.eq_4 w c e f g]
    have h : scanRows w = [false] := by
      match w with
      | [] | [_] => rfl
      | false :: false :: t => exact (e t rfl).elim
      | false :: true :: t => exact (f t rfl).elim
      | true :: b :: t => exact (g b t rfl).elim
    rw [h, lifted]
    simp [frames]

private def lookup (w : Word) (i j : ℕ) :=
  if frameLt (encodeNat (i + 1)) (scanRows w) then
    frameAt (encodeNat j) (frameAt (encodeNat i) (scanRows w)) else [true]

private theorem lookup_eq (w : Word) (i j : ℕ) : lookup w i j = Option.toList (slots w i j) := by
  obtain ⟨extra, he⟩ := scan_spec w []
  change [] ++ scanRows w = frames ((decodeCNF w).map clause ++ [extra]) at he
  rw [List.nil_append] at he
  have h : undelimitBlocks (scanRows w) = some ((decodeCNF w).map clause ++ [extra]) := by
    rw [he]; exact undelimitBlocks_flatten_delimit _
  simp only [lookup, frameLt, frameAt, h, decode_encodeNat, List.length_append, List.length_map,
    List.length_cons, List.length_nil, Nat.zero_add, Nat.add_lt_add_iff_right, decide_eq_true_eq]
  by_cases hi : i < (decodeCNF w).length
  · rw [ite_eq_left hi, slots, ite_eq_left hi, List.getD_eq_getElem _ _ hi,
      List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by simpa),
      List.getElem_map, clause, frames, undelimitBlocks_flatten_delimit]
    by_cases hj : j < (decodeCNF w)[i].length
    · simp [List.getD, hj]
    · simp [hj, Option.toList]
  · rw [ite_eq_right hi, slots, ite_eq_right hi]; rfl

theorem polySlot {w : Word → Word} {i j : Word → ℕ} (hw : IsPolyTime w)
    (hi : Unary i) (hj : Unary j) :
    IsPolyTime fun x => (slots (w x) (i x) (j x)).toList := by
  simp only [← lookup_eq, lookup]
  have hs : IsPolyTime scanRows := polyScan _ _ _
  have next : Unary fun x => i x + 1 := by
    simpa only [Unary, zeros, List.replicate_add] using polyAppend hi (polyConst (zeros 1))
  exact polyIte (polyFrameLt next.enc (hw.comp hs))
    (polyFrameAt hj.enc (polyFrameAt hi.enc (hw.comp hs))) (polyConst _)

end MetaMathlibExt.Complexity.NPComplete.Norinori.Code
