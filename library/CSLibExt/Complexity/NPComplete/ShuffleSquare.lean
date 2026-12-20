/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Languages.Shuffle
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# UNSHUFFLING A SQUARE belongs to NP

INSTANCE: a string `w` over an alphabet `Σ`.
QUESTION: is `w` a square, that is, is `w` a shuffle `u ⊙ u` of some string `u` with itself?

As in Buss and Soltys, `w` is a shuffle of `u` and `v` when there are (possibly empty) strings
`xᵢ` and `yᵢ` such that `u = x₁ x₂ ⋯ xₖ`, `v = y₁ y₂ ⋯ yₖ` and `w = x₁ y₁ x₂ y₂ ⋯ xₖ yₖ`, that is,
when `w` interleaves `u` and `v` keeping the order of each. This is the repository's
`Cslib.Language.IsShuffle u v w` (`CSLibExt.Computability.Languages.Shuffle`), which builds `w`
one symbol at a time, taken from the front of `u` or of `v`.

Symbols are natural numbers, so the alphabet is part of the input (the symbols occurring in
`w`). Buss and Soltys prove NP-completeness for general alphabets, and also for every fixed
alphabet with at least 7 symbols; this statement is the general-alphabet problem.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The certificate copies the input frames with one extra bit per payload to choose a side.
Finite-state scans recover the whole word and the two sides. Lockstep comparisons check the
whole word against the input and the sides against each other, comparing decoded symbols
rather than bit patterns since the decoder accepts noncanonical binary representations.

Source:
S. Buss and M. Soltys, "Unshuffling a square is NP-hard", Journal of Computer and System
Sciences 80(4) (2014), 766-776, doi:10.1016/j.jcss.2013.11.002, arXiv:1211.7161
(Section 1, definition of shuffle and square; Theorem 3).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ShuffleSquare

/-- An instance: the string `w`, a list of symbols. -/
abbrev ShuffleSquareInstance := List ℕ

/-- Well-formedness of an instance: every string of symbols is an instance. -/
def WellFormed (_i : ShuffleSquareInstance) : Prop := True

/-- `w` is a square: `w = u ⊙ u` for some string `u`. -/
def ShuffleSquareFeasible (i : ShuffleSquareInstance) : Prop :=
  ∃ u : List ℕ, Cslib.Language.IsShuffle u u i

open Classical in
/-- UNSHUFFLING A SQUARE as a decision problem over bitstrings. -/
noncomputable def shuffleSquareDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := ShuffleSquareInstance) x with
  | some i => decide (WellFormed i ∧ ShuffleSquareFeasible i)
  | none => false

open BitstringEncoding Computability ComplexityTheory Cslib.Language
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

-- At a marker (false) or a payload bit (true), remember whether to copy this frame.
-- `none` means we have not read its tag yet. An empty frame denotes a false-tagged zero.
private def route (keep : Bool → Bool) :
    Bool × Option Bool → Bool → (Bool × Option Bool) × List Bool
  | (false, k), true => ((true, k), [])
  | (false, k), false => ((false, none), if k.getD (keep false) then [false] else [])
  | (true, none), tag => ((false, some (keep tag)), [])
  | (true, some k), b => ((false, some k), if k then [true, b] else [])

private def project (keep : Bool → Bool) := scan (route keep) (fun _ => []) (false, none)

private theorem route_body (keep : Bool → Bool) (k : Bool) (p r : List Bool) :
    scan (route keep) (fun _ => []) (false, some k) (delimit p ++ r) =
      (if k then delimit p else []) ++ project keep r := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    cases k <;> simp [delimit, scan, route, ih]

private def selected (keep : Bool → Bool) (bs : List (List Bool)) :=
  (bs.filter fun b => keep (b.head?.getD false)).map List.tail

private theorem project_frames (keep : Bool → Bool) (bs : List (List Bool)) :
    project keep (bs.map delimit).flatten = ((selected keep bs).map delimit).flatten := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have step : project keep (delimit b ++ (bs.map delimit).flatten) =
        (if keep (b.head?.getD false) then delimit b.tail else []) ++
          project keep (bs.map delimit).flatten := by
      cases b with
      | nil => rfl
      | cons t b => exact route_body keep (keep t) b _
    rw [List.map_cons, List.flatten_cons, step, ih]
    cases h : keep (b.head?.getD false) <;> simp [selected, h]

private def symbols (keep : Bool → Bool) (bs : List (List Bool)) :=
  (selected keep bs).map decodeNat

private theorem projections_shuffle (bs : List (List Bool)) :
    IsShuffle (symbols not bs) (symbols id bs) (symbols (fun _ => true) bs) := by
  induction bs with
  | nil => exact .nil
  | cons b bs ih =>
    cases h : b.head?.getD false
    · simpa [symbols, selected, List.filter_cons, h] using IsShuffle.left (decodeNat b.tail) ih
    · simpa [symbols, selected, List.filter_cons, h] using IsShuffle.right (decodeNat b.tail) ih

-- Add tags directly to the original payloads, so the bound holds for any encoding.
private theorem tag_shuffle {u v w : List ℕ} (h : IsShuffle u v w)
    (bs : List (List Bool)) (hw : bs.map decodeNat = w) :
    ∃ ts : List (List Bool), (ts.map delimit).flatten.length ≤ 3 * (bs.map delimit).flatten.length ∧
      symbols (fun _ => true) ts = w ∧ symbols not ts = u ∧ symbols id ts = v := by
  induction h generalizing bs with
  | nil => exact ⟨[], Nat.zero_le _, rfl, rfl, rfl⟩
  | left a _ ih =>
    cases bs with
    | nil => simp at hw
    | cons b bs =>
      obtain ⟨rfl, he⟩ := List.cons.inj hw
      obtain ⟨ts, hl, ht, hu, hv⟩ := ih bs he
      refine ⟨(false :: b) :: ts, ?_, ?_⟩
      · simp only [List.map_cons, List.flatten_cons, List.length_append, length_delimit,
          List.length_cons]
        omega
      · simpa [symbols, selected] using And.intro ht (And.intro hu hv)
  | right a _ ih =>
    cases bs with
    | nil => simp at hw
    | cons b bs =>
      obtain ⟨rfl, he⟩ := List.cons.inj hw
      obtain ⟨ts, hl, ht, hu, hv⟩ := ih bs he
      refine ⟨(true :: b) :: ts, ?_, ?_⟩
      · simp only [List.map_cons, List.flatten_cons, List.length_append, length_delimit,
          List.length_cons]
        omega
      · simpa [symbols, selected, List.filter_cons] using And.intro ht (And.intro hu hv)

private def sameWord := all2 (fun _ a b => decide (decodeNat a = decodeNat b)) []

private theorem sameWord_frames (bs cs : List (List Bool)) :
    sameWord (bs.map delimit).flatten (cs.map delimit).flatten = true ↔
      bs.map decodeNat = cs.map decodeNat := by
  unfold sameWord
  rw [all2_frames]
  induction bs generalizing cs with
  | nil => cases cs <;> simp
  | cons b bs ih =>
    cases cs with
    | nil => simp
    | cons c cs =>
      specialize ih cs
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_cons, Nat.succ.injEq,
        List.zip_cons_cons, List.all_cons, List.map_cons, List.cons.injEq] at ih ⊢
      rw [← ih, and_left_comm]

private def verify (q : List Bool × List Bool) : Bool :=
  (undelimitBlocks q.2).isSome && sameWord q.1 (project (fun _ => true) q.2) &&
    sameWord (project not q.2) (project id q.2)

private theorem polySameWord {f g : List Bool → List Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun s => sameWord (f s) (g s) :=
  polyAll2 (P := fun _ a b => decide (decodeNat a = decodeNat b))
    (polyNatEq (polyAfterFrame.comp polyFirstFrame) (polyAfterFrame.comp polyAfterFrame))
    (polyConst []) hf hg

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have ht := polyAfterFrame.comp hu
  have hp (keep : Bool → Bool) : IsPolyTime (project keep) := polyScan _ _ _
  have hv := combine Bool.and (combine Bool.and (ht.comp polyUndelimitBlocksIsSome)
    (polySameWord hx (ht.comp (hp (fun _ => true)))))
    (polySameWord (ht.comp (hp not)) (ht.comp (hp id)))
  refine polyFromRaw hv fun ⟨x, t⟩ => ?_
  have he : bitEncode (x, t) = delimit (bitEncode x) ++ bitEncode t := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

private theorem verify_frames (bs ts : List (List Bool)) :
    verify ((bs.map delimit).flatten, (ts.map delimit).flatten) = true ↔
      bs.map decodeNat = symbols (fun _ => true) ts ∧ symbols not ts = symbols id ts := by
  simp only [verify, undelimitBlocks_flatten_delimit, Option.isSome_some, Bool.true_and,
    Bool.and_eq_true, project_frames, sameWord_frames, symbols]

/-- **UNSHUFFLING A SQUARE belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem shuffleSquare_mem_NP :
    shuffleSquareDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 3 * Polynomial.X, verify, polyVerify, fun x => ?_⟩
  simp only [shuffleSquareDec, ShuffleSquareInstance, decode_list_nat,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  cases hx : undelimitBlocks x with
  | none => simp [verify, sameWord, all2, hx]
  | some bs =>
    rw [blocks_decode_sound hx]
    rw [Option.map_some]
    classical
    change decide (WellFormed (bs.map decodeNat) ∧ ShuffleSquareFeasible (bs.map decodeNat)) =
      true ↔ _
    rw [decide_eq_true_eq, WellFormed, true_and]
    constructor
    · rintro ⟨u, h⟩
      obtain ⟨ts, hl, ht, hu, hv⟩ := tag_shuffle h bs rfl
      exact ⟨_, hl, (verify_frames bs ts).mpr ⟨ht.symm, hu.trans hv.symm⟩⟩
    · rintro ⟨t, _, h⟩
      cases he : undelimitBlocks t with
      | none => simp [verify, he] at h
      | some ts =>
        rw [blocks_decode_sound he, verify_frames] at h
        rw [h.1]
        exact ⟨_, h.2 ▸ projections_shuffle ts⟩

end MetaMathlibExt.Complexity.NPComplete.ShuffleSquare
