/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ShuffleOfSeveralStringsDefs
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import Mathlib.Data.List.Forall2
import Mathlib.Tactic.Linarith

/-!
# ITERATED SHUFFLE MEMBERSHIP belongs to NP

A certificate lists the successive shuffles in the right-nested definition of `shuffleAll`.
Each row tags the letters of the current word: one projection must be the fixed word `u`, the
other the word on the next row. The first word must be `w` and the final remainder empty.
Finite-state scans project the rows, and lockstep loops compare adjacent rows and compare
letters by decoded value, including when the input encoding is noncanonical.

Each row uses three bits per letter before framing. For nonempty `u` every row shortens the
word, giving a quadratic certificate bound. For empty `u`, zero rows suffice on all yes-instances.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.IteratedShuffleMembership

open ShuffleOfSeveralStrings (shuffleAll)

/-- An instance: the string `w` and the string `u`. -/
abbrev IteratedShuffleMembershipInstance := List ℕ × List ℕ

/-- Well-formedness of an instance: both strings are over the alphabet `{0, 1, 2}`. -/
def WellFormed (i : IteratedShuffleMembershipInstance) : Prop :=
  (∀ a ∈ i.1, a < 3) ∧ ∀ a ∈ i.2, a < 3

/-- `w` is in the iterated shuffle of `u`: it is a shuffle of `m` copies of `u` for some `m`. -/
def IteratedShuffleMembershipFeasible (i : IteratedShuffleMembershipInstance) : Prop :=
  ∃ m : ℕ, i.1 ∈ shuffleAll (List.replicate m i.2)

open Classical in
/-- ITERATED SHUFFLE MEMBERSHIP as a decision problem over bitstrings. -/
noncomputable def iteratedShuffleMembershipDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := IteratedShuffleMembershipInstance) x with
  | some i => decide (WellFormed i ∧ IteratedShuffleMembershipFeasible i)
  | none => false

open Cslib.Language (IsShuffle)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory Computability
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### Reading one shuffle -/

-- A triple is a tag followed by two bits naming a letter. An incomplete final triple
-- contributes nothing to any projection, so even an arbitrary row describes a shuffle.
private def letter (a b : Bool) : ℕ := if a then 2 else if b then 1 else 0

private def project (keep : Bool → Bool) : List Bool → List ℕ
  | t :: a :: b :: r =>
    if keep t then letter a b :: project keep r else project keep r
  | _ => []

private theorem projects (r : List Bool) :
    IsShuffle (project id r) (project Bool.not r) (project (fun _ => true) r) := by
  match r with
  | [] | [_] | [_, _] => exact .nil
  | true :: a :: b :: r => exact .left (letter a b) (projects r)
  | false :: a :: b :: r => exact .right (letter a b) (projects r)

private theorem row_exists {u v w : List ℕ} (hs : IsShuffle u v w)
    (hw : ∀ a ∈ w, a < 3) :
    ∃ r : List Bool, r.length = 3 * w.length ∧ project id r = u ∧ project Bool.not r = v ∧
      project (fun _ => true) r = w ∧ w.length = u.length + v.length ∧ ∀ a ∈ v, a < 3 := by
  have enc (n : ℕ) (hn : n < 3) : letter (decide (n = 2)) (decide (n = 1)) = n := by
    simp only [letter, decide_eq_true_eq]
    split_ifs <;> omega
  induction hs with
  | nil => exact ⟨[], rfl, rfl, rfl, rfl, rfl, by simp⟩
  | left n _ ih =>
    obtain ⟨hn, hw'⟩ := List.forall_mem_cons.mp hw
    obtain ⟨r, hr, hl, hv, he, hlen, hsmall⟩ := ih hw'
    refine ⟨true :: decide (n = 2) :: decide (n = 1) :: r, ?_⟩
    simpa [project, enc n hn, hr, hl, hv, he, hlen, Nat.mul_succ, Nat.add_right_comm] using hsmall
  | right n _ ih =>
    obtain ⟨hn, hw'⟩ := List.forall_mem_cons.mp hw
    obtain ⟨r, hr, hl, hv, he, hlen, hsmall⟩ := ih hw'
    refine ⟨false :: decide (n = 2) :: decide (n = 1) :: r, ?_⟩
    simpa [project, enc n hn, hr, hl, hv, he, hlen, hn, Nat.mul_add, Nat.add_assoc] using hsmall

private def rowStep (keep : Bool → Bool) :
    Option (Bool × Option Bool) → Bool → Option (Bool × Option Bool) × List Bool
  | none, t => (some (t, none), [])
  | some (t, none), a => (some (t, some a), [])
  | some (t, some a), b => (none, if keep t then delimit (bitEncode (letter a b)) else [])

private theorem scan_project (keep : Bool → Bool) (r : List Bool) :
    scan (rowStep keep) (fun _ => []) none r = bitEncode (project keep r) := by
  match r with
  | [] | [_] | [_, _] => rfl
  | t :: a :: b :: r =>
    simp only [scan, rowStep, List.nil_append, scan_project keep r, project]
    split <;> rfl

private theorem polyProject (keep : Bool → Bool) :
    IsPolyTime fun r => bitEncode (project keep r) := by
  rw [← funext (scan_project keep)]
  exact polyScan _ _ _

/-! ### Checking words and neighbouring rows -/

private def sameWord (x y : List Bool) : Bool :=
  all2 (fun _ a b => decide (decodeNat a = decodeNat b)) [] x y

private theorem sameWord_iff {x y : List Bool} {u v : List ℕ}
    (hx : bitDecode x = some u) (hy : bitDecode y = some v) : sameWord x y ↔ u = v := by
  unfold sameWord
  rw [all2_decode (Q := fun a b => decide (a = b)) hx hy (by
    intro p q a b ha hb
    change some (decodeNat p) = some a at ha
    change some (decodeNat q) = some b at hb
    rw [Option.some.inj ha, Option.some.inj hb])]
  have he := List.forall₂_iff_zip (R := Eq) (l₁ := u) (l₂ := v)
  rw [List.forall₂_eq_eq_eq] at he
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Prod.forall, he]

private def alphabet (x : List Bool) : Bool :=
  allF (fun _ p => decide (decodeNat p < decodeNat [true, true])) [] x

private theorem alphabet_iff {x : List Bool} {u : List ℕ} (hx : bitDecode x = some u) :
    alphabet x ↔ ∀ a ∈ u, a < 3 := by
  unfold alphabet
  rw [allF_decode (Q := fun a => decide (a < 3)) hx (by
    intro p a ha
    change some (decodeNat p) = some a at ha
    rw [Option.some.inj ha]
    rfl)]
  simp

private def link (u r s : List Bool) : Bool :=
  sameWord u (bitEncode (project id r)) &&
    sameWord (bitEncode (project Bool.not r)) (bitEncode (project (fun _ => true) s))

private def chain (u y : List Bool) : Bool :=
  all2 link u y (afterFrame (y ++ delimit []))

private def frames (rows : List (List Bool)) := (rows.map delimit).flatten

private def front (rows : List (List Bool)) := project (fun _ => true) (rows.headD [])

private theorem chain_cons {p : List Bool} {u : List ℕ} (hp : bitDecode p = some u)
    (r : List Bool) (rs : List (List Bool)) :
    chain p (frames (r :: rs)) ↔
      (u = project id r ∧ project Bool.not r = front rs) ∧ chain p (frames rs) := by
  have step : frames rs ++ delimit [] =
      delimit (rs.headD []) ++ afterFrame (frames rs ++ delimit []) := by
    cases rs with
    | nil => rfl
    | cons a as => simp [frames]
  unfold chain
  change all2 link p (delimit r ++ frames rs) (afterFrame ((delimit r ++ frames rs) ++ _)) ↔ _
  conv_lhs => rw [List.append_assoc, afterFrame_delimit, step]
  have hfr : undelimitBlocks (frames rs) = some rs := undelimitBlocks_flatten_delimit rs
  simp only [all2, blocks_delimit, hfr, Option.map_some]
  cases undelimitBlocks (afterFrame (frames rs ++ delimit [])) with
  | none => simp
  | some bs =>
    simp only [Option.map_some, List.length_cons,
      Nat.succ.injEq, List.zip_cons_cons, List.all_cons, Bool.and_eq_true, decide_eq_true_eq,
      link, sameWord_iff hp (bitDecode_bitEncode _),
      sameWord_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _), front]
    tauto

private theorem chain_sound {p : List Bool} {u : List ℕ} (hp : bitDecode p = some u)
    (rs : List (List Bool)) (hc : chain p (frames rs)) :
    front rs ∈ shuffleAll (List.replicate rs.length u) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨⟨hl, hr⟩, ht⟩ := (chain_cons hp r rs).mp hc
    rw [List.length_cons, List.replicate_succ]
    refine ⟨u, rfl, front rs, ih ht, ?_⟩
    rw [hl, ← hr]
    exact projects r

private theorem chain_exists {p : List Bool} {u w : List ℕ} (hp : bitDecode p = some u)
    (m : ℕ) (hs : w ∈ shuffleAll (List.replicate m u)) (hw : ∀ a ∈ w, a < 3) :
    w.length = m * u.length ∧ ∃ rs, front rs = w ∧ chain p (frames rs) ∧
      (frames rs).length ≤ 7 * w.length ^ 2 := by
  induction m generalizing w with
  | zero =>
    change w = [] at hs
    subst w
    exact ⟨by simp, [], rfl, rfl, le_rfl⟩
  | succ m ih =>
    rw [List.replicate_succ] at hs
    obtain ⟨a, ha, v, hv, hsh⟩ := Cslib.Language.mem_shuffle.mp hs
    change a = u at ha
    subst a
    obtain ⟨r, hsize, hl, hr, hword, hlen, hsmall⟩ := row_exists hsh hw
    obtain ⟨hvlen, rs, hfront, hc, hbound⟩ := ih hv hsmall
    refine ⟨by rw [Nat.succ_mul]; omega, ?_⟩
    by_cases hu : u.length = 0
    · have hempty : w = [] := List.eq_nil_of_length_eq_zero (by simp [hlen, hvlen, hu])
      exact ⟨[], hempty.symm, rfl, Nat.zero_le _⟩
    refine ⟨r :: rs, hword, (chain_cons hp r rs).mpr ⟨⟨hl.symm, hr.trans hfront.symm⟩, hc⟩, ?_⟩
    change (delimit r ++ frames rs).length ≤ _
    rw [List.length_append, length_delimit, hsize]
    have hlt : v.length + 1 ≤ w.length := by omega
    nlinarith [Nat.mul_self_le_mul_self hlt]

/-! ### The verifier on raw instance and certificate bits -/

private def verify (q : List Bool × List Bool) : Bool :=
  let w := firstFrame q.1
  let u := afterFrame q.1
  (bitDecode (α := IteratedShuffleMembershipInstance) q.1).isSome &&
    (alphabet w && alphabet u) &&
    sameWord w (bitEncode (project (fun _ => true) (firstFrame q.2))) && chain u q.2

private theorem polySameWord {x y : List Bool → List Bool} (hx : IsPolyTime x) (hy : IsPolyTime y) :
    IsPolyTime fun s => sameWord (x s) (y s) :=
  polyAll2 (P := fun _ a b => decide (decodeNat a = decodeNat b))
    (polyNatEq (polyAfterFrame.comp polyFirstFrame) (polyAfterFrame.comp polyAfterFrame))
    (polyConst []) hx hy

private theorem polyAlphabet {x : List Bool → List Bool} (hx : IsPolyTime x) :
    IsPolyTime fun s => alphabet (x s) :=
  polyAllF (P := fun _ p => decide (decodeNat p < decodeNat [true, true]))
    (polyNatLt polyAfterFrame (polyConst [true, true])) (polyConst []) hx

private theorem polyVerify : IsPolyTime verify := by
  have hread : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hread
  have hy := polyAfterFrame.comp hread
  have hw := hx.comp polyFirstFrame
  have hu := hx.comp polyAfterFrame
  have hinst : PolyDecodable IteratedShuffleMembershipInstance :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat) (polyDecodable_list polyDecodable_nat)
  have hr := polyAfterFrame.comp polyFirstFrame
  have hs := polyAfterFrame.comp polyAfterFrame
  have hlink : IsPolyTime fun s => link (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.and (polySameWord polyFirstFrame (hr.comp (polyProject id)))
      (polySameWord (hr.comp (polyProject Bool.not)) (hs.comp (polyProject (fun _ => true))))
  have hchain := polyAll2 hlink hu hy ((polyAppend hy (polyConst (delimit []))).comp polyAfterFrame)
  have hfirst := polySameWord hw ((hy.comp polyFirstFrame).comp (polyProject (fun _ => true)))
  have h := combine Bool.and (combine Bool.and (combine Bool.and (hinst _ hx)
    (combine Bool.and (polyAlphabet hw) (polyAlphabet hu))) hfirst) hchain
  refine polyFromRaw h fun q => ?_
  have he : bitEncode q = delimit (bitEncode q.1) ++ bitEncode q.2 := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify, chain]

private theorem verify_iff {x : List Bool} {w u : List ℕ} (hx : bitDecode x = some (w, u))
    (rs : List (List Bool)) : verify (x, frames rs) ↔
      WellFormed (w, u) ∧ w = front rs ∧ chain (afterFrame x) (frames rs) := by
  obtain ⟨hw, hu⟩ := decode_pair_fields hx
  have hf : firstFrame (frames rs) = rs.headD [] := by cases rs <;> simp [frames]
  simp only [verify, hx, Option.isSome_some, Bool.true_and, Bool.and_eq_true, alphabet_iff hw,
    alphabet_iff hu, hf, sameWord_iff hw (bitDecode_bitEncode _), WellFormed, front, and_assoc]

/-- **ITERATED SHUFFLE MEMBERSHIP belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem iteratedShuffleMembership_mem_NP :
    iteratedShuffleMembershipDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 7 * Polynomial.X ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := IteratedShuffleMembershipInstance) x with
  | none => simp [iteratedShuffleMembershipDec, verify, hx]
  | some i =>
    obtain ⟨w, u⟩ := i
    have hu := (decode_pair_fields hx).2
    simp only [iteratedShuffleMembershipDec, hx, decide_eq_true_eq, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    constructor
    · rintro ⟨hwf, m, hs⟩
      obtain ⟨_, rs, hf, hc, hlen⟩ := chain_exists hu m hs hwf.1
      exact ⟨frames rs, hlen.trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (decoded_fst_list_length_le hx) _)),
        (verify_iff hx rs).mpr ⟨hwf, hf.symm, hc⟩⟩
    · rintro ⟨y, _, hy⟩
      cases hd : undelimitBlocks y with
      | none => simp [verify, chain, all2, hd] at hy
      | some rs =>
        rw [blocks_decode_sound hd] at hy
        obtain ⟨hwf, rfl, hc⟩ := (verify_iff hx rs).mp hy
        exact ⟨hwf, rs.length, chain_sound hu rs hc⟩

end MetaMathlibExt.Complexity.NPComplete.IteratedShuffleMembership
