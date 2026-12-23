/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.CenterStringEditDistanceDefs
import CSLibExt.Algorithms.Lean.DynamicProgramming.EditDistance.Bounds
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.ShortestCommonSupersequenceHardness
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ZipXor
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# SAT reduces to CENTER STRING under the edit distance

`satDec_polyManyOneRed_centerStringEditDistance` composes the reduction from SAT to binary
SHORTEST COMMON SUPERSEQUENCE with a reduction to CENTER STRING over the alphabet `{0, 1, 2}`.

For a supersequence bound `L`, let `N` be the length of the encoded list of input words. If
`L ≥ N`, concatenation gives a common supersequence and the reduction returns a fixed yes-instance.
Otherwise, pad each input word to length `N` with the letter `2`, add the words `2^N` and
`(01)^L 2^N`, and set the edit radius to `L`. The two added words force a center to have length
`N + L`. At this length, its distance to each word attains the length-difference lower bound.
Consequently the center ends in `2^N` and its binary prefix contains every input as a subsequence.
Conversely, a common supersequence padded to length `L` and followed by `2^N` is a center.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CenterStringEditDistance

open Cslib.Algorithms.Lean
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.ShortestCommonSupersequence
open List (replicate)

/-! ### Edit distance and subsequences -/

private abbrev ed (x y : List ℕ) : ℕ := (editDistance x y).ret.distance

-- A script costs at least the length lost, and costs exactly that only when it deletes.
private theorem script_sublist (script : EditScript ℕ) : ∀ (s r : List ℕ),
    script.Transforms s r →
      s.length ≤ r.length + script.cost ∧ (s.length = r.length + script.cost → r.Sublist s) := by
  induction script with
  | nil =>
    intro s r h
    cases s with
    | nil =>
      change some [] = some r at h
      simp only [Option.some.injEq] at h
      subst h
      simp [EditScript.cost]
    | cons a s =>
      change none = some r at h
      simp at h
  | cons step script ih =>
    intro s r h
    cases step with
    | keep v =>
      cases s with
      | nil => change none = some r at h; simp at h
      | cons a s =>
        change (if v == a then Option.map (v :: ·) _ else none) = some r at h
        simp only [beq_iff_eq] at h
        split_ifs at h with hva
        obtain ⟨r', hr, rfl⟩ := Option.map_eq_some_iff.mp h
        subst hva
        obtain ⟨h₁, h₂⟩ := ih s r' hr
        simp only [EditScript.cost, EditStep.cost, List.length_cons]
        exact ⟨by omega, fun he => (h₂ (by omega)).cons_cons v⟩
    | delete v =>
      cases s with
      | nil => change none = some r at h; simp at h
      | cons a s =>
        change (if v == a then _ else none) = some r at h
        simp only [beq_iff_eq] at h
        split_ifs at h with hva
        subst hva
        obtain ⟨h₁, h₂⟩ := ih s r h
        simp only [EditScript.cost, EditStep.cost, List.length_cons]
        exact ⟨by omega, fun he => (h₂ (by omega)).cons v⟩
    | insert v =>
      change Option.map (v :: ·) _ = some r at h
      obtain ⟨r', hr, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨h₁, -⟩ := ih s r' hr
      simp only [EditScript.cost, EditStep.cost, List.length_cons]
      exact ⟨by omega, fun he => by omega⟩
    | substitute v w =>
      cases s with
      | nil => change none = some r at h; simp at h
      | cons a s =>
        change (if v == a then Option.map (w :: ·) _ else none) = some r at h
        simp only [beq_iff_eq] at h
        split_ifs at h with hva
        obtain ⟨r', hr, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨h₁, -⟩ := ih s r' hr
        simp only [EditScript.cost, EditStep.cost, List.length_cons]
        exact ⟨by omega, fun he => by omega⟩

private theorem length_le_ed (s r : List ℕ) : s.length ≤ r.length + ed s r := by
  have h := script_sublist _ s r (editDistance_script_applies s r)
  rw [editDistance_script_cost] at h
  exact h.1

private theorem sublist_of_ed {s r : List ℕ} (h : ed s r + r.length ≤ s.length) :
    r.Sublist s := by
  have h' := script_sublist _ s r (editDistance_script_applies s r)
  rw [editDistance_script_cost] at h'
  change (editDistance s r).ret.distance + r.length ≤ s.length at h
  exact h'.2 (by have := h'.1; omega)

private theorem ed_of_sublist {s r : List ℕ} (h : r.Sublist s) : ed s r + r.length ≤ s.length := by
  induction h with
  | slnil => simp [ed, editDistance_nil_left]
  | @cons l₁ l₂ a _ ih =>
    have he := editDistance_append_le [a] l₂ [] l₁
    simp only [List.singleton_append, List.nil_append, editDistance_nil_right,
      List.length_singleton] at he
    simp only [ed, List.length_cons] at ih ⊢
    omega
  | @cons_cons l₁ l₂ a _ ih =>
    have he := editDistance_append_le [a] l₂ [a] l₁
    simp only [List.singleton_append, editDistance_self] at he
    simp only [ed, List.length_cons] at ih ⊢
    omega

/-! ### The strings of the reduction -/

private def toL (b : Bool) : ℕ := if b then 1 else 0

private def pad (N : ℕ) (u : List Bool) : List ℕ := u.map toL ++ replicate (N - u.length) 2

private def alt (L : ℕ) : List ℕ := (replicate L [0, 1]).flatten

private def strings (N L : ℕ) (R : List (List Bool)) : List (List ℕ) :=
  R.map (pad N) ++ [replicate N 2, alt L ++ replicate N 2]

private theorem length_alt (L : ℕ) : (alt L).length = 2 * L := by
  induction L with
  | zero => rfl
  | succ L ih => simp only [alt, List.replicate_succ, List.flatten_cons] at ih ⊢; simp; omega

private theorem mem_alt {L a : ℕ} (h : a ∈ alt L) : a < 2 := by
  simp only [alt, List.mem_flatten, List.mem_replicate] at h
  obtain ⟨l, ⟨-, rfl⟩, hl⟩ := h
  simp at hl
  omega

private theorem sublist_alt : ∀ (L : ℕ) (a : List ℕ), (∀ x ∈ a, x < 2) → a.length ≤ L →
    a.Sublist (alt L)
  | _, [], _, _ => List.nil_sublist _
  | 0, _ :: _, _, h => by simp at h
  | L + 1, x :: a, hx, h => by
    have ih := sublist_alt L a (fun y hy => hx y (List.mem_cons_of_mem _ hy))
      (by simp at h; omega)
    have hx' := hx x List.mem_cons_self
    change (x :: a).Sublist (0 :: 1 :: alt L)
    rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl
    · exact (ih.cons 1).cons_cons 0
    · exact (ih.cons_cons 1).cons 0

private theorem toL_lt (b : Bool) : toL b < 2 := by cases b <;> simp [toL]

private theorem toL_ne (b : Bool) : toL b ≠ 2 := by cases b <;> simp [toL]

private theorem map_toL_beq (u : List Bool) : (u.map toL).map (fun n => n == 1) = u := by
  induction u with
  | nil => rfl
  | cons b u ih => cases b <;> simp_all [toL]

private theorem length_pad {N : ℕ} {u : List Bool} (h : u.length ≤ N) :
    (pad N u).length = N := by
  simp [pad]
  omega

private theorem filter_pad (N : ℕ) (u : List Bool) :
    (pad N u).filter (fun n => n != 2) = u.map toL := by
  simp only [pad, List.filter_append]
  rw [List.filter_eq_self.mpr, List.filter_eq_nil_iff.mpr]
  · simp
  · simp
  · intro a ha
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha
    simpa using toL_ne b

-- Binary SCS with bound `L` is CENTER STRING on `strings N L R` with bound `L`.
private theorem feasible_iff (R : List (List Bool)) (N L : ℕ) (hN : ∀ u ∈ R, u.length ≤ N) :
    ShortestCommonSupersequenceFeasible (R, L) ↔
      WellFormed (3, strings N L R, L) ∧
        CenterStringEditDistanceFeasible (3, strings N L R, L) := by
  have hwf : WellFormed (3, strings N L R, L) := by
    refine ⟨by norm_num, by simp [strings], ?_⟩
    intro s hs a ha
    simp only [strings, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
      or_false] at hs
    rcases hs with ⟨u, -, rfl⟩ | rfl | rfl
    · simp only [pad, List.mem_append, List.mem_map, List.mem_replicate] at ha
      rcases ha with ⟨b, -, rfl⟩ | ⟨-, rfl⟩
      · exact (toL_lt b).trans (by norm_num)
      · norm_num
    · simp only [List.mem_replicate] at ha
      omega
    · simp only [List.mem_append, List.mem_replicate] at ha
      rcases ha with ha | ⟨-, rfl⟩
      · exact (mem_alt ha).trans (by norm_num)
      · norm_num
  constructor
  · rintro ⟨sup, hlen, hsub⟩
    refine ⟨hwf, sup.map toL ++ replicate (L - sup.length) 0 ++ replicate N 2, ?_, ?_⟩
    · intro a ha
      simp only [List.mem_append, List.mem_map, List.mem_replicate] at ha
      rcases ha with (⟨b, -, rfl⟩ | ⟨-, rfl⟩) | ⟨-, rfl⟩
      · exact (toL_lt b).trans (by norm_num)
      · norm_num
      · norm_num
    have ht : (sup.map toL ++ replicate (L - sup.length) 0 ++ replicate N 2).length = L + N := by
      simp
      omega
    intro s hs
    simp only [strings, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
      or_false] at hs
    change ed _ s ≤ L
    rcases hs with ⟨u, hu, rfl⟩ | rfl | rfl
    · have h := ed_of_sublist (s := sup.map toL ++ replicate (L - sup.length) 0 ++
        replicate N 2) (r := pad N u) (((hsub u hu).map toL).trans
          (List.sublist_append_left _ _) |>.append
          (List.sublist_replicate_iff.mpr ⟨_, Nat.sub_le _ _, rfl⟩))
      rw [length_pad (hN u hu), ht] at h
      omega
    · have h := ed_of_sublist (List.sublist_append_right
        (sup.map toL ++ replicate (L - sup.length) 0) (replicate N 2))
      rw [ht] at h
      simp only [List.length_replicate] at h
      omega
    · have hs : (sup.map toL ++ replicate (L - sup.length) 0).Sublist (alt L) := by
        apply sublist_alt
        · intro x hx
          simp only [List.mem_append, List.mem_map, List.mem_replicate] at hx
          rcases hx with ⟨b, -, rfl⟩ | ⟨-, rfl⟩
          · exact toL_lt b
          · norm_num
        · simp
          omega
      have h := ed_of_sublist (hs.append (List.Sublist.refl (replicate N 2)))
      rw [ht] at h
      simp only [List.length_append, length_alt, List.length_replicate] at h
      change ed _ (alt L ++ replicate N 2) ≤ L
      rw [ed, editDistance_comm]
      change ed _ _ ≤ L
      omega
  · rintro ⟨-, t, -, hd⟩
    have hz := hd (alt L ++ replicate N 2) (by simp [strings])
    have h2 := hd (replicate N 2) (by simp [strings])
    change ed t _ ≤ L at hz h2
    have hl₁ := length_le_ed t (replicate N 2)
    have hl₂ := length_le_length_add_editDistance t (alt L ++ replicate N 2)
    simp only [List.length_append, length_alt, List.length_replicate] at hl₁ hl₂
    change _ ≤ _ + ed t _ at hl₂
    have htl : t.length = L + N := by omega
    have htz : t.Sublist (alt L ++ replicate N 2) := by
      apply sublist_of_ed
      rw [ed, editDistance_comm]
      change ed _ _ + _ ≤ _
      simp only [List.length_append, length_alt, List.length_replicate]
      omega
    have h2t : (replicate N 2).Sublist t := sublist_of_ed (by simp; omega)
    obtain ⟨a, b, rfl, ha, hb⟩ := List.sublist_append_iff.mp htz
    obtain ⟨k, hk, rfl⟩ := List.sublist_replicate_iff.mp hb
    have ha2 : ∀ x ∈ a, x ≠ 2 := fun x hx => by have := mem_alt (ha.subset hx); omega
    have hc := h2t.count_le 2
    rw [List.count_append, List.count_replicate_self, List.count_replicate_self,
      List.count_eq_zero.mpr (fun h => ha2 2 h rfl)] at hc
    have hal : a.length = L := by simp at htl; omega
    refine ⟨a.map (fun n => n == 1), by simp [hal], fun u hu => ?_⟩
    have hpu := hd (pad N u) (by
      simp only [strings, List.mem_append, List.mem_map]
      exact Or.inl ⟨u, hu, rfl⟩)
    change ed _ _ ≤ L at hpu
    have hsub : (pad N u).Sublist (a ++ replicate k 2) :=
      sublist_of_ed (by rw [length_pad (hN u hu), htl]; omega)
    have hf := hsub.filter (fun n => n != 2)
    rw [filter_pad, List.filter_append, List.filter_eq_self.mpr (by simpa using ha2),
      List.filter_eq_nil_iff.mpr (by simp), List.append_nil] at hf
    have hm := hf.map (fun n => n == 1)
    rwa [map_toL_beq] at hm

/-! ### Raw codes of letters and strings -/

open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize)

private abbrev Word := List Bool

private def code (a : ℕ) : Word := delimit (bitEncode a)

private theorem bitEncode_word (w : List ℕ) : bitEncode w = w.flatMap code :=
  Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap w

private theorem bitEncode_word_append (a b : List ℕ) :
    bitEncode (a ++ b) = bitEncode a ++ bitEncode b := by
  simp only [bitEncode_word, List.flatMap_append]

private theorem bitEncode_lists (l : List (List ℕ)) :
    bitEncode l = l.flatMap fun w => delimit (bitEncode w) :=
  Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap l

private theorem bitEncode_strings (l : List (List Bool)) :
    bitEncode l = l.flatMap fun u => delimit (bitEncode u) :=
  Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap l

private def twosN (n : ℕ) : Word := (replicate n (code 2)).flatten

private theorem twosN_add (a b : ℕ) : twosN (a + b) = twosN a ++ twosN b := by
  simp only [twosN, List.replicate_add, List.flatten_append]

private theorem flatMap_replicate_code (n a : ℕ) :
    (replicate n a).flatMap code = (replicate n (code a)).flatten := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

private theorem bitEncode_replicate_two (n : ℕ) : bitEncode (replicate n 2) = twosN n := by
  rw [bitEncode_word, flatMap_replicate_code]
  rfl

private theorem bitEncode_pad (N : ℕ) (u : List Bool) :
    bitEncode (pad N u) = (u.map toL).flatMap code ++ twosN (N - u.length) := by
  rw [bitEncode_word, pad, List.flatMap_append, flatMap_replicate_code]
  rfl

private theorem bitEncode_alt (L : ℕ) :
    bitEncode (alt L) = (replicate L false).flatMap fun _ => code 0 ++ code 1 := by
  rw [bitEncode_word]
  induction L with
  | zero => rfl
  | succ L ih =>
    simp only [alt, List.replicate_succ, List.flatten_cons, List.flatMap_append,
      List.flatMap_cons] at ih ⊢
    rw [ih]
    simp

private theorem length_code_toL (b : Bool) : (code (toL b)).length ≤ 3 := by
  cases b <;> decide

private theorem length_bitEncode_pad {N : ℕ} {u : List Bool} (h : u.length ≤ N) :
    (bitEncode (pad N u)).length ≤ 5 * N := by
  rw [bitEncode_pad]
  have h₁ : ((u.map toL).flatMap code).length ≤ 3 * u.length := by
    induction u with
    | nil => simp
    | cons b u ih =>
      simp only [List.map_cons, List.flatMap_cons, List.length_append, List.length_cons]
      have := length_code_toL b
      have := ih (by simp at h; omega)
      omega
  have h₂ (n : ℕ) : (twosN n).length = 5 * n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have h5 : (twosN 1).length = 5 := by decide
      rw [twosN_add, List.length_append, ih, h5]
      omega
  rw [List.length_append, h₂]
  omega

/-! ### Polynomial-time building blocks -/

private theorem polyCopies (block : Word) :
    IsPolyTime (fun w : Word => w.flatMap fun _ => block) := by
  let emitBlock (_ : Unit) (_ : Bool) := ((), block)
  suffices scan emitBlock (fun _ => []) () = (fun w : Word => w.flatMap fun _ => block) by
    rw [← this]
    exact polyScan _ _ _
  funext w
  induction w with
  | nil => rfl
  | cons b w ih => exact congrArg (block ++ ·) ih

private theorem polySelf : IsPolyTime (fun w : Word => w) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

private def fill (w : Word) : Word := replicate w.length false

private theorem polyFill : IsPolyTime fill := by
  change IsPolyTime (fun w : Word => replicate w.length false)
  simpa only [Polynomial.eval_X] using polySize (Polynomial.X : Polynomial ℕ)

private def twos (w : Word) : Word := w.flatMap fun _ => code 2

private theorem twos_eq (w : Word) : twos w = twosN w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    simp only [twos, List.flatMap_cons] at ih ⊢
    rw [ih, List.length_cons, Nat.add_comm, twosN_add]
    simp [twosN]

private theorem polyTwos : IsPolyTime twos := polyCopies _

/-! ### Reading the letters and the padding of one encoded string

The encoded strings of an SCS instance are delimited blocks of `[true, b, false]` triples. The
scan `pick true` writes the codes of the letters `b` of the first block; `pick false` writes one
code of the letter `2` for every other bit. -/

private def pickStep (lt : Bool) (q : Fin 7) (b : Bool) : Fin 7 × Word :=
  if q = 6 then (6, if lt then [] else code 2)
  else if q = 0 then (if b then 1 else 6, if lt then [] else code 2)
  else if q = 3 then (4, if lt then code (toL b) else [])
  else (if q = 5 then 0 else q + 1, if lt then [] else code 2)

private def pick (lt : Bool) : Word → Word := scan (pickStep lt) (fun _ => []) 0

private theorem polyPick (lt : Bool) : IsPolyTime (pick lt) := polyScan _ _ _

private theorem pick_done (lt : Bool) (r : Word) :
    scan (pickStep lt) (fun _ => []) 6 r = if lt then [] else twosN r.length := by
  induction r with
  | nil => cases lt <;> rfl
  | cons b r ih =>
    rw [List.length_cons, Nat.add_comm, twosN_add]
    cases lt <;> simp_all [scan, pickStep]
    rfl

private theorem delimit_bitEncode (u : List Bool) :
    delimit (bitEncode u) = u.flatMap (fun b => [true, true, true, b, true, false]) ++ [false] := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    change delimit (delimit [b] ++ bitEncode u) = _
    simp [delimit, ih]

private theorem pick_frame (lt : Bool) (u : List Bool) (r : Word) :
    pick lt (delimit (bitEncode u) ++ r) =
      if lt then (u.map toL).flatMap code else twosN (5 * u.length + 1 + r.length) := by
  have aux : scan (pickStep lt) (fun _ => []) 0
      (u.flatMap (fun b => [true, true, true, b, true, false]) ++ false :: r) =
      (if lt then (u.map toL).flatMap code else twosN (5 * u.length)) ++
        ((if lt then [] else code 2) ++ scan (pickStep lt) (fun _ => []) 6 r) := by
    induction u with
    | nil => cases lt <;> simp [scan, pickStep, twosN]
    | cons b u ih =>
      rw [List.length_cons, Nat.mul_succ, Nat.add_comm, twosN_add]
      cases lt <;> simp_all [scan, pickStep]
      rfl
  rw [delimit_bitEncode, List.append_assoc, List.singleton_append]
  unfold pick
  rw [aux, pick_done]
  cases lt
  · simp only [Bool.false_eq_true, ↓reduceIte, ← List.append_assoc]
    rw [twosN_add, twosN_add (5 * u.length) 1, show twosN 1 = code 2 by simp [twosN]]
  · simp

/-! ### Writing the bound in unary

The state `δ(p) δ(q) 0^c` holds the binary bound `p`, a padding block `q` and a unary counter.
One step adds a zero while the counter is below the bound. -/

private theorem replicate_false_eq (j : ℕ) :
    replicate j false = ((replicate j ([] : Word)).map delimit).flatten := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [List.replicate_succ, List.replicate_succ, List.map_cons, List.flatten_cons, ← ih]
    rfl

private theorem frameLt_replicate (p : Word) (j : ℕ) :
    frameLt p (replicate j false) = decide (Computability.decodeNat p < j) := by
  rw [frameLt, replicate_false_eq, undelimitBlocks_flatten_delimit]
  simp

private def stA (s : Word) : Word :=
  if frameLt (firstFrame s) (afterFrame (afterFrame s) ++ [false]) then s else s ++ [false]

private theorem polyStA : IsPolyTime stA :=
  polyIte (polyFrameLt polyFirstFrame (polyAppend (polyAfterFrame.comp polyAfterFrame)
    (polyConst [false]))) polySelf (polyAppend polySelf (polyConst [false]))

private theorem stA_iterate (p q : Word) (k : ℕ) :
    stA^[k] (delimit p ++ (delimit q ++ [])) =
      delimit p ++ (delimit q ++ replicate (min k (Computability.decodeNat p)) false) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, stA]
    simp only [firstFrame_delimit, afterFrame_delimit]
    rw [← List.replicate_succ', frameLt_replicate]
    by_cases h : k < Computability.decodeNat p
    · rw [decide_eq_false (by omega)]
      simp only [Bool.false_eq_true, ↓reduceIte, List.append_assoc, List.replicate_succ',
        show min (k + 1) (Computability.decodeNat p) = min k (Computability.decodeNat p) + 1 by
          omega]
    · rw [decide_eq_true (by omega)]
      simp only [↓reduceIte, show min (k + 1) (Computability.decodeNat p) =
        min k (Computability.decodeNat p) by omega]

private def initA (y : Word) : Word := delimit (afterFrame y) ++ (delimit (firstFrame y) ++ [])

private def unaryA (y : Word) : Word :=
  afterFrame (afterFrame (stA^[(bitEncode (initA y)).length + 1] (initA y)))

private theorem polyUnaryA : IsPolyTime unaryA := by
  have hi : IsPolyTime initA :=
    polyPack polyAfterFrame (polyPack polyFirstFrame (polyConst []))
  have hs := polyStA.iterate 3 (fun b => by
    rw [length_bitEncode_bits, length_bitEncode_bits, stA]
    split <;> simp
    omega)
  exact (hi.comp hs).comp (polyAfterFrame.comp polyAfterFrame)

private theorem unaryA_eq (p r : Word) (h : Computability.decodeNat r < p.length) :
    unaryA (delimit p ++ r) = replicate (Computability.decodeNat r) false := by
  unfold unaryA initA
  simp only [firstFrame_delimit, afterFrame_delimit]
  rw [stA_iterate]
  simp only [afterFrame_delimit]
  congr 1
  rw [length_bitEncode_bits]
  simp only [List.length_append, length_delimit, List.length_nil]
  omega

/-! ### Padding every string

The state `δ(D) δ(S) out` holds the encoded strings already done, those still to do, and the
output. One step pads the first string of `S` to the total length of `D` and `S`. -/

private def stB (D S out : Word) : Word := delimit D ++ (delimit S ++ out)

private def emit (D S : Word) : Word := pick true S ++ (twos D ++ pick false S)

private def stepB (s : Word) : Word :=
  if (firstFrame (afterFrame s)).isEmpty then s else
    stB (firstFrame s ++ delimit (firstFrame (firstFrame (afterFrame s))))
      (afterFrame (firstFrame (afterFrame s)))
      (afterFrame (afterFrame s) ++ delimit (emit (firstFrame s) (firstFrame (afterFrame s))))

private theorem polyStepB : IsPolyTime stepB := by
  have hD := polyFirstFrame
  have hS := polyAfterFrame.comp polyFirstFrame
  have hO := polyAfterFrame.comp polyAfterFrame
  have hE : IsPolyTime fun s => emit (firstFrame s) (firstFrame (afterFrame s)) :=
    polyAppend (hS.comp (polyPick true))
      (polyAppend (hD.comp polyTwos) (hS.comp (polyPick false)))
  exact polyIte (hS.comp polyIsEmpty) polySelf
    (polyPack (polyAppend hD ((hS.comp polyFirstFrame).comp polyDelimit))
      (polyPack (hS.comp polyAfterFrame) (polyAppend hO (hE.comp polyDelimit))))

private theorem bitEncode_append {α : Type} [BitstringEncoding α] (a b : List α) :
    bitEncode (a ++ b) = bitEncode a ++ bitEncode b := by
  simp [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap]

private def stateB (R : List (List Bool)) (k : ℕ) : Word :=
  stB (bitEncode (R.take k)) (bitEncode (R.drop k))
    (bitEncode ((R.take k).map (pad (bitEncode R).length)))

private theorem length_bitEncode_strings (R : List (List Bool)) :
    (bitEncode R).length = (R.map fun u => 6 * u.length + 1).sum := by
  rw [bitEncode_strings]
  induction R with
  | nil => rfl
  | cons u R ih =>
    simp only [List.flatMap_cons, List.length_append, length_delimit, length_bitEncode_bits,
      List.map_cons, List.sum_cons] at ih ⊢
    omega

private theorem le_length_bitEncode (R : List (List Bool)) :
    R.length ≤ (bitEncode R).length ∧ ∀ u ∈ R, u.length ≤ (bitEncode R).length := by
  rw [length_bitEncode_strings]
  induction R with
  | nil => simp
  | cons u R ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons, List.mem_cons,
      forall_eq_or_imp]
    exact ⟨by omega, by omega, fun v hv => by have := ih.2 v hv; omega⟩

private theorem stepB_stateB (R : List (List Bool)) (k : ℕ) :
    stepB (stateB R k) = stateB R (k + 1) := by
  by_cases hk : k < R.length
  · have hd := List.drop_eq_getElem_cons hk
    have ht := List.take_succ_eq_append_getElem hk
    have hN : (bitEncode R).length = (bitEncode (R.take k)).length +
        (2 * (3 * R[k].length) + 1) + (bitEncode (R.drop (k + 1))).length := by
      conv_lhs => rw [← List.take_append_drop k R, hd]
      rw [bitEncode_append]
      change (bitEncode (R.take k) ++ (delimit (bitEncode R[k]) ++
        bitEncode (R.drop (k + 1)))).length = _
      simp [length_bitEncode_bits]
      omega
    have hc : bitEncode (R[k] :: R.drop (k + 1)) =
        delimit (bitEncode R[k]) ++ bitEncode (R.drop (k + 1)) := rfl
    have hne (x y : Word) : (delimit x ++ y).isEmpty = false := by cases x <;> rfl
    have hA : bitEncode [R[k]] = delimit (bitEncode R[k]) := by simp [bitEncode_strings]
    have hC : bitEncode ([R[k]].map (pad (bitEncode R).length)) =
        delimit (bitEncode (pad (bitEncode R).length R[k])) := by simp [bitEncode_lists]
    have hE : emit (bitEncode (R.take k)) (delimit (bitEncode R[k]) ++
        bitEncode (R.drop (k + 1))) = bitEncode (pad (bitEncode R).length R[k]) := by
      rw [emit, pick_frame, pick_frame, twos_eq, bitEncode_pad]
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [← twosN_add]
      congr 2
      omega
    unfold stepB stateB stB
    rw [hd, hc]
    simp only [firstFrame_delimit, afterFrame_delimit, hne, Bool.false_eq_true, ↓reduceIte]
    rw [hE, ht, bitEncode_append, List.map_append, bitEncode_append, hA, hC]
  · have hd : R.drop k = [] := List.drop_eq_nil_of_le (by omega)
    have hd' : R.drop (k + 1) = [] := List.drop_eq_nil_of_le (by omega)
    have ht : R.take (k + 1) = R.take k := by
      rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
    unfold stepB stateB stB
    rw [hd, hd', ht]
    simp [show bitEncode ([] : List (List Bool)) = [] from rfl]

private theorem length_stateB (R : List (List Bool)) (k : ℕ) :
    (stateB R k).length ≤ 2 * (bitEncode R).length + 2 +
      (bitEncode R).length * (10 * (bitEncode R).length + 1) := by
  set N := (bitEncode R).length
  have hlen : (bitEncode (R.take k)).length + (bitEncode (R.drop k)).length = N := by
    rw [← List.length_append, ← bitEncode_append, List.take_append_drop]
  have hout : (bitEncode ((R.take k).map (pad N))).length ≤ (R.take k).length * (10 * N + 1) := by
    have hu : ∀ u ∈ R.take k, u.length ≤ N :=
      fun u hu => (le_length_bitEncode R).2 u (List.mem_of_mem_take hu)
    generalize R.take k = l at hu
    induction l with
    | nil => simp [show bitEncode ([] : List (List ℕ)) = [] from rfl]
    | cons u l ih =>
      rw [List.map_cons]
      change (delimit (bitEncode (pad N u)) ++ bitEncode (l.map (pad N))).length ≤ _
      have h₁ := length_bitEncode_pad (hu u List.mem_cons_self)
      have h₂ := ih (fun v hv => hu v (List.mem_cons_of_mem _ hv))
      simp only [List.length_append, length_delimit, List.length_cons]
      nlinarith
  have hk : (R.take k).length ≤ N := by
    have := (le_length_bitEncode R).1
    simp only [List.length_take]
    omega
  unfold stateB stB
  simp only [List.length_append, length_delimit]
  nlinarith

private noncomputable def bufP : Polynomial ℕ :=
  Polynomial.C 32 * Polynomial.X ^ 2 + Polynomial.C 32

private noncomputable def initB (y : Word) : Word :=
  delimit (delimit [] ++ (delimit (firstFrame y) ++ [])) ++
    replicate (bufP.eval y.length) false

-- Prefix the next state to the old buffer, retaining exactly its original length.
private def advance (w : Word) : Word :=
  (delimit (stepB (firstFrame w)) ++ w).take w.length

private theorem polyAdvance : IsPolyTime advance := by
  have truncate (bits : Word) (n : ℕ) :
      List.zipWith xor bits (replicate n false) = bits.take n := by
    induction bits generalizing n with
    | nil => simp
    | cons b bs ih => cases n <;> simp_all [List.replicate_succ]
  have hp := (polyPair (polyPack (polyFirstFrame.comp polyStepB) polySelf) polyFill).comp
    Cslib.Complexity.PolynomialEncoding.ZipXor.isPolyTime_zipWith_xor
  change IsPolyTime (fun w : Word =>
    List.zipWith xor (delimit (stepB (firstFrame w)) ++ w) (replicate w.length false)) at hp
  unfold advance
  simpa only [truncate] using hp

private noncomputable def loopB (y : Word) : Word :=
  let w := initB y
  afterFrame (afterFrame (firstFrame (advance^[(bitEncode w).length + 1] w)))

private theorem polyLoopB : IsPolyTime loopB := by
  have hi : IsPolyTime initB :=
    polyPack (polyPack (polyConst []) (polyPack polyFirstFrame (polyConst []))) (polySize bufP)
  have hi' := polyAdvance.iterate 0 (fun w => by simp [length_bitEncode_bits, advance])
  exact (hi.comp hi').comp (polyFirstFrame.comp (polyAfterFrame.comp polyAfterFrame))

private theorem read_iterate {w : Word} (R : List (List Bool))
    (h₀ : firstFrame w = stateB R 0)
    (hcap : ∀ k, 2 * (stateB R k).length + 1 ≤ w.length) (n : ℕ) :
    firstFrame (advance^[n] w) = stateB R n := by
  suffices ∀ k, (advance^[k] w).length = w.length ∧ firstFrame (advance^[k] w) = stateB R k from
    (this n).2
  intro k
  induction k with
  | zero => exact ⟨rfl, h₀⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply', advance, ih.2, stepB_stateB]
    constructor
    · simp [ih.1]
    · rw [List.take_append, List.take_of_length_le (by simpa [ih.1] using hcap (k + 1)),
        firstFrame_delimit]

private theorem loopB_eq (R : List (List Bool)) (r : Word) :
    loopB (delimit (bitEncode R) ++ r) = bitEncode (R.map (pad (bitEncode R).length)) := by
  set N := (bitEncode R).length
  have h0 : stateB R 0 = delimit [] ++ (delimit (bitEncode R) ++ []) := rfl
  have hy : N ≤ (delimit (bitEncode R) ++ r).length := by simp; omega
  dsimp only [loopB]
  rw [read_iterate R]
  · unfold stateB stB
    simp only [afterFrame_delimit]
    rw [List.take_of_length_le]
    have := (le_length_bitEncode R).1
    rw [length_bitEncode_bits, initB]
    simp only [List.length_append, length_delimit, List.length_nil, firstFrame_delimit]
    omega
  · rw [initB, firstFrame_delimit, firstFrame_delimit, h0]
  · intro k
    have := length_stateB R k
    have h2 : (2 * (bitEncode R).length + 1) ^ 2 ≤ (2 * (bitEncode R).length + 1 + r.length) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    rw [initB]
    simp only [List.length_append, length_delimit, List.length_replicate, bufP,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, firstFrame_delimit, List.length_nil]
    nlinarith

/-! ### The reduction on raw bit strings -/

private def yesInst : CenterStringEditDistanceInstance := (1, [[]], 0)

private def zc (y : Word) : Word :=
  (unaryA y).flatMap (fun _ => code 0 ++ code 1) ++ twos (firstFrame y)

private noncomputable def mainOut (y : Word) : Word :=
  delimit (bitEncode (3 : ℕ)) ++
    (delimit (loopB y ++ (delimit (twos (firstFrame y)) ++ delimit (zc y))) ++ afterFrame y)

private noncomputable def reduce (y : Word) : Word :=
  if (bitDecode (α := ShortestCommonSupersequenceInstance) y).isSome then
    (if frameLt (afterFrame y) (fill (firstFrame y)) then mainOut y else bitEncode yesInst)
  else []

private theorem polyReduce : IsPolyTime reduce := by
  have hv : IsPolyTime fun y => (bitDecode (α := ShortestCommonSupersequenceInstance) y).isSome :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_bool))
      polyDecodable_nat _ polySelf
  have hz : IsPolyTime zc :=
    polyAppend (polyUnaryA.comp (polyCopies _)) (polyFirstFrame.comp polyTwos)
  have hm : IsPolyTime mainOut :=
    polyPack (polyConst _) (polyPack (polyAppend polyLoopB
      (polyAppend ((polyFirstFrame.comp polyTwos).comp polyDelimit) (hz.comp polyDelimit)))
      polyAfterFrame)
  exact polyIte hv (polyIte (polyFrameLt polyAfterFrame (polyFirstFrame.comp polyFill)) hm
    (polyConst _)) (polyConst _)

/-! ### Correctness of the reduction -/

private theorem decode_pack {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {p r : Word} {a : α} {b : β} (ha : bitDecode p = some a) (hb : bitDecode r = some b) :
    bitDecode (α := α × β) (delimit p ++ r) = some (a, b) := by
  change (match undelimit (delimit p ++ r) with
    | none => none
    | some (p, r) => match bitDecode (α := α) p, bitDecode (α := β) r with
      | some a, some b => some (a, b)
      | _, _ => none) = _
  simp [ha, hb]

private theorem canon_list {α : Type} [BitstringEncoding α]
    (hc : ∀ (l : Word) (a : α), bitDecode l = some a → l = bitEncode a) {l : Word}
    {as : List α} (h : bitDecode l = some as) : l = bitEncode as := by
  change (undelimitBlocks l).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  have hl := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  rw [hl, Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap]
  clear hl hm hb h
  induction hf with
  | nil => rfl
  | cons hba _ ih => simp [hc _ _ hba, ih]

private theorem canon_strings {l : Word} {R : List (List Bool)} (h : bitDecode l = some R) :
    l = bitEncode R :=
  canon_list (fun _ _ hu => canon_list (fun _ _ hb => bool_eq_of_decode hb) hu) h

private theorem dec_nil : centerStringEditDistanceDec [] = false := rfl

private theorem dec_yes : centerStringEditDistanceDec (bitEncode yesInst) = true := by
  unfold centerStringEditDistanceDec
  rw [bitDecode_bitEncode]
  simp only [decide_eq_true_eq]
  refine ⟨⟨by norm_num [yesInst], by simp [yesInst], by simp [yesInst]⟩, [], by simp, ?_⟩
  simp [yesInst, editDistance_nil_left]

open Classical in
private theorem reduce_correct (y : Word) :
    shortestCommonSupersequenceDec y = centerStringEditDistanceDec (reduce y) := by
  cases hy : bitDecode (α := ShortestCommonSupersequenceInstance) y with
  | none => simp [shortestCommonSupersequenceDec, reduce, hy, dec_nil]
  | some i =>
    obtain ⟨R, L⟩ := i
    obtain ⟨p, r, rfl, hp, hr⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hy
    have hpR := canon_strings hp
    have hL : L = Computability.decodeNat r := (Option.some.inj hr).symm
    subst hpR hL
    have hscs : shortestCommonSupersequenceDec (delimit (bitEncode R) ++ r) =
        decide (ShortestCommonSupersequenceFeasible (R, Computability.decodeNat r)) := by
      simp [shortestCommonSupersequenceDec, hy]
    rw [hscs, reduce, hy]
    simp only [Option.isSome_some, ↓reduceIte, firstFrame_delimit, afterFrame_delimit, fill,
      frameLt_replicate]
    set N := (bitEncode R).length
    set L := Computability.decodeNat r
    by_cases hLN : L < N
    · simp only [decide_eq_true hLN, ↓reduceIte]
      have hS : loopB (delimit (bitEncode R) ++ r) ++ (delimit (twos (bitEncode R)) ++
          delimit (zc (delimit (bitEncode R) ++ r))) = bitEncode (strings N L R) := by
        rw [strings, bitEncode_append, loopB_eq]
        congr 1
        change _ = delimit (bitEncode (replicate N 2)) ++
          (delimit (bitEncode (alt L ++ replicate N 2)) ++ [])
        rw [List.append_nil, zc, unaryA_eq _ _ hLN, firstFrame_delimit, bitEncode_word_append,
          bitEncode_alt, bitEncode_replicate_two, twos_eq]
      have hdec : bitDecode (α := CenterStringEditDistanceInstance)
          (mainOut (delimit (bitEncode R) ++ r)) = some (3, strings N L R, L) := by
        rw [mainOut, afterFrame_delimit, firstFrame_delimit, hS]
        exact decode_pack (bitDecode_bitEncode _) (decode_pack (bitDecode_bitEncode _) rfl)
      unfold centerStringEditDistanceDec
      rw [hdec]
      exact decide_eq_decide.mpr (feasible_iff R N L (le_length_bitEncode R).2)
    · simp only [decide_eq_false hLN, Bool.false_eq_true, ↓reduceIte]
      rw [dec_yes, decide_eq_true_iff]
      refine ⟨R.flatten, ?_, fun u hu => List.sublist_flatten_of_mem hu⟩
      have key (R' : List (List Bool)) : R'.flatten.length ≤ (bitEncode R').length := by
        rw [List.length_flatten, length_bitEncode_strings]
        induction R' with
        | nil => simp
        | cons u R' ih => simp only [List.map_cons, List.sum_cons] at ih ⊢; omega
      have : R.flatten.length ≤ N := key R
      change R.flatten.length ≤ L
      omega

/-- **SAT reduces to CENTER STRING under the edit distance.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Nicolas and Rivals (2003, 2005). -/
public theorem satDec_polyManyOneRed_centerStringEditDistance :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec centerStringEditDistanceDec := by
  obtain ⟨f, hf, hcorr⟩ := satDec_polyManyOneRed_shortestCommonSupersequence
  exact ⟨reduce ∘ f, hf.comp polyReduce, fun x => (hcorr x).trans (reduce_correct (f x))⟩

end MetaMathlibExt.Complexity.NPComplete.CenterStringEditDistance
