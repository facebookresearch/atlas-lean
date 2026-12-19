/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Computability.Complexity
public import MathlibExt.Computability.BinaryNatEncoding
public import CSLibExt.Logics.Propositional.CNF.Semantics
import Mathlib.Algebra.Order.BigOperators.Group.List
import Cslib.Foundations.Relation.RelatesInSteps
import CSLibExt.Algorithms.SAT.TwoSAT.Basic
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.Parameterized.PermutationConsensusBlockMedian.Internal.Frames
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# 2-SAT is in P

Use the implication-graph criterion of `Cslib.Algorithms.SAT.TwoSAT.cnfSat_iff_of_isTwoCNF`.
For a fixed starting literal, keep two bits per clause, one per implication. In each round
mark the implications whose sources were reachable in the preceding round. A literal is
reachable if it is the starting literal or the target of a marked implication. This uses only
literal occurrences, never a table of size equal to the binary variable bound.

Both the rounds and the scan that rewrites the marks in a single round use bounded iteration.
The scan uses the polynomial-time frame operations of `PolynomialEncoding.FrameLoop`. Literal
comparisons use decoded variable numbers, so noncanonical encodings need no special case.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.TwoSATInP

open MetaMathlibExt.ComplexityTheory

open Classical in
/-- **2-SAT as a decision problem.** The 2-SAT decision problem accepts a bitstring $x$ exactly
when $x$ decodes, under the canonical bitstring encoding, to a pair $(n, \varphi)$ of a natural
number $n$ and a CNF formula $\varphi$ such that every clause of $\varphi$ has at most two
literals, every variable occurring in $\varphi$ is less than $n$, and there is a list
$(a_0, \dots, a_{n-1})$ of booleans such that $\varphi$ is satisfied by the assignment that
sends each variable $v < n$ to $a_v$ and every other variable to false. -/
noncomputable def twoSatDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := ℕ × Cslib.Logic.LegacyPL.CNF) x with
  | some i => decide (
      (∀ clause ∈ i.2, clause.length ≤ 2 ∧ ∀ l ∈ clause, l.1 < i.1) ∧
      ∃ assign : List Bool, assign.length = i.1 ∧
        Cslib.Logic.LegacyPL.CNF.Satisfies (fun v => assign.getD v false) i.2)
  | none => false

open BitstringEncoding Computability Relation
open Cslib.Logic.LegacyPL Cslib.Algorithms.SAT.TwoSAT
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.PermutationConsensus.BlockMedianInternal.Machine.FixedFrames
open PHCollapse (Bits polyConst)
open IsPolyTime (combine)

/-! ### Rewriting the clause frames -/

-- A scan with read-only context. The two extra bits allowed per payload suffice both for
-- initializing the marks and for overwriting them. Reject an unfinished frame by returning [].
private def rewriteRows (f : Bits → Bits → Bits) (c xs : Bits) : Bits :=
  ((((undelimitBlocks xs).getD []).map (f c)).map delimit).flatten

private theorem polyRewriteRows (f : Bits → Bits → Bits)
    (hf : ∀ {c p : Bits → Bits}, IsPolyTime c → IsPolyTime p → IsPolyTime fun s => f (c s) (p s))
    (hsize : ∀ c p, (f c p).length ≤ p.length + 2)
    {c xs : Bits → Bits} (hc : IsPolyTime c) (hx : IsPolyTime xs) :
    IsPolyTime fun s => rewriteRows f (c s) (xs s) := by
  -- Put the unread rows in a frame, but leave the growing output as a raw suffix.
  let step (s : Bits) :=
    let rest := firstFrame (afterFrame s)
    let out := afterFrame (afterFrame s)
    delimit (firstFrame s) ++ (delimit (afterFrame rest) ++
      (out ++ if rest.isEmpty then [] else delimit (f (firstFrame s) (firstFrame rest))))
  have hs : IsPolyTime step := by
    have hr := polyAfterFrame.comp polyFirstFrame
    exact polyPack polyFirstFrame (polyPack (hr.comp polyAfterFrame)
      (polyAppend (polyAfterFrame.comp polyAfterFrame) (polyIte (hr.comp polyIsEmpty)
        (polyConst []) ((hf polyFirstFrame (hr.comp polyFirstFrame)).comp polyDelimit))))
  -- At most two terminators to restore plus a new output frame with two extra marks:
  -- at most seven new bits, each taking three bits in the canonical encoding of a bit list.
  have hit := hs.iterate 21 fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_frames s
    have := length_frames (afterFrame s)
    have := length_frames (firstFrame (afterFrame s))
    have := hsize (firstFrame s) (firstFrame (firstFrame (afterFrame s)))
    simp only [step, List.length_append, length_delimit]
    split <;> simp only [List.length_nil, length_delimit] <;> omega
  have run (z : Bits) (k : ℕ) (ps : List Bits) (acc : Bits) (hk : ps.length ≤ k) :
      step^[k] (delimit z ++ (delimit (ps.map delimit).flatten ++ acc)) =
        delimit z ++ (delimit [] ++ (acc ++ ((ps.map (f z)).map delimit).flatten)) := by
    induction k generalizing ps acc with
    | zero => simp [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hk)]
    | succ k ih =>
      rw [Function.iterate_succ_apply]
      cases ps with
      | nil =>
        simpa only [step, List.map_nil, List.flatten_nil, firstFrame_delimit,
          afterFrame_delimit, afterFrame_nil, List.isEmpty_nil, ↓reduceIte, List.append_nil]
          using ih [] acc (Nat.zero_le _)
      | cons p ps =>
        have he : (delimit p ++ (ps.map delimit).flatten).isEmpty = false := by
          cases p <;> rfl
        simp only [List.map_cons, List.flatten_cons, step, firstFrame_delimit,
          afterFrame_delimit, he, Bool.false_eq_true, ↓reduceIte]
        simpa only [List.append_assoc] using ih ps (acc ++ delimit (f z p)) (by simpa using hk)
  have hinit := polyPack hc (hx.comp polyDelimit)
  have hout := ((hinit.comp hit).comp polyAfterFrame).comp polyAfterFrame
  convert polyIte (hx.comp polyUndelimitBlocksIsSome) hout (polyConst []) using 2 with s
  simp only [Function.comp_apply, rewriteRows]
  cases h : undelimitBlocks (xs s) with
  | none => rfl
  | some ps =>
    rw [blocks_decode_sound h]
    have hn := length_le_length_flatten_delimit ps
    have hr := run (c s) (bitEncode (delimit (c s) ++ delimit (ps.map delimit).flatten)).length.succ
      ps [] (by rw [length_bitEncode_bits]; simp only [List.length_append, length_delimit]; omega)
    rw [List.append_nil] at hr
    simp only [Option.getD_some, Option.isSome_some, ↓reduceIte, hr, afterFrame_delimit,
      List.nil_append]

/-! ### The two implications contributed by a clause -/

private def value (x : Bits) : ℕ × Bool := (decodeNat (firstFrame x), (afterFrame x).headD false)

private theorem value_of_decode {x : Bits} {l : ℕ × Bool} (h : bitDecode x = some l) :
    value x = l := by
  obtain ⟨n, b⟩ := l
  obtain ⟨hn, hb⟩ := decode_pair_fields h
  exact Prod.ext (Option.some.inj hn) (by simp [value, bool_eq_of_decode hb])

private def opposite (x : Bits) : Bits := delimit (firstFrame x) ++ [!(afterFrame x).headD false]

private theorem value_opposite (x : Bits) : value (opposite x) = neg (value x) := by
  simp [value, opposite, neg]

-- Use the first literal twice in a unit clause.
private def other (p : Bits) : Bits :=
  if frameLt [true] p then frameAt [true] p else frameAt [] p

private theorem clause_edges {p : Bits} {C : CNFClause} (hd : bitDecode p = some C)
    (hw : 0 < C.length ∧ C.length ≤ 2) (u v : ℕ × Bool) :
    (neg u ∈ C ∧ v ∈ C ∧ (neg u ≠ v ∨ ∀ t ∈ C, t = v)) ↔
      (u = neg (value (other p)) ∧ v = value (frameAt [] p)) ∨
      (u = neg (value (frameAt [] p)) ∧ v = value (other p)) := by
  have h₀ : decodeNat [] = 0 := rfl
  have h₁ : decodeNat [true] = 1 := rfl
  have ha := value_of_decode (frameAt_decode hd (j := []) (by rw [h₀]; exact hw.1))
  rw [other, frameLt_decode hd, h₁, ha]
  have hn (w : ℕ × Bool) : neg u = w ↔ u = neg w := Function.Involutive.eq_iff neg_neg
  match C with
  | [] => simp at hw
  | [a] => simp [hn]; grind
  | [a, b] =>
    have hb := value_of_decode (frameAt_decode hd (j := [true]) (by simp [h₁]))
    simp [hb, hn]
    grind
  | _ :: _ :: _ :: _ => simp at hw

private theorem edges {ps : List Bits} {φ : CNF}
    (hd : List.Forall₂ (fun p C => bitDecode p = some C) ps φ)
    (hw : ∀ C ∈ φ, 0 < C.length ∧ C.length ≤ 2) (u v : ℕ × Bool) :
    ImpEdge φ u v ↔ ∃ p ∈ ps,
      (u = neg (value (other p)) ∧ v = value (frameAt [] p)) ∨
      (u = neg (value (frameAt [] p)) ∧ v = value (other p)) := by
  unfold ImpEdge
  induction hd with
  | nil => simp
  | cons h _ ih =>
    rw [List.exists_mem_cons_iff, List.exists_mem_cons_iff, clause_edges h (hw _ (by simp)),
      ih (fun C hC => hw C (List.mem_cons_of_mem _ hC))]

/-! ### Parallel relaxation of all implications -/

-- Each row is two marks followed by a clause. The seed is reachable even when no row is marked.
private def marked (y row : Bits) : Bool :=
  (row.headD false && decide (value (frameAt [] row.tail.tail) = value y)) ||
    (row.tail.headD false && decide (value (other row.tail.tail) = value y))

private def seen (s y : Bits) : Bool :=
  decide (value (firstFrame s) = value y) || anyF marked y (afterFrame s)

private def updateRow (s row : Bits) : Bits :=
  if row.tail.isEmpty then [] else
    let p := row.tail.tail
    seen s (opposite (other p)) :: seen s (opposite (frameAt [] p)) :: p

private def advance (s : Bits) : Bits :=
  delimit (firstFrame s) ++ rewriteRows updateRow s (afterFrame s)

private def table (a : Bits) (ps : List Bits) (flags : Bits → Bool × Bool) : Bits :=
  delimit a ++ ((ps.map fun p => (flags p).1 :: (flags p).2 :: p).map delimit).flatten

private theorem seen_table (a y : Bits) (ps : List Bits) (flags : Bits → Bool × Bool) :
    seen (table a ps flags) y = true ↔ value a = value y ∨ ∃ p ∈ ps,
      ((flags p).1 = true ∧ value (frameAt [] p) = value y) ∨
      ((flags p).2 = true ∧ value (other p) = value y) := by
  simp only [seen, table, firstFrame_delimit, afterFrame_delimit, anyF,
    undelimitBlocks_flatten_delimit, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
    List.mem_map, marked, Bool.and_eq_true]
  simp

private theorem advance_table (a : Bits) (ps : List Bits) (flags : Bits → Bool × Bool) :
    advance (table a ps flags) = table a ps (fun p =>
      (seen (table a ps flags) (opposite (other p)),
        seen (table a ps flags) (opposite (frameAt [] p)))) := by
  simp only [advance, table, rewriteRows, firstFrame_delimit, afterFrame_delimit,
    undelimitBlocks_flatten_delimit, Option.getD_some]
  simp [Function.comp_def, updateRow]

-- After k rounds the marks describe exactly the paths of length at most k.
private theorem rounds {ps : List Bits} {φ : CNF}
    (hd : List.Forall₂ (fun p C => bitDecode p = some C) ps φ)
    (hw : ∀ C ∈ φ, 0 < C.length ∧ C.length ≤ 2) (a : Bits) (k : ℕ) :
    ∃ flags, advance^[k] (table a ps (fun _ => (false, false))) = table a ps flags ∧
      ∀ y, seen (table a ps flags) y = true ↔
        RelatesWithinSteps (ImpEdge φ) (value a) (value y) k := by
  induction k with
  | zero =>
    refine ⟨fun _ => (false, false), rfl, fun y => ?_⟩
    simp [seen_table, RelatesWithinSteps.zero_iff]
  | succ k ih =>
    obtain ⟨flags, he, hs⟩ := ih
    rw [Function.iterate_succ_apply', he, advance_table]
    refine ⟨_, rfl, fun y => ?_⟩
    simp only [seen_table, hs, value_opposite]
    constructor
    · rintro (h | ⟨p, hp, (⟨h, hy⟩ | ⟨h, hy⟩)⟩)
      · exact ⟨0, Nat.zero_le _, RelatesInSteps.zero_iff.mpr h⟩
      · exact h.trans (.single ((edges hd hw _ _).mpr ⟨p, hp, Or.inl ⟨rfl, hy.symm⟩⟩))
      · exact h.trans (.single ((edges hd hw _ _).mpr ⟨p, hp, Or.inr ⟨rfl, hy.symm⟩⟩))
    · rintro ⟨m, hm, path⟩
      cases m with
      | zero => exact Or.inl path.zero
      | succ m =>
        obtain ⟨u, hu, huv⟩ := path.succ
        obtain ⟨p, hp, h⟩ := (edges hd hw _ _).mp huv
        refine Or.inr ⟨p, hp, ?_⟩
        rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
        · exact Or.inl ⟨⟨m, Nat.le_of_succ_le_succ hm, hu⟩, h.symm⟩
        · exact Or.inr ⟨⟨m, Nat.le_of_succ_le_succ hm, hu⟩, h.symm⟩

-- A path only visits its starting point and literals actually written in the formula.
private theorem short_path {φ : CNF} {a b : ℕ × Bool} (h : ImpReach φ a b) :
    RelatesWithinSteps (ImpEdge φ) a b φ.flatten.length := by
  let nodes := (a :: φ.flatten).toFinset
  have sub : {x | ReflTransGen (ImpEdge φ) a x} ⊆ (nodes : Set (ℕ × Bool)) := by
    intro x hx
    simp only [nodes, Finset.mem_coe, List.mem_toFinset, List.mem_cons]
    rcases ReflTransGen.cases_tail hx with e | ⟨_, _, C, hC, _, hx, _⟩
    · exact Or.inl e
    · exact Or.inr (List.mem_flatten.mpr ⟨C, hC, hx⟩)
  obtain ⟨k, path, hk⟩ := ReflTransGen.relatesInSteps_lt_encard h
  have hlt := hk.trans_le (Set.encard_le_encard sub)
  rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_lt] at hlt
  exact ⟨k, Nat.le_of_lt_succ (hlt.trans_le (List.toFinset_card_le _)), path⟩

private def start (xs a : Bits) : Bits :=
  delimit a ++ rewriteRows (fun _ p => false :: false :: p) [] xs

private def crosses (xs a : Bits) : Bool :=
  let s := start xs a
  seen (advance^[(bitEncode s).length + 1] s) (opposite a)

private theorem crosses_iff {xs : Bits} {φ : CNF} (hd : bitDecode xs = some φ)
    (hw : ∀ C ∈ φ, 0 < C.length ∧ C.length ≤ 2) (a : Bits) :
    crosses xs a = true ↔ ImpReach φ (value a) (neg (value a)) := by
  obtain ⟨ps, hps, hmap⟩ := frames_of_bitDecode hd
  obtain ⟨hlen, rfl⟩ := decode_iff.mp hps
  have ht : start (ps.map delimit).flatten a = table a ps (fun _ => (false, false)) := by
    simp only [start, rewriteRows, undelimitBlocks_flatten_delimit, Option.getD_some, table]
  have hbound : φ.flatten.length ≤
      (bitEncode (table a ps (fun _ => (false, false)))).length + 1 := by
    have hsize := length_le_length_flatten_delimit (ps.map fun p => false :: false :: p)
    rw [List.length_map] at hsize
    have h₂ : φ.flatten.length ≤ φ.length * 2 := by
      rw [List.length_flatten]
      simpa using List.sum_le_length_nsmul (φ.map List.length) 2 (by
        simpa using (show ∀ C ∈ φ, C.length ≤ 2 from fun C hC => (hw C hC).2))
    have h₃ : φ.length ≤ (table a ps (fun _ => (false, false))).length := by
      rw [table, List.length_append, ← hlen]
      exact hsize.trans (Nat.le_add_left _ _)
    rw [length_bitEncode_bits]
    omega
  unfold crosses
  simp only [ht]
  obtain ⟨flags, eq, hs⟩ := rounds (List.mapM_eq_some_iff_forall₂.mp hmap) hw a
    ((bitEncode (table a ps (fun _ => (false, false)))).length + 1)
  rw [eq, hs, value_opposite]
  exact ⟨fun ⟨_, _, h⟩ => h.reflTransGen, fun h => RelatesWithinSteps.mono hbound (short_path h)⟩

/-! ### Cost of the reachability test -/

private theorem polyOther {p : Bits → Bits} (hp : IsPolyTime p) :
    IsPolyTime fun s => other (p s) :=
  polyIte (polyFrameLt (polyConst [true]) hp) (polyFrameAt (polyConst [true]) hp)
    (polyFrameAt (polyConst []) hp)

private theorem polyOpposite {x : Bits → Bits} (hx : IsPolyTime x) :
    IsPolyTime fun s => opposite (x s) :=
  polyPack (hx.comp polyFirstFrame) ((polyNotB (polyHead (hx.comp polyAfterFrame))).comp
    isPolyTime_singleton)

private theorem polySameValue {x y : Bits → Bits} (hx : IsPolyTime x) (hy : IsPolyTime y) :
    IsPolyTime fun s => decide (value (x s) = value (y s)) := by
  have h := combine Bool.and (polyNatEq (hx.comp polyFirstFrame) (hy.comp polyFirstFrame))
    (combine (fun a b => decide (a = b)) (polyHead (hx.comp polyAfterFrame))
      (polyHead (hy.comp polyAfterFrame)))
  simpa [value, Prod.ext_iff, Function.comp_def] using h

private theorem polySeen {s y : Bits → Bits} (hs : IsPolyTime s) (hy : IsPolyTime y) :
    IsPolyTime fun x => seen (s x) (y x) := by
  have hr := polyAfterFrame.comp polyTail
  have hp := hr.comp polyTail
  have hm : IsPolyTime fun x => marked (firstFrame x) (afterFrame x) :=
    combine Bool.or
      (combine Bool.and (polyHead polyAfterFrame)
        (polySameValue (polyFrameAt (polyConst []) hp) polyFirstFrame))
      (combine Bool.and (polyHead hr) (polySameValue (polyOther hp) polyFirstFrame))
  exact combine Bool.or (polySameValue (hs.comp polyFirstFrame) hy)
    (polyAnyF hm hy (hs.comp polyAfterFrame))

private theorem updateRow_le (s row : Bits) : (updateRow s row).length ≤ row.length := by
  match row with
  | [] => exact le_rfl
  | [_] => exact Nat.zero_le _
  | _ :: _ :: _ => exact le_rfl

private theorem polyAdvance : IsPolyTime advance := by
  refine polyPack polyFirstFrame (polyRewriteRows updateRow ?_ ?_ (c := id)
    ⟨Turing.idComputableInPolyTime _⟩ polyAfterFrame)
  · intro c p hc hp
    have ht := hp.comp polyTail
    have hr := ht.comp polyTail
    exact polyIte (ht.comp polyIsEmpty) (polyConst [])
      (polyAppend ((polySeen hc (polyOpposite (polyOther hr))).comp isPolyTime_singleton)
        (polyAppend ((polySeen hc (polyOpposite (polyFrameAt (polyConst []) hr))).comp
          isPolyTime_singleton) hr))
  · exact fun c p => (updateRow_le c p).trans (Nat.le_add_right _ _)

-- Even on arbitrary strings a round cannot enlarge a row. Only re-framing a possibly
-- unterminated seed may cost an extra bit.
private theorem advance_le (s : Bits) : (advance s).length ≤ s.length + 1 := by
  have hr : (rewriteRows updateRow s (afterFrame s)).length ≤ (afterFrame s).length := by
    unfold rewriteRows
    cases h : undelimitBlocks (afterFrame s) with
    | none => simp
    | some ps =>
      rw [blocks_decode_sound h]
      simp only [Option.getD_some]
      clear h
      induction ps with
      | nil => exact le_rfl
      | cons p ps ih =>
        simp only [List.map_cons, List.flatten_cons, List.length_append, length_delimit]
        have := updateRow_le s p
        omega
  rw [advance, List.length_append, length_delimit]
  have := length_frames s
  omega

private theorem polyCrosses {xs a : Bits → Bits} (hx : IsPolyTime xs) (ha : IsPolyTime a) :
    IsPolyTime fun x => crosses (xs x) (a x) := by
  have hs : IsPolyTime fun x => start (xs x) (a x) :=
    polyPack ha (polyRewriteRows (fun _ p => false :: false :: p)
      (fun _ hp => polyAppend (polyConst [false, false]) hp) (fun _ _ => le_rfl)
      (polyConst []) hx)
  have hit := polyAdvance.iterate 3 fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := advance_le s
    omega
  exact polySeen (hs.comp hit) (polyOpposite ha)

/-! ### Decoding, well-formedness and the SCC criterion -/

private def validClause (bound p : Bits) : Bool :=
  frameLt [] p && !frameLt [false, true] p &&
    allF (fun n x => decide (decodeNat (firstFrame x) < decodeNat n)) bound p

private def compatible (xs x : Bits) : Bool := !(crosses xs x && crosses xs (opposite x))

private def check (s : Bits) : Bool :=
  (bitDecode (α := ℕ × CNF) s).isSome &&
    allF validClause (firstFrame s) (afterFrame s) &&
    allF (allF compatible) (afterFrame s) (afterFrame s)

private theorem polyCheck : IsPolyTime check := by
  have hdec := polyDecodable_prod polyDecodable_nat (polyDecodable_list (polyDecodable_list
    (polyDecodable_prod polyDecodable_nat polyDecodable_bool)))
  have hv : IsPolyTime fun s => validClause (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (polyFrameLt (polyConst []) polyAfterFrame)
      (polyNotB (polyFrameLt (polyConst [false, true]) polyAfterFrame)))
      (polyAllF (P := fun n x => decide (decodeNat (firstFrame x) < decodeNat n))
        (polyNatLt (polyAfterFrame.comp polyFirstFrame) polyFirstFrame)
        polyFirstFrame polyAfterFrame)
  have hc : IsPolyTime fun s => compatible (firstFrame s) (afterFrame s) :=
    polyNotB (combine Bool.and (polyCrosses polyFirstFrame polyAfterFrame)
      (polyCrosses polyFirstFrame (polyOpposite polyAfterFrame)))
  exact combine Bool.and (combine Bool.and (hdec id ⟨Turing.idComputableInPolyTime _⟩)
    (polyAllF hv polyFirstFrame polyAfterFrame))
    (polyAllF (P := allF compatible) (polyAllF hc polyFirstFrame polyAfterFrame)
      polyAfterFrame polyAfterFrame)

private theorem valid_iff {bound xs : Bits} {n : ℕ} {φ : CNF} (hn : bitDecode bound = some n)
    (hd : bitDecode xs = some φ) :
    allF validClause bound xs = true ↔
      ∀ C ∈ φ, (0 < C.length ∧ C.length ≤ 2) ∧ ∀ l ∈ C, l.1 < n := by
  have en : decodeNat bound = n := Option.some.inj hn
  rw [allF_decode (Q := fun C => decide (0 < C.length ∧ C.length ≤ 2) &&
      C.all (fun l => decide (l.1 < n))) hd]
  · simp
  intro p C hC
  unfold validClause
  rw [frameLt_decode hC, frameLt_decode hC, allF_decode (Q := fun l => decide (l.1 < n)) hC]
  · rw [Bool.eq_iff_iff]
    simp [show decodeNat [] = 0 from rfl, show decodeNat [false, true] = 2 from rfl]
  intro x l hl
  have e : decodeNat (firstFrame x) = l.1 := congrArg Prod.fst (value_of_decode hl)
  rw [e, en]

private theorem compatible_iff {xs : Bits} {φ : CNF} (hd : bitDecode xs = some φ)
    (hw : ∀ C ∈ φ, 0 < C.length ∧ C.length ≤ 2) :
    allF (allF compatible) xs xs = true ↔ CNFSat φ := by
  classical
  let ok (v : ℕ) := ¬ (ImpReach φ (v, true) (v, false) ∧ ImpReach φ (v, false) (v, true))
  have hc (x : Bits) (l : ℕ × Bool) (hl : bitDecode x = some l) :
      compatible xs x = decide (ok l.1) := by
    rw [Bool.eq_iff_iff, compatible, Bool.not_eq_true', ← Bool.not_eq_true, Bool.and_eq_true,
      crosses_iff hd hw, crosses_iff hd hw, value_opposite, neg_neg, value_of_decode hl,
      decide_eq_true_eq]
    obtain ⟨v, b⟩ := l
    cases b <;> simp [neg, ok, and_comm]
  rw [allF_decode (Q := fun C => C.all fun l => decide (ok l.1)) hd
    (fun _ _ hC => allF_decode hC hc), cnfSat_iff_of_isTwoCNF (fun C hC => (hw C hC).2)]
  simp only [List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    refine ⟨fun he => (Nat.lt_irrefl 0) (hw [] he).1, fun v hv => ?_⟩
    obtain ⟨C, hC, b, hb⟩ := CNF.mem_vars.mp (mem_vars_of_impReach_true_false hv.1)
    exact h C hC (v, b) hb hv
  · exact fun h _ _ l _ => h.2 l.1

private theorem check_eq (s : Bits) : check s = twoSatDec s := by
  unfold check twoSatDec
  cases hd : bitDecode (α := ℕ × CNF) s with
  | none => rfl
  | some i =>
    obtain ⟨n, φ⟩ := i
    obtain ⟨hn, hφ⟩ := decode_pair_fields hd
    rw [Bool.eq_iff_iff]
    simp only [Option.isSome_some, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq,
      valid_iff hn hφ]
    constructor
    · rintro ⟨hw, hc⟩
      obtain ⟨σ, hσ⟩ := cnfSat_iff_exists_satisfies.mp
        ((compatible_iff hφ (fun C hC => (hw C hC).1)).mp hc)
      refine ⟨fun C hC => ⟨(hw C hC).1.2, (hw C hC).2⟩,
        List.ofFn (fun i : Fin n => σ i), by simp, CNF.satisfies_congr ?_ hσ⟩
      intro v hv
      obtain ⟨C, hC, b, hb⟩ := CNF.mem_vars.mp hv
      have hlt : v < n := (hw C hC).2 (v, b) hb
      simp [List.getD_eq_getElem?_getD, hlt]
    · rintro ⟨hw, a, _, ha⟩
      have hpos (C) (hC : C ∈ φ) : 0 < C.length := by
        obtain ⟨l, hl, _⟩ := ha C hC
        exact List.length_pos_of_mem hl
      refine ⟨fun C hC => ⟨⟨hpos C hC, (hw C hC).1⟩, (hw C hC).2⟩, ?_⟩
      exact (compatible_iff hφ (fun C hC => ⟨hpos C hC, (hw C hC).1⟩)).mpr
        (cnfSat_iff_exists_satisfies.mpr ⟨_, ha⟩)

/-- **2-SAT is in P.** The 2-SAT decision problem lies in the complexity class P.

Source: M. Davis, G. Logemann, and D. Loveland, "A machine program for
theorem-proving", Communications of the ACM 5 (1962), 394-397; B. Aspvall, M. F. Plass,
and R. E. Tarjan, "A linear-time algorithm for testing the truth of certain quantified
Boolean formulas", Information Processing Letters 8 (1979), 121-123. -/
public theorem two_sat_in_p :
    twoSatDec ∈ MetaMathlibExt.ComplexityTheory.P := by
  rw [← funext check_eq]
  exact polyCheck

end MetaMathlibExt.Complexity.KeyTheorems.TwoSATInP
