/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Data.List.OfFn
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# B-BALANCED CUT belongs to NP

`MetaMathlibExt.Complexity.NPComplete.BBalancedCut.bBalancedCut_mem_NP` proves
membership in NP using a membership bit for each vertex.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BBalancedCut

/-- An instance: the vertex count `n`, the vertex weights, the edges `(u, v, c(e))`, the balance
`b = p / q` as `(p, q)`, and the bound `K`. -/
abbrev BBalancedCutInstance := ℕ × List ℕ × List (ℕ × ℕ × ℕ) × (ℕ × ℕ) × ℕ

/-- Well-formedness of an instance: one weight per vertex; every edge joins two different
vertices below `n`, with at most one edge per unordered pair; `0 < b ≤ 1/2`; and `0 < K`. -/
def WellFormed (i : BBalancedCutInstance) : Prop :=
  i.2.1.length = i.1 ∧ i.2.2.1.Nodup ∧
    (∀ e ∈ i.2.2.1, e.1 < i.1 ∧ e.2.1 < i.1 ∧ e.1 ≠ e.2.1) ∧
    (∀ e1 ∈ i.2.2.1, ∀ e2 ∈ i.2.2.1,
      (e1.1 = e2.1 ∧ e1.2.1 = e2.2.1 ∨ e1.1 = e2.2.1 ∧ e1.2.1 = e2.1) → e1 = e2) ∧
    0 < i.2.2.2.1.1 ∧ 2 * i.2.2.2.1.1 ≤ i.2.2.2.1.2 ∧ 0 < i.2.2.2.2

/-- The total weight `w(S)` of a set `S` of vertices. -/
def weight (i : BBalancedCutInstance) (S : Finset ℕ) : ℕ :=
  ∑ v ∈ S, i.2.1.getD v 0

/-- The weight of the cut `C`: the total cost of the edges with exactly one endpoint in `C`. -/
def cutCost (i : BBalancedCutInstance) (C : Finset ℕ) : ℕ :=
  ((i.2.2.1.filter fun e => decide (e.1 ∈ C) ≠ decide (e.2.1 ∈ C)).map fun e => e.2.2).sum

/-- There is a cut `C ⊆ V` with `min {w(C), w(V − C)} ≥ b · w(V)` and weight at most `K`. -/
def BBalancedCutFeasible (i : BBalancedCutInstance) : Prop :=
  ∃ C : Finset ℕ, (∀ v ∈ C, v < i.1) ∧
    i.2.2.2.1.1 * weight i (Finset.range i.1) ≤
      i.2.2.2.1.2 * min (weight i C) (weight i (Finset.range i.1 \ C)) ∧
    cutCost i C ≤ i.2.2.2.2

open Classical in
/-- B-BALANCED CUT as a decision problem over bitstrings. -/
noncomputable def bBalancedCutDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := BBalancedCutInstance) x with
  | some i => decide (WellFormed i ∧ BBalancedCutFeasible i)
  | none => false

section Helpers

open BitstringEncoding ComplexityTheory Function
open Computability (decodeNat encodeNat decode_encodeNat)
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.FramedCNF
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

local notation "Bits" => List Bool
local notation "F" => firstFrame
local notation "A" => afterFrame
local notation "D" => delimit
local notation "N" => decodeNat
local notation "E" => encodeNat

private theorem polyId : IsPolyTime (id : Bits → Bits) := ⟨Turing.idComputableInPolyTime _⟩

private theorem polyF {f : Bits → Bits} (h : IsPolyTime f) : IsPolyTime (fun s => F (f s)) :=
  h.comp polyFirstFrame

private theorem polyA {f : Bits → Bits} (h : IsPolyTime f) : IsPolyTime (fun s => A (f s)) :=
  h.comp polyAfterFrame

private theorem polyAnd {f g : Bits → Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => f x && g x) :=
  IsPolyTime.combine Bool.and hf hg

private theorem polyOr {f g : Bits → Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => f x || g x) :=
  IsPolyTime.combine Bool.or hf hg

private theorem polyLe {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun s => decide (N (a s) ≤ N (b s))) := by
  simpa only [← decide_not, Nat.not_lt] using polyNotB (polyNatLt hb ha)

private def runLoop (step : Bits → Bits) (s : Bits) : Bits :=
  step^[(bitEncode s).length + 1] s

private theorem polyLoop {step : Bits → Bits} (h : IsPolyTime step) (k : ℕ)
    (hk : ∀ s, (step s).length ≤ s.length + k) : IsPolyTime (runLoop step) :=
  h.iterate (3 * k) fun s => by
    simp only [length_bitEncode_bits]
    have := hk s
    omega

private def sumBits (s : Bits) : Bits := F (Partition.reduceToSubsetSum s)

private theorem polySum : IsPolyTime sumBits :=
  Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyFirstFrame

private theorem natDecode (s : Bits) : bitDecode (α := ℕ) s = some (N s) := rfl

private def frames (ps : List Bits) : Bits := (ps.map D).flatten

private theorem decodeFrames (ps : List Bits) :
    bitDecode (α := List ℕ) (frames ps) = some (ps.map N) := by
  change (undelimitBlocks (frames ps)).bind (List.mapM bitDecode) = _
  rw [frames, undelimitBlocks_flatten_delimit]
  change ps.mapM (m := Option) (fun p => some (N p)) = _
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [ih]

private theorem sumBits_frames (ps : List Bits) :
    sumBits (frames ps) = E (ps.map N).sum := by
  simp [sumBits, Partition.reduceToSubsetSum, decodeFrames, Cslib.Complexity.Karp.encodeSS]

private def addBits (a b : Bits) : Bits := sumBits (D a ++ D b)

private theorem decode_addBits (a b : Bits) : N (addBits a b) = N a + N b := by
  have h := sumBits_frames [a, b]
  simp only [frames, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
  rw [addBits, h, decode_encodeNat]

private theorem polyAdd {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun s => addBits (a s) (b s)) :=
  (polyPack ha (hb.comp polyDelimit)).comp polySum

private def revStep (s : Bits) : Bits :=
  if (A s).isEmpty then s else D ((A s).headD false :: F s) ++ (A s).tail

private theorem polyRevStep : IsPolyTime revStep :=
  polyIte (polyAfterFrame.comp polyIsEmpty) polyId
    (polyPack (polyAppend ((polyHead polyAfterFrame).comp isPolyTime_singleton) polyFirstFrame)
      (polyAfterFrame.comp polyTail))

private theorem length_revStep (s : Bits) : (revStep s).length ≤ s.length + 2 := by
  have h := length_frames s
  cases hs : A s with
  | nil => simp [revStep, hs]
  | cons b t =>
    simp [revStep, hs, length_delimit] at h ⊢
    omega

private theorem revStep_run (a bs : Bits) (k : ℕ) (hk : bs.length ≤ k) :
    revStep^[k] (D a ++ bs) = D (bs.reverse ++ a) := by
  induction k generalizing a bs with
  | zero =>
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [this]
  | succ k ih =>
    rw [iterate_succ_apply]
    cases bs with
    | nil =>
      simp only [revStep, afterFrame_delimit, List.isEmpty_nil, ite_true]
      simpa using ih a [] (by simp)
    | cons b bs =>
      simp only [revStep, afterFrame_delimit, firstFrame_delimit, List.isEmpty_cons,
        Bool.false_eq_true, ite_false, List.headD_cons, List.tail_cons]
      rw [ih _ _ (by simpa using hk)]
      simp [List.reverse_cons, List.append_assoc]

private theorem polyReverse : IsPolyTime (List.reverse : Bits → Bits) := by
  have h := ((polyPack (polyConst []) polyId).comp
    (polyLoop polyRevStep 2 length_revStep)).comp polyFirstFrame
  have he (s : Bits) : F (runLoop revStep (D [] ++ s)) = s.reverse := by
    unfold runLoop
    rw [revStep_run, List.append_nil]
    · simpa only [List.append_nil] using firstFrame_delimit s.reverse []
    · simp only [length_bitEncode_bits, List.length_append, length_delimit, List.length_nil]
      omega
  exact (funext he) ▸ h

-- Interpret ordinary little-endian bits, with high zero padding allowed.
private def value : Bits → ℕ
  | [] => 0
  | b :: s => b.toNat + 2 * value s

private theorem value_append (s : Bits) (b : Bool) :
    value (s ++ [b]) = value s + b.toNat * 2 ^ s.length := by
  induction s with
  | nil => simp [value]
  | cons c s ih =>
    simp only [List.cons_append, value, ih, List.length_cons, pow_succ]
    ring

private theorem value_lt (s : Bits) : value s < 2 ^ s.length := by
  induction s with
  | nil => decide
  | cons b s ih =>
    cases b <;> simp only [value, Bool.toNat, Bool.cond_false, Bool.cond_true,
      List.length_cons, pow_succ] <;> omega

private theorem value_canonical (s : Bits) (h : s = [] ∨ s.getLast? = some true) :
    value s = N s := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    cases s with
    | nil =>
      cases b
      · simp at h
      · rfl
    | cons c s =>
      have hh : (c :: s).getLast? = some true := by simpa using h
      have hi := ih (Or.inr hh)
      rw [value, hi]
      cases b <;> simp [Computability.decodeNat, Computability.decodeNum,
        Computability.decodePosNum, Bool.toNat] <;> omega

private theorem normalized_value (a : Bits) : value (normalizeNat a) = N a := by
  have h : E (N (normalizeNat a)) = normalizeNat a := by
    rw [normalizeNat_eq_encode_decode a, decode_encodeNat]
  rw [value_canonical _ ((Cslib.Complexity.SatVerifier.encodeNat_decodeNat_eq_iff _).mp h),
    normalizeNat_eq_encode_decode a, decode_encodeNat]

private theorem decode_lt_pow (s : Bits) : N s < 2 ^ (s.length + 1) := by
  rw [← normalized_value s]
  exact (value_lt _).trans_le (Nat.pow_le_pow_right (by decide) (length_normalizeNat_le _))

private def markHigh (a : Bits) : Bits :=
  scan (fun (_ : Unit) (_ : Bool) => ((), [false])) (fun _ => [true]) () a

private theorem polyMarkHigh : IsPolyTime markHigh := polyScan _ _ _

private theorem markHigh_eq (a : Bits) : markHigh a = a.map (fun _ => false) ++ [true] := by
  induction a with
  | nil => rfl
  | cons b a ih =>
    change false :: markHigh a = false :: (a.map (fun _ => false) ++ [true])
    rw [ih]

private theorem decode_markHigh (a : Bits) : N (markHigh a) = 2 ^ a.length := by
  rw [markHigh_eq, ← value_canonical _ (Or.inr (by simp)), value_append, List.length_map]
  have hz (s : Bits) : value (s.map fun _ => false) = 0 := by
    induction s with
    | nil => rfl
    | cons b s ih =>
      rw [List.map_cons, value, ih]
      rfl
  rw [hz]
  simp [Bool.toNat]

private def dropHigh (s : Bits) : Bits := s.reverse.tail

private def trimStart : Bits → Bits
  | [] => []
  | true :: s => true :: s
  | false :: s => trimStart s

private theorem polyTrimStart : IsPolyTime trimStart := by
  let step (q b : Bool) : Bool × Bits := (q || b, if q || b then [b] else [])
  have hall (s : Bits) : scan step (fun _ => []) true s = s := by
    induction s with
    | nil => rfl
    | cons b s ih =>
      change b :: scan step (fun _ => []) true s = b :: s
      rw [ih]
  have he : trimStart = scan step (fun _ => []) false := by
    funext s
    induction s with
    | nil => rfl
    | cons b s ih =>
      cases b
      · exact ih
      · change true :: s = true :: scan step (fun _ => []) true s
        rw [hall]
  rw [he]
  exact polyScan _ _ _

private theorem trimStart_spec (s : Bits) :
    value (trimStart s).reverse = value s.reverse ∧
      (trimStart s = [] ∨ (trimStart s).head? = some true) := by
  induction s with
  | nil => exact ⟨rfl, Or.inl rfl⟩
  | cons b s ih =>
    cases b
    · refine ⟨?_, ih.2⟩
      change value (trimStart s).reverse = value (false :: s).reverse
      rw [List.reverse_cons, value_append]
      simpa only [Bool.toNat, Bool.cond_false, Nat.zero_mul, Nat.add_zero] using ih.1
    · exact ⟨rfl, Or.inr rfl⟩

private def unmark (s : Bits) : Bits := (trimStart (dropHigh s)).reverse

private theorem polyUnmark : IsPolyTime unmark :=
  ((polyReverse.comp polyTail).comp polyTrimStart).comp polyReverse

private theorem decode_unmark (s : Bits) (m : ℕ)
    (hc : s = E (N s)) (hl : 2 ^ m ≤ N s) (hu : N s < 2 ^ (m + 1)) :
    N (unmark s) + 2 ^ m = N s := by
  have hsize : s.length = (N s).size := calc
    s.length = (E (N s)).length := congrArg List.length hc
    _ = (N s).size := BinaryNatEncoding.length_encodeNat _
  have hle : (N s).size ≤ m + 1 := Nat.size_le.mpr hu
  have hnle : ¬ (N s).size ≤ m := fun h => (Nat.not_lt_of_ge hl) (Nat.size_le.mp h)
  have hlen : s.length = m + 1 := by omega
  have hcanon := (Cslib.Complexity.SatVerifier.encodeNat_decodeNat_eq_iff s).mp hc.symm
  have hlast : s.getLast? = some true := hcanon.resolve_left (by
    intro he
    rw [he, List.length_nil] at hlen
    omega)
  have hhead : s.reverse.head? = some true := by simpa using hlast
  have hrev : s.reverse = true :: dropHigh s := by
    cases hs : s.reverse with
    | nil => simp [hs] at hhead
    | cons b bs =>
      have hb : b = true := by simpa [hs] using hhead
      simp [dropHigh, hs, hb]
  have he : s = (dropHigh s).reverse ++ [true] := by
    have h := congrArg List.reverse hrev
    simpa only [List.reverse_reverse, List.reverse_cons] using h
  have hlen' : (dropHigh s).reverse.length = m := by
    have h := congrArg List.length he
    simp only [List.length_append, List.length_cons, List.length_nil] at h
    omega
  obtain ⟨hv, ht⟩ := trimStart_spec (dropHigh s)
  have htrim : unmark s = [] ∨ (unmark s).getLast? = some true := by
    rcases ht with ht | ht
    · exact Or.inl (by simp [unmark, ht])
    · exact Or.inr (by simpa [unmark] using ht)
  rw [← value_canonical _ htrim, ← value_canonical s hcanon]
  change value (trimStart (dropHigh s)).reverse + 2 ^ m = value s
  conv_rhs => rw [he]
  rw [hv, value_append, hlen']
  simp [Bool.toNat]

private theorem addBits_eq (a b : Bits) : addBits a b = E (N a + N b) := by
  simpa [addBits, frames] using sumBits_frames [a, b]

private def mulState (a bs t : Bits) : Bits := D a ++ (D bs ++ t)

private def mulStep (s : Bits) : Bits :=
  let a := F s
  let bs := F (A s)
  let t := A (A s)
  if !bs.isEmpty && decide (N a ≤ N t) then
    mulState a bs.tail (addBits (addBits t t) (if bs.headD false then a else []))
  else s

private theorem polyMulStep : IsPolyTime mulStep := by
  have hb := polyF polyAfterFrame
  have ht := polyA polyAfterFrame
  exact polyIte (polyAnd (polyNotB (hb.comp polyIsEmpty)) (polyLe polyFirstFrame ht))
    (polyPack polyFirstFrame (polyPack (hb.comp polyTail)
      (polyAdd (polyAdd ht ht) (polyIte (polyHead hb) polyFirstFrame (polyConst [])))))
    polyId

private theorem length_mulStep (s : Bits) : (mulStep s).length ≤ s.length + 5 := by
  have h₁ := length_frames s
  have h₂ := length_frames (A s)
  dsimp only [mulStep]
  split
  · rename_i hg
    have ha := of_decide_eq_true ((Bool.and_eq_true_iff.mp hg).2)
    let t := A (A s)
    let b := if (F (A s)).headD false then F s else []
    have hb : N b ≤ N t := by
      dsimp only [b]
      split
      · exact ha
      · exact Nat.zero_le _
    have hv : N (addBits t t) + N b < 2 ^ (t.length + 3) := by
      rw [decode_addBits, show t.length + 3 = t.length + 1 + 1 + 1 by omega,
        pow_succ, pow_succ]
      have := decode_lt_pow t
      omega
    have hm : (addBits (addBits t t) b).length ≤ t.length + 3 := by
      rw [addBits_eq, BinaryNatEncoding.length_encodeNat]
      exact Nat.size_le.mpr hv
    have htail : (F (A s)).tail.length ≤ (F (A s)).length := by simp
    simp only [mulState, List.length_append, length_delimit]
    change 2 * (F s).length + 1 + (2 * (F (A s)).tail.length + 1 +
      (addBits (addBits t t) b).length) ≤ s.length + 5
    change (addBits (addBits t t) b).length ≤ (A (A s)).length + 3 at hm
    omega
  · omega

-- A sentinel above the product keeps the Horner accumulator at least as large as
-- the multiplicand, so each update can increase the encoded state by only a constant.
private def mulInit (a b : Bits) : Bits :=
  mulState a (normalizeNat b).reverse (addBits (markHigh (normalizeNat a)) [])

private def mulBits (a b : Bits) : Bits := unmark (A (A (runLoop mulStep (mulInit a b))))

private theorem polyMul {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun s => mulBits (a s) (b s)) := by
  have hn := NormalizeMachine.isPolyTime_normalizeNat
  exact (polyA (polyA ((polyPack ha (polyPack ((hb.comp hn).comp polyReverse)
    (polyAdd ((ha.comp hn).comp polyMarkHigh) (polyConst [])))).comp
      (polyLoop polyMulStep 5 length_mulStep)))).comp polyUnmark

private theorem mulStep_run (a bs t : Bits) (h : N a ≤ N t) (ht : t = E (N t))
    (k : ℕ) (hk : bs.length ≤ k) :
    ∃ r, mulStep^[k] (mulState a bs t) = mulState a [] r ∧
      N r = N t * 2 ^ bs.length + N a * value bs.reverse ∧ r = E (N r) := by
  induction k generalizing bs t with
  | zero =>
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst bs
    exact ⟨t, rfl, by simp [value], ht⟩
  | succ k ih =>
    rw [iterate_succ_apply]
    cases bs with
    | nil =>
      have he : mulStep (mulState a [] t) = mulState a [] t := by
        simp [mulStep, mulState]
      rw [he]
      exact ih [] t h ht (by simp)
    | cons b bs =>
      let u := addBits (addBits t t) (if b then a else [])
      have hu : N u = 2 * N t + b.toNat * N a := by
        dsimp only [u]
        rw [decode_addBits, decode_addBits]
        cases b <;> simp [Bool.toNat, show N [] = 0 from rfl, Nat.two_mul]
      have hcan : u = E (N u) := by
        simp only [u, addBits_eq, decode_encodeNat]
      have he : mulStep (mulState a (b :: bs) t) = mulState a bs u := by
        simp [mulStep, mulState, h, u]
      rw [he]
      obtain ⟨r, hr, hv, hc⟩ := ih bs u (by have := Nat.zero_le (b.toNat * N a); omega)
        hcan (by simpa using hk)
      refine ⟨r, hr, ?_, hc⟩
      rw [hv, hu, List.length_cons, pow_succ, List.reverse_cons, value_append, List.length_reverse]
      ring

private theorem decode_mulBits (a b : Bits) : N (mulBits a b) = N a * N b := by
  let s := normalizeNat a
  let u := normalizeNat b
  have ha : N a < 2 ^ s.length := normalized_value a ▸ value_lt s
  have hb : N b < 2 ^ u.length := normalized_value b ▸ value_lt u
  let t := addBits (markHigh s) []
  have ht : N t = 2 ^ s.length := by simp [t, decode_addBits, decode_markHigh,
    show N [] = 0 from rfl]
  have hcan : t = E (N t) := by simp only [t, addBits_eq, decode_encodeNat]
  obtain ⟨r, hr, hv, hc⟩ := mulStep_run a u.reverse t (ht.symm ▸ ha.le) hcan
    ((bitEncode (mulState a u.reverse t)).length + 1)
    (by
      simp only [mulState, length_bitEncode_bits, List.length_append, length_delimit,
        List.length_reverse]
      omega)
  change N (unmark (A (A (runLoop mulStep (mulState a u.reverse t))))) = _
  unfold runLoop
  rw [hr]
  simp only [mulState, afterFrame_delimit]
  simp only [ht, List.length_reverse, List.reverse_reverse, ← pow_add] at hv
  rw [show value u = N b from normalized_value b] at hv
  have hm : N a * N b < 2 ^ (s.length + u.length) := by
    rw [pow_add]
    calc
      N a * N b ≤ N a * 2 ^ u.length := Nat.mul_le_mul_left _ hb.le
      _ < 2 ^ s.length * 2 ^ u.length := Nat.mul_lt_mul_of_pos_right ha (by positivity)
  have hd := decode_unmark r (s.length + u.length) hc (by omega) (by
    rw [pow_succ]
    omega)
  omega

-- Visit corresponding frames while retaining the context and the unread suffix.
-- The output is accumulated in reverse order for the sums and conjunctions below.
private def mapState (c xs ys acc : Bits) : Bits := D c ++ (D xs ++ (D ys ++ acc))

private def mapStep (g : Bits → Bits → Bits → Bits → Bits) (s : Bits) : Bits :=
  let c := F s
  let xs := F (A s)
  let ys := F (A (A s))
  let acc := A (A (A s))
  if xs.isEmpty then s else
    mapState c (A xs) (A ys) (D (g c (F xs) (A xs) (F ys)) ++ acc)

private theorem polyMapStep {g : Bits → Bits → Bits → Bits → Bits}
    (hg : IsPolyTime fun s => g (F s) (F (A s)) (F (A (A s))) (A (A (A s)))) :
    IsPolyTime (mapStep g) := by
  have hc := polyFirstFrame
  have hx := polyF polyAfterFrame
  have hy := polyF (polyA polyAfterFrame)
  have ha := polyA (polyA polyAfterFrame)
  have hv : IsPolyTime (fun s => g (F s) (F (F (A s))) (A (F (A s))) (F (F (A (A s))))) := by
    have hp := (polyPack hc (polyPack (polyF hx) (polyPack (polyA hx) (polyF hy)))).comp hg
    refine Eq.mp (congrArg IsPolyTime ?_) hp
    funext s
    simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit]
  unfold mapStep mapState
  exact polyIte (hx.comp polyIsEmpty) polyId
      (polyPack hc (polyPack (polyA hx) (polyPack (polyA hy) (polyPack hv ha))))

private theorem length_mapStep {g : Bits → Bits → Bits → Bits → Bits} (k : ℕ)
    (hg : ∀ c x r y, (g c x r y).length ≤ x.length + k) (s : Bits) :
    (mapStep g s).length ≤ s.length + (2 * k + 4) := by
  have h₁ := length_frames s
  have h₂ := length_frames (A s)
  have h₃ := length_frames (A (A s))
  have hx := length_frames (F (A s))
  have hy := length_afterFrame_le (F (A (A s)))
  have hh := hg (F s) (F (F (A s))) (A (F (A s))) (F (F (A (A s))))
  simp only [mapStep]
  split
  · omega
  · simp only [mapState, List.length_append, length_delimit]
    omega

private def mapFrames (g : Bits → Bits → Bits → Bits → Bits) (c xs ys : Bits) : Bits :=
  A (A (A (runLoop (mapStep g) (mapState c xs ys []))))

private theorem polyMapFrames {g : Bits → Bits → Bits → Bits → Bits}
    (hg : IsPolyTime fun s => g (F s) (F (A s)) (F (A (A s))) (A (A (A s))))
    (k : ℕ) (hsize : ∀ c x r y, (g c x r y).length ≤ x.length + k)
    {c xs ys : Bits → Bits} (hc : IsPolyTime c) (hx : IsPolyTime xs) (hy : IsPolyTime ys) :
    IsPolyTime (fun s => mapFrames g (c s) (xs s) (ys s)) :=
  polyA (polyA (polyA ((polyPack hc (polyPack hx (polyPack hy (polyConst [])))).comp
    (polyLoop (polyMapStep hg) _ (length_mapStep k hsize)))))

private def frameOutputs (g : Bits → Bits → Bits → Bits → Bits) (c : Bits) :
    List Bits → List Bits → List Bits
  | [], _ => []
  | x :: xs, ys => g c x (frames xs) (ys.headD []) :: frameOutputs g c xs ys.tail

private theorem frames_cons (p : Bits) (ps : List Bits) : frames (p :: ps) = D p ++ frames ps :=
  rfl

private theorem frames_append (xs ys : List Bits) : frames (xs ++ ys) = frames xs ++ frames ys := by
  simp [frames]

private theorem frames_nonempty (x : Bits) (xs : List Bits) :
    (frames (x :: xs)).isEmpty = false := by
  cases x <;> rfl

private theorem mapStep_run (g : Bits → Bits → Bits → Bits → Bits) (c acc : Bits)
    (xs ys : List Bits) (k : ℕ) (hk : xs.length ≤ k) :
    (mapStep g)^[k] (mapState c (frames xs) (frames ys) acc) =
      mapState c [] (frames (ys.drop xs.length))
        (frames (frameOutputs g c xs ys).reverse ++ acc) := by
  induction k generalizing acc xs ys with
  | zero =>
    have : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst xs
    rfl
  | succ k ih =>
    rw [iterate_succ_apply]
    cases xs with
    | nil =>
      have he : mapStep g (mapState c (frames []) (frames ys) acc) =
          mapState c (frames []) (frames ys) acc := by simp [mapStep, mapState, frames]
      rw [he]
      exact ih acc [] ys (by simp)
    | cons x xs =>
      have hf : F (frames ys) = ys.headD [] := by cases ys <;> simp [frames]
      have ha : A (frames ys) = frames ys.tail := by cases ys <;> simp [frames]
      simp only [mapStep, mapState, firstFrame_delimit, afterFrame_delimit, frames_nonempty,
        Bool.false_eq_true, ite_false]
      rw [frames_cons, firstFrame_delimit, afterFrame_delimit, hf, ha]
      change (mapStep g)^[k] (mapState c (frames xs) (frames ys.tail)
        (D (g c x (frames xs) (ys.headD [])) ++ acc)) = _
      rw [ih _ _ _ (by simpa using hk)]
      simp only [mapState, frameOutputs, List.reverse_cons, frames_append, frames_cons,
        List.append_assoc, List.length_cons]
      cases ys <;> simp [frames]

private theorem mapFrames_run (g : Bits → Bits → Bits → Bits → Bits) (c : Bits)
    (xs ys : List Bits) :
    mapFrames g c (frames xs) (frames ys) = frames (frameOutputs g c xs ys).reverse := by
  have h := length_le_length_flatten_delimit xs
  simp only [mapFrames, runLoop]
  rw [mapStep_run _ _ _ _ _ _ (by
    simp only [mapState, length_bitEncode_bits, List.length_append, length_delimit]
    change xs.length ≤ (frames xs).length at h
    omega)]
  simp [mapState]

private theorem payloads {α : Type} [BitstringEncoding α] {s : Bits} {as : List α}
    (h : bitDecode s = some as) :
    ∃ xs, s = frames xs ∧ List.Forall₂ (fun p a => bitDecode p = some a) xs as := by
  change (undelimitBlocks s).bind (List.mapM bitDecode) = _ at h
  obtain ⟨xs, hxs, hm⟩ := Option.bind_eq_some_iff.mp h
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  exact ⟨xs, blocks_decode_sound hxs, hf⟩

private theorem natOf {p : Bits} {a : ℕ} (h : bitDecode p = some a) : N p = a :=
  Option.some.inj ((natDecode p).symm.trans h)

private abbrev Edge := ℕ × ℕ × ℕ

private theorem edgeFields {p : Bits} {e : Edge} (h : bitDecode p = some e) :
    N (F p) = e.1 ∧ N (F (A p)) = e.2.1 ∧ N (A (A p)) = e.2.2 := by
  rcases e with ⟨u, v, cost⟩
  obtain ⟨hu, ht⟩ := decode_pair_fields h
  obtain ⟨hv, hc⟩ := decode_pair_fields ht
  exact ⟨natOf hu, natOf hv, natOf hc⟩

private def sameEnds (e f : Bits) : Bool :=
  (decide (N (F e) = N (F f)) && decide (N (F (A e)) = N (F (A f)))) ||
  (decide (N (F e) = N (F (A f))) && decide (N (F (A e)) = N (F f)))

private theorem polySameEnds {e f : Bits → Bits} (he : IsPolyTime e) (hf : IsPolyTime f) :
    IsPolyTime (fun s => sameEnds (e s) (f s)) :=
  polyOr
    (polyAnd (polyNatEq (polyF he) (polyF hf)) (polyNatEq (polyF (polyA he)) (polyF (polyA hf))))
    (polyAnd (polyNatEq (polyF he) (polyF (polyA hf))) (polyNatEq (polyF (polyA he)) (polyF hf)))

private def uniqueEntry (_ e rest _ : Bits) : Bits := [!anyF sameEnds e rest]

private def uniqueEdges (es : Bits) : Bool :=
  allF (fun _ b => b.headD false) [] (mapFrames uniqueEntry [] es [])

private theorem polyUniqueEdges {es : Bits → Bits} (he : IsPolyTime es) :
    IsPolyTime (fun s => uniqueEdges (es s)) := by
  have hp : IsPolyTime (fun s : Bits => uniqueEntry (F s) (F (A s)) (F (A (A s))) (A (A (A s)))) :=
    (polyNotB (polyAnyF (P := sameEnds) (polySameEnds polyFirstFrame polyAfterFrame)
      (polyF polyAfterFrame) (polyF (polyA polyAfterFrame)))).comp isPolyTime_singleton
  exact polyAllF (P := fun _ b => b.headD false) (polyHead polyAfterFrame) (polyConst [])
    (polyMapFrames hp 1 (by intros; simp [uniqueEntry]) (polyConst []) he (polyConst []))

private def SameEnds (e f : Edge) : Prop :=
  e.1 = f.1 ∧ e.2.1 = f.2.1 ∨ e.1 = f.2.1 ∧ e.2.1 = f.1

private theorem sameEnds_eq {x y : Bits} {e f : Edge}
    (hx : bitDecode x = some e) (hy : bitDecode y = some f) :
    sameEnds x y = true ↔ SameEnds e f := by
  obtain ⟨hu, hv, _⟩ := edgeFields hx
  obtain ⟨hu', hv', _⟩ := edgeFields hy
  simp [sameEnds, SameEnds, hu, hv, hu', hv']

private theorem uniqueEdges_iff {es : Bits} {edges : List Edge} (he : bitDecode es = some edges) :
    uniqueEdges es = true ↔ edges.Pairwise (fun e f => ¬ SameEnds e f) := by
  classical
  obtain ⟨xs, rfl, hf⟩ := payloads he
  unfold uniqueEdges
  rw [show ([] : Bits) = frames [] from rfl, mapFrames_run]
  simp only [allF, frames, undelimitBlocks_flatten_delimit, List.all_reverse]
  change (frameOutputs uniqueEntry [] xs []).all (fun b => b.headD false) = true ↔ _
  clear he
  induction hf with
  | nil => simp [frameOutputs]
  | @cons x e xs es hx hs ih =>
    have hrest : bitDecode (α := List Edge) (frames xs) = some es := by
      change (undelimitBlocks (frames xs)).bind (List.mapM bitDecode) = _
      simp [frames, undelimitBlocks_flatten_delimit, List.mapM_eq_some_iff_forall₂.mpr hs]
    have heq (y : Bits) (f : Edge) (hy : bitDecode y = some f) :
        sameEnds x y = decide (SameEnds e f) := by
      exact Bool.eq_iff_iff.mpr ((sameEnds_eq hx hy).trans (Iff.of_eq decide_eq_true_eq).symm)
    rw [List.pairwise_cons]
    simp only [frameOutputs, List.all_cons, uniqueEntry, List.headD_cons, List.tail_nil,
      Bool.and_eq_true, ih, Bool.not_eq_true']
    rw [anyF_decode hrest (fun y f hy => heq y f hy)]
    simp [List.any_eq_false]

private theorem unique_spec (es : List Edge) :
    es.Pairwise (fun e f => ¬ SameEnds e f) ↔
      es.Nodup ∧ ∀ e ∈ es, ∀ f ∈ es, SameEnds e f → e = f := by
  have refl (e : Edge) : SameEnds e e := Or.inl ⟨rfl, rfl⟩
  have symm {e f : Edge} : SameEnds e f → SameEnds f e := by
    rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · exact Or.inl ⟨h₁.symm, h₂.symm⟩
    · exact Or.inr ⟨h₂.symm, h₁.symm⟩
  induction es with
  | nil => simp
  | cons e es ih =>
    constructor
    · intro h
      obtain ⟨hd, ht⟩ := List.pairwise_cons.mp h
      obtain ⟨hn, he⟩ := ih.mp ht
      refine ⟨List.nodup_cons.mpr ⟨fun hm => hd e hm (refl e), hn⟩, ?_⟩
      intro a ha b hb hab
      simp only [List.mem_cons] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · rfl
      · exact (hd _ hb hab).elim
      · exact (hd _ ha (symm hab)).elim
      · exact he _ ha _ hb hab
    · rintro ⟨hn, h⟩
      obtain ⟨hne, ht⟩ := List.nodup_cons.mp hn
      refine List.pairwise_cons.mpr ⟨?_, ih.mpr ⟨ht, ?_⟩⟩
      · intro f hf hab
        have he : e = f := h e (by simp) f (by simp [hf]) hab
        exact hne (he ▸ hf)
      · exact fun a ha b hb hab => h a (by simp [ha]) b (by simp [hb]) hab

private def vertexEntry (side : Bool) (_ w _ b : Bits) : Bits :=
  if b.headD false == side then w else []

private theorem polyVertexEntry (side : Bool) {xs ys : Bits → Bits}
    (hx : IsPolyTime xs) (hy : IsPolyTime ys) :
    IsPolyTime (fun s => sumBits (mapFrames (vertexEntry side) [] (xs s) (ys s))) := by
  have hp : IsPolyTime
      (fun s : Bits => vertexEntry side (F s) (F (A s)) (F (A (A s))) (A (A (A s)))) := by
    have hb := polyHead (polyA (polyA polyAfterFrame))
    cases side
    · exact polyIte (polyNotB hb) (polyF polyAfterFrame) (polyConst [])
    · exact polyIte hb (polyF polyAfterFrame) (polyConst [])
  exact (polyMapFrames hp 0 (by intros; simp [vertexEntry]; split <;> simp)
    (polyConst []) hx hy).comp polySum

private def edgeEntry (w e _ _ : Bits) : Bits :=
  if !((frameAt (F e) w).headD false == (frameAt (F (A e)) w).headD false) then A (A e) else []

private theorem polyEdgeEntry {es w : Bits → Bits} (he : IsPolyTime es) (hw : IsPolyTime w) :
    IsPolyTime (fun s => sumBits (mapFrames edgeEntry (w s) (es s) [])) := by
  have ep := polyF polyAfterFrame
  have h₁ := polyHead (polyFrameAt (polyF ep) polyFirstFrame)
  have h₂ := polyHead (polyFrameAt (polyF (polyA ep)) polyFirstFrame)
  have hp : IsPolyTime (fun s : Bits => edgeEntry (F s) (F (A s)) (F (A (A s))) (A (A (A s)))) :=
    polyIte (IsPolyTime.combine (fun a b : Bool => !(a == b)) h₁ h₂)
      (polyA (polyA ep)) (polyConst [])
  have hs (c x r y : Bits) : (edgeEntry c x r y).length ≤ x.length + 0 := by
    unfold edgeEntry
    split
    · exact (length_afterFrame_le _).trans (length_afterFrame_le _)
    · simp
  exact (polyMapFrames hp 0 hs hw he (polyConst [])).comp polySum

private def edgeOK (n e : Bits) : Bool :=
  decide (N (F e) < N n) && decide (N (F (A e)) < N n) &&
    !decide (N (F e) = N (F (A e)))

private theorem polyEdgeOK {n es : Bits → Bits} (hn : IsPolyTime n) (he : IsPolyTime es) :
    IsPolyTime (fun s => allF edgeOK (n s) (es s)) :=
  polyAllF (P := edgeOK)
    (polyAnd (polyAnd (polyNatLt (polyF polyAfterFrame) polyFirstFrame)
      (polyNatLt (polyF (polyA polyAfterFrame)) polyFirstFrame))
      (polyNotB (polyNatEq (polyF polyAfterFrame) (polyF (polyA polyAfterFrame))))) hn he

private def checkData (n ws es p q k w : Bits) : Bool :=
  let total := mulBits p (sumBits ws)
  let left := mulBits q (sumBits (mapFrames (vertexEntry true) [] ws w))
  let right := mulBits q (sumBits (mapFrames (vertexEntry false) [] ws w))
  let cost := sumBits (mapFrames edgeEntry w es [])
  frameCountEq n ws && frameCountEq n w && allF edgeOK n es && uniqueEdges es &&
    decide (0 < N p) && decide (N (addBits p p) ≤ N q) && decide (0 < N k) &&
    decide (N total ≤ N left) && decide (N total ≤ N right) && decide (N cost ≤ N k)

private theorem polyCheckData {n ws es p q k w : Bits → Bits} (hn : IsPolyTime n)
    (hws : IsPolyTime ws) (hes : IsPolyTime es) (hp : IsPolyTime p) (hq : IsPolyTime q)
    (hk : IsPolyTime k) (hw : IsPolyTime w) :
    IsPolyTime (fun s => checkData (n s) (ws s) (es s) (p s) (q s) (k s) (w s)) := by
  have ht := polyMul hp (hws.comp polySum)
  exact polyAnd (polyAnd (polyAnd (polyAnd (polyAnd (polyAnd (polyAnd (polyAnd (polyAnd
    (polyFrameCountEq hn hws) (polyFrameCountEq hn hw))
    (polyEdgeOK hn hes)) (polyUniqueEdges hes))
    (polyNatLt (polyConst []) hp)) (polyLe (polyAdd hp hp) hq))
    (polyNatLt (polyConst []) hk)) (polyLe ht (polyMul hq (polyVertexEntry true hws hw))))
    (polyLe ht (polyMul hq (polyVertexEntry false hws hw))))
    (polyLe (polyEdgeEntry hes hw) hk)

private def check (x w : Bits) : Bool :=
  (bitDecode (α := BBalancedCutInstance) x).isSome &&
    (bitDecode (α := List Bool) w).isSome &&
    checkData (F x) (F (A x)) (F (A (A x))) (F (F (A (A (A x)))))
      (A (F (A (A (A x))))) (A (A (A (A x)))) w

private theorem polyCheck : IsPolyTime (fun s => check (F s) (A s)) := by
  have h₁ := polyA polyFirstFrame
  have h₂ := polyA h₁
  have h₃ := polyA h₂
  have h₄ := polyF h₃
  have hnat := polyDecodable_nat
  have he := polyDecodable_prod hnat (polyDecodable_prod hnat hnat)
  have hi := polyDecodable_prod hnat (polyDecodable_prod (polyDecodable_list hnat)
    (polyDecodable_prod (polyDecodable_list he)
      (polyDecodable_prod (polyDecodable_prod hnat hnat) hnat)))
  exact polyAnd
    (polyAnd (hi _ polyFirstFrame) (polyDecodable_list polyDecodable_bool _ polyAfterFrame))
    (polyCheckData (polyF polyFirstFrame) (polyF h₁) (polyF h₂)
      (polyF h₄) (polyA h₄) (polyA h₃) polyAfterFrame)

private theorem polyVerify : IsPolyTime (fun z : Bits × Bits => check z.1 z.2) := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hp : IsPolyTime (fun s => D (unframeBits (F s)) ++ unframeBits (A s)) :=
    polyPack (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)
  apply polyEncoded ((hp.comp polyCheck).comp isPolyTime_singleton)
  rintro ⟨x, w⟩
  change [check (F (D (unframeBits (F (D (bitEncode x) ++ bitEncode w))) ++
    unframeBits (A (D (bitEncode x) ++ bitEncode w))))
    (A (D (unframeBits (F (D (bitEncode x) ++ bitEncode w))) ++
    unframeBits (A (D (bitEncode x) ++ bitEncode w))))] = [check x w]
  simp [unframeBits_encode]

private theorem sumBits_decode {s : Bits} {as : List ℕ} (hs : bitDecode s = some as) :
    N (sumBits s) = as.sum := by
  obtain ⟨ps, rfl, _⟩ := payloads hs
  have he := Option.some.inj ((decodeFrames ps).symm.trans hs)
  rw [sumBits_frames, decode_encodeNat, he]

private theorem decode_vertexOutputs (side : Bool) {xs ys : List Bits} {ws : List ℕ}
    {bs : List Bool} (hx : List.Forall₂ (fun p a => bitDecode p = some a) xs ws)
    (hy : List.Forall₂ (fun p b => bitDecode p = some b) ys bs) (hlen : ws.length = bs.length) :
    (frameOutputs (vertexEntry side) [] xs ys).map N =
      (ws.zip bs).map fun (w, b) => if b = side then w else 0 := by
  induction hx generalizing bs ys with
  | nil => rfl
  | cons hw hws ih =>
    cases hy with
    | nil => simp at hlen
    | cons hb hbs =>
      obtain rfl := bool_eq_of_decode hb
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [frameOutputs, vertexEntry, List.headD_cons, beq_iff_eq, List.map_cons,
        List.tail_cons, List.zip_cons_cons, ih hbs hlen, List.cons.injEq, and_true]
      split <;> simp_all [natOf hw, show N [] = 0 from rfl]

private theorem vertexSum (side : Bool) {xs ys : Bits} {ws : List ℕ} {bs : List Bool}
    (hx : bitDecode xs = some ws) (hy : bitDecode ys = some bs) (hlen : ws.length = bs.length) :
    N (sumBits (mapFrames (vertexEntry side) [] xs ys)) =
      ((ws.zip bs).map fun (w, b) => if b = side then w else 0).sum := by
  obtain ⟨xb, rfl, hxb⟩ := payloads hx
  obtain ⟨yb, rfl, hyb⟩ := payloads hy
  rw [mapFrames_run, sumBits_frames, decode_encodeNat, List.map_reverse, List.sum_reverse,
    decode_vertexOutputs side hxb hyb hlen]

private def cutOf (n : ℕ) (bs : List Bool) : Finset ℕ :=
  (Finset.range n).filter fun v => bs.getD v false = true

private theorem vertexWeight (i : BBalancedCutInstance) (bs : List Bool)
    (hw : i.2.1.length = i.1) (hb : bs.length = i.1) (side : Bool) :
    (((i.2.1.zip bs).map fun (w, b) => if b = side then w else 0)).sum =
      ∑ v ∈ Finset.range i.1, if bs.getD v false = side then i.2.1.getD v 0 else 0 := by
  let f (v : ℕ) := if bs.getD v false = side then i.2.1.getD v 0 else 0
  have he : (i.2.1.zip bs).map (fun (w, b) => if b = side then w else 0) =
      List.ofFn (n := i.1) (fun v => f v) := by
    apply List.ext_getElem
    · simp [hw, hb]
    · intro j hj _
      have h : j < i.1 := by simpa [hw, hb] using hj
      have h₁ : j < i.2.1.length := hw.symm ▸ h
      have h₂ : j < bs.length := hb.symm ▸ h
      simp [f, List.getElem_zip, h₁, h₂]
  rw [he, List.sum_ofFn, Fin.sum_univ_eq_sum_range]

private theorem sides_weight (i : BBalancedCutInstance) (bs : List Bool)
    (hw : i.2.1.length = i.1) (hb : bs.length = i.1) :
    (((i.2.1.zip bs).map fun (w, b) => if b = true then w else 0)).sum = weight i (cutOf i.1 bs) ∧
    (((i.2.1.zip bs).map fun (w, b) => if b = false then w else 0)).sum =
      weight i (Finset.range i.1 \ cutOf i.1 bs) := by
  constructor
  · rw [vertexWeight i bs hw hb, weight, cutOf, Finset.sum_filter]
  · rw [vertexWeight i bs hw hb, weight]
    have he : Finset.range i.1 \ cutOf i.1 bs =
        (Finset.range i.1).filter fun v => bs.getD v false = false := by
      ext v
      by_cases hv : v < i.1 <;> simp [cutOf, hv]
    rw [he, Finset.sum_filter]

private theorem totalWeight (i : BBalancedCutInstance) (hw : i.2.1.length = i.1) :
    i.2.1.sum = weight i (Finset.range i.1) := by
  let f (v : ℕ) := i.2.1.getD v 0
  have he : i.2.1 = List.ofFn (n := i.1) (fun v => f v) := by
    apply List.ext_getElem
    · simpa using hw
    · intro j hj _
      simp [f, hj]
  have h := congrArg List.sum he
  rwa [List.sum_ofFn, Fin.sum_univ_eq_sum_range] at h

private theorem certificateBit {w : Bits} {bs : List Bool}
    (hw : bitDecode w = some bs) (j : Bits) (hj : N j < bs.length) :
    (frameAt j w).headD false = bs.getD (N j) false := by
  have h := bool_eq_of_decode (frameAt_decode hw hj)
  simp [h, hj]

private theorem getD_cutOf (n : ℕ) (bs : List Bool) (j : ℕ) (hj : j < n) :
    bs.getD j false = decide (j ∈ cutOf n bs) := by
  have he : j ∈ cutOf n bs ↔ bs.getD j false = true := by
    simp only [cutOf, Finset.mem_filter, Finset.mem_range, hj, true_and]
  exact Bool.eq_iff_iff.mpr (he.symm.trans (Iff.of_eq decide_eq_true_eq).symm)

private theorem decode_edgeOutputs {w : Bits} {bs : List Bool}
    (hw : bitDecode w = some bs) {xs : List Bits} {es : List Edge}
    (hx : List.Forall₂ (fun p a => bitDecode p = some a) xs es)
    {n : ℕ} (hb : bs.length = n) (he : ∀ e ∈ es, e.1 < n ∧ e.2.1 < n) :
    (frameOutputs edgeEntry w xs []).map N =
      es.map fun e =>
        if !(decide (e.1 ∈ cutOf n bs) == decide (e.2.1 ∈ cutOf n bs)) then e.2.2 else 0 := by
  induction hx with
  | nil => rfl
  | @cons x e xs es hx hs ih =>
    obtain ⟨hu, hv, hc⟩ := edgeFields hx
    obtain ⟨h₁, h₂⟩ := he e (by simp)
    simp only [frameOutputs, List.map_cons, List.tail_nil, List.headD_nil,
      ih (fun f hf => he f (by simp [hf]))]
    congr 1
    simp only [edgeEntry, certificateBit hw _ (by rwa [hu, hb]),
      certificateBit hw _ (by rwa [hv, hb]), hu, hv, getD_cutOf n bs _ h₁, getD_cutOf n bs _ h₂]
    split_ifs
    · exact hc
    · rfl

private theorem sum_filter_map (es : List Edge) (P : Edge → Bool) :
    (es.map fun e => if P e then e.2.2 else 0).sum =
      ((es.filter P).map fun e => e.2.2).sum := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases h : P e <;> simp [h, ih]

private theorem edgeSum {es w : Bits} {bs : List Bool} (i : BBalancedCutInstance)
    (hx : bitDecode es = some i.2.2.1) (hw : bitDecode w = some bs) (hb : bs.length = i.1)
    (he : ∀ e ∈ i.2.2.1, e.1 < i.1 ∧ e.2.1 < i.1) :
    N (sumBits (mapFrames edgeEntry w es [])) = cutCost i (cutOf i.1 bs) := by
  obtain ⟨xs, rfl, hf⟩ := payloads hx
  rw [show ([] : Bits) = frames [] from rfl, mapFrames_run, sumBits_frames, decode_encodeNat,
    List.map_reverse, List.sum_reverse, decode_edgeOutputs hw hf hb he, cutCost]
  simpa using sum_filter_map i.2.2.1
    (fun e => !(decide (e.1 ∈ cutOf i.1 bs) == decide (e.2.1 ∈ cutOf i.1 bs)))

private theorem edgeOK_iff {n es : Bits} {edges : List Edge} (he : bitDecode es = some edges) :
    allF edgeOK n es = true ↔ ∀ e ∈ edges, e.1 < N n ∧ e.2.1 < N n ∧ e.1 ≠ e.2.1 := by
  have hh (p : Bits) (e : Edge) (h : bitDecode p = some e) :
      edgeOK n p = decide (e.1 < N n ∧ e.2.1 < N n ∧ e.1 ≠ e.2.1) := by
    obtain ⟨hu, hv, _⟩ := edgeFields h
    apply Bool.eq_iff_iff.mpr
    simp [edgeOK, hu, hv, and_assoc]
  rw [allF_decode he hh]
  simp [List.all_eq_true]

private theorem checkData_iff {n ws es p q k w : Bits} {weights : List ℕ} {edges : List Edge}
    {bs : List Bool} (hws : bitDecode ws = some weights) (hes : bitDecode es = some edges)
    (hbs : bitDecode w = some bs) :
    let i : BBalancedCutInstance := (N n, weights, edges, (N p, N q), N k)
    let C := cutOf i.1 bs
    checkData n ws es p q k w = true ↔ WellFormed i ∧ bs.length = i.1 ∧
      N p * weight i (Finset.range i.1) ≤ N q * min (weight i C) (weight i (Finset.range i.1 \ C)) ∧
      cutCost i C ≤ N k := by
  dsimp only
  let i : BBalancedCutInstance := (N n, weights, edges, (N p, N q), N k)
  let C := cutOf i.1 bs
  change _ ↔ WellFormed i ∧ bs.length = i.1 ∧ _ ≤ N q * min (weight i C) _ ∧ cutCost i C ≤ N k
  simp only [checkData, Bool.and_eq_true, frameCountEq_decode hws, frameCountEq_decode hbs,
    decide_eq_true_eq, edgeOK_iff hes, uniqueEdges_iff hes, unique_spec, decode_addBits,
    ← Nat.two_mul, decode_mulBits, sumBits_decode hws]
  by_cases hW : weights.length = N n
  · by_cases hB : bs.length = N n
    · by_cases hE : ∀ e ∈ edges, e.1 < N n ∧ e.2.1 < N n ∧ e.1 ≠ e.2.1
      · have hlen := hW.trans hB.symm
        obtain ⟨hl, hr⟩ := sides_weight i bs hW hB
        rw [vertexSum true hws hbs hlen, hl, vertexSum false hws hbs hlen, hr,
          totalWeight i hW, edgeSum i hes hbs hB (fun e he => ⟨(hE e he).1, (hE e he).2.1⟩)]
        have hm (q a b : ℕ) : q * min a b = min (q * a) (q * b) := by
          rcases le_total a b with h | h
          · rw [min_eq_left h, min_eq_left (Nat.mul_le_mul_left q h)]
          · rw [min_eq_right h, min_eq_right (Nat.mul_le_mul_left q h)]
        simp only [WellFormed, i, C, SameEnds, hm, le_min_iff]
        tauto
      · simp only [WellFormed, i]
        tauto
    · simp [hB, i]
  · simp [hW, WellFormed, i]

private theorem check_iff {x : Bits} {i : BBalancedCutInstance} (hx : bitDecode x = some i)
    {bs : List Bool} {w : Bits} (hw : bitDecode w = some bs) :
    check x w = true ↔ WellFormed i ∧ bs.length = i.1 ∧
      i.2.2.2.1.1 * weight i (Finset.range i.1) ≤ i.2.2.2.1.2 *
        min (weight i (cutOf i.1 bs)) (weight i (Finset.range i.1 \ cutOf i.1 bs)) ∧
      cutCost i (cutOf i.1 bs) ≤ i.2.2.2.2 := by
  rcases i with ⟨n, ws, es, ⟨p, q⟩, k⟩
  obtain ⟨hn, h₁⟩ := decode_pair_fields hx
  obtain ⟨hws, h₂⟩ := decode_pair_fields h₁
  obtain ⟨hes, h₃⟩ := decode_pair_fields h₂
  obtain ⟨hpq, hk⟩ := decode_pair_fields h₃
  obtain ⟨hp, hq⟩ := decode_pair_fields hpq
  simp only [check, hx, hw, Option.isSome_some, Bool.true_and]
  simpa only [natOf hn, natOf hp, natOf hq, natOf hk] using
    (checkData_iff (n := F x) (p := F (F (A (A (A x))))) (q := A (F (A (A (A x)))))
      (k := A (A (A (A x)))) hws hes hw)

private theorem listBound {x : Bits} {i : BBalancedCutInstance} (hx : bitDecode x = some i) :
    i.2.1.length ≤ x.length := by
  rcases i with ⟨n, ws, es, pq, k⟩
  obtain ⟨_, h⟩ := decode_pair_fields hx
  exact (decoded_fst_list_length_le h).trans (length_afterFrame_le _)

private theorem certificates (x : Bits) :
    bBalancedCutDec x = true ↔ ∃ w : Bits, w.length ≤ 3 * x.length ∧ check x w = true := by
  unfold bBalancedCutDec
  cases hx : bitDecode (α := BBalancedCutInstance) x with
  | none => simp [check, hx]
  | some i =>
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨hW, C, hC, hb, hc⟩
      let bs := List.ofFn (n := i.1) fun j => decide (j.val ∈ C)
      have hl : bs.length = i.1 := List.length_ofFn
      have hC' : cutOf i.1 bs = C := by
        ext v
        by_cases hv : v < i.1
        · simp [cutOf, hv, bs]
        · have hnot : v ∉ C := fun h => hv (hC _ h)
          simp [cutOf, hv, hnot]
      refine ⟨bitEncode bs, ?_, (check_iff hx (bitDecode_bitEncode bs)).mpr ?_⟩
      · rw [length_bitEncode_bits, hl, ← hW.1]
        exact Nat.mul_le_mul_left _ (listBound hx)
      · exact ⟨hW, hl, by rwa [hC'], by rwa [hC']⟩
    · rintro ⟨w, _, h⟩
      cases hw : bitDecode (α := List Bool) w with
      | none => simp [check, hw] at h
      | some bs =>
        obtain ⟨hW, _, hb, hc⟩ := (check_iff hx hw).mp h
        exact ⟨hW, cutOf i.1 bs, fun v hv => Finset.mem_range.mp (Finset.mem_filter.mp hv).1,
          hb, hc⟩

private theorem membership : bBalancedCutDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 3 * Polynomial.X, fun q => check q.1 q.2, polyVerify, fun x => ?_⟩
  simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] using certificates x

end Helpers

/-- **B-BALANCED CUT belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem bBalancedCut_mem_NP :
    bBalancedCutDec ∈ Cslib.Complexity.NP
    := by exact membership

end MetaMathlibExt.Complexity.NPComplete.BBalancedCut
