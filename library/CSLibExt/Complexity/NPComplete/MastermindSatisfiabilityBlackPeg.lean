/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MastermindSatisfiabilityBlackPegDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Computability.Complexity.Karp.BinaryCspEmit
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.PolynomialEncoding.FlatMapRange
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# SAT reduces to black-peg Mastermind satisfiability

This module proves `satDec_polyManyOneRed_mastermindSatisfiabilityBlackPeg`.
A fourth color is excluded by a zero-score query. Each edge has an auxiliary position;
three queries require its endpoints and auxiliary position to contain each color once.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MastermindSatisfiabilityBlackPeg

open MetaMathlibExt BitstringEncoding ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.MastermindSatisfiability (blackPegs)
open Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize)

section Helpers

private def width (d : ℕ) := d + d * d

private def auxiliary (d u v : ℕ) := d + u * d + v

private def guess (d u v c : ℕ) : List ℕ :=
  (List.range (width d)).map fun j => if j = u ∨ j = v ∨ j = auxiliary d u v then c else 3

private def instanceOf (d : ℕ) (es : List (ℕ × ℕ)) :
    MastermindSatisfiabilityBlackPegInstance :=
  (4, width d, (List.replicate (width d) 3, 0) ::
    (List.range d).flatMap fun u => (List.range d).flatMap fun v =>
      if (u, v) ∈ es then (List.range 3).map fun c => (guess d u v c, 1) else [])

private theorem auxiliary_bounds {d u v : ℕ} (hu : u < d) (hv : v < d) :
    d ≤ auxiliary d u v ∧ auxiliary d u v < width d := by
  have hm := Nat.mul_le_mul_right d (show u + 1 ≤ d by omega)
  rw [Nat.add_mul, Nat.one_mul] at hm
  simp only [auxiliary, width]
  omega

private theorem wellFormed_instanceOf (d : ℕ) (es : List (ℕ × ℕ)) :
    WellFormed (instanceOf d es) := by
  change ∀ q ∈ (instanceOf d es).2.2, q.1.length = width d ∧ ∀ a ∈ q.1, a < 4
  intro q hq
  simp only [instanceOf, List.mem_cons, List.mem_flatMap, List.mem_range] at hq
  rcases hq with rfl | ⟨u, _, v, _, hq⟩
  · simp [List.mem_replicate]
  · split at hq
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hq
      simp only [List.mem_range] at hc
      refine ⟨by simp [guess], ?_⟩
      intro a ha
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha
      split <;> omega
    · contradiction

private theorem blackPegs_replicate (n : ℕ) (V : Fin n → Fin 4) :
    blackPegs (List.replicate n 3) V = 0 ↔ ∀ j, (V j).val ≠ 3 := by
  have hg (j : Fin n) : (List.replicate n 3).getD j 0 = 3 := by
    simp [j.isLt]
  simp only [blackPegs, hg, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
    Finset.mem_univ, true_implies]
  simp [eq_comm]

private theorem guess_score {d u v c : ℕ} (hu : u < d) (hv : v < d) (hne : u ≠ v)
    (V : Fin (width d) → Fin 4) (hV : ∀ j, (V j).val ≠ 3) :
    blackPegs (guess d u v c) V =
      (if (V ⟨u, by unfold width; omega⟩).val = c then 1 else 0) +
      (if (V ⟨v, by unfold width; omega⟩).val = c then 1 else 0) +
      (if (V ⟨auxiliary d u v, (auxiliary_bounds hu hv).2⟩).val = c then 1 else 0) := by
  let a : Fin (width d) := ⟨u, by unfold width; omega⟩
  let b : Fin (width d) := ⟨v, by unfold width; omega⟩
  let t : Fin (width d) := ⟨auxiliary d u v, (auxiliary_bounds hu hv).2⟩
  have hab : a ≠ b := fun h => hne (congrArg Fin.val h)
  have hat : a ≠ t := by
    intro h
    have he := congrArg Fin.val h
    have := (auxiliary_bounds hu hv).1
    change u = auxiliary d u v at he
    omega
  have hbt : b ≠ t := by
    intro h
    have he := congrArg Fin.val h
    have := (auxiliary_bounds hu hv).1
    change v = auxiliary d u v at he
    omega
  have he : (Finset.univ.filter fun j : Fin (width d) =>
      (guess d u v c).getD j 0 = (V j).val) =
      ({a, b, t} : Finset (Fin (width d))).filter fun j => (V j).val = c := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    have hg : (guess d u v c).getD j 0 =
        if j.val = u ∨ j.val = v ∨ j.val = auxiliary d u v then c else 3 := by
      have hlen : j.val < (guess d u v c).length := by
        simp only [guess, List.length_map, List.length_range]
        exact j.isLt
      rw [List.getD_eq_getElem _ _ hlen]
      simp [guess]
    rw [hg]
    have hj : (j.val = u ∨ j.val = v ∨ j.val = auxiliary d u v) ↔
        j = a ∨ j = b ∨ j = t := by simp [a, b, t, Fin.ext_iff]
    by_cases h : j = a ∨ j = b ∨ j = t
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (hj.mpr h))]
      exact ⟨fun e => ⟨h, e.symm⟩, fun e => e.2.symm⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false fun hp => h (hj.mp hp))]
      exact ⟨fun e => absurd e.symm (hV j), fun e => absurd e.1 h⟩
  unfold blackPegs
  rw [he]
  change (({a, b, t} : Finset (Fin (width d))).filter fun j => (V j).val = c).card =
    (if (V a).val = c then 1 else 0) + (if (V b).val = c then 1 else 0) +
    (if (V t).val = c then 1 else 0)
  by_cases ha : (V a).val = c <;> by_cases hb : (V b).val = c <;>
    by_cases ht : (V t).val = c <;>
    simp [Finset.filter_insert, Finset.filter_singleton, ha, hb, ht, hab, hat, hbt]

private def third (a b : Fin 3) : Fin 3 :=
  if a = 0 then if b = 1 then 2 else 1 else
    if a = 1 then if b = 0 then 2 else 0 else if b = 0 then 1 else 0

private theorem third_counts : ∀ a b : Fin 3, a ≠ b → ∀ c : Fin 3,
    (if a.val = c.val then 1 else 0) + (if b.val = c.val then 1 else 0) +
      (if (third a b).val = c.val then 1 else 0) = (1 : ℕ) := by
  decide

private def extend (d : ℕ) (c : ℕ → Fin 3) (j : Fin (width d)) : Fin 4 :=
  if j.val < d then (c j.val).castLE (by decide) else
    (third (c ((j.val - d) / d)) (c ((j.val - d) % d))).castLE (by decide)

private theorem extend_old {d : ℕ} (c : ℕ → Fin 3) {j : Fin (width d)} (hj : j.val < d) :
    (extend d c j).val = (c j.val).val := by simp [extend, hj]

private theorem extend_aux {d u v : ℕ} (c : ℕ → Fin 3) (hu : u < d) (hv : v < d) :
    (extend d c ⟨auxiliary d u v, (auxiliary_bounds hu hv).2⟩).val =
      (third (c u) (c v)).val := by
  have hd : 0 < d := by omega
  have hnot : ¬ auxiliary d u v < d := Nat.not_lt.mpr (auxiliary_bounds hu hv).1
  simp only [extend, hnot, ite_false]
  change (third (c ((auxiliary d u v - d) / d))
    (c ((auxiliary d u v - d) % d))).val = _
  have he : auxiliary d u v - d = u * d + v := by unfold auxiliary; omega
  rw [he]
  have hdiv : (u * d + v) / d = u := by
    rw [Nat.mul_comm u d, Nat.mul_add_div hd, Nat.div_eq_of_lt hv, Nat.add_zero]
  have hmod : (u * d + v) % d = v := by simp [Nat.add_mod, Nat.mod_eq_of_lt hv]
  rw [hdiv, hmod]

private theorem extend_palette (d : ℕ) (c : ℕ → Fin 3) (j : Fin (width d)) :
    (extend d c j).val < 3 := by
  unfold extend
  split
  · change (c j.val).val < 3
    exact (c j.val).isLt
  · change (third _ _).val < 3
    exact (third _ _).isLt

private theorem feasible_of_coloring {d : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < d ∧ e.2 < d ∧ e.1 ≠ e.2)
    (c : ℕ → Fin 3) (hc : ColProper c es) :
    MastermindSatisfiabilityBlackPegFeasible (instanceOf d es) := by
  change ∃ V : Fin (width d) → Fin 4, ∀ q ∈ (instanceOf d es).2.2, blackPegs q.1 V = q.2
  refine ⟨extend d c, ?_⟩
  intro q hq
  simp only [instanceOf, List.mem_cons, List.mem_flatMap, List.mem_range] at hq
  rcases hq with rfl | ⟨u, hu, v, hv, hq⟩
  · exact (blackPegs_replicate _ _).2 fun j => by have := extend_palette d c j; omega
  · split at hq
    · rename_i he
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
      change blackPegs (guess d u v k) (extend d c) = 1
      rw [guess_score hu hv (hb _ he).2.2 _
        (fun j => by have := extend_palette d c j; omega)]
      rw [extend_old c hu, extend_old c hv, extend_aux c hu hv]
      exact third_counts (c u) (c v) (hc _ he) ⟨k, List.mem_range.mp hk⟩
    · contradiction

private theorem coloring_of_feasible {d : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < d ∧ e.2 < d ∧ e.1 ≠ e.2)
    (h : MastermindSatisfiabilityBlackPegFeasible (instanceOf d es)) :
    ∃ c, ColProper c es := by
  change ∃ V : Fin (width d) → Fin 4, ∀ q ∈ (instanceOf d es).2.2, blackPegs q.1 V = q.2 at h
  obtain ⟨V, hV⟩ := h
  have hn : ∀ j, (V j).val ≠ 3 :=
    (blackPegs_replicate _ _).1 (hV (List.replicate (width d) 3, 0)
      (List.mem_cons_self ..))
  have hp (j) : (V j).val < 3 := by have := (V j).isLt; have := hn j; omega
  let c : ℕ → Fin 3 := fun j => if hj : j < width d then ⟨(V ⟨j, hj⟩).val, hp _⟩ else 0
  refine ⟨c, ?_⟩
  intro e he hce
  obtain ⟨u, v⟩ := e
  obtain ⟨hu, hv, hne⟩ := hb _ he
  have hu' : u < width d := by unfold width; omega
  have hv' : v < width d := by unfold width; omega
  have hval : (V ⟨u, hu'⟩).val = (V ⟨v, hv'⟩).val := by
    have := congrArg Fin.val hce
    simpa [c, hu', hv'] using this
  let k := (V ⟨u, hu'⟩).val
  have hk : k < 3 := hp _
  have hq : (guess d u v k, 1) ∈ (instanceOf d es).2.2 := by
    simp only [instanceOf, List.mem_cons, List.mem_flatMap, List.mem_range]
    right
    refine ⟨u, hu, v, hv, ?_⟩
    simp only [he, ite_true, List.mem_map, List.mem_range, Prod.mk.injEq, and_true]
    exact ⟨k, hk, rfl⟩
  have hs := hV _ hq
  change blackPegs (guess d u v k) V = 1 at hs
  rw [guess_score hu hv hne V hn] at hs
  simp only [k, hval, ite_true] at hs
  omega

private theorem feasible_iff {d : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < d ∧ e.2 < d ∧ e.1 ≠ e.2) :
    MastermindSatisfiabilityBlackPegFeasible (instanceOf d es) ↔ ∃ c, ColProper c es :=
  ⟨coloring_of_feasible hb, fun ⟨c, hc⟩ => feasible_of_coloring hb c hc⟩

private abbrev Bits := List Bool

private def edgeMatches (key p : Bits) : Bool :=
  decide (Computability.decodeNat (firstFrame key) = Computability.decodeNat (firstFrame p)) &&
    decide (Computability.decodeNat (afterFrame key) =
      Computability.decodeNat (firstFrame (afterFrame p)))

private def present (s : Bits) (u v : ℕ) : Bool :=
  anyF edgeMatches (delimit (bitEncode u) ++ bitEncode v) (afterFrame (reduceCsp s))

private theorem present_encode (n u v : ℕ) (es : List (ℕ × ℕ)) :
    present (encodeE n es) u v = decide ((u, v) ∈ es) := by
  have hp : afterFrame (reduceCsp (encodeE n es)) =
      bitEncode (es.map fun e => (e.1, e.2, cspEdgeRel e.1 e.2)) := by
    simp only [reduceCsp, decodeE_encodeE]
    change afterFrame (delimit (bitEncode (List.replicate n cspColors)) ++ _) = _
    rw [afterFrame_delimit]
    rfl
  unfold present
  rw [hp, anyF_decode (bitDecode_bitEncode _) (Q := fun e : ℕ × ℕ × List (ℕ × ℕ) =>
    decide (e.1 = u ∧ e.2.1 = v))]
  · apply Bool.eq_iff_iff.mpr
    simp [List.any_eq_true, and_comm, and_assoc]
  · intro b e he
    obtain ⟨he₁, he₂⟩ := decode_pair_fields he
    obtain ⟨he₂, _⟩ := decode_pair_fields he₂
    change some (Computability.decodeNat (firstFrame b)) = some e.1 at he₁
    change some (Computability.decodeNat (firstFrame (afterFrame b))) = some e.2.1 at he₂
    simp only [Option.some.injEq] at he₁ he₂
    simp [edgeMatches, he₁, he₂, eq_comm]

private theorem polyBinary : IsPolyTime (fun x : Bits => bitEncode x.length) := by
  have h := MetaMathlibExt.Complexity.NPComplete.CardinalitySubsetSum.polyFramedLength.comp
    polyFirstFrame
  have he (x : Bits) : firstFrame (delimit x) = x := by
    simpa using firstFrame_delimit x []
  simpa [Function.comp_def, he] using h

private theorem polyPresent {s u v : Bits → Bits} (hs : IsPolyTime s) (hu : IsPolyTime u)
    (hv : IsPolyTime v) : IsPolyTime fun x => present (s x) (u x).length (v x).length := by
  have hm : IsPolyTime fun x => edgeMatches (firstFrame x) (afterFrame x) :=
    IsPolyTime.combine Bool.and
      (polyNatEq (polyFirstFrame.comp polyFirstFrame) (polyAfterFrame.comp polyFirstFrame))
      (polyNatEq (polyFirstFrame.comp polyAfterFrame)
        ((polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame))
  exact polyAnyF hm (polyPack (hu.comp polyBinary) (hv.comp polyBinary))
    ((hs.comp isPolyTime_reduceCsp).comp polyAfterFrame)

private def guessBits (d u v c : ℕ) : Bits :=
  (List.range (width d)).flatMap fun j =>
    delimit (bitEncode (if j = u ∨ j = v ∨ j = auxiliary d u v then c else 3 : ℕ))

private theorem guessBits_eq (d u v c : ℕ) :
    guessBits d u v c = bitEncode (guess d u v c) := by
  change _ = (((guess d u v c).map bitEncode).map delimit).flatten
  simp only [guessBits, guess, List.map_map, List.flatMap_def]
  rfl

private theorem polyGuessBits (c : ℕ) {d u v : Bits → ℕ}
    (hd : IsPolyTime fun x => bitEncode (d x))
    (hu : IsPolyTime fun x => bitEncode (u x))
    (hv : IsPolyTime fun x => bitEncode (v x))
    (hn : IsPolyTime fun x => List.replicate (width (d x)) false) :
    IsPolyTime fun x => guessBits (d x) (u x) (v x) c := by
  apply polyFlatMapRange hn
  have hj := polyFirstFrame.comp polyBinary
  have hd' := polyAfterFrame.comp hd
  have hu' := polyAfterFrame.comp hu
  have hv' := polyAfterFrame.comp hv
  have ht := polyEncodeAdd (polyEncodeAdd hd' (polyEncodeMul hu' hd')) hv'
  have he := IsPolyTime.combine Bool.or (IsPolyTime.combine Bool.or
    (polyNatEq hj hu') (polyNatEq hj hv')) (polyNatEq hj ht)
  convert polyIte he (polyConst (delimit (bitEncode c)))
    (polyConst (delimit (bitEncode (3 : ℕ)))) using 2 with x
  simp only [Function.comp_apply, BinaryNatEncoding.bitEncode_nat,
    Computability.decode_encodeNat, Bool.or_eq_true, decide_eq_true_eq, auxiliary]
  split_ifs <;> simp_all only [or_assoc, ↓reduceIte]

private theorem encode_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) : bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl

private theorem encode_list {α : Type} [BitstringEncoding α] (xs : List α) :
    bitEncode xs = xs.flatMap (fun a => delimit (bitEncode a)) := by
  change ((xs.map bitEncode).map delimit).flatten = _
  simp only [List.map_map, List.flatMap_def]
  rfl

private theorem polyPad :
    IsPolyTime fun x : Bits => List.replicate (width x.length) false := by
  have hpad := polySize (Polynomial.X + Polynomial.X * Polynomial.X)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X] at hpad
  exact hpad

private def cell (s : Bits) (u v : ℕ) : Bits :=
  if present s u v then
    ((List.range 3).map fun c => (guess (s.length) u v c, (1 : ℕ))).flatMap
      fun q => delimit (bitEncode q)
  else []

private theorem polyCell {s u v : Bits → Bits} (hs : IsPolyTime s) (hu : IsPolyTime u)
    (hv : IsPolyTime v) : IsPolyTime fun x => cell (s x) (u x).length (v x).length := by
  have hn : IsPolyTime fun x => List.replicate (width (s x).length) false := hs.comp polyPad
  have hq (c : ℕ) : IsPolyTime fun x =>
      delimit (delimit (guessBits (s x).length (u x).length (v x).length c) ++ bitEncode (1 : ℕ)) :=
    (polyPack (polyGuessBits c (hs.comp polyBinary) (hu.comp polyBinary)
      (hv.comp polyBinary) hn) (polyConst _)).comp polyDelimit
  convert polyIte (polyPresent hs hu hv) (polyAppend (hq 0) (polyAppend (hq 1) (hq 2)))
    (polyConst []) using 2 with x
  simp only [cell]
  split <;> simp [guessBits_eq, encode_pair, List.range_succ]

private def rows (s : Bits) : Bits :=
  (List.range s.length).flatMap fun u => (List.range s.length).flatMap (cell s u)

private theorem polyRows : IsPolyTime rows := by
  have hid : IsPolyTime (fun x : Bits => x) := ⟨Turing.idComputableInPolyTime _⟩
  have hz : IsPolyTime fun x : Bits => List.replicate x.length false := by
    simpa only [Polynomial.eval_X] using polySize Polynomial.X
  apply polyFlatMapRange hz
  have hn : IsPolyTime fun x : Bits => List.replicate (afterFrame x).length false :=
    polyAfterFrame.comp hz
  apply polyFlatMapRange hn
  exact polyCell (polyAfterFrame.comp polyAfterFrame)
    (polyAfterFrame.comp polyFirstFrame) polyFirstFrame

private def convertGraph (s : Bits) : Bits :=
  let n := width s.length
  delimit (bitEncode (4 : ℕ)) ++ (delimit (bitEncode n) ++
    (delimit (delimit (bitEncode (List.replicate n 3)) ++ bitEncode (0 : ℕ)) ++ rows s))

private theorem polyConvertGraph : IsPolyTime convertGraph := by
  have hn : IsPolyTime fun s : Bits => List.replicate (width s.length) false := polyPad
  have hg : IsPolyTime fun s : Bits => bitEncode (List.replicate (width s.length) 3) := by
    have h := hn.comp (polyScan (fun (_ : Unit) (_ : Bool) =>
      ((), delimit (bitEncode (3 : ℕ)))) (fun _ => []) ())
    have he (x : Bits) : scan (fun (_ : Unit) (_ : Bool) =>
        ((), delimit (bitEncode (3 : ℕ)))) (fun _ => []) () x =
        bitEncode (List.replicate x.length (3 : ℕ)) := by
      induction x with
      | nil => rfl
      | cons b x ih =>
        change delimit (bitEncode (3 : ℕ)) ++ _ = _
        rw [ih]
        rfl
    convert h using 1
    funext s
    simp only [Function.comp_apply, he, List.length_replicate]
  have hb : IsPolyTime fun s : Bits => bitEncode (width s.length) := by
    convert hn.comp polyBinary using 1
    funext s
    simp only [Function.comp_apply, List.length_replicate]
  exact polyPack (polyConst _) (polyPack hb
    (polyAppend ((polyPack hg (polyConst _)).comp polyDelimit) polyRows))

private theorem convertGraph_encode (n : ℕ) (es : List (ℕ × ℕ)) :
    convertGraph (encodeE n es) = bitEncode (instanceOf (encodeE n es).length es) := by
  simp only [convertGraph, instanceOf, encode_pair, encode_list, List.flatMap_cons,
    List.flatMap_assoc, rows]
  congr 3
  apply List.flatMap_congr
  intro u _
  apply List.flatMap_congr
  intro v _
  simp only [cell, present_encode, decide_eq_true_eq]
  by_cases h : (u, v) ∈ es
  · simp [h]
  · simp [h]

private theorem order_bound (n : ℕ) (es : List (ℕ × ℕ)) : n ≤ (encodeE n es).length := by
  simp [encodeE_eq]

end Helpers

/-- **SAT reduces to MASTERMIND SATISFIABILITY with black-peg results.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Goodrich (2009), Theorem 1 (membership: guess `V` and check
every response; hardness: a reduction from 3-DIMENSIONAL MATCHING). -/
public theorem satDec_polyManyOneRed_mastermindSatisfiabilityBlackPeg :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec mastermindSatisfiabilityBlackPegDec
    := by
  refine ⟨convertGraph ∘ reduceCol, isPolyTime_reduceCol.comp polyConvertGraph, fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ :=
    MetaMathlibExt.Complexity.NPComplete.GraphColoring.Hardness.reduceCol_range x
  have hd := order_bound n es
  have hr : ∀ e ∈ es, e.1 < (encodeE n es).length ∧ e.2 < (encodeE n es).length ∧
      e.1 ≠ e.2 := fun e he => ⟨(hb e he).1.trans_le hd,
        (hb e he).2.1.trans_le hd, (hb e he).2.2⟩
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, hx, convertGraph_encode,
    Bool.eq_iff_iff, col3Dec_encodeE_eq_true, colorable_iff_exists_colProper hb]
  simp only [mastermindSatisfiabilityBlackPegDec, bitDecode_bitEncode, decide_eq_true_eq,
    wellFormed_instanceOf, feasible_iff hr, true_and]
  exact ⟨fun h => h.2, fun h => ⟨fun e he => ⟨(hb e he).1, (hb e he).2.1⟩, h⟩⟩

end MetaMathlibExt.Complexity.NPComplete.MastermindSatisfiabilityBlackPeg
