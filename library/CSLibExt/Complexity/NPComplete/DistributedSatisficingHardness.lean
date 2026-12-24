/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DistributedSatisficingDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.FlatMapRange

/-!
# SAT reduces to DISTRIBUTED SATISFICING

The reduction uses three possible decisions per agent and the canonical encoding of a list of
allowed quadruples. Its input is any bit string, not necessarily an encoded formula.

The polynomial-time check for `pairEqRaw` follows
`CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DistributedSatisficing

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize)
open MaximumLeafSpanningTree (inListRaw pairEqRaw pairEqRaw_eq)
open GraphColoring.Transducer (convF isPolyTime_convF)

private abbrev Bits := List Bool

-- Equal answers are forbidden on listed edges; unequal answers are forbidden on the diagonal.
private def allowed (edges : Bits) (u v : ℕ) (p : ℕ × ℕ) : Bool :=
  if p.1 = p.2 then !inListRaw edges (bitEncode (u, v)) else !decide (u = v)

private def table (n : ℕ) (edges : Bits) : List (ℕ × ℕ × ℕ × ℕ) :=
  (List.range n).flatMap fun u =>
    (List.range n).flatMap fun v =>
      (((List.range 3).product (List.range 3)).filter (allowed edges u v)).map fun p =>
        (u, v, p)

private theorem mem_table (n : ℕ) (es : List (ℕ × ℕ)) (u v a b : ℕ) :
    (u, v, a, b) ∈ table n (bitEncode es) ↔
      u < n ∧ v < n ∧ a < 3 ∧ b < 3 ∧ (u = v → a = b) ∧ ((u, v) ∈ es → a ≠ b) := by
  have hit : inListRaw (bitEncode es) (bitEncode (u, v)) = decide ((u, v) ∈ es) := by
    rw [Bool.eq_iff_iff, inListRaw,
      anyF_decode (Q := fun e => decide ((u, v) = e)) (bitDecode_bitEncode es)
        (fun _ _ he => pairEqRaw_eq (bitDecode_bitEncode _) he)]
    simp
  have accept : allowed (bitEncode es) u v (a, b) = true ↔
      (u = v → a = b) ∧ ((u, v) ∈ es → a ≠ b) := by
    by_cases h : a = b <;> simp [allowed, h, hit]
  simp [table, and_assoc, accept]

private theorem accepts_iff (n : ℕ) (es : List (ℕ × ℕ))
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    distributedSatisficingDec (bitEncode (n, n, 3, 3, table n (bitEncode es))) = true ↔
      ∃ c, ColProper c es := by
  have hw : WellFormed (n, n, 3, 3, table n (bitEncode es)) := by
    rintro ⟨u, v, a, b⟩ h
    obtain ⟨hu, hv, ha, hb', -⟩ := (mem_table n es u v a b).mp h
    exact ⟨hu, hv, ha, hb'⟩
  simp only [distributedSatisficingDec, bitDecode_bitEncode, decide_eq_true_eq, hw, true_and,
    DistributedSatisficingFeasible, mem_table, Fin.isLt]
  constructor
  · rintro ⟨f, g, h⟩
    have agree (v : Fin n) : f v = g v := Fin.ext ((h v v).1 rfl)
    refine ⟨fun i => if hi : i < n then f ⟨i, hi⟩ else 0, ?_⟩
    rintro ⟨u, v⟩ he
    obtain ⟨hu, hv⟩ := hb (u, v) he
    simp only [hu, hv, dite_true]
    rw [agree ⟨v, hv⟩]
    exact fun e => (h ⟨u, hu⟩ ⟨v, hv⟩).2 he (congrArg Fin.val e)
  · rintro ⟨c, hc⟩
    refine ⟨fun u => c u, fun v => c v, fun u v => ⟨?_, ?_⟩⟩
    · exact fun e => congrArg (fun i => (c i).val) e
    · exact fun he e => hc (u, v) he (Fin.ext e)

-- `convF` supplies a canonical edge list. On loop-free graphs each unary edge occupies at
-- least three bits, enough for its three new vertices. Spare observations are isolated.
private def convertGraph (x : Bits) : Bits :=
  let edges := firstFrame (afterFrame (convF x))
  bitEncode ((x.length, x.length, 3, 3, table x.length edges) : DistributedSatisficingInstance)

private theorem convertGraph_correct {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) = distributedSatisficingDec (convertGraph (encodeE n es)) := by
  have hr : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  have bound : n + 3 * es.length ≤ (encodeE n es).length := by
    clear hr
    induction es with
    | nil => simp [encodeE]
    | cons e es ih =>
      have hne := (hb e List.mem_cons_self).2.2
      specialize ih (fun f hf => hb f (List.mem_cons_of_mem _ hf))
      simp only [encodeE, List.flatMap_cons, List.length_append, List.length_cons,
        List.length_replicate, List.length_nil] at ih ⊢
      omega
  have hg : ∀ e ∈ GraphColoring.Hardness.gad n es,
      e.1 < n + 3 * es.length ∧ e.2 < n + 3 * es.length ∧ e.1 ≠ e.2 := by
    intro e he
    obtain ⟨h₁, h₂, h₃, -⟩ := (GraphColoring.Hardness.wellFormed_target hr).2 e he
    exact ⟨h₁, h₂, h₃⟩
  have edges : firstFrame (afterFrame (convF (encodeE n es))) =
      bitEncode (GraphColoring.Hardness.gad n es) := by
    rw [GraphColoring.Hardness.convF_encodeE]
    change firstFrame (afterFrame (delimit (bitEncode (n + 3 * es.length)) ++
      (delimit (bitEncode (GraphColoring.Hardness.gad n es)) ++ bitEncode (3 : ℕ)))) = _
    rw [afterFrame_delimit, firstFrame_delimit]
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true, and_iff_right hr,
    ← GraphColoring.Hardness.colorable_target_iff hb, convertGraph, edges]
  exact (colorable_iff_exists_colProper hg).trans (accepts_iff _ _ fun e he =>
    ⟨(hg e he).1.trans_le bound, (hg e he).2.1.trans_le bound⟩).symm

-- Each observation pair has a fixed list of candidate decisions. Emit just the allowed ones.
private theorem polyEntries {E i j : Bits → Bits} (hE : IsPolyTime E) (hi : IsPolyTime i)
    (hj : IsPolyTime j) (cs : List (ℕ × ℕ)) : IsPolyTime fun s =>
      (cs.filter (allowed (E s) (i s).length (j s).length)).flatMap fun p =>
        delimit (bitEncode ((i s).length, (j s).length, p)) := by
  have hlen : IsPolyTime fun x : Bits => bitEncode x.length := by
    convert CardinalitySubsetSum.polyFramedLength.comp polyFirstFrame using 2 with x
    simpa [BinaryNatEncoding.bitEncode_nat] using (firstFrame_delimit (encodeNat x.length) []).symm
  have hu := hi.comp hlen
  have hv := hj.comp hlen
  have heq : IsPolyTime fun s => pairEqRaw (firstFrame s) (afterFrame s) :=
    IsPolyTime.combine Bool.and
      (polyNatEq (polyFirstFrame.comp polyFirstFrame) (polyAfterFrame.comp polyFirstFrame))
      (polyNatEq (polyFirstFrame.comp polyAfterFrame) (polyAfterFrame.comp polyAfterFrame))
  induction cs with
  | nil => exact polyConst []
  | cons p cs ih =>
    have ok : IsPolyTime fun s => allowed (E s) (i s).length (j s).length p := by
      unfold allowed
      split
      · exact polyNotB (polyAnyF heq (polyPack hu hv) hE)
      · simpa only [Function.comp_def, BinaryNatEncoding.bitEncode_nat, decode_encodeNat] using
          polyNotB (polyNatEq hu hv)
    have entry := (polyPack hu (polyPack hv (polyConst (bitEncode p)))).comp polyDelimit
    convert polyIte ok (polyAppend entry ih) ih using 2 with s
    rw [List.filter_cons]
    split <;> rfl

private theorem polyConvertGraph : IsPolyTime convertGraph := by
  let E (x : Bits) := firstFrame (afterFrame (convF x))
  have hE : IsPolyTime E := isPolyTime_convF.comp (polyAfterFrame.comp polyFirstFrame)
  have hsize : IsPolyTime fun x : Bits => List.replicate x.length false := by
    simpa only [Polynomial.eval_X] using polySize Polynomial.X
  have ht : IsPolyTime fun x : Bits => bitEncode (table x.length (E x)) := by
    simp only [table, Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap,
      List.flatMap_assoc, List.flatMap_map]
    apply polyFlatMapRange (n := List.length) hsize
    apply polyFlatMapRange (n := fun s => (afterFrame s).length) (polyAfterFrame.comp hsize)
    exact polyEntries ((polyAfterFrame.comp polyAfterFrame).comp hE)
      (polyAfterFrame.comp polyFirstFrame) polyFirstFrame _
  exact polyAppend CardinalitySubsetSum.polyFramedLength
    (polyAppend CardinalitySubsetSum.polyFramedLength
      (polyPack (polyConst (bitEncode (3 : ℕ))) (polyPack (polyConst (bitEncode (3 : ℕ))) ht)))

/-- **SAT reduces to ZERO-COMMUNICATION DISTRIBUTED PROTOCOL DESIGN.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Papadimitriou and Tsitsiklis (1982), Theorem 1. -/
public theorem satDec_polyManyOneRed_distributedSatisficing :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec distributedSatisficingDec := by
  refine ⟨convertGraph ∘ reduceCol, isPolyTime_reduceCol.comp polyConvertGraph, fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, hx]
  exact convertGraph_correct hb

end MetaMathlibExt.Complexity.NPComplete.DistributedSatisficing
