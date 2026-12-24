/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.BoundedComponentSpanningForestDefs
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.PolynomialEncoding.FlatMapRange
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Algebra.BigOperators.Fin

/-!
# SAT reduces to bounded component spanning forest

`satDec_polyManyOneRed_boundedComponentSpanningForest` factors through PARTITION.
Two zero-weight centers connect the items assigned to their respective sides.
Scaling weights by four lets us use the positive bound twice the total plus one,
even when all entries vanish.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BoundedComponentSpanningForest

section Helpers

open Partition ComplexityTheory BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan FrameMap
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize)

private def spokes (n j : ℕ) := (List.range n).map fun i => (j, i + 2)

private abbrev target (xs : List ℕ) : BoundedComponentSpanningForestInstance :=
  (xs.length + 2, spokes xs.length 0 ++ spokes xs.length 1,
    0 :: 0 :: xs.map (fun a => a * 2 * 2), 2, xs.sum * 2 + 1)

private theorem wellFormed (xs : List ℕ) : WellFormed (target xs) := by
  have hn (j : ℕ) : (spokes xs.length j).Nodup :=
    List.nodup_range.map (by
      intro a b h
      exact Nat.add_right_cancel (congrArg Prod.snd h))
  refine ⟨⟨List.nodup_append.mpr ⟨hn 0, hn 1, ?_⟩, ?_⟩, by simp⟩
  · intro e h₀ e' h₁ he
    simp [spokes] at h₀ h₁
    grind
  · rintro ⟨u, v⟩
    simp [spokes]
    grind

private def load (xs : List ℕ) {k : ℕ} (c : Fin xs.length → Fin k) (j : Fin k) :=
  ∑ i, if c i = j then xs.get i else 0

private theorem splitSum (xs : List ℕ) (c : Fin xs.length → Fin 2) :
    load xs c 0 + load xs c 1 = xs.sum := by
  induction xs with
  | nil => simp [load]
  | cons a xs ih =>
    have h := ih (fun i => c i.succ)
    have hc : c 0 = 0 ∨ c 0 = 1 := by omega
    rcases hc with hc | hc <;>
      simp [load, Fin.sum_univ_succ, hc] at h ⊢ <;> omega

private theorem selectSum (xs : List ℕ) (t : ℕ) :
    (∃ c : Fin xs.length → Fin 2, load xs c 0 = t) ↔
      ∃ ys : List ℕ, ys.Sublist xs ∧ ys.sum = t := by
  induction xs generalizing t with
  | nil => simp [load]
  | cons a xs ih =>
    have step (c : Fin (a :: xs).length → Fin 2) :
        load (a :: xs) c 0 = (if c 0 = 0 then a else 0) + load xs (fun i => c i.succ) 0 := by
      simp [load, Fin.sum_univ_succ]
    constructor
    · rintro ⟨c, rfl⟩
      obtain ⟨ys, hs, he⟩ := (ih _).mp ⟨fun i => c i.succ, rfl⟩
      rw [step]
      split
      · exact ⟨a :: ys, hs.cons_cons _, by rw [List.sum_cons, he]⟩
      · exact ⟨ys, hs.cons _, by rw [zero_add, he]⟩
    · rintro ⟨ys, hs, rfl⟩
      rcases List.sublist_cons_iff.mp hs with hs | ⟨zs, rfl, hz⟩
      · obtain ⟨c, hc⟩ := (ih _).mpr ⟨ys, hs, rfl⟩
        exact ⟨Fin.cases 1 c, by simp [step, hc]⟩
      · obtain ⟨c, hc⟩ := (ih _).mpr ⟨zs, hz, rfl⟩
        exact ⟨Fin.cases 0 c, by simp [step, hc]⟩

private theorem weight (xs : List ℕ) {k : ℕ} (c : Fin (xs.length + 2) → Fin k) (j : Fin k) :
    (∑ v with c v = j, (target xs).2.2.1.getD v 0) =
      load xs (fun i => c i.succ.succ) j * 2 * 2 := by
  rw [Finset.sum_filter, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [List.getD, load, Finset.sum_mul]

private def assign (xs : List ℕ) (c : Fin xs.length → Fin 2) :
    Fin (xs.length + 2) → Fin 2 := Fin.cases 0 (Fin.cases 1 c)

private def center (xs : List ℕ) (j : Fin 2) : Fin (xs.length + 2) := ⟨j.val, by omega⟩

private theorem atCenter (xs : List ℕ) (c : Fin xs.length → Fin 2) (j : Fin 2) :
    assign xs c (center xs j) = j := by
  have : j = 0 ∨ j = 1 := by omega
  rcases this with rfl | rfl <;> rfl

private theorem connected (xs : List ℕ) (c : Fin xs.length → Fin 2) (j : Fin 2) :
    ((Graph (target xs)).induce {v | assign xs c v = j}).Connected := by
  let G := (Graph (target xs)).induce {v | assign xs c v = j}
  let z : {v : Fin (xs.length + 2) // assign xs c v = j} := ⟨center xs j, atCenter xs c j⟩
  have reach (v : {v : Fin (xs.length + 2) // assign xs c v = j}) : G.Reachable z v := by
    by_cases h : v.val.val < 2
    · let i : Fin 2 := ⟨v.val.val, h⟩
      have he : v.val = center xs i := rfl
      have hj := v.property
      rw [he, atCenter] at hj
      have hv : v = z := Subtype.ext (he.trans (congrArg (center xs) hj))
      rw [hv]
    · apply SimpleGraph.Adj.reachable
      change (Graph (target xs)).Adj (center xs j) v.val
      have hv : v.val.val < xs.length + 2 := v.val.isLt
      refine ⟨by intro e; have := congrArg Fin.val e; simp [center] at this; omega, Or.inl ?_⟩
      have hj : j = 0 ∨ j = 1 := by omega
      have mem : (j.val, v.val.val) ∈ spokes xs.length j.val :=
        List.mem_map.mpr ⟨v.val.val - 2, List.mem_range.mpr (by omega),
          Prod.ext rfl (by simp; omega)⟩
      rcases hj with rfl | rfl
      · exact List.mem_append_left _ mem
      · exact List.mem_append_right _ mem
  have : Nonempty {v : Fin (xs.length + 2) // assign xs c v = j} := ⟨z⟩
  exact ⟨fun u v => (reach u).symm.trans (reach v)⟩

private theorem feasible (xs : List ℕ) :
    BoundedComponentSpanningForestFeasible (target xs) ↔ PartitionFeasible xs := by
  constructor
  · rintro ⟨k, hk, c, _, hc⟩
    change k ≤ 2 at hk
    let d (i : Fin xs.length) := Fin.castLE hk (c i.succ.succ)
    have bound (j : Fin 2) : load xs d j * 2 ≤ xs.sum := by
      by_cases hj : j.val < k
      · let l : Fin k := ⟨j.val, hj⟩
        have h := (hc l).2
        rw [weight xs c l] at h
        change _ ≤ xs.sum * 2 + 1 at h
        have e (i : Fin xs.length) : d i = j ↔ c i.succ.succ = l := by
          simp [Fin.ext_iff, d, l]
        simp only [load, e] at h ⊢
        omega
      · have e (i : Fin xs.length) : d i ≠ j := by
          simp [Fin.ext_iff, d]
          omega
        simp [load, e]
    obtain ⟨ys, hs, he⟩ := (selectSum xs _).mp ⟨d, rfl⟩
    exact ⟨ys, hs, by have := splitSum xs d; have := bound 0; have := bound 1; omega⟩
  · rintro ⟨ys, hs, he⟩
    obtain ⟨c, hc⟩ := (selectSum xs _).mpr ⟨ys, hs, rfl⟩
    refine ⟨2, le_rfl, assign xs c, fun j => ⟨_, atCenter xs c j⟩, fun j =>
      ⟨connected xs c j, ?_⟩⟩
    rw [weight xs (assign xs c) j]
    change load xs c j * 2 * 2 ≤ xs.sum * 2 + 1
    have := splitSum xs c
    have hj : j = 0 ∨ j = 1 := by omega
    rcases hj with rfl | rfl <;> omega

private abbrev Bits := List Bool

private theorem encodeList {α : Type} [BitstringEncoding α] (xs : List α) :
    bitEncode xs = xs.flatMap (fun x => delimit (bitEncode x)) := by
  change ((xs.map bitEncode).map delimit).flatten = _
  rw [List.map_map, List.flatMap_def]
  rfl

private theorem shifted {f : Bits → Bits} (h : IsPolyTime f) :
    IsPolyTime fun w => encodeNat ((f w).length + 2) := by
  have e (p : Bits) : firstFrame (delimit p) = p := by simpa using firstFrame_delimit p []
  have hl := (h.comp CardinalitySubsetSum.polyFramedLength).comp polyFirstFrame
  simpa only [Function.comp_apply, e, decode_encodeNat] using
    polyEncodeAdd hl (polyConst (encodeNat 2))

private theorem polySpokes (j : ℕ) :
    IsPolyTime fun w => bitEncode (spokes (frameMarks w).length j) := by
  have hm : IsPolyTime frameMarks := polyScan _ _ _
  have hn : IsPolyTime fun w => List.replicate (frameMarks w).length false := by
    simpa [Function.comp_def] using hm.comp (polySize Polynomial.X)
  simp only [spokes, encodeList, List.flatMap_map]
  apply polyFlatMapRange hn
  exact (polyPack (polyConst (encodeNat j)) (shifted polyFirstFrame)).comp polyDelimit

-- The membership reduction emits the total followed by the doubled entries.
private theorem fields (xs : List ℕ) :
    reduceToSubsetSum (bitEncode xs) =
      delimit (encodeNat xs.sum) ++ bitEncode (xs.map (· * 2)) := by
  simp [reduceToSubsetSum, Cslib.Complexity.Karp.encodeSS, encodeList (xs.map (· * 2)),
    BinaryNatEncoding.bitEncode_nat]

private theorem machine :
    ∃ f : Bits → Bits, IsPolyTime f ∧ ∀ xs : List ℕ, f (bitEncode xs) = bitEncode (target xs) := by
  have hm : IsPolyTime frameMarks := polyScan _ _ _
  have hd := MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyAfterFrame
  have hr := hd.comp MembershipMachine.isPolyTime_reduceToSubsetSum
  have hw := polyPack (polyConst (encodeNat 0))
    (polyPack (polyConst (encodeNat 0)) (hr.comp polyAfterFrame))
  have hb := polyEncodeAdd (hr.comp polyFirstFrame) (polyConst (encodeNat 1))
  refine ⟨_, polyPack (shifted hm) (polyPack (polyAppend (polySpokes 0) (polySpokes 1))
    (polyPack hw (polyPack (polyConst (encodeNat 2)) hb))), fun xs => ?_⟩
  have count : (frameMarks (bitEncode xs)).length = xs.length := by
    change (frameMarks ((xs.map bitEncode).map delimit).flatten).length = _
    rw [frameMarks_frames, List.length_replicate, List.length_map]
  have es (a b : List (ℕ × ℕ)) : bitEncode a ++ bitEncode b = bitEncode (a ++ b) := by
    simp only [encodeList, List.flatMap_append]
  have sum : (xs.map (· * 2)).sum = xs.sum * 2 := by
    simpa using List.sum_map_mul_right xs id 2
  simp only [Function.comp_apply, count, es, fields, afterFrame_delimit, firstFrame_delimit,
    decode_encodeNat, sum, List.map_map, Function.comp_def]
  have cons (ys : List ℕ) : delimit (encodeNat 0) ++ bitEncode ys = bitEncode (0 :: ys) := by
    rw [encodeList, encodeList, List.flatMap_cons, BinaryNatEncoding.bitEncode_nat]
  rw [cons, cons]
  have pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (a : α) (b : β) :
      bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl
  simp only [target, pair, BinaryNatEncoding.bitEncode_nat]

end Helpers

open Partition BitstringEncoding

/-- **SAT reduces to BOUNDED COMPONENT SPANNING FOREST.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Dyer and Frieze (1985), Theorem 2.1(a), which proves
partitioning the vertices into connected sets of exactly $k$ vertices NP-complete for each fixed
$k \ge 3$; BOUNDED COMPONENT SPANNING FOREST with unit weights, component bound $B = k$ and
$K = |V|/k$ components, for a graph with vertex set $V$, is that problem (derived); Dyer and Frieze
(§1) cite Garey and Johnson (1979) and Hadlock (1974) for the general case. -/
public theorem satDec_polyManyOneRed_boundedComponentSpanningForest :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec boundedComponentSpanningForestDec
    := by
  obtain ⟨g, hg, hgSat⟩ := Cslib.Complexity.Karp.subsetSumDec_npHard _
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP
  obtain ⟨f, hf, htarget⟩ := machine
  refine ⟨_, hg.comp (HardnessMachine.isPolyTime_reduceFromSubsetSum.comp hf), fun x => ?_⟩
  have canonical (w : List Bool) : ∃ xs : List ℕ, reduceFromSubsetSum w = bitEncode xs := by
    cases h : Cslib.Complexity.Karp.SSVerify.decodeSS w with
    | none => exact ⟨[1], by simp [reduceFromSubsetSum, h]⟩
    | some p => exact ⟨fromSubsetSum p.1 p.2, by simp [reduceFromSubsetSum, h]⟩
  obtain ⟨xs, e⟩ := canonical (g x)
  rw [hgSat, reduceFromSubsetSum_correct, Function.comp_apply, Function.comp_apply, e,
    htarget, Bool.eq_iff_iff, partitionDec_bitEncode]
  simp [boundedComponentSpanningForestDec, wellFormed, feasible]

end MetaMathlibExt.Complexity.NPComplete.BoundedComponentSpanningForest
