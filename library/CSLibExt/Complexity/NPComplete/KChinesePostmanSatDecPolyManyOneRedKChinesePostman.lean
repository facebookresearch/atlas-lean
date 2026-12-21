/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.KChinesePostmanDefs
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.Karp.VetoManipulationMembershipMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.SatVerifierTM
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# SAT reduces to k-CHINESE POSTMAN

`satDec_polyManyOneRed_kChinesePostman` uses PARTITION. Each item becomes a loop of
twice its weight at a single vertex. Two walks of length at most the original total
must split the load evenly, even when repeated traversals are allowed.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.KChinesePostman

section Helpers

open ChinesePostmanMixedGraphs (Step stepEnds stepLength)
open Partition
open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding.StreamScan

private def loopEdge (n : ℕ) : ℕ × ℕ × ℕ := (0, 0, n)

private def graph (a : List ℕ) (t : ℕ) : KChinesePostmanInstance :=
  (1, a.map loopEdge, 0, 2, t)

private def traverse (j : ℕ) : Step := (false, j, true)

private def weight (a : List ℕ) (j : ℕ) := a.getD j 0

private theorem weights (a : List ℕ) :
    (List.range a.length).map (weight a) = a := by
  apply List.ext_getElem (by simp)
  intro i _ hi
  simp [weight, List.getElem?_eq_getElem hi]

private theorem edgeAt (a : List ℕ) (j : ℕ) :
    (a.map loopEdge).getD j (0, 0, 0) = loopEdge (weight a j) := by
  simp only [List.getD, List.getElem?_map, weight]
  cases a[j]? <;> rfl

private theorem walk (a js : List ℕ) (t : ℕ) (h : js ⊆ List.range a.length) :
    IsCycleFrom (graph a t) (js.map traverse) ∧
      ((js.map traverse).map (stepLength (mixed (graph a t)))).sum =
        (js.map (weight a)).sum := by
  have ends (s : Step) : stepEnds (mixed (graph a t)) s = (0, 0) := by
    rcases s with ⟨b, j, d⟩
    cases b <;> cases d <;> simp only [stepEnds, mixed, graph, edgeAt, loopEdge, Bool.false_eq_true,
      ↓reduceIte] <;> rfl
  constructor
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro s hs
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hs
      exact ⟨rfl, by simpa [graph, traverse] using List.mem_range.mp (h hj)⟩
    · simp [List.isChain_iff_getElem, ends]
    · intro s _; rw [ends]; rfl
    · intro s _; rw [ends]; rfl
  · simp only [List.map_map, Function.comp_def, stepLength, mixed, graph, traverse,
      Bool.false_eq_true, ↓reduceIte, edgeAt, loopEdge]

private theorem bound (a : List ℕ) (t : ℕ) (w : List Step)
    (hw : IsCycleFrom (graph a t) w ∧
      (w.map (stepLength (mixed (graph a t)))).sum ≤ t)
    (js : List ℕ) (hn : js.Nodup) (hs : js ⊆ w.map (fun s => s.2.1)) :
    (js.map (weight a)).sum ≤ t := by
  obtain ⟨ks, hp, hk⟩ := List.subperm_iff.mp (hn.subperm hs)
  have he : (w.map fun s => s.2.1).map (weight a) =
      w.map (stepLength (mixed (graph a t))) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro s h
    simp only [Function.comp_apply, stepLength, (hw.1.1 s h).1, mixed, graph,
      Bool.false_eq_true, ↓reduceIte, edgeAt, loopEdge]
  apply (List.Sublist.sum_le_sum (hk.map (weight a)) (fun _ _ => Nat.zero_le _)).trans
  rw [(hp.map (weight a)).sum_eq, he]
  exact hw.2

private theorem complement {s l : List ℕ} (h : s.Sublist l) :
    ∃ r, (s ++ r).Perm l := by
  induction h with
  | slnil => exact ⟨[], .rfl⟩
  | cons x _ ih =>
    obtain ⟨r, hr⟩ := ih
    exact ⟨x :: r, List.perm_middle.trans (hr.cons x)⟩
  | cons_cons x _ ih =>
    obtain ⟨r, hr⟩ := ih
    exact ⟨r, hr.cons x⟩

private theorem split_iff (a : List ℕ) (t : ℕ) (ht : a.sum = t * 2) :
    KChinesePostmanFeasible (graph a t) ↔ ∃ s : List ℕ, s.Sublist a ∧ s.sum = t := by
  let l := List.range a.length
  have total (u v : List ℕ) (hp : (u ++ v).Perm l) :
      (u.map (weight a)).sum + (v.map (weight a)).sum = t * 2 := by
    simpa [l, weights, ht] using (hp.map (weight a)).sum_eq
  constructor
  · rintro ⟨ws, hl, hw, hc⟩
    obtain ⟨w, z, rfl⟩ : ∃ w z, ws = [w, z] := by
      change ws.length = 2 at hl
      match ws with
      | [w, z] => exact ⟨w, z, rfl⟩
      | [] | [_] | _ :: _ :: _ :: _ => simp at hl
    let p := fun j : ℕ => decide (j ∈ w.map (fun s => s.2.1))
    have h₁ := bound a t w (hw w (by simp)) (l.filter p) (List.nodup_range.filter _)
      (fun j hj => of_decide_eq_true (List.mem_filter.mp hj).2)
    have h₂ : ((l.filter (fun j => !p j)).map (weight a)).sum ≤ t := by
      apply bound a t z (hw z (by simp)) _ (List.nodup_range.filter _)
      intro j hj
      obtain ⟨hj, hn⟩ := List.mem_filter.mp hj
      obtain ⟨v, hv, s, hs, rfl⟩ := hc j (by simpa [graph] using List.mem_range.mp hj)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · have hm : s.2.1 ∈ v.map (fun st => st.2.1) := List.mem_map_of_mem hs
        simp only [p, hm, decide_true, Bool.not_true, Bool.false_eq_true] at hn
      · exact List.mem_map_of_mem hs
    have he := total _ _ (List.filter_append_perm p l)
    refine ⟨_, ?_, show ((l.filter p).map (weight a)).sum = t by omega⟩
    simpa [l, weights] using (List.filter_sublist (l := l) (p := p)).map (weight a)
  · rintro ⟨s, hs, he⟩
    rw [← weights a] at hs
    obtain ⟨u, hu, rfl⟩ := List.sublist_map_iff.mp hs
    obtain ⟨v, hp⟩ := complement hu
    have hv : v ⊆ l := fun j hj => hp.subset (List.mem_append_right u hj)
    have ht' := total u v hp
    refine ⟨[u.map traverse, v.map traverse], rfl, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro w (rfl | rfl)
      · obtain ⟨hw, hw'⟩ := walk a u t hu.subset
        exact ⟨hw, hw'.trans_le he.le⟩
      · obtain ⟨hw, hw'⟩ := walk a v t hv
        exact ⟨hw, hw'.trans_le (by change (v.map (weight a)).sum ≤ t; omega)⟩
    · intro j hj
      have hj' : j ∈ l := List.mem_range.mpr (by simpa [graph] using hj)
      rcases List.mem_append.mp (hp.symm.subset hj') with h | h
      · exact ⟨_, List.mem_cons_self, traverse j, List.mem_map_of_mem h, rfl⟩
      · exact ⟨v.map traverse, by simp, traverse j, List.mem_map_of_mem h, rfl⟩

-- Choose one of two fixed words according to whether a bit string is empty.
private theorem polyEmpty (c d : List Bool) :
    IsPolyTime (fun x : List Bool => if x = [] then c else d) := by
  let step := fun (_ _ : Bool) => (true, ([] : List Bool))
  let finish := fun b : Bool => if b then d else c
  have tail (x : List Bool) : scan step finish true x = d := by
    induction x with
    | nil => rfl
    | cons b x ih => exact ih
  have h : scan step finish false = fun x => if x = [] then c else d := by
    funext x
    cases x with
    | nil => rfl
    | cons b x => exact tail x
  rw [← h]
  exact polyScan _ _ _

private theorem polyWord (c : List Bool) : IsPolyTime (fun _ : List Bool => c) := by
  simpa using polyEmpty c c

-- A loop has two zero endpoints. Inside its frame each zero contributes a
-- single false bit, itself escaped by a true bit.
private def edges := blocks [true, false, true, false] (fun b => [true, b]) (fun _ => [false])

private def items (a : List ℕ) := a.flatMap fun n => delimit (encodeNat n)

private theorem edges_items (a : List ℕ) :
    edges (items a) = bitEncode (a.map loopEdge) := by
  have chunk (x : List Bool) : x.flatMap (fun b => [true, b]) ++ [false] = delimit x := by
    induction x with
    | nil => rfl
    | cons b x ih => simp [delimit, ih]
  induction a with
  | nil => exact blocks_nil _ _ _
  | cons n a ih =>
    change edges (delimit (encodeNat n) ++ items a) =
      delimit (bitEncode (loopEdge n)) ++ bitEncode (a.map loopEdge)
    rw [← ih, edges, blocks_frame, List.append_assoc _ _ [false], chunk]
    rfl

-- A zero total always admits a partition. A positive total with no items
-- is the sentinel for malformed input, so give it zero vertices.
private def convert (x : List Bool) : List Bool :=
  if x.headD false then
    (if field false true x = [] then delimit (encodeNat 0) else delimit (encodeNat 1)) ++
      (delimit (edges (field false true x)) ++
        ((delimit (encodeNat 0) ++ delimit (encodeNat 2)) ++ field true false x))
  else bitEncode (graph [] 1)

private theorem polyConvert : IsPolyTime convert := by
  have hh : IsPolyTime (fun x : List Bool => x.headD false) :=
    isPolyTime_dup.comp (isPolyTime_heads fun b _ => b)
  exact VetoManipulation.polyIte hh
    (polyAppend ((polyField false true).comp (polyEmpty _ _))
      (polyAppend (((polyField false true).comp (polyBlocks _ _ _)).comp polyDelimit)
        (polyAppend (polyWord _) (polyField true false)))) (polyWord _)

private theorem convert_pos (a : List ℕ) (t : ℕ) (ha : a ≠ []) (ht : 0 < t) :
    convert (encodeSS a t) = bitEncode (graph a t) := by
  have hn : encodeNat t ≠ [] := by
    intro h
    apply ht.ne'
    rw [← decode_encodeNat t, h]
    rfl
  have head : (encodeSS a t).headD false = true := by
    unfold encodeSS
    cases h : encodeNat t with
    | nil => contradiction
    | cons => rfl
  have hi : items a ≠ [] := by
    cases a with
    | nil => contradiction
    | cons n a =>
      change delimit (encodeNat n) ++ items a ≠ []
      cases encodeNat n <;> simp [delimit]
  rw [convert, head, ite_eq_left rfl]
  change (if field false true (delimit (encodeNat t) ++ items a) = [] then _ else _) ++
    (delimit (edges (field false true (delimit (encodeNat t) ++ items a))) ++
      (_ ++ field true false (delimit (encodeNat t) ++ items a))) = _
  simp only [field_delimit, Bool.false_eq_true, ↓reduceIte, List.nil_append,
    List.append_nil, hi, edges_items, List.append_assoc]
  change _ = delimit (bitEncode (1 : ℕ)) ++ (delimit (bitEncode (a.map loopEdge)) ++
    (delimit (bitEncode (0 : ℕ)) ++ (delimit (bitEncode (2 : ℕ)) ++ bitEncode t)))
  simp only [BinaryNatEncoding.bitEncode_nat]

private theorem graph_correct (a : List ℕ) (t : ℕ) (ht : 0 < t) (hs : a.sum = t * 2) :
    kChinesePostmanDec (bitEncode (graph a t)) = true ↔ ∃ s : List ℕ, s.Sublist a ∧ s.sum = t := by
  classical
  have hw : WellFormed (graph a t) := by simp [WellFormed, graph, loopEdge, ht]
  simp only [kChinesePostmanDec, bitDecode_bitEncode, decide_eq_true_eq, hw, true_and,
    split_iff a t hs]

private theorem correct (x : List Bool) :
    partitionDec x = kChinesePostmanDec (convert (reduceToSubsetSum x)) := by
  classical
  rw [partitionDec, reduceToSubsetSum]
  cases hd : bitDecode (α := List ℕ) x with
  | none =>
    have h : convert noSS = bitEncode (α := KChinesePostmanInstance) (0, [], 0, 2, 1) := by
      have hh : noSS.headD false = true := rfl
      have hr : noSS = delimit (encodeNat 1) ++ [] := rfl
      rw [convert, hh, ite_eq_left rfl, hr, field_delimit, field_delimit]
      simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil,
        edges, blocks_nil, List.append_assoc]
      rfl
    simp [h, kChinesePostmanDec, WellFormed]
  | some a =>
    change decide (PartitionFeasible a) =
      kChinesePostmanDec (convert (encodeSS (a.map (· * 2)) a.sum))
    rw [Bool.eq_iff_iff, decide_eq_true_eq, feasible_iff_doubled_sublist]
    by_cases ht : a.sum = 0
    · rw [ht]
      have hz (l : List ℕ) : convert (encodeSS l 0) = bitEncode (graph [] 1) := rfl
      rw [hz]
      constructor
      · intro _
        have hw : WellFormed (graph [] 1) := by simp [WellFormed, graph]
        have hf : KChinesePostmanFeasible (graph [] 1) :=
          ⟨[[], []], rfl, by simp [IsCycleFrom, graph], by simp [graph]⟩
        simp [kChinesePostmanDec, hw, hf]
      · intro _
        exact ⟨[], List.nil_sublist _, rfl⟩
    · have ha : a.map (· * 2) ≠ [] := by
        simp only [ne_eq, List.map_eq_nil_iff]
        rintro rfl
        exact ht rfl
      have hs : (a.map (· * 2)).sum = a.sum * 2 := by
        simpa using List.sum_map_mul_right a id 2
      rw [convert_pos _ _ ha (Nat.pos_of_ne_zero ht), graph_correct _ _ (Nat.pos_of_ne_zero ht) hs]

end Helpers

/-- **SAT reduces to k-CHINESE POSTMAN.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Frederickson, Hecht and Kim (1978) (abstract), which lists
the minimax $k$-person Chinese postman problem among the NP-complete routing problems it treats; the
problem is MINIMUM K-CHINESE POSTMAN PROBLEM of Crescenzi and Kann's compendium. -/
public theorem satDec_polyManyOneRed_kChinesePostman :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec kChinesePostmanDec
    := by
  obtain ⟨f, hp, hf⟩ := Partition.partition_npComplete.2 _
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP
  exact ⟨convert ∘ Partition.reduceToSubsetSum ∘ f,
    (hp.comp Partition.MembershipMachine.isPolyTime_reduceToSubsetSum).comp polyConvert,
    fun x => (hf x).trans (correct (f x))⟩

end MetaMathlibExt.Complexity.NPComplete.KChinesePostman
