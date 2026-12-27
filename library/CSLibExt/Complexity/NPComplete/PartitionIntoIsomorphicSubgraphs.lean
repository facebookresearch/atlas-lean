/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PartitionIntoIsomorphicSubgraphsDefs
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Logic.Equiv.Fintype

/-!
# SAT reduces to partition into isomorphic subgraphs

`satDec_polyManyOneRed_partitionIntoIsomorphicSubgraphs` uses a spanning pattern
consisting of a clique and isolated vertices. The extra edges between images of
pattern vertices are allowed by the non-induced definition.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoIsomorphicSubgraphs

section Helpers

open Cslib.CookLevin Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory Computability
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

private abbrev Bits := List Bool

private def target (n k : ℕ) (b : Bits) : PartitionIntoIsomorphicSubgraphsInstance :=
  (n, edgesOfBits n b, n, pairs k)

private theorem valid {n k : ℕ} (hk : k ≤ n) (b : Bits) : WellFormed (target n k b) := by
  refine ⟨wellFormed_edges n 0 b, ⟨pairs_nodup k, ?_⟩, 1, by decide, (one_mul n).symm⟩
  rintro ⟨u, v⟩ he
  obtain ⟨hu, hv⟩ := mem_pairs.mp he
  exact ⟨hu.trans_le (hv.le.trans hk), hv.trans_le hk, hu.ne,
    fun hr => hu.not_gt (mem_pairs.mp hr).1⟩

private theorem host_eq {n k : ℕ} {b : Bits} (hb : b.length = (pairs n).length) :
    Graph (target n k b) = toGraph n b := by
  have forward (i j : Fin n) (h : i < j) :
      (edgeGraph n (edgesOfBits n b)).Adj i j ↔ (toGraph n b).Adj i j := by
    have hr : (j.val, i.val) ∉ edgesOfBits n b := fun he => h.not_gt (edge_increasing he).1
    rw [edgeGraph, SimpleGraph.fromRel_adj]
    simp only [toGraph, hr, or_false, mem_edges hb (show i.val < j.val from h) j.isLt]
  change edgeGraph n (edgesOfBits n b) = _
  ext i j
  rcases lt_trichotomy i j with h | rfl | h
  · exact forward i j h
  · simp
  · rw [SimpleGraph.adj_comm, forward j i h, SimpleGraph.adj_comm]

private theorem packing_iff {n k : ℕ} (hk : k ≤ n) (b : Bits) :
    PartitionIntoIsomorphicSubgraphsFeasible (target n k b) ↔
      ∃ s, (Graph (target n k b)).IsNClique k s := by
  classical
  change _ ↔ ∃ s, (edgeGraph n (edgesOfBits n b)).IsNClique k s
  let S := Finset.univ.image (Fin.castLE hk)
  have size : S.card = k := by
    rw [Finset.card_image_of_injective _ (Fin.castLE_injective hk)]
    simp
  have mem (i : Fin n) : i ∈ S ↔ i.val < k := by
    constructor
    · intro hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      exact j.isLt
    · exact fun hi => Finset.mem_image.mpr ⟨⟨i.val, hi⟩, Finset.mem_univ _, Fin.ext rfl⟩
  have adj (i j : Fin n) :
      (Pattern (target n k b)).Adj i j ↔ i ≠ j ∧ i ∈ S ∧ j ∈ S := by
    change (edgeGraph n (pairs k)).Adj i j ↔ _
    rw [edgeGraph, SimpleGraph.fromRel_adj, mem_pairs, mem_pairs, mem, mem]
    omega
  constructor
  · rintro ⟨q, hq, P, hP⟩
    obtain ⟨f, hf⟩ := hP ⟨0, hq⟩
    let g : Fin n → Fin n := fun i => (f i).val
    have inj : Function.Injective g := fun _ _ h => hf.1 (Subtype.ext h)
    refine ⟨S.image g, ?_, (Finset.card_image_of_injective _ inj).trans size⟩
    intro x hx y hy hxy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    exact f.map_rel' ((adj i j).mpr ⟨fun e => hxy (congrArg g e), hi, hj⟩)
  · rintro ⟨s, hs, hcard⟩
    let e : S ≃ s := Fintype.equivOfCardEq (by simpa using size.trans hcard.symm)
    let P : Fin n → Fin 1 := fun _ => 0
    refine ⟨1, by decide, P, fun a => ?_⟩
    let f : Pattern (target n k b) →g (Graph (target n k b)).induce {v | P v = a} :=
      { toFun := fun i => ⟨e.extendSubtype i, Subsingleton.elim _ _⟩
        map_rel' := by
          intro i j hij
          obtain ⟨hne, hi, hj⟩ := (adj i j).mp hij
          exact hs (e.extendSubtype_mem i hi) (e.extendSubtype_mem j hj)
            (e.extendSubtype.injective.ne hne) }
    refine ⟨f, fun _ _ h => e.extendSubtype.injective (congrArg Subtype.val h), fun v => ?_⟩
    exact ⟨e.extendSubtype.symm v.val, Subtype.ext (e.extendSubtype.apply_symm_apply _)⟩

-- Expand the initial unary field only, ignoring the graph that follows it.
private def repeatHeader (w : Bits) :=
  scan (fun active bit => (active && bit, if active && bit then w else []))
    (fun _ => []) true

private theorem repeatHeader_eq (w : Bits) (k n : ℕ) (b : Bits) :
    repeatHeader w (encodeKG k n b) = (List.replicate k w).flatten := by
  have stop (r : Bits) :
      scan (fun active bit => (active && bit, if active && bit then w else []))
        (fun _ => []) false r = [] := by
    induction r <;> simp_all [scan]
  induction k with
  | zero => exact stop (List.replicate n true ++ false :: b)
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, ← ih]
    rfl

-- One clause with k occurrences gives a pair table on exactly k vertices.
private def sample (x : Bits) :=
  [true, false] ++ (repeatHeader [true] x ++ ([false] ++ repeatHeader (encodeLit (0, true)) x))

private theorem sample_eq (k n : ℕ) (b : Bits) :
    sample (encodeKG k n b) = encodeCNF [List.replicate k (0, true)] := by
  simp [sample, repeatHeader_eq, encodeCNF, encodeClause, List.flatMap_replicate]

-- Keep the unary vertex count and set every subsequent adjacency bit.
private def fill := scan (fun before bit => (before && bit, [!before || bit]))
  (fun _ => []) true

private theorem fill_eq (k : ℕ) (b : Bits) :
    fill (List.replicate k true ++ false :: b) =
      List.replicate k true ++ false :: List.replicate b.length true := by
  have tail : scan (fun before bit => (before && bit, [!before || bit]))
      (fun _ => []) false b = List.replicate b.length true := by
    induction b <;> simp_all [scan, List.replicate_succ]
  induction k with
  | zero => exact congrArg (false :: ·) tail
  | succ k ih => exact congrArg (true :: ·) ih

private def completeCode (x : Bits) :=
  [false] ++ fill (reduceClique (sample x)).tail.tail

private theorem completeCode_eq (k n : ℕ) (b : Bits) :
    completeCode (encodeKG k n b) = encodeKG 0 k (List.replicate (pairs k).length true) := by
  let φ := [List.replicate k (0, true)]
  have count : (occs φ).length = k := by
    simpa [φ] using congrArg List.length (EmitClique.occs_snd φ)
  rw [completeCode, sample_eq, reduceClique, decodeCNF_encodeCNF]
  change [false] ++ fill (List.replicate (occs φ).length true ++ false :: cliqueBits φ) = _
  rw [fill_eq, cliqueBits, List.length_map, count]
  rfl

private theorem completeEdges (k : ℕ) :
    edgesOfBits k (List.replicate (pairs k).length true) = pairs k := by
  unfold edgesOfBits Cslib.Complexity.DensestKSubgraph.Internal.markedEdges
  generalize pairs k = es
  induction es <;> simp_all [List.replicate_succ]

private def assemble (y z : Bits) : Bits :=
  let n := firstFrame y
  let es := firstFrame (afterFrame y)
  let k := firstFrame (afterFrame (afterFrame y))
  if y.isEmpty then [] else if decide (decodeNat n < decodeNat k) then []
  else delimit n ++ (delimit es ++ (delimit n ++ firstFrame (afterFrame z)))

private def reduce (x : Bits) :=
  assemble (cliqueToDensest x) (cliqueToDensest (completeCode x))

private theorem polyReduce : IsPolyTime reduce := by
  have hr (w : Bits) : IsPolyTime (repeatHeader w) := polyScan _ _ _
  have hs : IsPolyTime sample := polyAppend (polyConst _) (polyAppend (hr _)
    (polyAppend (polyConst _) (hr _)))
  have hc : IsPolyTime completeCode := polyAppend (polyConst _)
    ((((hs.comp isPolyTime_reduceClique).comp polyTail).comp polyTail).comp
      (show IsPolyTime fill from polyScan _ _ _))
  have hy := isPolyTime_cliqueToDensest
  have hn := hy.comp polyFirstFrame
  have ht := hy.comp polyAfterFrame
  have hp := ((hc.comp hy).comp polyAfterFrame).comp polyFirstFrame
  exact polyIte (hy.comp polyIsEmpty) (polyConst [])
    (polyIte (polyNatLt hn ((ht.comp polyAfterFrame).comp polyFirstFrame)) (polyConst [])
      (polyPack hn (polyPack (ht.comp polyFirstFrame) (polyPack hn hp))))

private theorem assemble_eq (n k : ℕ) (b : Bits) :
    assemble (bitEncode (n, edgesOfBits n b, k, k.choose 2))
      (bitEncode (k, pairs k, 0, 0)) =
      if n < k then [] else bitEncode (target n k b) := by
  have ne : (delimit (encodeNat n)).isEmpty = false := by cases encodeNat n <;> rfl
  change assemble (delimit (encodeNat n) ++ (delimit (bitEncode (edgesOfBits n b)) ++
    (delimit (encodeNat k) ++ encodeNat (k.choose 2))))
    (delimit (encodeNat k) ++ (delimit (bitEncode (pairs k)) ++
      (delimit (encodeNat 0) ++ encodeNat 0))) = _
  simp only [assemble, List.isEmpty_append, ne, Bool.false_and, Bool.false_eq_true, ite_false,
    firstFrame_delimit, afterFrame_delimit, decode_encodeNat, decide_eq_true_eq]
  rfl

private theorem correct (x : Bits) :
    cliqueDec x = partitionIntoIsomorphicSubgraphsDec (reduce x) := by
  have reject : partitionIntoIsomorphicSubgraphsDec [] = false := rfl
  have empty (z : Bits) : assemble [] z = [] := rfl
  unfold reduce cliqueDec
  cases hx : decodeKG x with
  | none =>
    rw [kgDec_of_decodeKG_eq_none hx, cliqueToDensest, hx]
    rfl
  | some data =>
    obtain ⟨k, n, b⟩ := data
    rw [decodeKG_eq_some_iff] at hx
    subst x
    rw [Bool.eq_iff_iff, kgDec_encodeKG_eq_true, completeCode_eq]
    unfold cliqueToDensest
    rw [decodeKG_encodeKG, decodeKG_encodeKG]
    by_cases hb : b.length = (pairs n).length
    · simp only [hb, true_and, List.length_replicate, ite_true, completeEdges, Nat.choose_zero_succ,
        assemble_eq]
      split
      · rename_i h
        rw [reject]
        simp only [Bool.false_eq_true, iff_false]
        rintro ⟨s, _, hs⟩
        exact h.not_ge (by simpa [hs] using s.card_le_univ)
      · rename_i h
        rw [partitionIntoIsomorphicSubgraphsDec, bitDecode_bitEncode]
        simp only [decide_eq_true_eq, valid (le_of_not_gt h), true_and,
          packing_iff (le_of_not_gt h), host_eq hb]
        rfl
    · simp [hb, empty, reject]

end Helpers

/-- **SAT reduces to PARTITION INTO ISOMORPHIC SUBGRAPHS, in the non-induced (`H`-factor) form,.**
The reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Kirkpatrick and Hell (1978, 1983); Garey and Johnson
(1979), p. 193, comment to [GT12]. -/
public theorem satDec_polyManyOneRed_partitionIntoIsomorphicSubgraphs :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec partitionIntoIsomorphicSubgraphsDec
    :=
  Cslib.Complexity.Karp.satDec_polyManyOneRed_cliqueDec.trans ⟨reduce, polyReduce, correct⟩

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoIsomorphicSubgraphs
