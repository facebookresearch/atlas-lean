/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SetCoverDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Karp.Clique
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.FlatMapRange
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Combinatorics.SimpleGraph.VertexCover
import Mathlib.Data.Fintype.Card

/-!
# VERTEX COVER reduces to SET COVER

This module proves `vertexCoverDec_polyManyOneRed_setCover`: VERTEX COVER reduces to SET COVER.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SetCover

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.FrameMap (frameMarks frameMarks_frames marksStep)
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
  (edgesOfBits cliqueToDensest edge_increasing mem_edges)
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction (isPolyTime_cliqueToDensest)
open MetaMathlibExt.Complexity.NPComplete.CardinalitySubsetSum (polyFramedLength)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)

/-! ### The set system of a graph -/

-- The positions of the edges of `es` that have `v` as an endpoint.
private def incident (es : List (ℕ × ℕ)) (v : ℕ) : List ℕ :=
  (List.range es.length).flatMap fun j =>
    if decide ((es.getD j (0, 0)).1 = v) || decide ((es.getD j (0, 0)).2 = v) then [j] else []

-- The SET COVER instance of the edge list `es` with the sets of the numbers below `N` and bound
-- `k`: the universe is the list of edges of the graph, and each vertex contributes the set of the
-- positions of the edges at it. Numbers that are not vertices touch no edge and give empty sets,
-- which never help to cover.
private def instanceOf (N k : ℕ) (es : List (ℕ × ℕ)) : SetCoverInstance :=
  (es.length, (List.range N).map (incident es), k)

private theorem mem_incident {es : List (ℕ × ℕ)} {v j : ℕ} :
    j ∈ incident es v ↔ ∃ h : j < es.length, es[j].1 = v ∨ es[j].2 = v := by
  simp only [incident, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨i, hi, hj⟩
    split_ifs at hj with h
    · obtain rfl := List.mem_singleton.mp hj
      rw [List.getD_eq_getElem _ _ hi] at h
      exact ⟨hi, by simpa using h⟩
    · simp at hj
  · rintro ⟨hj, h⟩
    refine ⟨j, hj, ?_⟩
    rw [List.getD_eq_getElem _ _ hj]
    rcases h with h | h <;> simp [h]

private theorem wellFormed_instanceOf (N k : ℕ) (es : List (ℕ × ℕ)) :
    WellFormed (instanceOf N k es) := by
  intro s hs
  obtain ⟨v, -, rfl⟩ := List.mem_map.mp hs
  refine ⟨List.nodup_flatMap.mpr ⟨fun j _ => by split <;> simp, ?_⟩,
    fun j hj => (mem_incident.mp hj).1⟩
  exact List.nodup_range.imp fun {i j} hij => by
    simp only [Function.onFun]
    split <;> split <;> simp [Ne.symm hij]

-- For `k` at most the number `n` of vertices and `N ≥ n` sets, covers by at most `k` sets
-- correspond to vertex covers of exactly `k` vertices. The edge list `es` lists the edges of the
-- graph, each once, as increasing pairs. The sets of a vertex cover of exactly `k` vertices cover
-- every edge; conversely, the vertices whose sets form a cover by at most `k` sets meet every edge,
-- and they can be padded to exactly `k` vertices because `k ≤ n`.
private theorem feasible_iff {n N k : ℕ} {bits : List Bool} {es : List (ℕ × ℕ)}
    (hinc : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n)
    (hmem : ∀ u v, u < v → v < n → ((u, v) ∈ es ↔ adjBits n bits u v = true)) (hk : k ≤ n)
    (hN : n ≤ N) :
    SetCoverFeasible (instanceOf N k es) ↔
      ∃ s : Finset (Fin n), s.card = k ∧ (toGraph n bits).IsVertexCover (s : Set (Fin n)) := by
  -- Each listed edge joins two adjacent vertices.
  have hedge (j : ℕ) (hj : j < es.length) : ∃ (h₁ : es[j].1 < n) (h₂ : es[j].2 < n),
      (toGraph n bits).Adj ⟨es[j].1, h₁⟩ ⟨es[j].2, h₂⟩ := by
    have hj' : es[j] ∈ es := List.getElem_mem hj
    obtain ⟨hlt, hn⟩ := hinc _ hj'
    exact ⟨hlt.trans hn, hn, fun h => hlt.ne (congrArg Fin.val h), (hmem _ _ hlt hn).mp hj'⟩
  -- Each pair of adjacent vertices is a listed edge, in one of its two orientations.
  have hindex (a b : Fin n) (hab : (toGraph n bits).Adj a b) : ∃ j, ∃ hj : j < es.length,
      (es[j].1 = a ∧ es[j].2 = b) ∨ (es[j].1 = b ∧ es[j].2 = a) := by
    obtain ⟨hne, hbit⟩ := hab
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
    · obtain ⟨j, hj, he⟩ := List.getElem_of_mem ((hmem _ _ h b.isLt).mpr hbit)
      exact ⟨j, hj, Or.inl (by simp [he])⟩
    · obtain ⟨j, hj, he⟩ :=
        List.getElem_of_mem ((hmem _ _ h a.isLt).mpr (by rwa [adjBits_comm]))
      exact ⟨j, hj, Or.inr (by simp [he])⟩
  constructor
  · rintro ⟨sub, hsub, hlen, hcov⟩
    obtain ⟨l, hl, rfl⟩ := List.sublist_map_iff.mp hsub
    let s₀ : Finset (Fin n) := Finset.univ.filter fun a => (a : ℕ) ∈ l
    have hcard : s₀.card ≤ k := by
      have h₁ : s₀.card ≤ l.toFinset.card :=
        Finset.card_le_card_of_injOn (fun a => (a : ℕ))
          (fun a ha => by simpa [s₀] using ha) (fun a _ b _ h => Fin.ext h)
      have h₂ := List.toFinset_card_of_nodup (List.nodup_range.sublist hl)
      have h₃ : (l.map (incident es)).length = l.length := List.length_map ..
      change (l.map (incident es)).length ≤ k at hlen
      omega
    obtain ⟨s, hs₀, hs⟩ := Finset.exists_superset_card_eq hcard (by simpa using hk)
    refine ⟨s, hs, fun a b hab => ?_⟩
    obtain ⟨j, hj, hab'⟩ := hindex a b hab
    obtain ⟨S, hS, hjS⟩ := hcov j hj
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hS
    obtain ⟨hj', hw'⟩ := mem_incident.mp hjS
    have hwab : w = a ∨ w = b := by
      rcases hab' with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rcases hw' with h | h <;> omega
    rcases hwab with rfl | rfl
    · exact Or.inl (Finset.mem_coe.mpr (hs₀ (by simpa [s₀] using hw)))
    · exact Or.inr (Finset.mem_coe.mpr (hs₀ (by simpa [s₀] using hw)))
  · rintro ⟨s, hs, hcov⟩
    let T : Finset ℕ := s.map Fin.valEmbedding
    let l := (List.range N).filter fun v => decide (v ∈ T)
    have hl (v : ℕ) : v ∈ l ↔ v ∈ T := by
      simp only [l, List.mem_filter, List.mem_range, decide_eq_true_eq, and_iff_right_iff_imp]
      intro hv
      obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hv
      exact a.isLt.trans_le hN
    have hvert (a : Fin n) (ha : a ∈ s) : (a : ℕ) ∈ l :=
      (hl a).mpr (Finset.mem_map_of_mem _ ha)
    refine ⟨l.map (incident es), List.filter_sublist.map _, ?_, fun j hj => ?_⟩
    · have hT : l.toFinset = T := Finset.ext fun v => by simpa using hl v
      change (l.map (incident es)).length ≤ k
      rw [List.length_map, ← List.toFinset_card_of_nodup (List.nodup_range.filter _), hT,
        Finset.card_map, hs]
    · obtain ⟨h₁, h₂, hadj⟩ := hedge j hj
      rcases hcov hadj with h | h
      · exact ⟨_, List.mem_map_of_mem (hvert _ h), mem_incident.mpr ⟨hj, Or.inl rfl⟩⟩
      · exact ⟨_, List.mem_map_of_mem (hvert _ h), mem_incident.mpr ⟨hj, Or.inr rfl⟩⟩

/-! ### The bit-level map -/

-- Every bit replaced by `false`.
private def blank : List Bool → List Bool :=
  scan (fun (_ : Unit) _ => ((), [false])) (fun _ => []) ()

private theorem blank_eq (w : List Bool) : blank w = List.replicate w.length false := by
  induction w with | nil => rfl | cons b w ih => exact congrArg (List.cons false) ih

-- The edge list of the parsed input.
private def edgeWord (x : List Bool) : List Bool := firstFrame (afterFrame (cliqueToDensest x))

-- Whether the edge encoded by `e` has the vertex encoded by `w` as an endpoint.
private def touches (e w : List Bool) : Bool :=
  decide (decodeNat (firstFrame e) = decodeNat w) || decide (decodeNat (afterFrame e) = decodeNat w)

-- The element `j` of the set of the vertex `v`, present when the edge at position `j` touches
-- `v`.
private def member (x : List Bool) (v j : ℕ) : List Bool :=
  if touches (frameAt (encodeNat j) (edgeWord x)) (encodeNat v) then delimit (encodeNat j) else []

-- The set of the vertex `v`.
private def setOf (x : List Bool) (v : ℕ) : List Bool :=
  (List.range (frameMarks (edgeWord x)).length).flatMap (member x v)

-- The sets of the numbers below the length of the input, one frame each.
private def setsOf (x : List Bool) : List Bool :=
  (List.range x.length).flatMap fun v => delimit (setOf x v)

-- A parsed instance `(n, E, k)` with `k ≤ n` goes to `(|E|, sets, k)`; anything else to `[]`.
-- The input is parsed by the CLIQUE-to-DENSEST-k-SUBGRAPH conversion, which already lists the
-- edges of the graph. Two nested loops over unary counters write the sets: one set for each number
-- below the length of the input, which bounds the number of vertices, and one test for each edge.
-- When `k` exceeds the number of vertices there is no vertex cover of exactly `k` vertices, and the
-- output is a no-instance.
private def reduce (x : List Bool) : List Bool :=
  let y := cliqueToDensest x
  if y.isEmpty then []
  else if decide (decodeNat (firstFrame y) < decodeNat (firstFrame (afterFrame (afterFrame y))))
    then []
  else delimit (encodeNat (frameMarks (edgeWord x)).length) ++
    (delimit (setsOf x) ++ firstFrame (afterFrame (afterFrame y)))

/-! ### The map is polynomial-time -/

private theorem polyIndex : IsPolyTime fun s => encodeNat (firstFrame s).length := by
  have h := (polyFirstFrame.comp polyFramedLength).comp polyFirstFrame
  convert h using 1
  funext s
  simpa using (firstFrame_delimit (encodeNat (firstFrame s).length) []).symm

private theorem polyEdgeWord : IsPolyTime edgeWord :=
  isPolyTime_cliqueToDensest.comp (polyAfterFrame.comp polyFirstFrame)

private theorem polyBlank : IsPolyTime blank := polyScan _ _ ()

-- The element test on `delimit j ++ (delimit v ++ x)`, for unary `j` and `v`.
private theorem polyMember :
    IsPolyTime fun t => member (afterFrame (afterFrame t)) (firstFrame (afterFrame t)).length
      (firstFrame t).length := by
  have he : IsPolyTime fun t =>
      frameAt (encodeNat (firstFrame t).length) (edgeWord (afterFrame (afterFrame t))) :=
    polyFrameAt polyIndex ((polyAfterFrame.comp polyAfterFrame).comp polyEdgeWord)
  have hv : IsPolyTime fun t => encodeNat (firstFrame (afterFrame t)).length :=
    polyAfterFrame.comp polyIndex
  have ht := combine Bool.or (polyNatEq (he.comp polyFirstFrame) hv)
    (polyNatEq (he.comp polyAfterFrame) hv)
  exact polyIte ht (polyIndex.comp polyDelimit) (polyConst [])

-- The set of a vertex on `delimit v ++ x`, for unary `v`.
private theorem polySetOf : IsPolyTime fun s => setOf (afterFrame s) (firstFrame s).length := by
  have hn : IsPolyTime fun s =>
      List.replicate (frameMarks (edgeWord (afterFrame s))).length false := by
    have h := ((polyAfterFrame.comp polyEdgeWord).comp
      (show IsPolyTime frameMarks from polyScan _ _ _)).comp polyBlank
    convert h using 1
    funext s
    exact (blank_eq _).symm
  exact polyFlatMapRange (n := fun s => (frameMarks (edgeWord (afterFrame s))).length)
    (f := fun s j => member (afterFrame s) (firstFrame s).length j) hn polyMember

private theorem polySetsOf : IsPolyTime setsOf := by
  have hn : IsPolyTime fun x : List Bool => List.replicate x.length false := by
    convert polyBlank using 1
    funext x
    exact (blank_eq x).symm
  exact polyFlatMapRange (n := fun x : List Bool => x.length)
    (f := fun x v => delimit (setOf x v)) hn (polySetOf.comp polyDelimit)

private theorem polyReduce : IsPolyTime reduce := by
  have hy := isPolyTime_cliqueToDensest
  have hk : IsPolyTime fun x => firstFrame (afterFrame (afterFrame (cliqueToDensest x))) :=
    hy.comp ((polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame)
  have hm : IsPolyTime fun x => encodeNat (frameMarks (edgeWord x)).length := by
    have h := ((polyEdgeWord.comp (show IsPolyTime frameMarks from polyScan _ _ _)).comp
      polyDelimit).comp polyIndex
    convert h using 1
    funext x
    simp [Function.comp_apply, show ∀ w, firstFrame (delimit w) = w from
      fun w => by simpa using firstFrame_delimit w []]
  exact polyIte (hy.comp polyIsEmpty) (polyConst [])
    (polyIte (polyNatLt (hy.comp polyFirstFrame) hk) (polyConst [])
      (polyPack hm (polyPack polySetsOf hk)))

/-! ### The map preserves the answer -/

private theorem setOf_eq {x : List Bool} {es : List (ℕ × ℕ)} (hx : edgeWord x = bitEncode es)
    (v : ℕ) : setOf x v = bitEncode (incident es v) := by
  have hdec : bitDecode (α := List (ℕ × ℕ)) (edgeWord x) = some es := by
    rw [hx, bitDecode_bitEncode]
  have hcount : (frameMarks (edgeWord x)).length = es.length := by
    rw [hx, bitEncode_eq_flatMap, List.flatMap_def,
      show es.map (fun e => delimit (bitEncode e)) = (es.map bitEncode).map delimit from
        (List.map_map ..).symm, frameMarks_frames, List.length_replicate, List.length_map]
  unfold setOf incident
  rw [hcount, bitEncode_eq_flatMap, List.flatMap_assoc]
  refine List.flatMap_congr fun j hj => ?_
  have hj' : j < es.length := List.mem_range.mp hj
  have hf := frameAt_decode hdec (j := encodeNat j) (by simpa using hj')
  simp only [Computability.decode_encodeNat] at hf
  obtain ⟨h₁, h₂⟩ := decode_pair_fields hf
  change some (decodeNat _) = some _ at h₁ h₂
  simp only [member, touches, Option.some.inj h₁, Option.some.inj h₂,
    Computability.decode_encodeNat, List.getD_eq_getElem _ _ hj', List.get_eq_getElem]
  split <;> simp

private theorem reduce_encodeKG {k n : ℕ} {bits : List Bool}
    (hb : bits.length = (pairs n).length) :
    reduce (encodeKG k n bits) = if n < k then [] else
      bitEncode (instanceOf (encodeKG k n bits).length k (edgesOfBits n bits)) := by
  have hy : cliqueToDensest (encodeKG k n bits) =
      delimit (encodeNat n) ++ (delimit (bitEncode (edgesOfBits n bits)) ++
        (delimit (encodeNat k) ++ encodeNat (k.choose 2))) := by
    simp only [cliqueToDensest, decodeKG_encodeKG, hb, ↓reduceIte]
    rfl
  have hx : edgeWord (encodeKG k n bits) = bitEncode (edgesOfBits n bits) := by
    simp [edgeWord, hy]
  have hsets : setsOf (encodeKG k n bits) =
      bitEncode ((List.range (encodeKG k n bits).length).map (incident (edgesOfBits n bits))) := by
    unfold setsOf
    rw [bitEncode_eq_flatMap, List.flatMap_map]
    exact List.flatMap_congr fun v _ => by rw [setOf_eq hx]
  have hcount : (frameMarks (edgeWord (encodeKG k n bits))).length =
      (edgesOfBits n bits).length := by
    rw [hx, bitEncode_eq_flatMap, List.flatMap_def,
      show (edgesOfBits n bits).map (fun e => delimit (bitEncode e)) =
        ((edgesOfBits n bits).map bitEncode).map delimit from (List.map_map ..).symm,
      frameMarks_frames, List.length_replicate, List.length_map]
  have hne : (delimit (encodeNat n) ++ (delimit (bitEncode (edgesOfBits n bits)) ++
      (delimit (encodeNat k) ++ encodeNat (k.choose 2)))).isEmpty = false := by
    cases encodeNat n <;> rfl
  simp only [reduce, hy, hne, Bool.false_eq_true, ↓reduceIte, firstFrame_delimit,
    afterFrame_delimit, Computability.decode_encodeNat, decide_eq_true_eq, hcount, hsets]
  split_ifs <;> rfl

private theorem reduce_correct (x : List Bool) : vertexCoverDec x = setCoverDec (reduce x) := by
  have hnil : setCoverDec [] = false := rfl
  have hdead (h : cliqueToDensest x = []) : reduce x = [] := by simp [reduce, h]
  rcases hx : decodeKG x with _ | ⟨k, n, bits⟩
  · rw [hdead (by simp [cliqueToDensest, hx]), hnil]
    exact kgDec_of_decodeKG_eq_none hx
  obtain rfl := decodeKG_eq_some_iff.mp hx
  by_cases hb : bits.length = (pairs n).length
  · rw [reduce_encodeKG hb]
    apply Bool.eq_iff_iff.mpr
    rw [vertexCoverDec, kgDec_encodeKG_eq_true, and_iff_right hb]
    split_ifs with hnk
    · refine iff_of_false ?_ (by simp [hnil])
      rintro ⟨s, hs, -⟩
      have := s.card_le_univ
      simp only [Fintype.card_fin] at this
      omega
    · simp only [setCoverDec, bitDecode_bitEncode, decide_eq_true_eq]
      rw [and_iff_right (wellFormed_instanceOf _ k _)]
      exact (feasible_iff (fun e he => edge_increasing he)
        (fun u v huv hv => mem_edges hb huv hv) (by omega) (by simp [encodeKG]; omega)).symm
  · rw [hdead (by simp [cliqueToDensest, hb]), hnil]
    exact Bool.eq_false_iff.mpr fun h => hb (kgDec_encodeKG_eq_true.mp h).1

/-- **VERTEX COVER reduces to SET COVER.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), SET COVER; R. M. Karp, "Reducibility among combinatorial problems" (1972).
-/
public theorem vertexCoverDec_polyManyOneRed_setCover :
    Cslib.Complexity.PolyManyOneRed
      Cslib.Complexity.Karp.vertexCoverDec setCoverDec :=
  ⟨reduce, polyReduce, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.SetCover
