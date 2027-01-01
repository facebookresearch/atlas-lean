/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ClusteringSumOfDistancesDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import CSLibExt.Complexity.NPComplete.ClusteringDefs
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.FlatMapRange
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# SAT reduces to CLUSTERING with the sum of within-cluster distances

In `satDec_polyManyOneRed_clusteringSumOfDistances`, an edge of a graph costs two
when its endpoints share a cluster. A budget of one thus enforces a proper coloring.
Three added isolated points allow all three clusters to be nonempty.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ClusteringSumOfDistances

open MetaMathlibExt.Complexity.NPComplete.Clustering (ClusteringInstance)

section Helpers

open Cslib.Complexity (IsPolyTime)
open Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyDelimit)
open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize)
open Computability (decodeNat decode_encodeNat)
open GraphColoring.Hardness (convF_encodeE gad gad_good colorable_target_iff reduceCol_range)
open GraphColoring.Transducer (convF isPolyTime_convF)

private abbrev Bits := List Bool

private def edgeMatch (indices pair : Bits) : Bool :=
  let a := decodeNat (firstFrame indices)
  let b := decodeNat (afterFrame indices)
  let u := decodeNat (firstFrame pair)
  let v := decodeNat (afterFrame pair)
  (decide (a = u) && decide (b = v)) || (decide (a = v) && decide (b = u))

private theorem polyEdgeMatch : IsPolyTime (fun x => edgeMatch (firstFrame x) (afterFrame x)) :=
  let a := polyFirstFrame.comp polyFirstFrame
  let b := polyFirstFrame.comp polyAfterFrame
  let u := polyAfterFrame.comp polyFirstFrame
  let v := polyAfterFrame.comp polyAfterFrame
  MetaMathlibExt.ComplexityTheory.IsPolyTime.combine Bool.or
    (MetaMathlibExt.ComplexityTheory.IsPolyTime.combine Bool.and (polyNatEq a u) (polyNatEq b v))
    (MetaMathlibExt.ComplexityTheory.IsPolyTime.combine Bool.and (polyNatEq a v) (polyNatEq b u))

private def penalty (edges : Bits) (a b : ℕ) : ℕ :=
  if a = b then 0 else if anyF edgeMatch (bitEncode (a, b)) edges then 2 else 0

private theorem penalty_encode (es : List (ℕ × ℕ)) (a b : ℕ) :
    penalty (bitEncode es) a b =
      if a ≠ b ∧ ((a, b) ∈ es ∨ (b, a) ∈ es) then 2 else 0 := by
  have hm (u v : ℕ) : edgeMatch (bitEncode (a, b)) (bitEncode (u, v)) =
      decide ((a, b) = (u, v) ∨ (b, a) = (u, v)) := by
    change edgeMatch (delimit (bitEncode a) ++ bitEncode b)
      (delimit (bitEncode u) ++ bitEncode v) = _
    apply Bool.eq_iff_iff.mpr
    simp only [edgeMatch, firstFrame_delimit, afterFrame_delimit, BinaryNatEncoding.bitEncode_nat,
      decode_encodeNat, Prod.mk.injEq, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    simp only [and_comm]
  have ha : anyF edgeMatch (bitEncode (a, b)) (bitEncode es) = true ↔
      (a, b) ∈ es ∨ (b, a) ∈ es := by
    change (match undelimitBlocks (((es.map bitEncode).map delimit).flatten) with
      | some bs => bs.any (edgeMatch (bitEncode (a, b)))
      | none => false) = true ↔ _
    simp only [undelimitBlocks_flatten_delimit, List.any_map, Function.comp_def]
    have hs (e : ℕ × ℕ) := hm e.1 e.2
    simp only [hs, List.any_eq_true, decide_eq_true_eq]
    exact ⟨fun ⟨e, he, h⟩ => h.elim (fun h' => Or.inl (h' ▸ he))
      (fun h' => Or.inr (h' ▸ he)),
      fun h => h.elim (fun he => ⟨_, he, Or.inl rfl⟩) (fun he => ⟨_, he, Or.inr rfl⟩)⟩
  simp only [penalty, ha]
  split_ifs <;> simp_all

private def order (x : Bits) : ℕ := 3 * x.length + 3

private def edgeCode (x : Bits) : Bits := firstFrame (afterFrame (convF x))

private def instanceOf (m : ℕ) (edges : Bits) : ClusteringInstance :=
  ((List.range (m + 3)).map fun a => (List.range (m + 3)).map (penalty edges a), 3, 1)

private theorem polyOrder : IsPolyTime (fun x => List.replicate (order x) false) := by
  convert polySize (Polynomial.C 3 * Polynomial.X + Polynomial.C 3) using 2 with x
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  rfl

private theorem polyEdgeCode : IsPolyTime edgeCode :=
  (isPolyTime_convF.comp polyAfterFrame).comp polyFirstFrame

private theorem polyLength : IsPolyTime (fun x : Bits => bitEncode x.length) := by
  convert CardinalitySubsetSum.polyFramedLength.comp polyFirstFrame using 2 with x
  change bitEncode x.length = firstFrame (delimit (bitEncode x.length))
  simpa only [List.append_nil] using (firstFrame_delimit (bitEncode x.length) []).symm

private theorem polyCell {s a b : Bits → Bits} (hs : IsPolyTime s) (ha : IsPolyTime a)
    (hb : IsPolyTime b) :
    IsPolyTime (fun x => delimit (bitEncode (if decodeNat (a x) = decodeNat (b x) then 0
      else if anyF edgeMatch (delimit (a x) ++ b x) (s x) then 2 else (0 : ℕ)))) := by
  have ht := polyAnyF polyEdgeMatch (polyPack ha hb) hs
  convert polyIte (polyNatEq ha hb) (polyConst (delimit (bitEncode (0 : ℕ))))
    (polyIte ht (polyConst (delimit (bitEncode (2 : ℕ)))) (polyConst (delimit (bitEncode (0 : ℕ)))))
    using 2 with x
  simp only [decide_eq_true_eq]
  split_ifs <;> rfl

private def row (x : Bits) (a : ℕ) : Bits :=
  delimit ((List.range (order x)).flatMap fun b =>
    delimit (bitEncode (penalty (edgeCode x) a b)))

private theorem polyRow : IsPolyTime (fun x => row (afterFrame x) (firstFrame x).length) := by
  apply IsPolyTime.comp _ polyDelimit
  apply polyFlatMapRange (polyAfterFrame.comp polyOrder)
  have hs := (polyAfterFrame.comp polyAfterFrame).comp polyEdgeCode
  have ha := (polyAfterFrame.comp polyFirstFrame).comp polyLength
  have hb := polyFirstFrame.comp polyLength
  have h := polyCell hs ha hb
  change IsPolyTime (fun x => delimit (bitEncode (if
      decodeNat (bitEncode (firstFrame (afterFrame x)).length) =
      decodeNat (bitEncode (firstFrame x).length) then 0 else if
      anyF edgeMatch (bitEncode ((firstFrame (afterFrame x)).length, (firstFrame x).length))
        (edgeCode (afterFrame (afterFrame x))) then 2 else (0 : ℕ)))) at h
  simpa only [penalty, BinaryNatEncoding.bitEncode_nat, decode_encodeNat] using h

private def assemble (x : Bits) : Bits := bitEncode (instanceOf (3 * x.length) (edgeCode x))

private theorem polyAssemble : IsPolyTime assemble := by
  have h := polyPack (polyFlatMapRange polyOrder polyRow)
    (polyConst (bitEncode ((3, 1) : ℕ × ℕ)))
  convert h using 2 with x
  change delimit (bitEncode ((List.range (order x)).map fun a =>
    (List.range (order x)).map (penalty (edgeCode x) a))) ++ bitEncode ((3, 1) : ℕ × ℕ) =
    delimit ((List.range (order x)).flatMap (row x)) ++ bitEncode ((3, 1) : ℕ × ℕ)
  simp only [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, List.flatMap_map]
  rfl

private theorem matrixLength (m : ℕ) (edges : Bits) :
    (instanceOf m edges).1.length = m + 3 := by
  simp [instanceOf]

private theorem distance_instance (m : ℕ) (edges : Bits) {a b : ℕ}
    (ha : a < m + 3) (hb : b < m + 3) :
    Clustering.distance (instanceOf m edges) a b = penalty edges a b := by
  simp [Clustering.distance, instanceOf, List.getD_eq_getElem?_getD,
    List.getElem?_range ha, List.getElem?_range hb]

private theorem wellFormed_instance (m : ℕ) (es : List (ℕ × ℕ)) :
    Clustering.WellFormed (instanceOf m (bitEncode es)) := by
  refine ⟨?_, ?_, ?_, Nat.zero_lt_succ _, Nat.zero_lt_succ _⟩
  · intro r hr
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hr
    simp [matrixLength]
  · intro a ha b hb
    rw [matrixLength] at ha hb
    rw [distance_instance _ _ ha hb, distance_instance _ _ hb ha, penalty_encode, penalty_encode]
    simp only [ne_comm, or_comm]
  · intro a ha
    rw [matrixLength] at ha
    simp [distance_instance _ _ ha ha, penalty]

private theorem feasible_iff (m : ℕ) (es : List (ℕ × ℕ))
    (hes : ∀ e ∈ es, e.1 < m ∧ e.2 < m ∧ e.1 ≠ e.2) :
    ClusteringSumOfDistancesFeasible (instanceOf m (bitEncode es)) ↔
      ∃ c, ColProper c es := by
  unfold ClusteringSumOfDistancesFeasible
  have hp (x y : Fin (instanceOf m (bitEncode es)).1.length) :
      Clustering.distance (instanceOf m (bitEncode es)) x y =
        if (x : ℕ) ≠ y ∧ (((x : ℕ), (y : ℕ)) ∈ es ∨ ((y : ℕ), (x : ℕ)) ∈ es)
        then 2 else 0 := by
    rw [distance_instance, penalty_encode]
    · simpa only [matrixLength] using x.isLt
    · simpa only [matrixLength] using y.isLt
  constructor
  · rintro ⟨c, _, hsum⟩
    change Fin (instanceOf m (bitEncode es)).1.length → Fin 3 at c
    refine ⟨fun a => if h : a < (instanceOf m (bitEncode es)).1.length then c ⟨a, h⟩ else 0,
      fun e he => ?_⟩
    obtain ⟨ha, hb, hne⟩ := hes e he
    have ha' : e.1 < (instanceOf m (bitEncode es)).1.length := by rw [matrixLength]; omega
    have hb' : e.2 < (instanceOf m (bitEncode es)).1.length := by rw [matrixLength]; omega
    let x : Fin (instanceOf m (bitEncode es)).1.length := ⟨e.1, ha'⟩
    let y : Fin (instanceOf m (bitEncode es)).1.length := ⟨e.2, hb'⟩
    change (if h : e.1 < (instanceOf m (bitEncode es)).1.length then c ⟨e.1, h⟩ else 0) ≠
      (if h : e.2 < (instanceOf m (bitEncode es)).1.length then c ⟨e.2, h⟩ else 0)
    rw [dite_eq_left ha', dite_eq_left hb']
    change c x ≠ c y
    intro hxy
    let block (j : Fin 3) := Finset.univ.filter (fun z => c z = j)
    let d (u v : Fin (instanceOf m (bitEncode es)).1.length) :=
      Clustering.distance (instanceOf m (bitEncode es)) u v
    have hx : x ∈ block (c x) := by simp [block]
    have hy : y ∈ block (c x) := by simp [block, hxy]
    have hdist : d x y = 2 := by
      change Clustering.distance (instanceOf m (bitEncode es)) x y = 2
      rw [hp]
      exact ite_eq_left ⟨hne, Or.inl he⟩
    have hcost : d x y ≤ 1 := calc
      d x y ≤ ∑ v ∈ block (c x), d x v :=
        Finset.single_le_sum (f := d x) (fun _ _ => Nat.zero_le _) hy
      _ ≤ ∑ u ∈ block (c x), ∑ v ∈ block (c x), d u v :=
        Finset.single_le_sum (f := fun u => ∑ v ∈ block (c x), d u v)
          (fun _ _ => Nat.zero_le _) hx
      _ ≤ ∑ j : Fin 3, ∑ u ∈ block j, ∑ v ∈ block j, d u v :=
        Finset.single_le_sum (f := fun j => ∑ u ∈ block j, ∑ v ∈ block j, d u v)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ (c x))
      _ ≤ 1 := hsum
    rw [hdist] at hcost
    exact (by decide : ¬ 2 ≤ 1) hcost
  · rintro ⟨f, hf⟩
    let c (x : Fin (instanceOf m (bitEncode es)).1.length) : Fin 3 :=
      if x.val < m then f x.val else ⟨x.val - m, by
        have hx : x.val < m + 3 := by simpa only [matrixLength] using x.isLt
        omega⟩
    refine ⟨c, ?_, ?_⟩
    · intro j
      have hj : j.val < 3 := j.isLt
      refine ⟨⟨m + j.val, by rw [matrixLength]; omega⟩, ?_⟩
      apply Fin.ext
      simp [c]
    · have hz (j : Fin 3) (x y : Fin (instanceOf m (bitEncode es)).1.length)
          (hx : x ∈ Finset.univ.filter (fun z => c z = j))
          (hy : y ∈ Finset.univ.filter (fun z => c z = j)) :
          Clustering.distance (instanceOf m (bitEncode es)) x y = 0 := by
        have hc : c x = c y :=
          ((Finset.mem_filter.mp hx).2).trans ((Finset.mem_filter.mp hy).2).symm
        rw [hp]
        split
        · rename_i h
          rcases h.2 with h | h
          · obtain ⟨ha, hb, _⟩ := hes _ h
            exact (hf _ h (by simpa [c, ha, hb] using hc)).elim
          · obtain ⟨hb, ha, _⟩ := hes _ h
            exact (hf _ h (by simpa [c, ha, hb] using hc.symm)).elim
        · rfl
      have hsum (j : Fin 3) : (∑ x ∈ Finset.univ.filter (fun z => c z = j),
          ∑ y ∈ Finset.univ.filter (fun z => c z = j),
            Clustering.distance (instanceOf m (bitEncode es)) x y) = 0 :=
        Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => hz j x y hx hy
      change (∑ j : Fin 3, ∑ x ∈ Finset.univ.filter (fun z => c z = j),
        ∑ y ∈ Finset.univ.filter (fun z => c z = j),
          Clustering.distance (instanceOf m (bitEncode es)) x y) ≤ 1
      rw [Finset.sum_eq_zero fun j _ => hsum j]
      decide

private theorem reduction :
    Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec clusteringSumOfDistancesDec := by
  refine ⟨assemble ∘ reduceCol, isPolyTime_reduceCol.comp polyAssemble, fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := reduceCol_range x
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, hx]
  have he : edgeCode (encodeE n es) = bitEncode (gad n es) := by
    rw [edgeCode, convF_encodeE]
    change firstFrame (afterFrame (delimit (bitEncode (n + 3 * es.length)) ++
      (delimit (bitEncode (gad n es)) ++ bitEncode (3 : ℕ)))) = _
    simp
  have hlen (edges : List (ℕ × ℕ)) : edges.length ≤ (edgeBits edges).length := by
    induction edges with
    | nil => exact Nat.zero_le _
    | cons e edges ih =>
      change edges.length + 1 ≤ ((List.replicate e.1 true ++
        false :: (List.replicate e.2 true ++ [false])) ++ edgeBits edges).length
      simp only [List.length_append, List.length_cons, List.length_replicate, List.length_nil]
      omega
  have hm : n + 3 * es.length ≤ 3 * (encodeE n es).length := by
    rw [encodeE_eq, List.length_append, List.length_replicate, List.length_cons]
    have := hlen es
    omega
  have hb' : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  obtain ⟨-, hg⟩ := gad_good n es n le_rfl hb'
  have ht : ∀ e ∈ gad n es, e.1 < n + 3 * es.length ∧ e.2 < n + 3 * es.length ∧ e.1 ≠ e.2 :=
    fun e he => ⟨(hg e he).2.1, (hg e he).2.2.1, (hg e he).2.2.2.1⟩
  apply Bool.eq_iff_iff.mpr
  rw [col3Dec_encodeE_eq_true, assemble, he]
  simp only [clusteringSumOfDistancesDec, bitDecode_bitEncode, decide_eq_true_eq,
    wellFormed_instance, true_and, feasible_iff _ _ (fun e he =>
      ⟨(ht e he).1.trans_le hm, (ht e he).2.1.trans_le hm, (ht e he).2.2⟩)]
  rw [and_iff_right hb', ← colorable_iff_exists_colProper ht]
  exact (colorable_target_iff hb).symm

end Helpers

/-- **SAT reduces to CLUSTERING with the sum of within-cluster distances.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [MS9], comment; Brucker (1978).
-/
public theorem satDec_polyManyOneRed_clusteringSumOfDistances :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec clusteringSumOfDistancesDec :=
  reduction

end MetaMathlibExt.Complexity.NPComplete.ClusteringSumOfDistances
