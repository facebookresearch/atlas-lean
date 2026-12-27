/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ClusteringSumOfDiametersMemNP
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Tabulate
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fintype.BigOperators

/-!
# SAT reduces to CLUSTERING with the sum of cluster diameters

This module proves `satDec_polyManyOneRed_clusteringSumOfDiameters`: a polynomial-time many-one
reduction from SAT (`Cslib.CookLevin.satDec`) to CLUSTERING with the sum of cluster diameters
(`clusteringSumOfDiametersDec`).

The reduction is derived here. Compose the library's SAT-to-3-COLOR reduction
(`Cslib.Complexity.Karp.reduceCol`) with a polynomial-time map `toClustering` that converts a
well-formed unary graph encoding `encodeE n es` (as produced by `reduceCol`, with `3 ≤ n` and every
endpoint below `n`) into the canonical bitstring encoding of the clustering instance `(M, 3, 3)`,
where `M` is the `n × n` matrix with `0` on the diagonal, `4` on adjacent distinct pairs, and `1`
on nonadjacent distinct pairs.

* If the graph has a proper 3-coloring and `3 ≤ n`, repeatedly recoloring one vertex from a color
  class of size at least two to an unused color yields a surjective proper 3-coloring. Every cluster
  is an independent set, so its diameter is at most `1`, and the sum of the three cluster diameters
  is at most `3`.
* Conversely, in any surjective partition into `3` clusters whose diameters sum to at most `3`, no
  cluster can contain an adjacent pair (which would raise that cluster's diameter to `4`), so the
  cluster assignment is a proper 3-coloring.

On the bit-string side, two finite-state scans (`Cslib.Complexity.PolynomialEncoding.StreamScan`)
extract the unary vertex count and re-frame the unary edge pairs, and two nested calls to
`Cslib.Complexity.PolynomialEncoding.FrameLoop.polyTabulate` emit the rows and entries of `M`
directly in canonical binary form. The bit-string helpers `nZeros`, `frameEdges`, `emitEntry`,
`emitRow`, and `toClustering` are proved correct on well-formed unary encodings `encodeE n es` as
produced by `Cslib.Complexity.Karp.reduceCol`.

## References

* [M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness* ([MS9] CLUSTERING, p. 281, comment)][garey1979computers] (not read; unverified)
* [P. Brucker, *On the Complexity of Clustering Problems* (pp. 45-54)][brucker1978clustering]
  (not read; unverified)
-/

namespace MetaMathlibExt.Complexity.NPComplete.ClusteringSumOfDiameters

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open MetaMathlibExt.Complexity.NPComplete.Clustering (ClusteringInstance distance)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open Cslib.Complexity.Karp
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode)
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop

/-! ### From 3-COLOR to CLUSTERING with the sum of cluster diameters -/

private def dist (es : List (ℕ × ℕ)) (i j : ℕ) : ℕ :=
  if i = j then 0
  else if (i, j) ∈ es ∨ (j, i) ∈ es then 4
  else 1

private def distMatrix (n : ℕ) (es : List (ℕ × ℕ)) : List (List ℕ) :=
  (List.range n).map fun i => (List.range n).map fun j => dist es i j

private def clusteringInst (n : ℕ) (es : List (ℕ × ℕ)) : ClusteringInstance :=
  (distMatrix n es, 3, 3)

private theorem dist_symm (es : List (ℕ × ℕ)) (i j : ℕ) : dist es i j = dist es j i := by
  unfold dist
  by_cases h : i = j
  · subst h; simp
  · have h' : j ≠ i := Ne.symm h
    simp [h, h', or_comm]

private theorem distance_clusteringInst {n : ℕ} {es : List (ℕ × ℕ)} {i j : ℕ}
    (hi : i < n) (hj : j < n) :
    distance (clusteringInst n es) i j = dist es i j := by
  simp [distance, clusteringInst, distMatrix, hi, hj]

private theorem wellFormed_clusteringInst (n : ℕ) (es : List (ℕ × ℕ)) :
    Clustering.WellFormed (clusteringInst n es) := by
  refine ⟨?_, ?_, ?_, Nat.zero_lt_succ 2, Nat.zero_lt_succ 2⟩
  · intro row hrow
    simp only [clusteringInst, distMatrix, List.mem_map, List.mem_range] at hrow
    obtain ⟨i, _, rfl⟩ := hrow
    simp [clusteringInst, distMatrix]
  · intro x hx y hy
    simp only [clusteringInst, distMatrix, List.length_map, List.length_range] at hx hy
    rw [distance_clusteringInst hx hy, distance_clusteringInst hy hx, dist_symm]
  · intro x hx
    simp only [clusteringInst, distMatrix, List.length_map, List.length_range] at hx
    rw [distance_clusteringInst hx hx]
    simp [dist]

private theorem exists_surjective_coloring {n k : ℕ} {G : SimpleGraph (Fin n)} (hkn : k ≤ n)
    (c : G.Coloring (Fin k)) :
    ∃ f : Fin n → Fin k, Function.Surjective f ∧ ∀ u v, G.Adj u v → f u ≠ f v := by
  have step : ∀ (m : ℕ) (f : Fin n → Fin k),
      (∀ u v, G.Adj u v → f u ≠ f v) → k - (Finset.univ.image f).card = m →
      ∃ f' : Fin n → Fin k, Function.Surjective f' ∧ ∀ u v, G.Adj u v → f' u ≠ f' v := by
    intro m
    induction m with
    | zero =>
      intro f hf hm
      have hcard : (Finset.univ : Finset (Fin k)).card ≤ (Finset.univ.image f).card := by
        simpa using Nat.le_of_sub_eq_zero hm
      have himg : Finset.univ.image f = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.subset_univ _) hcard
      refine ⟨f, fun b => ?_, hf⟩
      have hb : b ∈ Finset.univ.image f := himg.symm ▸ Finset.mem_univ b
      obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hb
      exact ⟨u, hu⟩
    | succ m ih =>
      intro f hf hm
      have hlt : (Finset.univ.image f).card < (Finset.univ : Finset (Fin k)).card := by
        simp only [Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨b, _, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      have hne_b : ∀ x : Fin n, f x ≠ b := fun x hx =>
        hb (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, hx⟩)
      have hlt_n : (Finset.univ.image f).card < (Finset.univ : Finset (Fin n)).card := by
        simp only [Finset.card_univ, Fintype.card_fin] at hlt ⊢
        omega
      obtain ⟨u, _, v, _, huv, hfv⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt_n
        (fun x _ => Finset.mem_image_of_mem f (Finset.mem_univ x))
      let f' : Fin n → Fin k := Function.update f u b
      have hf' : ∀ x y, G.Adj x y → f' x ≠ f' y := by
        intro x y hxy
        have hne : x ≠ y := G.ne_of_adj hxy
        by_cases hxu : x = u
        · subst hxu
          simp only [f', Function.update_self, Function.update_of_ne hne.symm]
          exact (hne_b y).symm
        · by_cases hyu : y = u
          · subst hyu
            simp only [f', Function.update_self, Function.update_of_ne hxu]
            exact hne_b x
          · simp only [f', Function.update_of_ne hxu, Function.update_of_ne hyu]
            exact hf x y hxy
      have himg' : Finset.univ.image f' = insert b (Finset.univ.image f) := by
        ext z
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨x, rfl⟩
          by_cases hxu : x = u
          · left; simp [f', hxu]
          · right; exact ⟨x, by simp [f', hxu]⟩
        · rintro (rfl | ⟨x, rfl⟩)
          · exact ⟨u, by simp [f']⟩
          · by_cases hxu : x = u
            · subst hxu
              exact ⟨v, by simp [f', huv.symm, hfv]⟩
            · exact ⟨x, by simp [f', hxu]⟩
      have hcard' : (Finset.univ.image f').card = (Finset.univ.image f).card + 1 := by
        rw [himg', Finset.card_insert_of_notMem hb]
      exact ih f' hf' (by omega)
  exact step (k - (Finset.univ.image c).card) c (fun _ _ h => c.valid h) rfl

private theorem feasible_clusteringInst_iff {n : ℕ} {es : List (ℕ × ℕ)} (hn : 3 ≤ n) :
    ClusteringSumOfDiametersFeasible (clusteringInst n es) ↔ (edgeGraph n es).Colorable 3 := by
  have hlen : (clusteringInst n es).1.length = n := by simp [clusteringInst, distMatrix]
  change (∃ c : Fin (clusteringInst n es).1.length → Fin 3, Function.Surjective c ∧
    ∑ j : Fin 3, diameter (clusteringInst n es) (Finset.univ.filter fun x => c x = j) ≤ 3) ↔ _
  constructor
  · rintro ⟨c, _, hsum⟩
    let c' : Fin n → Fin 3 := fun x => c (x.cast hlen.symm)
    refine ⟨SimpleGraph.Coloring.mk c' fun {x y} hadj hcol => ?_⟩
    have hxy : x ≠ y := (edgeGraph n es).ne_of_adj hadj
    have hmem : (x.val, y.val) ∈ es ∨ (y.val, x.val) ∈ es := by
      rw [edgeGraph, SimpleGraph.fromRel_adj] at hadj
      exact hadj.2
    let x' : Fin (clusteringInst n es).1.length := x.cast hlen.symm
    let y' : Fin (clusteringInst n es).1.length := y.cast hlen.symm
    let j : Fin 3 := c' x
    let S : Finset (Fin (clusteringInst n es).1.length) := Finset.univ.filter fun z => c z = j
    have hxS : x' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ x', rfl⟩
    have hyS : y' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ y', hcol.symm⟩
    have hdist : distance (clusteringInst n es) x' y' = 4 := by
      simp only [x', y', Fin.val_cast]
      rw [distance_clusteringInst x.isLt y.isLt]
      simp [dist, Fin.val_ne_of_ne hxy, hmem]
    have hle1 : distance (clusteringInst n es) x' y' ≤ diameter (clusteringInst n es) S := by
      unfold diameter
      exact le_trans
        (Finset.le_sup (f := fun z : Fin (clusteringInst n es).1.length =>
          distance (clusteringInst n es) x' z) hyS)
        (Finset.le_sup (f := fun w : Fin (clusteringInst n es).1.length =>
          S.sup fun z => distance (clusteringInst n es) w z) hxS)
    have hle2 : diameter (clusteringInst n es) S ≤
        ∑ k : Fin 3, diameter (clusteringInst n es) (Finset.univ.filter fun z => c z = k) :=
      Finset.single_le_sum (f := fun k : Fin 3 =>
        diameter (clusteringInst n es) (Finset.univ.filter fun z => c z = k))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega
  · rintro ⟨C⟩
    obtain ⟨f, hsurj, hprop⟩ := exists_surjective_coloring hn C
    let c : Fin (clusteringInst n es).1.length → Fin 3 := fun x => f (x.cast hlen)
    refine ⟨c, ?_, ?_⟩
    · intro j
      obtain ⟨x, hx⟩ := hsurj j
      exact ⟨x.cast hlen.symm, by simpa [c] using hx⟩
    · have hdiam : ∀ j : Fin 3,
          diameter (clusteringInst n es) (Finset.univ.filter fun z => c z = j) ≤ 1 := by
        intro j
        unfold diameter
        refine Finset.sup_le fun x hx => Finset.sup_le fun y hy => ?_
        have hcx : f (x.cast hlen) = j := (Finset.mem_filter.mp hx).2
        have hcy : f (y.cast hlen) = j := (Finset.mem_filter.mp hy).2
        have hxlt : x.val < n := x.isLt.trans_eq hlen
        have hylt : y.val < n := y.isLt.trans_eq hlen
        rw [distance_clusteringInst hxlt hylt]
        by_cases hxy : x.val = y.val
        · simp [dist, hxy]
        · have hnotadj : ¬(edgeGraph n es).Adj (x.cast hlen) (y.cast hlen) :=
            fun hadj => hprop _ _ hadj (hcx.trans hcy.symm)
          have hnotmem : ¬((x.val, y.val) ∈ es ∨ (y.val, x.val) ∈ es) := by
            intro hm
            apply hnotadj
            rw [edgeGraph, SimpleGraph.fromRel_adj]
            exact ⟨fun h => hxy (by simpa using congrArg Fin.val h), hm⟩
          simp [dist, hxy, hnotmem]
      calc
        ∑ j : Fin 3, diameter (clusteringInst n es) (Finset.univ.filter fun z => c z = j)
            ≤ ∑ _j : Fin 3, 1 := Finset.sum_le_sum fun j _ => hdiam j
        _ = 3 := by decide

/-! ### Finite-state scans on unary graph encodings -/

private def leadZerosStep : Bool → Bool → Bool × List Bool
  | true, true => (true, [false])
  | _, _ => (false, [])

private def nZeros : List Bool → List Bool :=
  scan leadZerosStep (fun _ => []) true

private theorem polyNZeros : IsPolyTime nZeros := polyScan _ _ _

private theorem nZeros_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    nZeros (encodeE n es) = List.replicate n false := by
  have hfalse : ∀ r : List Bool, scan leadZerosStep (fun _ => []) false r = [] := by
    intro r
    induction r with
    | nil => rfl
    | cons b r ih => cases b <;> simpa [scan, leadZerosStep] using ih
  have hrun : ∀ (k : ℕ) (r : List Bool),
      nZeros (List.replicate k true ++ false :: r) = List.replicate k false := by
    intro k r
    induction k with
    | zero => simpa [nZeros, scan, leadZerosStep] using hfalse r
    | succ k ih => simpa [nZeros, List.replicate_succ, scan, leadZerosStep] using ih
  exact hrun n (edgeBits es)

private def edgesStep : Fin 3 → Bool → Fin 3 × List Bool
  | 0, true => (0, [])
  | 0, false => (1, [])
  | 1, true => (1, [true, true, true, false])
  | 1, false => (2, [true, false])
  | 2, true => (2, [true, false])
  | 2, false => (1, [false])

private def frameEdges : List Bool → List Bool :=
  scan edgesStep (fun _ => []) 0

private theorem polyFrameEdges : IsPolyTime frameEdges := polyScan _ _ _

private def edgeFrame (e : ℕ × ℕ) : List Bool :=
  delimit (List.replicate e.1 false) ++ List.replicate e.2 false

private theorem frameEdges_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    frameEdges (encodeE n es) = ((es.map edgeFrame).map delimit).flatten := by
  have htwo : ∀ (v : ℕ) (r : List Bool),
      scan edgesStep (fun _ => []) 2 (List.replicate v true ++ false :: r) =
        delimit (List.replicate v false) ++ scan edgesStep (fun _ => []) 1 r := by
    intro v r
    induction v with
    | zero => rfl
    | succ v ih =>
      simp only [List.replicate_succ, List.cons_append, scan, edgesStep, delimit, ih,
        List.nil_append]
  have honePair : ∀ (u v : ℕ) (r : List Bool),
      scan edgesStep (fun _ => []) 1
        (List.replicate u true ++ false :: (List.replicate v true ++ false :: r)) =
        delimit (edgeFrame (u, v)) ++ scan edgesStep (fun _ => []) 1 r := by
    intro u v r
    induction u with
    | zero =>
      simp only [List.replicate_zero, List.nil_append, scan, edgesStep, edgeFrame, delimit,
        List.cons_append, htwo v r]
    | succ u ih =>
      simp only [List.replicate_succ, List.cons_append, scan, edgesStep, edgeFrame, delimit] at ih ⊢
      rw [ih]
      simp
  have honeList : ∀ (ls : List (ℕ × ℕ)),
      scan edgesStep (fun _ => []) 1 (edgeBits ls) = ((ls.map edgeFrame).map delimit).flatten := by
    intro ls
    induction ls with
    | nil => rfl
    | cons e ls ih =>
      have hbits : edgeBits (e :: ls) =
          List.replicate e.1 true ++ false ::
            (List.replicate e.2 true ++ false :: edgeBits ls) := by
        simp [edgeBits]
      rw [hbits, honePair, ih]
      simp
  have hzero : ∀ (k : ℕ) (r : List Bool),
      frameEdges (List.replicate k true ++ false :: r) = scan edgesStep (fun _ => []) 1 r := by
    intro k r
    induction k with
    | zero => rfl
    | succ k ih => simpa [frameEdges, List.replicate_succ, scan, edgesStep] using ih
  rw [encodeE_eq, hzero, honeList]

/-! ### Polynomial-time emission of the distance matrix -/

private theorem decodeNat_replicate_false_inj {a b : ℕ}
    (h : decodeNat (List.replicate a false) = decodeNat (List.replicate b false)) : a = b := by
  have he := congrArg encodeNat h
  rw [← normalizeNat_eq_encode_decode, ← normalizeNat_eq_encode_decode] at he
  have hlen : ∀ k : ℕ, (normalizeNat (List.replicate k false)).length =
      if k = 0 then 0 else k + 1 := by
    intro k
    cases k with
    | zero => rfl
    | succ k =>
      have hlast : (List.replicate (k + 1) false).getLast? = some false := by
        rw [List.replicate_succ']
        simp
      simp [normalizeNat, hlast]
  have hl := congrArg List.length he
  rw [hlen a, hlen b] at hl
  split_ifs at hl <;> omega

private def matchEdge (q e : List Bool) : Bool :=
  let a := firstFrame q
  let b := afterFrame q
  let u := firstFrame e
  let v := afterFrame e
  (decide (decodeNat a = decodeNat u) && decide (decodeNat b = decodeNat v)) ||
    (decide (decodeNat a = decodeNat v) && decide (decodeNat b = decodeNat u))

private theorem polyMatchEdge : IsPolyTime fun s => matchEdge (firstFrame s) (afterFrame s) := by
  have ha := polyFirstFrame.comp polyFirstFrame
  have hb := polyFirstFrame.comp polyAfterFrame
  have hu := polyAfterFrame.comp polyFirstFrame
  have hv := polyAfterFrame.comp polyAfterFrame
  exact IsPolyTime.combine Bool.or
    (IsPolyTime.combine Bool.and (polyNatEq ha hu) (polyNatEq hb hv))
    (IsPolyTime.combine Bool.and (polyNatEq ha hv) (polyNatEq hb hu))

private theorem anyF_matchEdge_frameEdges (n : ℕ) (es : List (ℕ × ℕ)) (i j : ℕ) :
    anyF matchEdge (delimit (List.replicate i false) ++ List.replicate j false)
        (frameEdges (encodeE n es)) = decide ((i, j) ∈ es ∨ (j, i) ∈ es) := by
  rw [frameEdges_encodeE, anyF, undelimitBlocks_flatten_delimit, Bool.eq_iff_iff]
  simp only [List.any_eq_true, List.mem_map, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨⟨u, v⟩, he, rfl⟩, hm⟩
    simp only [matchEdge, edgeFrame, firstFrame_delimit, afterFrame_delimit, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at hm
    rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [decodeNat_replicate_false_inj h1, decodeNat_replicate_false_inj h2]
      exact Or.inl he
    · rw [decodeNat_replicate_false_inj h1, decodeNat_replicate_false_inj h2]
      exact Or.inr he
  · rintro (he | he)
    · refine ⟨edgeFrame (i, j), ⟨(i, j), he, rfl⟩, ?_⟩
      simp [matchEdge, edgeFrame]
    · refine ⟨edgeFrame (j, i), ⟨(j, i), he, rfl⟩, ?_⟩
      simp [matchEdge, edgeFrame]

private def emitEntry (ju ctx : List Bool) : List Bool :=
  let iu := firstFrame ctx
  let ef := afterFrame ctx
  if decide (decodeNat iu = decodeNat ju) then delimit (encodeNat 0)
  else if anyF matchEdge (delimit iu ++ ju) ef then delimit (encodeNat 4)
  else delimit (encodeNat 1)

private theorem polyEmitEntry : IsPolyTime fun s => emitEntry (firstFrame s) (afterFrame s) := by
  have hju := polyFirstFrame
  have hiu := polyAfterFrame.comp polyFirstFrame
  have hef := polyAfterFrame.comp polyAfterFrame
  exact polyIte (polyNatEq hiu hju) (polyConst (delimit (encodeNat 0)))
    (polyIte (polyAnyF polyMatchEdge (polyPack hiu hju) hef)
      (polyConst (delimit (encodeNat 4))) (polyConst (delimit (encodeNat 1))))

private theorem emitEntry_eq (n : ℕ) (es : List (ℕ × ℕ)) (i j : ℕ) :
    emitEntry (List.replicate j false)
        (delimit (List.replicate i false) ++ frameEdges (encodeE n es)) =
      delimit (encodeNat (dist es i j)) := by
  simp only [emitEntry, firstFrame_delimit, afterFrame_delimit, anyF_matchEdge_frameEdges, dist]
  by_cases hij : i = j
  · subst hij; simp
  · have hneq : decodeNat (List.replicate i false) ≠ decodeNat (List.replicate j false) :=
      fun h => hij (decodeNat_replicate_false_inj h)
    simp only [hij, hneq, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hm : (i, j) ∈ es ∨ (j, i) ∈ es <;> simp [hm]

private def emitRow (iu ctx : List Bool) : List Bool :=
  let nz := firstFrame ctx
  let ef := afterFrame ctx
  delimit ((List.range nz.length).flatMap fun j =>
    emitEntry (List.replicate j false) (delimit iu ++ ef))

private theorem polyEmitRow : IsPolyTime fun s => emitRow (firstFrame s) (afterFrame s) :=
  (polyTabulate (polyAfterFrame.comp polyFirstFrame)
    (polyPack polyFirstFrame (polyAfterFrame.comp polyAfterFrame)) polyEmitEntry).comp polyDelimit

private def toClustering (y : List Bool) : List Bool :=
  let nz := nZeros y
  let ef := frameEdges y
  let rows := (List.range nz.length).flatMap fun i =>
    emitRow (List.replicate i false) (delimit nz ++ ef)
  delimit rows ++ (delimit (encodeNat 3) ++ encodeNat 3)

private theorem polyToClustering : IsPolyTime toClustering :=
  polyPack (polyTabulate polyNZeros (polyPack polyNZeros polyFrameEdges) polyEmitRow)
    (polyConst (delimit (encodeNat 3) ++ encodeNat 3))

private theorem toClustering_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    toClustering (encodeE n es) = bitEncode (clusteringInst n es) := by
  have hrow : ∀ i : ℕ,
      emitRow (List.replicate i false)
          (delimit (List.replicate n false) ++ frameEdges (encodeE n es)) =
        delimit (bitEncode ((List.range n).map fun j => dist es i j)) := by
    intro i
    simp only [emitRow, firstFrame_delimit, afterFrame_delimit, List.length_replicate,
      emitEntry_eq]
    congr 1
    change (List.range n).flatMap (fun j => delimit (encodeNat (dist es i j))) =
      ((((List.range n).map fun j => dist es i j).map bitEncode).map delimit).flatten
    rw [List.flatMap_def, List.map_map, List.map_map]
    rfl
  dsimp only [toClustering]
  rw [nZeros_encodeE, List.length_replicate]
  change delimit ((List.range n).flatMap fun i =>
      emitRow (List.replicate i false)
        (delimit (List.replicate n false) ++ frameEdges (encodeE n es))) ++
      (delimit (encodeNat 3) ++ encodeNat 3) =
    delimit (((distMatrix n es).map bitEncode).map delimit).flatten ++
      (delimit (bitEncode (3 : ℕ)) ++ bitEncode (3 : ℕ))
  simp only [BinaryNatEncoding.bitEncode_nat]
  congr 1
  congr 1
  simp only [hrow, distMatrix, List.flatMap_def, List.map_map]
  rfl

/-! ### Composing with the reduction from SAT to 3-COLOR -/

private theorem reduceCol_spec (x : List Bool) :
    ∃ n es, reduceCol x = encodeE n es ∧ 3 ≤ n ∧ ∀ e ∈ es, e.1 < n ∧ e.2 < n := by
  unfold reduceCol
  split
  · rename_i φ _
    exact ⟨_, _, rfl, (colGood_colSt φ).three_le,
      fun e he => colSt_em_lt φ e (List.mem_reverse.mp he)⟩
  · exact ⟨_, _, rfl, by decide, by decide⟩

/-- **SAT reduces to CLUSTERING with the sum of cluster diameters.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [MS9], comment; Brucker (1978).
-/
public theorem satDec_polyManyOneRed_clusteringSumOfDiameters :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec clusteringSumOfDiametersDec := by
  refine ⟨toClustering ∘ reduceCol, isPolyTime_reduceCol.comp polyToClustering, fun x => ?_⟩
  obtain ⟨n, es, he, hn, hb⟩ := reduceCol_spec x
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, he, toClustering_encodeE]
  apply Bool.eq_iff_iff.mpr
  rw [col3Dec_encodeE_eq_true]
  simp only [clusteringSumOfDiametersDec, bitDecode_bitEncode, decide_eq_true_eq,
    wellFormed_clusteringInst, feasible_clusteringInst_iff hn, true_and]
  exact ⟨fun h => h.2, fun h => ⟨hb, h⟩⟩

end MetaMathlibExt.Complexity.NPComplete.ClusteringSumOfDiameters
