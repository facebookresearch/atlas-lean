/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CliqueThreeIntervalDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# SAT reduces to CLIQUE on 3-interval graphs

This module proves `satDec_polyManyOneRed_cliqueThreeInterval`: SAT (`Cslib.CookLevin.satDec`) has a
polynomial-time many-one reduction to CLIQUE on 3-interval graphs (`cliqueThreeIntervalDec`).

INSTANCE: a 3-interval graph `G = (V, E)` and a positive integer `K ≤ |V|`.
QUESTION: does `G` contain a clique of size `K` or more?

The reduction and its proof are derived here. The SAT-to-CLIQUE reduction
`Cslib.Complexity.Karp.reduceClique` gives a graph `H` and a clique size `k`. Let `G` be the
complement of `H` with an isolated vertex added, and let `m` be the number of its edges. The
instance built is the complement of the 2-subdivision of `G`, in which every edge is replaced by a
path through two new vertices, with the clique size `k + 1 + m`.

## References

- [A. Butman, D. Hermelin, M. Lewenstein and D. Rawitz, *Optimization problems in
  multiple-interval graphs*][butman2010multiple] (not read; unverified): cited for NP-completeness
  of maximum clique on `t`-interval graphs for `t ≥ 3`.
- [M. C. Francis, D. Gonçalves and P. Ochem, *The maximum clique problem in multiple interval
  graphs*][francis2015clique] (not read; unverified): cited as recording NP-completeness for
  `t`-interval graphs when `t ≥ 3`.
- [Garey and Johnson, *Computers and Intractability* (problem GT19)][garey1979computers]
  (not read; unverified): cited for problem `[GT19]` CLIQUE.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CliqueThreeInterval

open BitstringEncoding ComplexityTheory Computability
open BinaryNatEncoding (bitEncode_nat)
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction (isPolyTime_cliqueToDensest)
open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.FrameMap (frameMarks frameMarks_frames)
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

/-! ### The target graph -/

-- The edges of the complement of the 2-subdivision of the graph on `0, …, n - 1` with the edges
-- `e i`, `i < m`: any two vertices are adjacent unless they are consecutive on a path
-- `(e i).1, n + 2 * i, n + 2 * i + 1, (e i).2`. The new vertices are numbered as in
-- `MinimumCutLinearArrangementTwoSubdivisionPlanar.twoSubdivisionEdges`. Each edge is listed once,
-- with its smaller end first.
private def coSubdivision (n m : ℕ) (e : ℕ → ℕ × ℕ) : List (ℕ × ℕ) :=
  ((List.range n).flatMap fun v => (List.range v).flatMap fun u => [(u, v)]) ++
    (List.range m).flatMap fun i => (List.range (n + 2 * i)).flatMap fun u =>
      (if (e i).1 = u then [] else [(u, n + 2 * i)]) ++
        if (e i).2 = u then [] else [(u, n + 2 * i + 1)]

private theorem mem_coSubdivision {n m u v : ℕ} {e : ℕ → ℕ × ℕ} :
    (u, v) ∈ coSubdivision n m e ↔ u < v ∧ v < n ∨ ∃ i < m, u < n + 2 * i ∧
      ((e i).1 ≠ u ∧ v = n + 2 * i ∨ (e i).2 ≠ u ∧ v = n + 2 * i + 1) := by
  simp only [coSubdivision, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_singleton,
    List.mem_ite_nil_left, Prod.mk.injEq]
  aesop

private theorem mem_coSubdivision_old {n m u v : ℕ} {e : ℕ → ℕ × ℕ} (hv : v < n) :
    (u, v) ∈ coSubdivision n m e ↔ u < v := by
  grind [mem_coSubdivision]

private theorem mem_coSubdivision_fst {n m u i : ℕ} {e : ℕ → ℕ × ℕ} (hi : i < m) :
    (u, n + 2 * i) ∈ coSubdivision n m e ↔ u < n + 2 * i ∧ (e i).1 ≠ u := by
  grind [mem_coSubdivision]

private theorem mem_coSubdivision_snd {n m u i : ℕ} {e : ℕ → ℕ × ℕ} (hi : i < m) :
    (u, n + 2 * i + 1) ∈ coSubdivision n m e ↔ u < n + 2 * i ∧ (e i).2 ≠ u := by
  grind [mem_coSubdivision]

private theorem coSubdivision_lt {n m : ℕ} {e : ℕ → ℕ × ℕ} {p : ℕ × ℕ}
    (hp : p ∈ coSubdivision n m e) : p.1 < p.2 ∧ p.2 < n + 2 * m := by
  rcases mem_coSubdivision.mp hp with h | ⟨i, hi, hu, h⟩ <;> omega

private theorem coSubdivision_nodup (n m : ℕ) (e : ℕ → ℕ × ℕ) : (coSubdivision n m e).Nodup := by
  -- Blocks are disjoint when the index of a block can be read off each of its entries.
  have blocks {f : ℕ → List (ℕ × ℕ)} (g : ℕ × ℕ → ℕ) (l : ℕ) (hf : ∀ i, (f i).Nodup)
      (hg : ∀ i, ∀ p ∈ f i, g p = i) : ((List.range l).flatMap f).Nodup :=
    List.nodup_flatMap.mpr ⟨fun i _ => hf i, List.nodup_range.imp fun hij =>
      List.disjoint_left.mpr fun p hi hj => hij ((hg _ p hi).symm.trans (hg _ p hj))⟩
  refine List.nodup_append'.mpr ⟨blocks Prod.snd n (fun v => blocks Prod.fst v (by simp)
    (by simp)) (by simp), blocks (fun p => (p.2 - n) / 2) m (fun i => blocks Prod.fst _
      (fun u => ?_) ?_) ?_, List.disjoint_left.mpr ?_⟩
  · split <;> split <;> simp
  all_goals grind

private theorem vertex_cases {n m v : ℕ} (hv : v < n + 2 * m) :
    v < n ∨ ∃ i < m, v = n + 2 * i ∨ v = n + 2 * i + 1 := by
  by_cases h : v < n
  · exact Or.inl h
  · exact Or.inr ⟨(v - n) / 2, by omega, by omega⟩

/-! ### Three intervals for each vertex -/

-- The endpoints of the three intervals of a vertex of `coSubdivision n m e`. A vertex `w < n`
-- covers the integers from `0` to `n + 1` except `w + 1`. The new vertices `n + 2 * i` and
-- `n + 2 * i + 1` get the points `(e i).1 + 1` and `(e i).2 + 1`. They also share out the integers
-- from `n + 2` to `n + m + 2` and those from `n + m + 3` to `n + 2 * m + 3`: the first new vertex
-- gets the lower part of the former and the upper part of the latter.
private def intervals (n m : ℕ) (e : ℕ → ℕ × ℕ) (w : ℕ) : Fin 3 → ℕ × ℕ :=
  let i := (w - n) / 2
  if w < n then ![(0, w), (w + 2, n + 1), (0, w)]
  else if (w - n) % 2 = 0 then
    ![((e i).1 + 1, (e i).1 + 1), (n + 2, n + i + 2), (n + m + i + 4, n + 2 * m + 3)]
  else ![((e i).2 + 1, (e i).2 + 1), (n + i + 3, n + m + 2), (n + m + 3, n + m + i + 3)]

private theorem intervals_old {n m w : ℕ} {e : ℕ → ℕ × ℕ} (h : w < n) :
    intervals n m e w = ![(0, w), (w + 2, n + 1), (0, w)] := by
  simp [intervals, h]

private theorem intervals_fst {n m i : ℕ} {e : ℕ → ℕ × ℕ} : intervals n m e (n + 2 * i) =
    ![((e i).1 + 1, (e i).1 + 1), (n + 2, n + i + 2), (n + m + i + 4, n + 2 * m + 3)] := by
  simp [intervals]

private theorem intervals_snd {n m i : ℕ} {e : ℕ → ℕ × ℕ} : intervals n m e (n + 2 * i + 1) =
    ![((e i).2 + 1, (e i).2 + 1), (n + i + 3, n + m + 2), (n + m + 3, n + m + i + 3)] := by
  have h₁ : n + 2 * i + 1 - n = 2 * i + 1 := by omega
  have h₂ : (2 * i + 1) / 2 = i := by omega
  simp [intervals, h₁, h₂, show ¬ n + 2 * i + 1 < n by omega]

private theorem intervals_meet {n m u v : ℕ} {e : ℕ → ℕ × ℕ}
    (he : ∀ i < m, (e i).1 < n ∧ (e i).2 < n ∧ (e i).1 ≠ (e i).2)
    (huv : u < v) (hv : v < n + 2 * m) :
    (∃ j j', (intervals n m e u j).1 ≤ (intervals n m e v j').2 ∧
      (intervals n m e v j').1 ≤ (intervals n m e u j).2) ↔ (u, v) ∈ coSubdivision n m e := by
  rcases vertex_cases (huv.trans hv) with hu | ⟨j, hj, hu⟩ <;>
    rcases vertex_cases hv with hv | ⟨i, hi, hv⟩
  · rw [mem_coSubdivision_old hv, intervals_old hu, intervals_old hv]
    exact iff_of_true ⟨0, 0, Nat.zero_le _, Nat.zero_le _⟩ huv
  · have := he i hi
    rcases hv with rfl | rfl <;>
      simp only [mem_coSubdivision_fst hi, mem_coSubdivision_snd hi, intervals_old hu,
        intervals_fst, intervals_snd, Fin.exists_fin_succ, Fin.exists_fin_zero,
        Matrix.cons_val_zero, Matrix.cons_val_succ, or_false] <;> omega
  · omega
  · have := he i hi
    have : j = i → (e j).1 = (e i).1 := fun h => h ▸ rfl
    rcases hv with rfl | rfl <;> rcases hu with rfl | rfl <;>
      simp only [mem_coSubdivision_fst hi, mem_coSubdivision_snd hi, intervals_fst, intervals_snd,
        Fin.exists_fin_succ, Fin.exists_fin_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
        or_false] <;> omega

private theorem isMultipleIntervalGraph_coSubdivision {n m : ℕ} {e : ℕ → ℕ × ℕ}
    (he : ∀ i < m, (e i).1 < n ∧ (e i).2 < n ∧ (e i).1 ≠ (e i).2) :
    IntervalNumberAtMostK.IsMultipleIntervalGraph 3
      (edgeGraph (n + 2 * m) (coSubdivision n m e)) := by
  have valid (w : Fin (n + 2 * m)) : ∀ j, (intervals n m e w j).1 ≤ (intervals n m e w j).2 := by
    rcases vertex_cases w.isLt with hw | ⟨i, hi, hw | hw⟩ <;>
      simp [intervals_old, intervals_fst, intervals_snd, Fin.forall_fin_succ, hw] <;> omega
  refine ⟨fun w j => (intervals n m e w j).1, fun w j => (intervals n m e w j).2,
    fun w j => Nat.cast_le.mpr (valid w j), fun u v huv => ?_⟩
  wlog h : u < v generalizing u v
  · rw [SimpleGraph.adj_comm, Set.inter_comm]
    exact this v u huv.symm (lt_of_le_of_ne (not_lt.mp h) huv.symm)
  have hadj : (edgeGraph (n + 2 * m) (coSubdivision n m e)).Adj u v ↔
      (u.val, v.val) ∈ coSubdivision n m e :=
    ⟨fun ha => ha.2.resolve_right fun hr => (coSubdivision_lt hr).1.not_gt h,
      fun hr => ⟨huv, Or.inl hr⟩⟩
  rw [hadj, ← intervals_meet he h v.isLt]
  -- Two unions of intervals meet exactly when an interval of one meets an interval of the other.
  constructor
  · rintro ⟨j, j', h₁, h₂⟩
    exact ⟨max ((intervals n m e u j).1 : ℝ) (intervals n m e v j').1,
      Set.mem_iUnion.mpr ⟨j, le_max_left _ _,
        max_le (Nat.cast_le.mpr (valid u j)) (Nat.cast_le.mpr h₂)⟩,
      Set.mem_iUnion.mpr ⟨j', le_max_right _ _,
        max_le (Nat.cast_le.mpr h₁) (Nat.cast_le.mpr (valid v j'))⟩⟩
  · rintro ⟨x, hu, hv⟩
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hu
    obtain ⟨j', hj'⟩ := Set.mem_iUnion.mp hv
    exact ⟨j, j', Nat.cast_le.mp (hj.1.trans hj'.2), Nat.cast_le.mp (hj'.1.trans hj.2)⟩

/-! ### Cliques of the target graph -/

private theorem feasible_iff {N K : ℕ} {es : List (ℕ × ℕ)} (hes : ∀ p ∈ es, p.1 < p.2) :
    CliqueThreeIntervalFeasible (N, es, K) ↔ ∃ T : Finset ℕ, (∀ v ∈ T, v < N) ∧ K ≤ T.card ∧
      ∀ u ∈ T, ∀ v ∈ T, u < v → (u, v) ∈ es := by
  constructor
  · rintro ⟨S, hc, hS⟩
    refine ⟨S.map Fin.valEmbedding, fun v hv => ?_, by simpa using hc, fun u hu v hv huv => ?_⟩
    · obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hv
      exact w.isLt
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hu
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hv
      exact (hS ha hb (fun h => huv.ne (congrArg Fin.val h))).2.resolve_right
        fun h => huv.not_gt (hes _ h)
  · rintro ⟨T, hT, hc, h⟩
    refine ⟨T.attachFin hT, by simpa using hc, fun u hu v hv huv => ⟨huv, ?_⟩⟩
    rw [Finset.mem_coe, Finset.mem_attachFin] at hu hv
    exact (lt_or_gt_of_ne (Fin.val_ne_of_ne huv)).imp (h _ hu _ hv) (h _ hv _ hu)

-- The graph on `0, …, n - 1` with the edges `e i` has an independent set of size `k` exactly when
-- the target graph, built with one more isolated vertex `n`, has a clique of size at least
-- `k + 1 + m`.
private theorem clique_iff {n m k : ℕ} {e : ℕ → ℕ × ℕ}
    (he : ∀ i < m, (e i).1 < n ∧ (e i).2 < n) :
    CliqueThreeIntervalFeasible (n + 1 + 2 * m, coSubdivision (n + 1) m e, k + 1 + m) ↔
      ∃ S : Finset ℕ, (∀ v ∈ S, v < n) ∧ S.card = k ∧ ∀ i < m, ¬((e i).1 ∈ S ∧ (e i).2 ∈ S) := by
  rw [feasible_iff fun p hp => (coSubdivision_lt hp).1]
  constructor
  · rintro ⟨T, hT, hc, h⟩
    -- Keep the vertices of the clique below `n`, except the first end of every `e i` with both ends
    -- in the clique. Apart from `n`, a vertex left out is such an end or a new vertex for some `i`,
    -- and at most one is left out for each `i`.
    let good := T.filter fun w => w < n ∧ ∀ i < m, (e i).1 = w → (e i).2 ∉ T
    have hlost : (T \ insert n good).card ≤ (Finset.range m).card := by
      refine Finset.card_le_card_of_forall_subsingleton (fun w i => w = n + 1 + 2 * i ∨
        w = n + 1 + 2 * i + 1 ∨ (e i).1 = w ∧ (e i).2 ∈ T) (fun w hw => ?_) fun i hi => ?_
      · obtain ⟨hw, hw'⟩ := Finset.mem_sdiff.mp hw
        have := vertex_cases (hT w hw)
        grind
      · have hi := Finset.mem_range.mp hi
        have hends := he i hi
        have hfst : n + 1 + 2 * i ∈ T → (e i).1 ∉ T := fun hv hu =>
          ((mem_coSubdivision_fst hi).mp (h _ hu _ hv (by omega))).2 rfl
        have hsnd : n + 1 + 2 * i + 1 ∈ T → (e i).2 ∉ T := fun hv hu =>
          ((mem_coSubdivision_snd hi).mp (h _ hu _ hv (by omega))).2 rfl
        have hmid : n + 1 + 2 * i + 1 ∈ T → n + 1 + 2 * i ∉ T := fun hv hu =>
          ((mem_coSubdivision_snd hi).mp (h _ hu _ hv (by omega))).1.false
        rintro a ⟨ha, ha'⟩ b ⟨hb, hb'⟩
        grind
    have hcard := Finset.card_le_card_sdiff_add_card (s := T) (t := insert n good)
    have hinsert := Finset.card_insert_le n good
    rw [Finset.card_range] at hlost
    obtain ⟨S, hS, hk⟩ := Finset.exists_subset_card_eq (show k ≤ good.card by omega)
    have mem {v : ℕ} (hv : v ∈ S) := Finset.mem_filter.mp (hS hv)
    exact ⟨S, fun v hv => (mem hv).2.1, hk, fun i hi hi' => (mem hi'.1).2.2 i hi rfl (mem hi'.2).1⟩
  · rintro ⟨S, hS, hc, h⟩
    -- Add the vertex `n` and, on every `e i`, a new vertex next to an end outside the set.
    let pick (i : ℕ) := if (e i).1 ∈ S then n + 1 + 2 * i + 1 else n + 1 + 2 * i
    have hpick (i : ℕ) : n + 1 + 2 * i ≤ pick i ∧ pick i ≤ n + 1 + 2 * i + 1 := by
      dsimp only [pick]
      split <;> omega
    refine ⟨insert n S ∪ (Finset.range m).image pick, by grind, ?_, fun u hu v hv huv => ?_⟩
    · rw [Finset.card_union_of_disjoint (by grind [Finset.disjoint_left]),
        Finset.card_insert_of_notMem (by grind),
        Finset.card_image_of_injective _ (fun i j hij => by grind), Finset.card_range, hc]
    · have hold : u < n → u ∈ S := by grind
      by_cases hvn : v < n + 1
      · exact (mem_coSubdivision_old hvn).mpr huv
      · obtain ⟨i, hi, rfl⟩ : ∃ i < m, pick i = v := by grind
        have := he i hi
        have := h i hi
        by_cases hi' : (e i).1 ∈ S
        · have hp : pick i = n + 1 + 2 * i + 1 := by simp [pick, hi']
          have : u ≠ n + 1 + 2 * i := by
            rintro rfl
            obtain ⟨j, hj⟩ : ∃ j, pick j = n + 1 + 2 * i := by grind
            obtain rfl : j = i := by have := hpick j; omega
            omega
          rw [hp, mem_coSubdivision_snd hi]
          grind
        · have hp : pick i = n + 1 + 2 * i := by simp [pick, hi']
          rw [hp, mem_coSubdivision_fst hi]
          grind

/-! ### The map on bit strings -/

private abbrev Word := List Bool

-- Turn each unary number `1ʲ0` into the frame of `1ʲ`, as the private map of the same name in
-- `MultipleChoiceMatchingBipartiteHardness` does.
private def unaryFrames : Word → Word :=
  scan (fun (_ : Unit) b => ((), if b then [true, true] else [false])) (fun _ => []) ()

-- The next four maps read the encoding of a CLIQUE instance: the clique size, the number of
-- vertices, the code of the list of pairs of nonadjacent vertices, and the entries of this list.
private def cliqueSize (y : Word) : ℕ := (firstFrame (unaryFrames y)).length

private def vertexCount (y : Word) : ℕ := (firstFrame (afterFrame (unaryFrames y))).length

private def nonEdges (y : Word) : Word := firstFrame (afterFrame (cliqueToDensest (flipKG y)))

private def nonEdge (y : Word) (i : ℕ) : ℕ × ℕ :=
  let p := frameAt (bitEncode i) (nonEdges y)
  (decodeNat (firstFrame p), decodeNat (afterFrame p))

-- The instance built from the encoding of a CLIQUE instance.
private def target (y : Word) : CliqueThreeIntervalInstance :=
  let m := (frameMarks (nonEdges y)).length
  (vertexCount y + 1 + 2 * m, coSubdivision (vertexCount y + 1) m (nonEdge y), cliqueSize y + 1 + m)

private theorem target_encodeKG (k : ℕ) {n : ℕ} {bits : Word}
    (hb : bits.length = (pairs n).length) :
    let es := edgesOfBits n (bits.map not)
    ∃ e : ℕ → ℕ × ℕ, (∀ i (hi : i < es.length), e i = es[i]) ∧ target (encodeKG k n bits) =
      (n + 1 + 2 * es.length, coSubdivision (n + 1) es.length e, k + 1 + es.length) := by
  intro es
  have frames (j : ℕ) (r : Word) : unaryFrames (List.replicate j true ++ false :: r) =
      delimit (List.replicate j true) ++ unaryFrames r := by
    induction j with
    | zero => rfl
    | succ j ih => simpa [List.replicate_succ, unaryFrames, scan, delimit] using ih
  have hsize : cliqueSize (encodeKG k n bits) = k := by simp [cliqueSize, encodeKG, frames]
  have hcount : vertexCount (encodeKG k n bits) = n := by simp [vertexCount, encodeKG, frames]
  have hnon : nonEdges (encodeKG k n bits) = bitEncode es := by
    simp only [nonEdges, flipKG, decodeKG_encodeKG, cliqueToDensest, List.length_map, hb, ite_true]
    change firstFrame (afterFrame (delimit (bitEncode n) ++ (delimit (bitEncode es) ++ _))) = _
    rw [afterFrame_delimit, firstFrame_delimit]
  have hm : (frameMarks (bitEncode es)).length = es.length := by
    change (frameMarks ((es.map bitEncode).map delimit).flatten).length = _
    rw [frameMarks_frames, List.length_replicate, List.length_map]
  refine ⟨nonEdge (encodeKG k n bits), fun i hi => ?_, by
    simp only [target, hsize, hcount, hnon, hm]⟩
  have h := frameAt_decode (bitDecode_bitEncode es) (j := bitEncode i)
    (by simpa only [bitEncode_nat, decode_encodeNat] using hi)
  simp only [bitEncode_nat, decode_encodeNat] at h
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  simp only [nonEdge, hnon, bitEncode_nat]
  exact Prod.ext (Option.some.inj h₁) (Option.some.inj h₂)

private theorem target_correct {k n : ℕ} {bits : Word} (hb : bits.length = (pairs n).length) :
    cliqueDec (encodeKG k n bits) =
      cliqueThreeIntervalDec (bitEncode (target (encodeKG k n bits))) := by
  obtain ⟨e, he, htarget⟩ := target_encodeKG k hb
  have hmem {u v : ℕ} (huv : u < v) (hv : v < n) :
      (u, v) ∈ edgesOfBits n (bits.map not) ↔ ¬ adjBits n bits u v = true := by
    rw [mem_edges (by simpa using hb) huv hv, adjBits_map_not hb huv.ne (huv.trans hv) hv,
      Bool.not_eq_true', Bool.not_eq_true]
  have hlt (i : ℕ) (hi : i < (edgesOfBits n (bits.map not)).length) :
      e i ∈ edgesOfBits n (bits.map not) ∧ (e i).1 < (e i).2 ∧ (e i).2 < n :=
    he i hi ▸ ⟨List.getElem_mem hi, edge_increasing (List.getElem_mem hi)⟩
  rw [Bool.eq_iff_iff, cliqueDec, kgDec_encodeKG_eq_true, and_iff_right hb, exists_natClique_iff,
    cliqueThreeIntervalDec, bitDecode_bitEncode, htarget]
  simp only [decide_eq_true_eq]
  rw [and_iff_right_of_imp,
    clique_iff fun i hi => ⟨(hlt i hi).2.1.trans (hlt i hi).2.2, (hlt i hi).2.2⟩]
  · refine exists_congr fun S => and_congr_right fun hS => and_congr_right fun _ =>
      ⟨fun h i hi hi' => ?_, fun h u hu v hv huv => ?_⟩
    · obtain ⟨hes, huv, hv⟩ := hlt i hi
      exact (hmem huv hv).mp hes (h _ hi'.1 _ hi'.2 huv)
    · by_contra hn
      obtain ⟨i, hi, hi'⟩ := List.getElem_of_mem ((hmem huv (hS v hv)).mpr hn)
      exact h i hi (by rw [he i hi, hi']; exact ⟨hu, hv⟩)
  · rintro ⟨S, hS, _⟩
    refine ⟨⟨coSubdivision_nodup _ _ _, fun p hp => ?_⟩, by dsimp only; omega,
      hS.trans ((Finset.card_le_univ S).trans_eq (Fintype.card_fin _)),
      isMultipleIntervalGraph_coSubdivision fun i hi => ?_⟩
    · obtain ⟨h₁, h₂⟩ := coSubdivision_lt hp
      exact ⟨h₁.trans h₂, h₂, h₁.ne, fun hr => h₁.not_gt (coSubdivision_lt hr).1⟩
    · have := hlt i hi
      omega

/-! ### Polynomial time -/

-- Concatenating words over two nested ranges takes polynomial time. The body reads the inner and
-- the outer index as the lengths of two frames in front of the input.
private theorem polyLoops {N : Word → ℕ} {R : Word → ℕ → ℕ} {f : Word → ℕ → ℕ → Word}
    (hN : PolyCount N) (hR : PolyCount fun s => R (afterFrame s) (firstFrame s).length)
    (hf : IsPolyTime fun s => f (afterFrame (afterFrame s)) (firstFrame (afterFrame s)).length
      (firstFrame s).length) :
    IsPolyTime fun y => (List.range (N y)).flatMap fun i => (List.range (R y i)).flatMap (f y i) :=
  polyFlatMapRange hN (f := fun y i => (List.range (R y i)).flatMap (f y i))
    (polyFlatMapRange hR (f := fun s => f (afterFrame s) (firstFrame s).length) hf)

-- The frame of a pair of numbers.
private theorem polyPairCode {a b : Word → ℕ} (ha : PolyCount a) (hb : PolyCount b) :
    IsPolyTime fun s => delimit (bitEncode (a s, b s)) :=
  (polyPack ha.binary hb.binary).comp polyDelimit

-- The same frame, or nothing when `f` codes the first number.
private theorem polyPairCodeUnless {f : Word → Word} {a b : Word → ℕ} (hf : IsPolyTime f)
    (ha : PolyCount a) (hb : PolyCount b) :
    IsPolyTime fun s => if decodeNat (f s) = a s then [] else delimit (bitEncode (a s, b s)) := by
  convert polyIte (polyNatEq hf ha.binary) (polyConst []) (polyPairCode ha hb) using 2 with s
  simp only [bitEncode_nat, decode_encodeNat]
  split <;> simp_all

private theorem polyTarget : IsPolyTime (fun y => bitEncode (target y)) := by
  have hframes : IsPolyTime unaryFrames := polyScan _ _ _
  have hsize : PolyCount cliqueSize := .length (hframes.comp polyFirstFrame)
  have hcount : PolyCount vertexCount := .length ((hframes.comp polyAfterFrame).comp polyFirstFrame)
  have hnon : IsPolyTime nonEdges :=
    ((isPolyTime_flipKG.comp isPolyTime_cliqueToDensest).comp polyAfterFrame).comp polyFirstFrame
  have hm : PolyCount fun y => (frameMarks (nonEdges y)).length :=
    .length (hnon.comp (polyScan _ _ _))
  have hone : PolyCount fun _ => 1 := .const 1
  have hindex : PolyCount fun s => (firstFrame s).length := .length polyFirstFrame
  have hpair : IsPolyTime fun s => frameAt (bitEncode (firstFrame s).length)
      (nonEdges (afterFrame s)) := polyFrameAt hindex.binary (polyAfterFrame.comp hnon)
  have hnew : PolyCount fun s => vertexCount (afterFrame s) + 1 + 2 * (firstFrame s).length :=
    (PolyCount.add (n := fun s => vertexCount (afterFrame s)) (polyAfterFrame.comp hcount) hone).add
      ((PolyCount.const 2).mul hindex)
  have hnew' : PolyCount fun s => vertexCount (afterFrame (afterFrame s)) + 1 +
      2 * (firstFrame (afterFrame s)).length := polyAfterFrame.comp hnew
  have hedges : IsPolyTime fun y => bitEncode
      (coSubdivision (vertexCount y + 1) (frameMarks (nonEdges y)).length (nonEdge y)) := by
    have code (p : Prop) [Decidable p] (q : ℕ × ℕ) :
        (if p then [] else [q]).flatMap (fun a => delimit (bitEncode a)) =
          if p then [] else delimit (bitEncode q) := by
      split <;> simp
    simp only [coSubdivision, bitEncode_eq_flatMap (α := ℕ × ℕ), List.flatMap_append,
      List.flatMap_assoc, List.flatMap_cons, List.flatMap_nil, List.append_nil, code]
    exact polyAppend
      (polyLoops (hcount.add hone) hindex
        (polyPairCode hindex (.length (polyAfterFrame.comp polyFirstFrame))))
      (polyLoops hm hnew (polyAppend
        (polyPairCodeUnless ((polyAfterFrame.comp hpair).comp polyFirstFrame) hindex hnew')
        (polyPairCodeUnless ((polyAfterFrame.comp hpair).comp polyAfterFrame) hindex
          (hnew'.add hone))))
  exact polyPack ((hcount.add hone).add ((PolyCount.const 2).mul hm)).binary
    (polyPack hedges ((hsize.add hone).add hm).binary)

/-- **SAT reduces to CLIQUE on 3-interval graphs.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Butman, Hermelin, Lewenstein and Rawitz (2010); Francis,
Gonçalves and Ochem (2015); Garey and Johnson (1979), [GT19]. -/
public theorem satDec_polyManyOneRed_cliqueThreeInterval :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec cliqueThreeIntervalDec := by
  refine ⟨_, isPolyTime_reduceClique.comp polyTarget, fun x => ?_⟩
  rw [satDec_eq_cliqueDec_reduceClique, Function.comp_apply, reduceClique]
  split
  · exact target_correct (by simp [cliqueBits])
  · exact target_correct (k := 1) (n := 0) (bits := []) rfl

end MetaMathlibExt.Complexity.NPComplete.CliqueThreeInterval
