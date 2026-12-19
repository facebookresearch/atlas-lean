/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ThreeDimensionalMatchingDefs
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Complexity.NPComplete.ThreeDimensionalMatching.Internal.UnaryEmitter
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SAT reduces to 3-DIMENSIONAL MATCHING

This module proves `satDec_polyManyOneRed_threeDimensionalMatching`: a polynomial-time many-one
reduction from SAT (`Cslib.CookLevin.satDec`) to 3-DIMENSIONAL MATCHING
(`threeDimensionalMatchingDec`).

## Sources and construction

The NP-completeness of 3-DIMENSIONAL MATCHING is due to R. M. Karp, "Reducibility among
combinatorial problems", in *Complexity of Computer Computations* (R. E. Miller and J. W. Thatcher,
eds.), Plenum Press (1972), pp. 85-103, Main Theorem, Problem 17 (3-DIMENSIONAL MATCHING)
(not read; unverified); see also M. R. Garey and D. S. Johnson, *Computers and Intractability:
A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979), Section 3.1.2, Theorem 3.2
(not read; unverified).

The reduction and its correctness proof are derived here: SAT is first reduced to 3-COLOR on
unary-encoded loopless graphs `(n, es)` via `Cslib.Complexity.Karp.reduceCol`,
`isPolyTime_reduceCol`, and `satDec_eq_col3Dec_reduceCol`; each loopless graph `(n, es)` with
`m = es.length` is then mapped to a 3-DIMENSIONAL MATCHING instance of part size `6 * n * (m + 1)`
using truth-setting rings of length `m + 1` (layer `0` for the positive 3-clauses
`(v, 0) ∨ (v, 1) ∨ (v, 2)` and layer `e + 1` for the negative 2-clauses `¬(u, c) ∨ ¬(w, c)` of
edge `e`), literal elements in the third coordinate, and `2 * n + 3 * (n - 1) * m` global
garbage-collection pairs.

## Polynomial-time computation

The bitstring map from `encodeE n es` to `bitEncode (colTo3DM n es)` uses the shared
`PolynomialEncoding.ScanIterate` lemmas and the internal emitter infrastructure in
`ThreeDimensionalMatching.Internal.UnaryEmitter`:
* a four-stack TM2 quadratic padder (`padSq`) composed to supply polynomial iteration budgets
  (`runPadded`);
* a single generic 5-bit rotating symbol-queue machine (`RQMachine`, `rqRun`) instantiated once as
  the two-level affine emitter `gridEmit` (for the ring, vertex, and garbage blocks, plus unary
  multiplication) and once as `edgeMachine` (for the edge-clause block);
* a zero-growth iterated finite-state scan (`unaryInstToBin`) converting all doubled-unary
  coordinates simultaneously to canonical binary encodings (`Computability.encodeNat`) and framing
  the result into `bitEncode`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ThreeDimensionalMatching

open Cslib.Complexity Cslib.Complexity.Karp MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.ComplexityTheory Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.NPComplete.ThreeDimensionalMatching.Internal

/-! ### Pure reduction from 3-COLOR to 3-DIMENSIONAL MATCHING -/

/-- Ring slot index for vertex `v < n`, color `c < 3`, and layer `j < m + 1`. -/
private def idx (n v c j : ℕ) : ℕ := 3 * (j * n + v) + c

/-- Number of truth-setting ring elements per part (`3 * n * (m + 1)`). -/
private def ringSize (n m : ℕ) : ℕ := 3 * n * (m + 1)

/-- Part size of the 3-DIMENSIONAL MATCHING instance (`6 * n * (m + 1)`). -/
private def partSize (n m : ℕ) : ℕ := 6 * n * (m + 1)

private theorem partSize_eq (n m : ℕ) : partSize n m = 2 * ringSize n m := by
  unfold partSize ringSize; ring

/-- Next ring index in the cycle of `(v, c)`, advancing layer `j` to `(j + 1) % (m + 1)`. -/
private def nextIdx (n m i : ℕ) : ℕ :=
  if i + 3 * n < ringSize n m then i + 3 * n else i - 3 * n * m

/-- Previous ring index in the cycle of `(v, c)`, moving layer `j` to `(j + m) % (m + 1)`. -/
private def prevIdx (n m i : ℕ) : ℕ :=
  if i < 3 * n then i + 3 * n * m else i - 3 * n

private theorem idx_lt {n m v c j : ℕ} (hv : v < n) (hc : c < 3) (hj : j < m + 1) :
    idx n v c j < ringSize n m := by
  unfold idx ringSize
  nlinarith

private theorem idx_inj {n v v' c c' j j' : ℕ} (hv : v < n) (hv' : v' < n)
    (hc : c < 3) (hc' : c' < 3) (h : idx n v c j = idx n v' c' j') :
    v = v' ∧ c = c' ∧ j = j' := by
  unfold idx at h
  have hcc : c = c' := by omega
  have hq : j * n + v = j' * n + v' := by omega
  have hjj : j = j' := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
  exact ⟨by nlinarith, hcc, hjj⟩

private theorem idx_surj {n m i : ℕ} (hi : i < ringSize n m) :
    ∃ v c j, v < n ∧ c < 3 ∧ j < m + 1 ∧ idx n v c j = i := by
  have hn : 0 < n := by
    by_contra h
    have hn0 : n = 0 := by omega
    simp [ringSize, hn0] at hi
  refine ⟨(i / 3) % n, i % 3, (i / 3) / n, Nat.mod_lt _ hn, Nat.mod_lt _ (by omega), ?_, ?_⟩
  · have hi' : i < 3 * (n * (m + 1)) := by unfold ringSize at hi; linarith
    have hq : i / 3 < n * (m + 1) := by omega
    exact (Nat.div_lt_iff_lt_mul hn).mpr (by rw [mul_comm]; exact hq)
  · unfold idx
    rw [mul_comm ((i / 3) / n) n, Nat.div_add_mod (i / 3) n, Nat.div_add_mod i 3]

private theorem idx_div3_mod {n v c j : ℕ} (hv : v < n) (hc : c < 3) :
    (idx n v c j / 3) % n = v := by
  have h1 : idx n v c j / 3 = j * n + v := by unfold idx; omega
  rw [h1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hv]

private theorem idx_mod3 {n v c j : ℕ} (hc : c < 3) : idx n v c j % 3 = c := by
  unfold idx; omega

private theorem nextIdx_idx {n m v c j : ℕ} (hv : v < n) (hc : c < 3) (hj : j < m + 1) :
    nextIdx n m (idx n v c j) = idx n v c ((j + 1) % (m + 1)) := by
  unfold nextIdx idx ringSize
  by_cases hjm : j < m
  · have h1 : 3 * (j * n + v) + c + 3 * n < 3 * n * (m + 1) := by nlinarith
    have h2 : (j + 1) % (m + 1) = j + 1 := Nat.mod_eq_of_lt (by omega)
    rw [ite_eq_left h1, h2]
    ring
  · have hjeq : j = m := by omega
    rw [hjeq]
    have h1 : ¬ (3 * (m * n + v) + c + 3 * n < 3 * n * (m + 1)) := by nlinarith
    rw [ite_eq_right h1, Nat.mod_self]
    have : 3 * (m * n + v) + c = 3 * n * m + (3 * v + c) := by ring
    omega

private theorem nextIdx_lt {n m i : ℕ} (hi : i < ringSize n m) : nextIdx n m i < ringSize n m := by
  obtain ⟨v, c, j, hv, hc, hj, rfl⟩ := idx_surj hi
  rw [nextIdx_idx hv hc hj]
  exact idx_lt hv hc (Nat.mod_lt _ (by omega))

private theorem prevIdx_nextIdx {n m i : ℕ} (hi : i < ringSize n m) :
    prevIdx n m (nextIdx n m i) = i := by
  have heq : ringSize n m = 3 * n * m + 3 * n := by unfold ringSize; ring
  unfold nextIdx prevIdx
  by_cases h : i + 3 * n < ringSize n m
  · rw [ite_eq_left h, ite_eq_right (by omega)]; omega
  · rw [ite_eq_right h, ite_eq_left (by omega)]; omega

private theorem nextIdx_same_var_col {n m i : ℕ} (hi : i < ringSize n m) :
    (nextIdx n m i / 3) % n = (i / 3) % n ∧ nextIdx n m i % 3 = i % 3 := by
  obtain ⟨v, c, j, hv, hc, hj, rfl⟩ := idx_surj hi
  rw [nextIdx_idx hv hc hj, idx_div3_mod hv hc, idx_div3_mod hv hc, idx_mod3 hc, idx_mod3 hc]
  exact ⟨rfl, rfl⟩

/-- Ring triples for layers `j < m` (`i < 3 * n * m`). -/
private def ringTriplesA (n m : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range (3 * n * m)).flatMap fun i => [(i, i, 2 * i), (i, i + 3 * n, 2 * i + 1)]

/-- Ring triples for the wrap-around layer `j = m` (`i = 3 * n * m + p`). -/
private def ringTriplesB (n m : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range (3 * n)).flatMap fun p =>
    [(3 * n * m + p, 3 * n * m + p, 2 * (3 * n * m + p)),
     (3 * n * m + p, p, 2 * (3 * n * m + p) + 1)]

/-- Unified form of all truth-setting ring triples. -/
private def ringTriples (n m : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range (ringSize n m)).flatMap fun i => [(i, i, 2 * i), (i, nextIdx n m i, 2 * i + 1)]

private theorem ringTriplesA_append_B (n m : ℕ) :
    ringTriplesA n m ++ ringTriplesB n m = ringTriples n m := by
  have hlen : ringSize n m = 3 * n * m + 3 * n := by unfold ringSize; ring
  rw [ringTriples, hlen, List.range_add, List.flatMap_append, List.flatMap_map]
  congr 1
  · refine List.flatMap_congr fun i hi => ?_
    rw [List.mem_range] at hi
    have hlt : i + 3 * n < ringSize n m := by unfold ringSize; nlinarith
    simp [nextIdx, hlt]
  · refine List.flatMap_congr fun p hp => ?_
    rw [List.mem_range] at hp
    have hge : ¬ (3 * n * m + p + 3 * n < ringSize n m) := by unfold ringSize; nlinarith
    simp [nextIdx, hge]

/-- Vertex-clause triples: for each vertex `v < n`, `(v, 0) ∨ (v, 1) ∨ (v, 2)`. -/
private def vtxTriples (n m : ℕ) : List (ℕ × ℕ × ℕ) :=
  let R := ringSize n m
  (List.range n).flatMap fun v =>
    [(R + v, R + v, 6 * v + 1),
     (R + v, R + v, 6 * v + 3),
     (R + v, R + v, 6 * v + 5)]

/-- Edge-clause triples: for each edge `e` joining `(u, w)` and each color `c < 3`,
`¬(u, c) ∨ ¬(w, c)`. -/
private def edgeTriples (n : ℕ) (es : List (ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  es.zipIdx.flatMap fun p =>
    [(ringSize n es.length + n + 3 * p.2, ringSize n es.length + n + 3 * p.2,
        2 * idx n p.1.1 0 (p.2 + 1)),
     (ringSize n es.length + n + 3 * p.2, ringSize n es.length + n + 3 * p.2,
        2 * idx n p.1.2 0 (p.2 + 1)),
     (ringSize n es.length + n + 3 * p.2 + 1, ringSize n es.length + n + 3 * p.2 + 1,
        2 * idx n p.1.1 1 (p.2 + 1)),
     (ringSize n es.length + n + 3 * p.2 + 1, ringSize n es.length + n + 3 * p.2 + 1,
        2 * idx n p.1.2 1 (p.2 + 1)),
     (ringSize n es.length + n + 3 * p.2 + 2, ringSize n es.length + n + 3 * p.2 + 2,
        2 * idx n p.1.1 2 (p.2 + 1)),
     (ringSize n es.length + n + 3 * p.2 + 2, ringSize n es.length + n + 3 * p.2 + 2,
        2 * idx n p.1.2 2 (p.2 + 1))]

/-- Number of garbage-collection pairs (`2 * n + 3 * (n - 1) * m`). -/
private def garbageCount (n m : ℕ) : ℕ := 2 * n + 3 * (n - 1) * m

/-- Start index of the garbage-collection pairs in `X` and `Y`. -/
private def garbageBase (n m : ℕ) : ℕ := ringSize n m + n + 3 * m

private theorem garbageBase_add_count {n m : ℕ} (h : n = 0 → m = 0) :
    garbageBase n m + garbageCount n m = partSize n m := by
  unfold garbageBase garbageCount ringSize partSize
  cases n with
  | zero => simp [h rfl]
  | succ k => simp only [Nat.add_sub_cancel]; ring

/-- Global garbage-collection triples: each garbage pair matches every element of `Z`. -/
private def garbageTriples (n m : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range (garbageCount n m)).flatMap fun k =>
    (List.range (partSize n m)).map fun z =>
      (garbageBase n m + k, garbageBase n m + k, z)

/-- The 3-DIMENSIONAL MATCHING instance constructed from a loopless graph `(n, es)`. -/
private def colTo3DM (n : ℕ) (es : List (ℕ × ℕ)) : ThreeDimensionalMatchingInstance :=
  (partSize n es.length,
    ringTriplesA n es.length ++ ringTriplesB n es.length ++
      vtxTriples n es.length ++ edgeTriples n es ++ garbageTriples n es.length)

private theorem wellFormed_colTo3DM {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) : WellFormed (colTo3DM n es) := by
  have h0 : n = 0 → es.length = 0 := by
    intro hn
    cases es with
    | nil => rfl
    | cons e _ => have := (hb e List.mem_cons_self).1; omega
  have hsum := garbageBase_add_count h0
  have hps := partSize_eq n es.length
  intro t ht
  change t.1 < partSize n es.length ∧ t.2.1 < partSize n es.length ∧ t.2.2 < partSize n es.length
  simp only [colTo3DM, List.append_assoc, ringTriplesA_append_B, List.mem_append] at ht
  rcases ht with ht | ht | ht | ht
  · rw [ringTriples, List.mem_flatMap] at ht
    obtain ⟨i, hi, ht⟩ := ht
    rw [List.mem_range] at hi
    have hni := nextIdx_lt hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> dsimp only <;> omega
  · rw [vtxTriples, List.mem_flatMap] at ht
    obtain ⟨v, hv, ht⟩ := ht
    rw [List.mem_range] at hv
    have hR : 3 * n ≤ ringSize n es.length := by unfold ringSize; nlinarith
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> dsimp only <;> omega
  · rw [edgeTriples, List.mem_flatMap] at ht
    obtain ⟨⟨⟨u, w⟩, e⟩, he, ht⟩ := ht
    obtain ⟨_, he_lt, hget⟩ := List.mem_zipIdx he
    simp only [Nat.zero_add, Nat.sub_zero] at he_lt hget
    have hmem : (u, w) ∈ es := hget ▸ List.getElem_mem he_lt
    obtain ⟨hu, hw⟩ := hb (u, w) hmem
    dsimp only at hu hw
    have hbound : ringSize n es.length + n + 3 * e + 2 < partSize n es.length := by
      unfold garbageBase at hsum; omega
    have hu0 := idx_lt hu (c := 0) (j := e + 1) (m := es.length) (by omega) (by omega)
    have hw0 := idx_lt hw (c := 0) (j := e + 1) (m := es.length) (by omega) (by omega)
    have hu1 := idx_lt hu (c := 1) (j := e + 1) (m := es.length) (by omega) (by omega)
    have hw1 := idx_lt hw (c := 1) (j := e + 1) (m := es.length) (by omega) (by omega)
    have hu2 := idx_lt hu (c := 2) (j := e + 1) (m := es.length) (by omega) (by omega)
    have hw2 := idx_lt hw (c := 2) (j := e + 1) (m := es.length) (by omega) (by omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; omega)
  · rw [garbageTriples, List.mem_flatMap] at ht
    obtain ⟨k, hk, ht⟩ := ht
    rw [List.mem_map] at ht
    obtain ⟨z, hz, rfl⟩ := ht
    rw [List.mem_range] at hk hz
    dsimp only; omega

/-! ### Forward direction: a proper 3-coloring gives a perfect 3-dimensional matching -/

private theorem existsUnique_of_nodup_map {α : Type} {M : List α} {f : α → ℕ} {N : ℕ}
    (hlen : M.length = N) (hnd : (M.map f).Nodup) (hlt : ∀ t ∈ M, f t < N) :
    ∀ a < N, ∃! t ∈ M, f t = a := by
  have hfin : (M.map f).toFinset = Finset.range N := by
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
      exact Finset.mem_range.mpr (hlt t ht)
    · rw [List.toFinset_card_of_nodup hnd, List.length_map, hlen, Finset.card_range]
  have hinj : ∀ t₁ ∈ M, ∀ t₂ ∈ M, f t₁ = f t₂ → t₁ = t₂ :=
    (List.nodup_map_iff_inj_on (List.Nodup.of_map f hnd)).mp hnd
  intro a ha
  have hmem : a ∈ M.map f := List.mem_toFinset.mp (hfin ▸ Finset.mem_range.mpr ha)
  obtain ⟨t, ht, hft⟩ := List.mem_map.mp hmem
  exact ⟨t, ⟨ht, hft⟩, fun t' ⟨ht', hft'⟩ => hinj t' ht' t ht (hft'.trans hft.symm)⟩

private theorem feasible_of_colProper {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    {col : ℕ → Fin 3} (hcol : ColProper col es) :
    ThreeDimensionalMatchingFeasible (colTo3DM n es) := by
  have h0 : n = 0 → es.length = 0 := by
    intro hn
    cases es with
    | nil => rfl
    | cons e _ => have := (hb e List.mem_cons_self).1; omega
  set m := es.length
  set R := ringSize n m
  set N := partSize n m
  set M0 := garbageBase n m
  set G := garbageCount n m
  have hsum : M0 + G = N := garbageBase_add_count h0
  have hps : N = 2 * R := partSize_eq n m
  let ringPick (i : ℕ) : ℕ × ℕ × ℕ :=
    if (col ((i / 3) % n)).val = i % 3 then (i, i, 2 * i) else (i, nextIdx n m i, 2 * i + 1)
  let chosenRing : List (ℕ × ℕ × ℕ) := (List.range R).map ringPick
  let chosenVtx : List (ℕ × ℕ × ℕ) :=
    (List.range n).map fun v => (R + v, R + v, 2 * idx n v (col v).val 0 + 1)
  let edgePick (p : (ℕ × ℕ) × ℕ) (c : ℕ) : ℕ × ℕ × ℕ :=
    (R + n + 3 * p.2 + c, R + n + 3 * p.2 + c,
      if (col p.1.1).val ≠ c then 2 * idx n p.1.1 c (p.2 + 1) else 2 * idx n p.1.2 c (p.2 + 1))
  let chosenEdge : List (ℕ × ℕ × ℕ) :=
    es.zipIdx.flatMap fun p => [edgePick p 0, edgePick p 1, edgePick p 2]
  let usedZ : List ℕ := (chosenRing ++ chosenVtx ++ chosenEdge).map (fun t => t.2.2)
  let remZ : List ℕ := (List.range N).filter (fun z => !usedZ.contains z)
  let chosenGarbage : List (ℕ × ℕ × ℕ) :=
    (List.range G).zipWith (fun k z => (M0 + k, M0 + k, z)) remZ
  let matching : List (ℕ × ℕ × ℕ) := chosenRing ++ chosenVtx ++ chosenEdge ++ chosenGarbage
  -- Sublist proofs for the four blocks
  have hsubR : chosenRing.Sublist (ringTriples n m) := by
    unfold chosenRing
    rw [← List.flatMap_singleton' ((List.range R).map _), List.flatMap_map, ringTriples]
    refine List.Sublist.flatMap_right (List.range R) fun i _ => ?_
    rw [List.singleton_sublist]; dsimp only [Function.comp_def, ringPick]; split_ifs <;> simp
  have hsubV : chosenVtx.Sublist (vtxTriples n m) := by
    unfold chosenVtx
    rw [← List.flatMap_singleton' ((List.range n).map _), List.flatMap_map, vtxTriples]
    refine List.Sublist.flatMap_right (List.range n) fun v _ => ?_
    rw [List.singleton_sublist]
    have hc := (col v).isLt
    change (ringSize n m + v, ringSize n m + v, 2 * (3 * (0 * n + v) + (col v).val) + 1) ∈ _
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, true_and]
    omega
  have hsubE : chosenEdge.Sublist (edgeTriples n es) := by
    unfold chosenEdge edgeTriples
    refine List.Sublist.flatMap_right es.zipIdx fun p _ => ?_
    have h0 : [edgePick p 0].Sublist
        [(R + n + 3 * p.2, R + n + 3 * p.2, 2 * idx n p.1.1 0 (p.2 + 1)),
         (R + n + 3 * p.2, R + n + 3 * p.2, 2 * idx n p.1.2 0 (p.2 + 1))] := by
      rw [List.singleton_sublist]; dsimp [edgePick]; split_ifs <;> simp
    have h1 : [edgePick p 1].Sublist
        [(R + n + 3 * p.2 + 1, R + n + 3 * p.2 + 1, 2 * idx n p.1.1 1 (p.2 + 1)),
         (R + n + 3 * p.2 + 1, R + n + 3 * p.2 + 1, 2 * idx n p.1.2 1 (p.2 + 1))] := by
      rw [List.singleton_sublist]; dsimp [edgePick]; split_ifs <;> simp
    have h2 : [edgePick p 2].Sublist
        [(R + n + 3 * p.2 + 2, R + n + 3 * p.2 + 2, 2 * idx n p.1.1 2 (p.2 + 1)),
         (R + n + 3 * p.2 + 2, R + n + 3 * p.2 + 2, 2 * idx n p.1.2 2 (p.2 + 1))] := by
      rw [List.singleton_sublist]; dsimp [edgePick]; split_ifs <;> simp
    simpa [R] using (h0.append h1).append h2
  -- Length of usedZ = M0, Nodup, and < N
  have hlenR : chosenRing.length = R := by simp [chosenRing]
  have hlenV : chosenVtx.length = n := by simp [chosenVtx]
  have hlenE : chosenEdge.length = 3 * m := by
    have : ∀ l : List ((ℕ × ℕ) × ℕ),
        (l.flatMap fun p => [edgePick p 0, edgePick p 1, edgePick p 2]).length = 3 * l.length := by
      intro l; induction l with
      | nil => rfl
      | cons _ _ ih => simp [ih]; omega
    simpa [chosenEdge, m] using this es.zipIdx
  have hlenUsed : usedZ.length = M0 := by
    simp [usedZ, hlenR, hlenV, hlenE, M0, garbageBase]; omega
  -- Helper: every element of usedZ is < N
  have husedLt : ∀ z ∈ usedZ, z < N := by
    intro z hz
    simp only [usedZ, List.map_append, List.mem_append, List.mem_map] at hz
    rcases hz with (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
      rw [List.mem_range] at hi
      dsimp only [ringPick]
      split_ifs <;> dsimp only <;> omega
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
      rw [List.mem_range] at hv
      have hlt : idx n v (col v).val 0 < R := idx_lt hv (col v).isLt (Nat.zero_lt_succ m)
      dsimp only; omega
    · obtain ⟨p, hp, ht⟩ := List.mem_flatMap.mp ht
      obtain ⟨_, he_lt, hget⟩ := List.mem_zipIdx hp
      simp only [Nat.zero_add, Nat.sub_zero] at he_lt hget
      have hmem : p.1 ∈ es := hget ▸ List.getElem_mem he_lt
      obtain ⟨hu, hw, _⟩ := hb p.1 hmem
      have hj : p.2 + 1 < m + 1 := by omega
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · dsimp only [edgePick]
        split_ifs
        · have : idx n p.1.1 0 (p.2 + 1) < R := idx_lt hu (by omega) hj; omega
        · have : idx n p.1.2 0 (p.2 + 1) < R := idx_lt hw (by omega) hj; omega
      · dsimp only [edgePick]
        split_ifs
        · have : idx n p.1.1 1 (p.2 + 1) < R := idx_lt hu (by omega) hj; omega
        · have : idx n p.1.2 1 (p.2 + 1) < R := idx_lt hw (by omega) hj; omega
      · dsimp only [edgePick]
        split_ifs
        · have : idx n p.1.1 2 (p.2 + 1) < R := idx_lt hu (by omega) hj; omega
        · have : idx n p.1.2 2 (p.2 + 1) < R := idx_lt hw (by omega) hj; omega
  -- Nodup of usedZ
  have hndZR : (chosenRing.map (fun t => t.2.2)).Nodup := by
    rw [List.map_map, List.nodup_map_iff_inj_on List.nodup_range]
    intro i _ j _ hij
    dsimp only [Function.comp_def, ringPick] at hij
    split_ifs at hij <;> dsimp only at hij <;> omega
  have hndZV : (chosenVtx.map (fun t => t.2.2)).Nodup := by
    rw [List.map_map, List.nodup_map_iff_inj_on List.nodup_range]
    intro v hv v' hv' hvv
    rw [List.mem_range] at hv hv'
    dsimp only [Function.comp_def] at hvv
    have hidx : idx n v (col v).val 0 = idx n v' (col v').val 0 := by omega
    exact (idx_inj hv hv' (col v).isLt (col v').isLt hidx).1
  have edgePick_thd_inj : ∀ {p q : (ℕ × ℕ) × ℕ} {c₁ c₂ : ℕ},
      p.1.1 < n → p.1.2 < n → q.1.1 < n → q.1.2 < n → c₁ < 3 → c₂ < 3 →
      (edgePick p c₁).2.2 = (edgePick q c₂).2.2 → c₁ = c₂ ∧ p.2 = q.2 := by
    intro p q c₁ c₂ hpu hpw hqu hqw hc₁ hc₂ h
    dsimp only [edgePick] at h
    split_ifs at h
    · have h0 : idx n p.1.1 c₁ (p.2 + 1) = idx n q.1.1 c₂ (q.2 + 1) := by omega
      have h1 := idx_inj hpu hqu hc₁ hc₂ h0; exact ⟨h1.2.1, by omega⟩
    · have h0 : idx n p.1.1 c₁ (p.2 + 1) = idx n q.1.2 c₂ (q.2 + 1) := by omega
      have h1 := idx_inj hpu hqw hc₁ hc₂ h0; exact ⟨h1.2.1, by omega⟩
    · have h0 : idx n p.1.2 c₁ (p.2 + 1) = idx n q.1.1 c₂ (q.2 + 1) := by omega
      have h1 := idx_inj hpw hqu hc₁ hc₂ h0; exact ⟨h1.2.1, by omega⟩
    · have h0 : idx n p.1.2 c₁ (p.2 + 1) = idx n q.1.2 c₂ (q.2 + 1) := by omega
      have h1 := idx_inj hpw hqw hc₁ hc₂ h0; exact ⟨h1.2.1, by omega⟩
  have hndZE : (chosenEdge.map (fun t => t.2.2)).Nodup := by
    have hmap : chosenEdge.map (fun t => t.2.2) =
        es.zipIdx.flatMap fun p =>
          [(edgePick p 0).2.2, (edgePick p 1).2.2, (edgePick p 2).2.2] := by
      simp [chosenEdge, List.map_flatMap]
    rw [hmap, List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro p hp
      obtain ⟨_, he_lt, hget⟩ := List.mem_zipIdx hp
      simp only [Nat.zero_add, Nat.sub_zero] at he_lt hget
      have hmem : p.1 ∈ es := hget ▸ List.getElem_mem he_lt
      obtain ⟨hu, hw, _⟩ := hb p.1 hmem
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        not_false_eq_true, and_true]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rcases h with h | h
        · exact absurd (edgePick_thd_inj hu hw hu hw (by omega) (by omega) h).1 (by omega)
        · exact absurd (edgePick_thd_inj hu hw hu hw (by omega) (by omega) h).1 (by omega)
      · exact absurd (edgePick_thd_inj hu hw hu hw (by omega) (by omega) h).1 (by omega)
    · have hpw : es.zipIdx.Pairwise fun p q => p.2 ≠ q.2 := by
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        simp only [List.getElem_zipIdx]
        omega
      refine hpw.imp_of_mem fun {p q} hp hq hne => ?_
      obtain ⟨_, hp_lt, hpget⟩ := List.mem_zipIdx hp
      obtain ⟨_, hq_lt, hqget⟩ := List.mem_zipIdx hq
      simp only [Nat.zero_add, Nat.sub_zero] at hp_lt hpget hq_lt hqget
      have hpmem : p.1 ∈ es := hpget ▸ List.getElem_mem hp_lt
      have hqmem : q.1 ∈ es := hqget ▸ List.getElem_mem hq_lt
      obtain ⟨hpu, hpw', _⟩ := hb p.1 hpmem
      obtain ⟨hqu, hqw, _⟩ := hb q.1 hqmem
      change List.Disjoint _ _
      rw [List.disjoint_left]
      intro z hz1 hz2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz1 hz2
      rcases hz1 with rfl | rfl | rfl <;> rcases hz2 with h | h | h <;>
        exact hne (edgePick_thd_inj hpu hpw' hqu hqw (by omega) (by omega) h).2
  have hdisjRV : List.Disjoint (chosenRing.map (fun t => t.2.2))
      (chosenVtx.map (fun t => t.2.2)) := by
    rw [List.disjoint_left]
    intro z hzR hzV
    obtain ⟨t₁, ht₁, rfl⟩ := List.mem_map.mp hzR
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht₁
    obtain ⟨t₂, ht₂, hEq⟩ := List.mem_map.mp hzV
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht₂
    rw [List.mem_range] at hi hv
    dsimp only [ringPick] at hEq
    split_ifs at hEq with hc
    · dsimp only at hEq; omega
    · dsimp only at hEq
      have hi_eq : i = idx n v (col v).val 0 := by omega
      subst hi_eq
      rw [idx_div3_mod hv (col v).isLt, idx_mod3 (col v).isLt] at hc
      exact hc rfl
  have hdisjRE : List.Disjoint (chosenRing.map (fun t => t.2.2))
      (chosenEdge.map (fun t => t.2.2)) := by
    rw [List.disjoint_left]
    intro z hzR hzE
    obtain ⟨t₁, ht₁, rfl⟩ := List.mem_map.mp hzR
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht₁
    obtain ⟨t₂, ht₂, hEq⟩ := List.mem_map.mp hzE
    obtain ⟨p, hp, ht₂⟩ := List.mem_flatMap.mp ht₂
    obtain ⟨_, hp_lt, hpget⟩ := List.mem_zipIdx hp
    simp only [Nat.zero_add, Nat.sub_zero] at hp_lt hpget
    have hpmem : p.1 ∈ es := hpget ▸ List.getElem_mem hp_lt
    obtain ⟨hu, hw, _⟩ := hb p.1 hpmem
    have hproper : col p.1.1 ≠ col p.1.2 := hcol p.1 hpmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht₂
    have aux : ∀ c < 3, (ringPick i).2.2 = (edgePick p c).2.2 → False := by
      intro c hc h
      dsimp only [ringPick, edgePick] at h
      split_ifs at h with h1 h2 h2 <;> dsimp only at h
      · have hi_eq : i = idx n p.1.1 c (p.2 + 1) := by omega
        subst hi_eq
        rw [idx_div3_mod hu hc, idx_mod3 hc] at h1
        exact h2 h1
      · have hi_eq : i = idx n p.1.2 c (p.2 + 1) := by omega
        subst hi_eq
        rw [idx_div3_mod hw hc, idx_mod3 hc] at h1
        exact hproper (Fin.ext (by omega))
      · omega
      · omega
    rcases ht₂ with rfl | rfl | rfl
    · exact aux 0 (by omega) hEq.symm
    · exact aux 1 (by omega) hEq.symm
    · exact aux 2 (by omega) hEq.symm
  have hdisjVE : List.Disjoint (chosenVtx.map (fun t => t.2.2))
      (chosenEdge.map (fun t => t.2.2)) := by
    rw [List.disjoint_left]
    intro z hzV hzE
    obtain ⟨t₁, ht₁, rfl⟩ := List.mem_map.mp hzV
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp ht₁
    obtain ⟨t₂, ht₂, hEq⟩ := List.mem_map.mp hzE
    obtain ⟨p, _, ht₂⟩ := List.mem_flatMap.mp ht₂
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht₂
    rcases ht₂ with rfl | rfl | rfl <;>
      (dsimp only [edgePick] at hEq; split_ifs at hEq <;> omega)
  have hndUsed : usedZ.Nodup := by
    simp only [usedZ, List.map_append]
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨hndZR, hndZV, List.disjoint_iff_ne.mp hdisjRV⟩, hndZE, fun a ha b hb' hab => ?_⟩
    subst hab
    rcases List.mem_append.mp ha with ha | ha
    · exact hdisjRE ha hb'
    · exact hdisjVE ha hb'
  -- Properties of remZ
  have hndRem : remZ.Nodup := List.nodup_range.filter _
  have hremFinset : remZ.toFinset = Finset.range N \ usedZ.toFinset := by
    ext z
    simp [remZ, List.mem_toFinset]
  have hlenRem : remZ.length = G := by
    have hsub : usedZ.toFinset ⊆ Finset.range N := by
      intro z hz
      exact Finset.mem_range.mpr (husedLt z (List.mem_toFinset.mp hz))
    have hcard : (Finset.range N \ usedZ.toFinset).card =
        (Finset.range N).card - usedZ.toFinset.card := Finset.card_sdiff_of_subset hsub
    rw [← hremFinset, List.toFinset_card_of_nodup hndRem,
      List.toFinset_card_of_nodup hndUsed, Finset.card_range, hlenUsed] at hcard
    omega
  -- Sublist for garbage block
  have hsubG : chosenGarbage.Sublist (garbageTriples n m) := by
    have aux : ∀ (l₁ l₂ : List ℕ), l₁.length = l₂.length → (∀ z ∈ l₂, z < N) →
        (l₁.zipWith (fun k z => (M0 + k, M0 + k, z)) l₂).Sublist
          (l₁.flatMap fun k => (List.range N).map fun z => (M0 + k, M0 + k, z)) := by
      intro l₁
      induction l₁ with
      | nil => intro l₂ _ _; simp
      | cons k l₁ ih =>
        intro l₂ hlen hlt
        cases l₂ with
        | nil => simp at hlen
        | cons z l₂ =>
          simp only [List.zipWith_cons_cons, List.flatMap_cons]
          have h1 : [(M0 + k, M0 + k, z)].Sublist
              ((List.range N).map fun z' => (M0 + k, M0 + k, z')) := by
            rw [List.singleton_sublist, List.mem_map]
            exact ⟨z, List.mem_range.mpr (hlt z List.mem_cons_self), rfl⟩
          have h2 := ih l₂ (by simpa using hlen) (fun z' hz' => hlt z' (List.mem_cons_of_mem _ hz'))
          simpa using h1.append h2
    exact aux (List.range G) remZ (by simp [hlenRem]) (fun z hz => by
      simp only [remZ, List.mem_filter, List.mem_range] at hz; exact hz.1)
  -- Overall sublist and length
  have hsubAll : matching.Sublist (colTo3DM n es).2 := by
    simp only [colTo3DM, List.append_assoc, ringTriplesA_append_B, matching]
    exact hsubR.append (hsubV.append (hsubE.append hsubG))
  have hlenG : chosenGarbage.length = G := by
    simp [chosenGarbage, hlenRem]
  have hlenAll : matching.length = N := by
    simp only [matching, List.length_append, hlenR, hlenV, hlenE, hlenG]
    unfold M0 garbageBase at hsum
    omega
  -- Coordinate maps and Nodup for X, Y, Z
  have hwf : WellFormed (colTo3DM n es) :=
    wellFormed_colTo3DM fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  have hltM : ∀ t ∈ matching, t.1 < N ∧ t.2.1 < N ∧ t.2.2 < N :=
    fun t ht => hwf t (hsubAll.subset ht)
  have hmapG_fst : chosenGarbage.map Prod.fst = (List.range G).map (M0 + ·) := by
    apply List.ext_getElem (by simp [chosenGarbage, hlenRem])
    intro k hk1 hk2
    simp [chosenGarbage]
  have hmapG_snd : chosenGarbage.map (fun t => t.2.1) = (List.range G).map (M0 + ·) := by
    apply List.ext_getElem (by simp [chosenGarbage, hlenRem])
    intro k hk1 hk2
    simp [chosenGarbage]
  have hmapG_thd : chosenGarbage.map (fun t => t.2.2) = remZ := by
    apply List.ext_getElem (by simp [chosenGarbage, hlenRem])
    intro k hk1 hk2
    simp [chosenGarbage]
  have hmapE_fst : chosenEdge.map Prod.fst = (List.range (3 * m)).map (R + n + ·) := by
    have hpart : ∀ (l : List ((ℕ × ℕ) × ℕ)) (j : ℕ),
        (∀ i (hi : i < l.length), l[i].2 = j + i) →
        (l.flatMap fun p => [edgePick p 0, edgePick p 1, edgePick p 2]).map Prod.fst =
          (List.range (3 * l.length)).map (fun t => R + n + 3 * j + t) := by
      intro l
      induction l with
      | nil => intro _ _; rfl
      | cons p l ih =>
        intro j hj
        have hp : p.2 = j := by
          have := hj 0 (by simp)
          simpa using this
        have htail := ih (j + 1) (fun i hi => by
          have := hj (i + 1) (by simpa using Nat.succ_lt_succ hi)
          simp only [List.getElem_cons_succ] at this
          omega)
        simp only [List.flatMap_cons, List.map_append, List.map_cons, List.map_nil,
          edgePick, hp, List.length_cons]
        rw [htail, show 3 * (l.length + 1) = 3 + 3 * l.length by omega, List.range_add,
          List.map_append, List.map_map]
        congr 1
        apply List.map_congr_left
        intro a _
        dsimp only [Function.comp_def]
        omega
    have hzip := hpart es.zipIdx 0 (fun i hi => by simp)
    simpa [chosenEdge, m] using hzip
  have hmapE_snd : chosenEdge.map (fun t => t.2.1) = (List.range (3 * m)).map (R + n + ·) := by
    have hEq : chosenEdge.map (fun t => t.2.1) = chosenEdge.map Prod.fst := by
      apply List.map_congr_left
      intro t ht
      obtain ⟨p, _, ht⟩ := List.mem_flatMap.mp ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl <;> rfl
    rw [hEq, hmapE_fst]
  have hndX : (matching.map Prod.fst).Nodup := by
    have hR : chosenRing.map Prod.fst = List.range R := by
      rw [List.map_map]
      simpa using List.map_id (List.range R) |> fun h => by
        refine (List.map_congr_left fun i _ => ?_).trans h
        dsimp only [Function.comp_def, ringPick]; split_ifs <;> rfl
    have hV : chosenVtx.map Prod.fst = (List.range n).map (R + ·) := by
      rw [List.map_map]; rfl
    have htail : (chosenRing ++ chosenVtx ++ chosenEdge ++ chosenGarbage).map Prod.fst =
        List.range N := by
      simp only [List.map_append, hR, hV, hmapE_fst, hmapG_fst]
      rw [← List.range_add, ← List.range_add, show R + n + 3 * m = M0 from rfl,
        ← List.range_add, hsum]
    rw [show matching.map Prod.fst = List.range N from htail]
    exact List.nodup_range
  have hndYR : (chosenRing.map (fun t => t.2.1)).Nodup := by
    rw [List.map_map, List.nodup_map_iff_inj_on List.nodup_range]
    intro i hi j hj hij
    rw [List.mem_range] at hi hj
    dsimp only [Function.comp_def, ringPick] at hij
    split_ifs at hij with hci hcj hcj <;> dsimp only at hij
    · exact hij
    · have ⟨hv, hc⟩ := nextIdx_same_var_col hj
      rw [← hij] at hv hc
      rw [hv, hc] at hci
      exact absurd hci hcj
    · have ⟨hv, hc⟩ := nextIdx_same_var_col hi
      rw [hij] at hv hc
      rw [hv, hc] at hcj
      exact absurd hcj hci
    · have := congrArg (prevIdx n m) hij
      rwa [prevIdx_nextIdx hi, prevIdx_nextIdx hj] at this
  have hndY : (matching.map (fun t => t.2.1)).Nodup := by
    have hV : chosenVtx.map (fun t => t.2.1) = (List.range n).map (R + ·) := by
      rw [List.map_map]; rfl
    have htail : (chosenVtx ++ chosenEdge ++ chosenGarbage).map (fun t => t.2.1) =
        (List.range (n + 3 * m + G)).map (R + ·) := by
      simp only [List.map_append, hV, hmapE_snd, hmapG_snd]
      rw [List.range_add, List.map_append, List.map_map, List.range_add, List.map_append,
        List.map_map]
      simp only [Function.comp_def, List.append_assoc]
      congr 1
      · congr 1
        · apply List.map_congr_left; intro a _; omega
        · apply List.map_congr_left; intro a _; unfold M0 garbageBase; omega
    have hndTail : ((chosenVtx ++ chosenEdge ++ chosenGarbage).map (fun t => t.2.1)).Nodup := by
      rw [htail]
      exact List.nodup_range.map (fun _ _ h => by omega)
    have heq : matching.map (fun t => t.2.1) =
        chosenRing.map (fun t => t.2.1) ++
          (chosenVtx ++ chosenEdge ++ chosenGarbage).map (fun t => t.2.1) := by
      simp [matching, List.append_assoc]
    rw [heq, List.nodup_append]
    refine ⟨hndYR, hndTail, fun a ha b hb' hab => ?_⟩
    subst hab
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
    rw [List.mem_range] at hi
    rw [htail, List.mem_map] at hb'
    obtain ⟨k, _, hk⟩ := hb'
    dsimp only [ringPick] at hk
    have hni := nextIdx_lt hi
    split_ifs at hk <;> dsimp only at hk <;> omega
  have hndZ : (matching.map (fun t => t.2.2)).Nodup := by
    have heq : matching.map (fun t => t.2.2) = usedZ ++ remZ := by
      simp [matching, usedZ, hmapG_thd]
    rw [heq, List.nodup_append]
    refine ⟨hndUsed, hndRem, fun a ha b hb' hab => ?_⟩
    subst hab
    have hnot : a ∉ usedZ := by simpa [remZ] using (List.mem_filter.mp hb').2
    exact hnot ha
  exact ⟨matching, hsubAll, hlenAll,
    existsUnique_of_nodup_map hlenAll hndX (fun t ht => (hltM t ht).1),
    existsUnique_of_nodup_map hlenAll hndY (fun t ht => (hltM t ht).2.1),
    existsUnique_of_nodup_map hlenAll hndZ (fun t ht => (hltM t ht).2.2)⟩

/-! ### Backward direction: a perfect 3-dimensional matching gives a proper 3-coloring -/

private theorem ring_mem_of_fst_lt {n : ℕ} {es : List (ℕ × ℕ)} {t : ℕ × ℕ × ℕ}
    (ht : t ∈ (colTo3DM n es).2) (hlt : t.1 < ringSize n es.length) :
    t = (t.1, t.1, 2 * t.1) ∨ t = (t.1, nextIdx n es.length t.1, 2 * t.1 + 1) := by
  simp only [colTo3DM, List.append_assoc, ringTriplesA_append_B, List.mem_append] at ht
  rcases ht with ht | ht | ht | ht
  · rw [ringTriples, List.mem_flatMap] at ht
    obtain ⟨i, _, ht⟩ := ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rw [vtxTriples, List.mem_flatMap] at ht
    obtain ⟨v, _, ht⟩ := ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> dsimp only at hlt <;> omega
  · rw [edgeTriples, List.mem_flatMap] at ht
    obtain ⟨p, _, ht⟩ := ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only at hlt <;> omega
  · rw [garbageTriples, List.mem_flatMap] at ht
    obtain ⟨k, _, ht⟩ := ht
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp ht
    dsimp only [garbageBase] at hlt
    omega

private theorem vtx_mem_of_fst {n : ℕ} {es : List (ℕ × ℕ)} {v : ℕ} (hv : v < n)
    {t : ℕ × ℕ × ℕ} (ht : t ∈ (colTo3DM n es).2) (hfst : t.1 = ringSize n es.length + v) :
    ∃ c < 3, t.2.2 = 2 * idx n v c 0 + 1 := by
  simp only [colTo3DM, List.append_assoc, ringTriplesA_append_B, List.mem_append] at ht
  rcases ht with ht | ht | ht | ht
  · rw [ringTriples, List.mem_flatMap] at ht
    obtain ⟨i, hi, ht⟩ := ht
    rw [List.mem_range] at hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> dsimp only at hfst <;> omega
  · rw [vtxTriples, List.mem_flatMap] at ht
    obtain ⟨v', _, ht⟩ := ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · dsimp only at hfst ⊢
      have hv' : v' = v := by omega
      exact ⟨0, by omega, by simp [idx, hv']; ring⟩
    · dsimp only at hfst ⊢
      have hv' : v' = v := by omega
      exact ⟨1, by omega, by simp [idx, hv']; ring⟩
    · dsimp only at hfst ⊢
      have hv' : v' = v := by omega
      exact ⟨2, by omega, by simp [idx, hv']; ring⟩
  · rw [edgeTriples, List.mem_flatMap] at ht
    obtain ⟨p, _, ht⟩ := ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only at hfst <;> omega
  · rw [garbageTriples, List.mem_flatMap] at ht
    obtain ⟨k, _, ht⟩ := ht
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp ht
    dsimp only [garbageBase] at hfst
    omega

private theorem edge_mem_of_fst {n : ℕ} {es : List (ℕ × ℕ)} {e c : ℕ}
    (he : e < es.length) (hc : c < 3) {t : ℕ × ℕ × ℕ}
    (ht : t ∈ (colTo3DM n es).2) (hfst : t.1 = ringSize n es.length + n + 3 * e + c) :
    t.2.2 = 2 * idx n es[e].1 c (e + 1) ∨ t.2.2 = 2 * idx n es[e].2 c (e + 1) := by
  simp only [colTo3DM, List.append_assoc, ringTriplesA_append_B, List.mem_append] at ht
  rcases ht with ht | ht | ht | ht
  · rw [ringTriples, List.mem_flatMap] at ht
    obtain ⟨i, hi, ht⟩ := ht
    rw [List.mem_range] at hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> dsimp only at hfst <;> omega
  · rw [vtxTriples, List.mem_flatMap] at ht
    obtain ⟨v', hv', ht⟩ := ht
    rw [List.mem_range] at hv'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> dsimp only at hfst <;> omega
  · rw [edgeTriples, List.mem_flatMap] at ht
    obtain ⟨⟨⟨u, w⟩, e'⟩, hp, ht⟩ := ht
    obtain ⟨_, _, hget⟩ := List.mem_zipIdx hp
    simp only [Nat.sub_zero] at hget
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · dsimp only at hfst hget ⊢
      have he' : e' = e := by omega
      have hc0 : c = 0 := by omega
      subst he'; subst hc0; rw [← hget]; exact Or.inl rfl
    · dsimp only at hfst hget ⊢
      have he' : e' = e := by omega
      have hc0 : c = 0 := by omega
      subst he'; subst hc0; rw [← hget]; exact Or.inr rfl
    · dsimp only at hfst hget ⊢
      have he' : e' = e := by omega
      have hc1 : c = 1 := by omega
      subst he'; subst hc1; rw [← hget]; exact Or.inl rfl
    · dsimp only at hfst hget ⊢
      have he' : e' = e := by omega
      have hc1 : c = 1 := by omega
      subst he'; subst hc1; rw [← hget]; exact Or.inr rfl
    · dsimp only at hfst hget ⊢
      have he' : e' = e := by omega
      have hc2 : c = 2 := by omega
      subst he'; subst hc2; rw [← hget]; exact Or.inl rfl
    · dsimp only at hfst hget ⊢
      have he' : e' = e := by omega
      have hc2 : c = 2 := by omega
      subst he'; subst hc2; rw [← hget]; exact Or.inr rfl
  · rw [garbageTriples, List.mem_flatMap] at ht
    obtain ⟨k, _, ht⟩ := ht
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp ht
    dsimp only [garbageBase] at hfst
    omega

private theorem colProper_of_feasible {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    (hf : ThreeDimensionalMatchingFeasible (colTo3DM n es)) :
    ∃ col : ℕ → Fin 3, ColProper col es := by
  classical
  obtain ⟨M, hsub, _, hX, hY, hZ⟩ := hf
  set m := es.length
  set R := ringSize n m
  set N := partSize n m
  have hps : N = 2 * R := partSize_eq n m
  have hRN : R ≤ N := by omega
  -- Truth predicate: vertex `v`, color `c` is set true at slot `j` iff its TRUE ring triple is in M
  let isT (v c j : ℕ) : Prop := (idx n v c j, idx n v c j, 2 * idx n v c j) ∈ M
  let isF (v c j : ℕ) : Prop :=
    (idx n v c j, idx n v c ((j + 1) % (m + 1)), 2 * idx n v c j + 1) ∈ M
  have ring_cases : ∀ {v c j}, v < n → c < 3 → j < m + 1 → isT v c j ∨ isF v c j := by
    intro v c j hv hc hj
    have hi : idx n v c j < R := idx_lt hv hc hj
    obtain ⟨t, ⟨htM, htfst⟩, _⟩ := hX (idx n v c j) (lt_of_lt_of_le hi hRN)
    rcases ring_mem_of_fst_lt (hsub.subset htM) (htfst ▸ hi) with h | h
    · left; dsimp only [isT]; rw [htfst] at h; exact h ▸ htM
    · right; dsimp only [isF]; rw [htfst, nextIdx_idx hv hc hj] at h; exact h ▸ htM
  -- Ring forcing: if slot `(j + 1) % (m + 1)` is true, then slot `j` is true.
  have ring_step : ∀ {v c j}, v < n → c < 3 → j < m + 1 →
      isT v c ((j + 1) % (m + 1)) → isT v c j := by
    intro v c j hv hc hj hnext
    by_cases hm0 : m = 0
    · have hj0 : j = 0 := by omega
      rw [hj0] at hnext ⊢
      rw [hm0] at hnext
      simpa using hnext
    · rcases ring_cases hv hc hj with hT | hF
      · exact hT
      · exfalso
        have hlt : idx n v c ((j + 1) % (m + 1)) < N :=
          lt_of_lt_of_le (idx_lt hv hc (Nat.mod_lt _ (by omega))) hRN
        obtain ⟨_, _, huniq⟩ := hY (idx n v c ((j + 1) % (m + 1))) hlt
        have heq := (huniq _ ⟨hF, rfl⟩).trans (huniq _ ⟨hnext, rfl⟩).symm
        have h1 : idx n v c j = idx n v c ((j + 1) % (m + 1)) := congrArg Prod.fst heq
        have hj_eq := (idx_inj hv hv hc hc h1).2.2
        have hne : j ≠ (j + 1) % (m + 1) := by
          by_cases hjm : j < m
          · rw [Nat.mod_eq_of_lt (by omega)]; omega
          · have hjeq : j = m := by omega
            rw [hjeq, Nat.mod_self]; omega
        exact hne hj_eq
  -- Propagate truth around the entire ring of length `m + 1`.
  have ring_all : ∀ {v c}, v < n → c < 3 → isT v c 0 → ∀ j < m + 1, isT v c j := by
    intro v c hv hc h0 j hj
    -- Walk backwards `k` steps from `0` (modulo `m + 1`): `(m + 1 - k) % (m + 1)`
    have walk : ∀ k ≤ m + 1, isT v c ((m + 1 - k) % (m + 1)) := by
      intro k hk
      induction k with
      | zero => simpa using h0
      | succ k ih =>
        have hprev : m + 1 - (k + 1) < m + 1 := by omega
        rw [Nat.mod_eq_of_lt hprev]
        apply ring_step hv hc hprev
        have hmod : (m + 1 - (k + 1) + 1) % (m + 1) = (m + 1 - k) % (m + 1) := by
          congr 1; omega
        rw [hmod]
        exact ih (by omega)
    have h := walk (m + 1 - j) (by omega)
    have hmod : (m + 1 - (m + 1 - j)) % (m + 1) = j := by
      rw [show m + 1 - (m + 1 - j) = j by omega, Nat.mod_eq_of_lt hj]
    rwa [hmod] at h
  -- Every vertex `v < n` has some color `c < 3` with `isT v c 0`.
  have exists_col : ∀ v < n, ∃ c : Fin 3, isT v c.val 0 := by
    intro v hv
    have hRv : R + v < N := by unfold R N ringSize partSize; nlinarith
    obtain ⟨t, ⟨htM, htfst⟩, _⟩ := hX (R + v) hRv
    obtain ⟨c, hc, htZ⟩ := vtx_mem_of_fst hv (hsub.subset htM) htfst
    refine ⟨⟨c, hc⟩, ?_⟩
    rcases ring_cases hv hc (Nat.zero_lt_succ m) with hT | hF
    · exact hT
    · exfalso
      have hidxR : idx n v c 0 < R := idx_lt hv hc (Nat.zero_lt_succ m)
      have hz_lt : 2 * idx n v c 0 + 1 < N := by omega
      obtain ⟨_, _, huniq⟩ := hZ (2 * idx n v c 0 + 1) hz_lt
      have heq := (huniq _ ⟨htM, htZ⟩).trans (huniq _ ⟨hF, rfl⟩).symm
      have h1 : t.1 = idx n v c 0 := congrArg Prod.fst heq
      omega
  -- Pick a color for each vertex `v`: if `v < n`, choose `c` with `isT v c 0`.
  let col : ℕ → Fin 3 := fun v =>
    if hv : v < n then Classical.choose (exists_col v hv) else 0
  have hcolT : ∀ v (hv : v < n), isT v (col v).val 0 := fun v hv => by
    simp only [col, dite_eq_left hv]
    exact Classical.choose_spec (exists_col v hv)
  refine ⟨col, fun e he => ?_⟩
  obtain ⟨ei, hei, hget⟩ := List.mem_iff_getElem.mp he
  obtain ⟨hu, hw, _⟩ := hb e he
  intro hEq
  set c := (col e.1).val
  have hc : c < 3 := (col e.1).isLt
  have hTu : isT e.1 c (ei + 1) := ring_all hu hc (hcolT e.1 hu) (ei + 1) (by omega)
  have hTw : isT e.2 c (ei + 1) := by
    have h0w : isT e.2 c 0 := by
      have := hcolT e.2 hw
      rwa [← hEq] at this
    exact ring_all hw hc h0w (ei + 1) (by omega)
  -- Look at the edge-clause triple for `(ei, c)`.
  have hP_lt : R + n + 3 * ei + c < N := by
    have h0 : n = 0 → m = 0 := by
      intro hn; omega
    have hsum := garbageBase_add_count h0
    unfold garbageBase at hsum
    omega
  obtain ⟨t, ⟨htM, htfst⟩, _⟩ := hX (R + n + 3 * ei + c) hP_lt
  rcases edge_mem_of_fst hei hc (hsub.subset htM) htfst with hzu | hzw
  · rw [hget] at hzu
    have hidxR : idx n e.1 c (ei + 1) < R := idx_lt hu hc (m := m) (by omega)
    have hz_lt : 2 * idx n e.1 c (ei + 1) < N := by omega
    obtain ⟨_, _, huniq⟩ := hZ (2 * idx n e.1 c (ei + 1)) hz_lt
    have heq := (huniq _ ⟨htM, hzu⟩).trans (huniq _ ⟨hTu, rfl⟩).symm
    have h1 : t.1 = idx n e.1 c (ei + 1) := congrArg Prod.fst heq
    omega
  · rw [hget] at hzw
    have hidxR : idx n e.2 c (ei + 1) < R := idx_lt hw hc (m := m) (by omega)
    have hz_lt : 2 * idx n e.2 c (ei + 1) < N := by omega
    obtain ⟨_, _, huniq⟩ := hZ (2 * idx n e.2 c (ei + 1)) hz_lt
    have heq := (huniq _ ⟨htM, hzw⟩).trans (huniq _ ⟨hTw, rfl⟩).symm
    have h1 : t.1 = idx n e.2 c (ei + 1) := congrArg Prod.fst heq
    omega

private theorem col3Dec_eq_3DM {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) = threeDimensionalMatchingDec (bitEncode (colTo3DM n es)) := by
  classical
  have hr : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true, threeDimensionalMatchingDec, bitDecode_bitEncode,
    decide_eq_true_eq, and_iff_right hr, and_iff_right (wellFormed_colTo3DM hr),
    colorable_iff_exists_colProper hb]
  exact ⟨fun ⟨_, hc⟩ => feasible_of_colProper hb hc, colProper_of_feasible hb⟩

/-! ### Polynomial-time edge-clause unary emitter (`edgeEmit`) -/

private def edgeCoords (p lay u w : ℕ) : Fin 18 → ℕ
  | 0 | 1 | 3 | 4 => p
  | 2 => 2 * lay + 6 * u
  | 5 => 2 * lay + 6 * w
  | 6 | 7 | 9 | 10 => p + 1
  | 8 => 2 * lay + 6 * u + 2
  | 11 => 2 * lay + 6 * w + 2
  | 12 | 13 | 15 | 16 => p + 2
  | 14 => 2 * lay + 6 * u + 4
  | _ => 2 * lay + 6 * w + 4

private def eCoeffP : Fin 18 → ℕ
  | 0 | 1 | 3 | 4 | 6 | 7 | 9 | 10 | 12 | 13 | 15 | 16 => 1
  | _ => 0

private def eCoeffLay : Fin 18 → ℕ
  | 2 | 5 | 8 | 11 | 14 | 17 => 2
  | _ => 0

private def eCoeffU : Fin 18 → ℕ
  | 2 | 8 | 14 => 6
  | _ => 0

private def eCoeffW : Fin 18 → ℕ
  | 5 | 11 | 17 => 6
  | _ => 0

private def eConst : Fin 18 → ℕ
  | 0 | 1 | 2 | 3 | 4 | 5 => 0
  | 6 | 7 | 9 | 10 => 1
  | 8 | 11 | 12 | 13 | 15 | 16 => 2
  | _ => 4

private theorem edgeCoords_eq (p lay u w : ℕ) (k : Fin 18) :
    edgeCoords p lay u w k =
      eCoeffP k * p + eCoeffLay k * lay + eCoeffU k * u + eCoeffW k * w + eConst k := by
  fin_cases k <;> simp [edgeCoords, eCoeffP, eCoeffLay, eCoeffU, eCoeffW, eConst]

private def edgeOutOne (p lay u w : ℕ) : List Bool :=
  (List.finRange 18).flatMap fun k => uNum (edgeCoords p lay u w k)

private def edgeOutLoop (n3 : ℕ) : ℕ → ℕ → List (ℕ × ℕ) → List Bool
  | _, _, [] => []
  | p, lay, (u, w) :: es => edgeOutOne p lay u w ++ edgeOutLoop n3 (p + 3) (lay + n3) es

private theorem edgeOutLoop_eq_edgeTriples (n : ℕ) (es : List (ℕ × ℕ)) :
    edgeOutLoop (3 * n) (ringSize n es.length + n) (3 * n) es =
      (edgeTriples n es).flatMap uTriple := by
  have aux : ∀ (l : List (ℕ × ℕ)) (e : ℕ),
      edgeOutLoop (3 * n) (ringSize n es.length + n + 3 * e) (3 * n * (e + 1)) l =
        ((l.zipIdx e).flatMap fun p =>
          [(ringSize n es.length + n + 3 * p.2, ringSize n es.length + n + 3 * p.2,
              2 * idx n p.1.1 0 (p.2 + 1)),
           (ringSize n es.length + n + 3 * p.2, ringSize n es.length + n + 3 * p.2,
              2 * idx n p.1.2 0 (p.2 + 1)),
           (ringSize n es.length + n + 3 * p.2 + 1, ringSize n es.length + n + 3 * p.2 + 1,
              2 * idx n p.1.1 1 (p.2 + 1)),
           (ringSize n es.length + n + 3 * p.2 + 1, ringSize n es.length + n + 3 * p.2 + 1,
              2 * idx n p.1.2 1 (p.2 + 1)),
           (ringSize n es.length + n + 3 * p.2 + 2, ringSize n es.length + n + 3 * p.2 + 2,
              2 * idx n p.1.1 2 (p.2 + 1)),
           (ringSize n es.length + n + 3 * p.2 + 2, ringSize n es.length + n + 3 * p.2 + 2,
              2 * idx n p.1.2 2 (p.2 + 1))]).flatMap uTriple := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons ew l ih =>
      obtain ⟨u, w⟩ := ew
      intro e
      simp only [edgeOutLoop, List.zipIdx_cons, List.flatMap_cons, List.flatMap_append]
      rw [show ringSize n es.length + n + 3 * e + 3 =
          ringSize n es.length + n + 3 * (e + 1) by omega,
        show 3 * n * (e + 1) + 3 * n = 3 * n * (e + 1 + 1) by ring, ih (e + 1)]
      congr 1
      have hfin : List.finRange 18 =
          [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17] := rfl
      simp only [edgeOutOne, hfin, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        edgeCoords, uTriple, idx, List.append_assoc]
      have h0u : 2 * (3 * n * (e + 1)) + 6 * u = 2 * (3 * ((e + 1) * n + u) + 0) := by ring
      have h0w : 2 * (3 * n * (e + 1)) + 6 * w = 2 * (3 * ((e + 1) * n + w) + 0) := by ring
      have h1u : 2 * (3 * n * (e + 1)) + 6 * u + 2 = 2 * (3 * ((e + 1) * n + u) + 1) := by ring
      have h1w : 2 * (3 * n * (e + 1)) + 6 * w + 2 = 2 * (3 * ((e + 1) * n + w) + 1) := by ring
      have h2u : 2 * (3 * n * (e + 1)) + 6 * u + 4 = 2 * (3 * ((e + 1) * n + u) + 2) := by ring
      have h2w : 2 * (3 * n * (e + 1)) + 6 * w + 4 = 2 * (3 * ((e + 1) * n + w) + 2) := by ring
      rw [h2w, h2u, h1w, h1u, h0w, h0u]
  simpa [edgeTriples] using aux es 0

/-- Edge-clause instance of the shared `RQMachine`:
data symbols `0 = p`, `1 = lay`, `2 = n3`, `3 = u`, `4 = w`;
control phases `0 = loadU`, `1 = loadW`, `2 = adv`. -/
private def edgeMachine : RQMachine 5 17 3 where
  hFit := by decide
  coeff k d := match d with
    | 0 => eCoeffP k | 1 => eCoeffLay k | 2 => 0 | 3 => eCoeffU k | 4 => eCoeffW k
  const := eConst
  afterEmit := 2
  flagA := 0
  flagB := 0
  rewrite _ t := t
  rewrite_inl _ _ := rfl
  pushData d mp := match d, mp with
    | 3, some (.ctrl 2) => []
    | 4, some (.ctrl 2) => []
    | 2, some (.ctrl 2) => [.inl 2, .inl 1]
    | d, _ => [.inl d]
  readsBit c := match c with | 0 | 1 => true | 2 => false
  pushCtrl c _ _ := match c with
    | 2 => [.inl 0, .inl 0, .inl 0, .inr (.ctrl 0)]
    | _ => []
  onBit c ob := match c, ob with
    | 0, some true => [.inl 3, .inr (.ctrl 0)]
    | 0, some false => [.inr (.ctrl 1)]
    | 1, some true => [.inl 4, .inr (.ctrl 1)]
    | 1, some false => [.inr (.emit 0)]
    | _, _ => []
  maxPush := 4
  pushData_le d mp := by
    fin_cases d <;> cases mp with
    | none => simp
    | some ph => cases ph with | emit _ => simp | ctrl c => fin_cases c <;> simp
  pushCtrl_le c _ _ := by fin_cases c <;> simp
  onBit_le c ob := by fin_cases c <;> cases ob with | none => simp | some b => cases b <;> simp

private theorem edge_rot_idle (c : Fin 3) (hc : c = 0 ∨ c = 1)
    {xs : List (RQSym 5 17 3)} (hxs : RQNoMk xs) (rem out : List Bool) :
    (rqStep edgeMachine)^[xs.length] (xs ++ [.inr (.ctrl c)], rem, out) =
      (.inr (.ctrl c) :: xs, rem, out) := by
  have hpd : ∀ d : Fin 5, edgeMachine.pushData d (some (.ctrl c)) = [.inl d] := fun d => by
    rcases hc with rfl | rfl <;> fin_cases d <;> rfl
  have hr := rqStep_rot_ctrl edgeMachine c xs [] rem out hxs (fun _ h => by cases h)
    (fun _ _ => rfl)
    (fun d _ u hu => by rw [hpd, List.mem_singleton] at hu; subst hu; intro ph h; cases h)
  rw [rqFlatMap_id hpd hxs] at hr
  simpa using hr

private theorem edge_loadU :
    ∀ (u : ℕ) (xs : List (RQSym 5 17 3)) (r out : List Bool), RQNoMk xs →
      ∃ t, t ≤ (u + 1) * (xs.length + u + 1) ∧
        (rqStep edgeMachine)^[t] (.inr (.ctrl 0) :: xs, List.replicate u true ++ false :: r, out) =
          (.inr (.ctrl 1) :: (xs ++ List.replicate u (.inl 3)), r, out)
  | 0, xs, r, out, hxs => by
    have h1 : rqStep edgeMachine (.inr (.ctrl 0) :: xs, false :: r, out) =
        (xs ++ [.inr (.ctrl 1)], r, out) := by
      dsimp only [rqStep, edgeMachine]; simp
    have h2 := edge_rot_idle 1 (Or.inr rfl) hxs r out
    refine ⟨xs.length + 1, by omega, ?_⟩
    simp only [List.replicate_zero, List.nil_append, List.append_nil, Function.iterate_succ_apply]
    rw [h1, h2]
  | u + 1, xs, r, out, hxs => by
    have h1 : rqStep edgeMachine (.inr (.ctrl 0) :: xs,
          true :: (List.replicate u true ++ false :: r), out) =
        ((xs ++ [.inl 3]) ++ [.inr (.ctrl 0)], List.replicate u true ++ false :: r, out) := by
      dsimp only [rqStep, edgeMachine]; simp [List.append_assoc]
    have hxs1 : RQNoMk (xs ++ [Sum.inl 3]) := fun s hs => by
      rcases List.mem_append.mp hs with hs | hs
      · exact hxs s hs
      · rw [List.mem_singleton.mp hs]; intro ph h; cases h
    have h2 := edge_rot_idle 0 (Or.inl rfl) hxs1 (List.replicate u true ++ false :: r) out
    obtain ⟨t', ht', hrec⟩ := edge_loadU u (xs ++ [Sum.inl 3]) r out hxs1
    refine ⟨t' + ((xs ++ [Sum.inl 3]).length + 1), ?_, ?_⟩
    · simp only [List.length_append, List.length_singleton] at ht' ⊢
      nlinarith
    · rw [List.replicate_succ, List.cons_append, Function.iterate_add_apply,
        Function.iterate_succ_apply, h1, h2, hrec]
      simp [List.replicate_succ, List.append_assoc]

private theorem edge_loadW :
    ∀ (w : ℕ) (xs : List (RQSym 5 17 3)) (r out : List Bool), RQNoMk xs →
      ∃ t, t ≤ (w + 1) * (xs.length + w + 1) ∧
        (rqStep edgeMachine)^[t] (.inr (.ctrl 1) :: xs, List.replicate w true ++ false :: r, out) =
          (xs ++ List.replicate w (.inl 4) ++ [.inr (.emit 0)], r, out)
  | 0, xs, r, out, _ =>
    ⟨1, by omega, by rw [Function.iterate_one]; dsimp only [rqStep, edgeMachine]; simp⟩
  | w + 1, xs, r, out, hxs => by
    have h1 : rqStep edgeMachine (.inr (.ctrl 1) :: xs,
          true :: (List.replicate w true ++ false :: r), out) =
        ((xs ++ [.inl 4]) ++ [.inr (.ctrl 1)], List.replicate w true ++ false :: r, out) := by
      dsimp only [rqStep, edgeMachine]; simp [List.append_assoc]
    have hxs1 : RQNoMk (xs ++ [Sum.inl 4]) := fun s hs => by
      rcases List.mem_append.mp hs with hs | hs
      · exact hxs s hs
      · rw [List.mem_singleton.mp hs]; intro ph h; cases h
    have h2 := edge_rot_idle 1 (Or.inr rfl) hxs1 (List.replicate w true ++ false :: r) out
    obtain ⟨t', ht', hrec⟩ := edge_loadW w (xs ++ [Sum.inl 4]) r out hxs1
    refine ⟨t' + ((xs ++ [Sum.inl 4]).length + 1), ?_, ?_⟩
    · simp only [List.length_append, List.length_singleton] at ht' ⊢
      nlinarith
    · rw [List.replicate_succ, List.cons_append, Function.iterate_add_apply,
        Function.iterate_succ_apply, h1, h2, hrec]
      simp [List.replicate_succ, List.append_assoc]

private def edgeAdvMap : RQSym 5 17 3 → List (RQSym 5 17 3)
  | .inl d => edgeMachine.pushData d (some (.ctrl 2))
  | .inr _ => []

private theorem edgeAdvMap_counts (l : List (RQSym 5 17 3)) (hl : RQNoMk l) :
    RQNoMk (l.flatMap edgeAdvMap) ∧
    (l.flatMap edgeAdvMap).count (.inl 0) = l.count (.inl 0) ∧
    (l.flatMap edgeAdvMap).count (.inl 1) = l.count (.inl 1) + l.count (.inl 2) ∧
    (l.flatMap edgeAdvMap).count (.inl 2) = l.count (.inl 2) ∧
    (l.flatMap edgeAdvMap).count (.inl 3) = 0 ∧
    (l.flatMap edgeAdvMap).count (.inl 4) = 0 ∧
    (l.flatMap edgeAdvMap).length ≤ l.length + l.count (.inl 2) := by
  have ha : ∀ d : Fin 5, edgeAdvMap (.inl d) =
      if d.val = 0 then [.inl 0] else if d.val = 1 then [.inl 1]
      else if d.val = 2 then [.inl 2, .inl 1] else [] := fun d => by fin_cases d <;> rfl
  induction l with
  | nil => simp [RQNoMk]
  | cons s l ih =>
    cases s with
    | inr ph => exact absurd rfl (hl _ List.mem_cons_self ph)
    | inl d =>
      obtain ⟨hnm, hp, hlay, hn3, hu, hw, hlen⟩ := ih fun t ht => hl t (List.mem_cons_of_mem _ ht)
      rw [List.flatMap_cons, ha d]
      fin_cases d <;> simp only [↓reduceIte, Nat.reduceEqDiff]
      · refine ⟨fun t ht => by
          rcases List.mem_cons.mp ht with rfl | ht
          · intro ph h; cases h
          · exact hnm t ht,
          by simp [hp], by simp [hlay], by simp [hn3], by simp [hu], by simp [hw], ?_⟩
        rw [List.singleton_append, List.length_cons, List.length_cons, List.count_cons_of_ne]
        · omega
        · decide
      · refine ⟨fun t ht => by
          rcases List.mem_cons.mp ht with rfl | ht
          · intro ph h; cases h
          · exact hnm t ht,
          by simp [hp], by simp [hlay]; omega, by simp [hn3], by simp [hu], by simp [hw], ?_⟩
        rw [List.singleton_append, List.length_cons, List.length_cons, List.count_cons_of_ne]
        · omega
        · decide
      · refine ⟨fun t ht => by
          simp only [List.cons_append, List.nil_append, List.mem_cons] at ht
          rcases ht with rfl | rfl | ht
          · intro ph h; cases h
          · intro ph h; cases h
          · exact hnm t ht,
          by simp [hp], by simp [hlay]; omega, by simp [hn3], by simp [hu], by simp [hw], ?_⟩
        have hc2 : ((Sum.inl ⟨2, by omega⟩ : RQSym 5 17 3) :: l).count (.inl 2) =
            l.count (.inl 2) + 1 := List.count_cons_self
        rw [List.cons_append, List.singleton_append, List.length_cons, List.length_cons,
          List.length_cons, hc2]
        omega
      · refine ⟨by simpa using hnm, by simp [hp], by simp [hlay], by simp [hn3], by simp [hu],
          by simp [hw], ?_⟩
        rw [List.nil_append, List.length_cons, List.count_cons_of_ne]
        · omega
        · decide
      · refine ⟨by simpa using hnm, by simp [hp], by simp [hlay], by simp [hn3], by simp [hu],
          by simp [hw], ?_⟩
        rw [List.nil_append, List.length_cons, List.count_cons_of_ne]
        · omega
        · decide

private theorem edge_loop (n3 : ℕ) :
    ∀ (es : List (ℕ × ℕ)) (xs : List (RQSym 5 17 3)) (out : List Bool), RQNoMk xs →
      xs.count (.inl 2) = n3 → xs.count (.inl 3) = 0 → xs.count (.inl 4) = 0 →
      ∃ xs' t, RQNoMk xs' ∧
        t ≤ (edgeBits es).length * (22 * (xs.length + es.length * (n3 + 3) +
          (edgeBits es).length + 2)) + 1 ∧
        (rqStep edgeMachine)^[t] (.inr (.ctrl 0) :: xs, edgeBits es, out) =
          (xs', [], out ++ edgeOutLoop n3 (xs.count (.inl 0)) (xs.count (.inl 1)) es)
  | [], xs, out, hxs, _, _, _ =>
    ⟨xs, 1, hxs, by simp, by
      rw [Function.iterate_one]; dsimp only [rqStep, edgeMachine, edgeBits, edgeOutLoop]; simp⟩
  | (u, w) :: es, xs, out, hxs, hn3, hu0, hw0 => by
    have heb : edgeBits ((u, w) :: es) =
        List.replicate u true ++ false :: (List.replicate w true ++ false :: edgeBits es) := by
      simp [edgeBits, List.append_assoc]
    obtain ⟨tU, htU, hU⟩ := edge_loadU u xs (List.replicate w true ++ false :: edgeBits es) out hxs
    let xsU := xs ++ List.replicate u (.inl 3)
    have hxsU : RQNoMk xsU := fun s hs => by
      rcases List.mem_append.mp hs with hs | hs
      · exact hxs s hs
      · rw [(List.mem_replicate.mp hs).2]; intro ph h; cases h
    obtain ⟨tW, htW, hW⟩ := edge_loadW w xsU (edgeBits es) out hxsU
    let xsW := xsU ++ List.replicate w (.inl 4)
    have hxsW : RQNoMk xsW := fun s hs => by
      rcases List.mem_append.mp hs with hs | hs
      · exact hxsU s hs
      · rw [(List.mem_replicate.mp hs).2]; intro ph h; cases h
    have hcW : xsW.count (.inl 0) = xs.count (.inl 0) ∧ xsW.count (.inl 1) = xs.count (.inl 1) ∧
        xsW.count (.inl 2) = n3 ∧ xsW.count (.inl 3) = u ∧ xsW.count (.inl 4) = w := by
      simp [xsW, xsU, List.count_append, List.count_replicate, hn3, hu0, hw0]
    have hEm := rqStep_emitAll edgeMachine (fun _ _ => rfl)
      (fun d _ => by fin_cases d <;> rfl) hxsW (edgeBits es) out
    have hsum_eq : ∀ k : Fin 18,
        (∑ d : Fin 5, edgeMachine.coeff k d * xsW.count (.inl d)) + edgeMachine.const k =
          edgeCoords (xs.count (.inl 0)) (xs.count (.inl 1)) u w k := fun k => by
      rw [edgeCoords_eq, Fin.sum_univ_five]
      simp [edgeMachine, hcW.1, hcW.2.1, hcW.2.2.2.1, hcW.2.2.2.2]
    simp_rw [hsum_eq] at hEm
    have hEm' : (rqStep edgeMachine)^[18 * (xsW.length + 1)]
        (xsW ++ [.inr (.emit 0)], edgeBits es, out) =
        (xsW ++ [.inr (.ctrl 2)], edgeBits es,
          out ++ edgeOutOne (xs.count (.inl 0)) (xs.count (.inl 1)) u w) := hEm
    let out1 := out ++ edgeOutOne (xs.count (.inl 0)) (xs.count (.inl 1)) u w
    have hAdv1 : (rqStep edgeMachine)^[xsW.length] (xsW ++ [.inr (.ctrl 2)], edgeBits es, out1) =
        (.inr (.ctrl 2) :: xsW.flatMap edgeAdvMap, edgeBits es, out1) := by
      have hr := rqStep_rot_ctrl edgeMachine 2 xsW [] (edgeBits es) out1 hxsW
        (fun _ h => by cases h) (fun _ _ => rfl)
        (fun d _ t ht => by
          have ha : edgeMachine.pushData d (some (.ctrl 2)) =
              if d.val = 0 then [.inl 0] else if d.val = 1 then [.inl 1]
              else if d.val = 2 then [.inl 2, .inl 1] else [] := by fin_cases d <;> rfl
          rw [ha] at ht
          fin_cases d <;> simp only [↓reduceIte, Nat.reduceEqDiff] at ht
          · rw [List.mem_singleton] at ht; subst ht; intro ph h; cases h
          · rw [List.mem_singleton] at ht; subst ht; intro ph h; cases h
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
            rcases ht with rfl | rfl <;> (intro ph h; cases h)
          · cases ht
          · cases ht)
      rw [List.nil_append] at hr
      rw [hr]; congr 3; funext s; cases s <;> rfl
    let xsA := xsW.flatMap edgeAdvMap
    have hAdv2 : rqStep edgeMachine (.inr (.ctrl 2) :: xsA, edgeBits es, out1) =
        ((xsA ++ [.inl 0, .inl 0, .inl 0]) ++ [.inr (.ctrl 0)], edgeBits es, out1) := by
      dsimp only [rqStep, edgeMachine]; simp [List.append_assoc]
    obtain ⟨hnmA, hpA, hlayA, hn3A, huA, hwA, hlenA⟩ := edgeAdvMap_counts xsW hxsW
    let xsNext := xsA ++ [.inl 0, .inl 0, .inl 0]
    have hxsNext : RQNoMk xsNext := fun s hs => by
      rcases List.mem_append.mp hs with hs | hs
      · exact hnmA s hs
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl <;> (intro ph h; cases h)
    have hAdv3 := edge_rot_idle 0 (Or.inl rfl) hxsNext (edgeBits es) out1
    have hlenNext : xsNext.length ≤ xs.length + (n3 + 3) := by
      have hdrop : (xsW.flatMap edgeAdvMap).length ≤ xs.length + n3 := by
        have h1 : (xsU.flatMap edgeAdvMap).length = (xs.flatMap edgeAdvMap).length := by
          have hrep : (List.replicate u (Sum.inl 3 : RQSym 5 17 3)).flatMap edgeAdvMap = [] := by
            induction u with
            | zero => rfl
            | succ _ _ => simp [List.replicate_succ, edgeAdvMap, edgeMachine]
          simp [xsU, List.flatMap_append, hrep]
        have h2 : (xsW.flatMap edgeAdvMap).length = (xsU.flatMap edgeAdvMap).length := by
          have hrep : (List.replicate w (Sum.inl 4 : RQSym 5 17 3)).flatMap edgeAdvMap = [] := by
            induction w with
            | zero => rfl
            | succ _ _ => simp [List.replicate_succ, edgeAdvMap, edgeMachine]
          simp [xsW, List.flatMap_append, hrep]
        have h3 := (edgeAdvMap_counts xs hxs).2.2.2.2.2.2
        rw [h2, h1]; omega
      simp only [xsNext, xsA, List.length_append, List.length_cons, List.length_nil]
      omega
    obtain ⟨xs', t', hxs', ht', hrec⟩ := edge_loop n3 es xsNext out1 hxsNext
      (by simp [xsNext, xsA, hn3A, hcW.2.2.1])
      (by simp [xsNext, xsA, huA])
      (by simp [xsNext, xsA, hwA])
    have hcNextP : xsNext.count (.inl 0) = xs.count (.inl 0) + 3 := by
      simp [xsNext, xsA, List.count_append, hpA, hcW.1]
    have hcNextL : xsNext.count (.inl 1) = xs.count (.inl 1) + n3 := by
      simp [xsNext, xsA, List.count_append, hlayA, hcW.2.1, hcW.2.2.1]
    refine ⟨xs', t' + (xsNext.length + (1 + (xsW.length + (18 * (xsW.length + 1) +
        (tW + tU))))), hxs', ?_, ?_⟩
    · have hlenEB : (edgeBits ((u, w) :: es)).length = u + w + 2 + (edgeBits es).length := by
        rw [heb]; simp; omega
      have hxsWlen : xsW.length = xs.length + u + w := by simp [xsW, xsU]; omega
      have hxsUlen : xsU.length = xs.length + u := by simp [xsU]
      set B := xs.length + (es.length + 1) * (n3 + 3) + (edgeBits ((u, w) :: es)).length + 2
      have hB1 : xsNext.length + es.length * (n3 + 3) + (edgeBits es).length + 2 ≤ B := by
        have : (es.length + 1) * (n3 + 3) = es.length * (n3 + 3) + (n3 + 3) := by ring
        omega
      have ht'B : t' ≤ (edgeBits es).length * (22 * B) + 1 := by
        have := Nat.mul_le_mul_left (edgeBits es).length (Nat.mul_le_mul_left 22 hB1)
        omega
      have hxsWB : xsW.length + 1 ≤ B := by omega
      have hxsNB : xsNext.length + 1 ≤ B := by omega
      have htUB : tU ≤ (u + 1) * B := by
        have := Nat.mul_le_mul_left (u + 1) (show xs.length + u + 1 ≤ B by omega); omega
      have htWB : tW ≤ (w + 1) * B := by
        rw [hxsUlen] at htW
        have := Nat.mul_le_mul_left (w + 1) (show xs.length + u + w + 1 ≤ B by omega); omega
      have hone : xsNext.length + (1 + (xsW.length + (18 * (xsW.length + 1) + (tW + tU)))) ≤
          (u + w + 2) * (22 * B) := by nlinarith
      have hmul : (u + w + 2) * (22 * B) + (edgeBits es).length * (22 * B) =
          (edgeBits ((u, w) :: es)).length * (22 * B) := by rw [hlenEB]; ring
      change t' + _ ≤ (edgeBits ((u, w) :: es)).length * (22 * B) + 1
      omega
    · rw [heb, Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
        Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
        Function.iterate_one, hU, hW, hEm', hAdv1, hAdv2, hAdv3, hrec, hcNextP, hcNextL]
      simp [out1, edgeOutLoop, List.append_assoc]

private def edgeBlocks : Fin 2 → List (Fin 5)
  | 0 => [0]
  | 1 => [1, 2]

private def edgeEmit : List Bool → List Bool :=
  rqRun edgeMachine (rqInit edgeMachine Nat.zero_lt_two edgeBlocks 0)

private theorem isPolyTime_edgeEmit : IsPolyTime edgeEmit :=
  isPolyTime_rqRun edgeMachine (isPolyTime_rqInit edgeMachine Nat.zero_lt_two edgeBlocks 0)

private theorem edgeEmit_eq (n : ℕ) (es : List (ℕ × ℕ)) :
    edgeEmit (List.replicate (ringSize n es.length + n) true ++ false ::
        (List.replicate (3 * n) true ++ false :: edgeBits es)) =
      (edgeTriples n es).flatMap uTriple := by
  have hrep : ∀ c : ℕ,
      ((List.replicate c ()).flatMap fun _ => ([Sum.inl 0] : List (RQSym 5 17 3))) =
        List.replicate c (.inl 0) := fun c => by
    induction c with | zero => rfl | succ c ih => simp [List.replicate_succ, ih]
  let xs : List (RQSym 5 17 3) :=
    List.replicate (ringSize n es.length + n) (.inl 0) ++
      (List.replicate (3 * n) ()).flatMap fun _ => [.inl 1, .inl 2]
  have hrep2 : ∀ k : ℕ,
      let l := (List.replicate k ()).flatMap fun _ => ([.inl 1, .inl 2] : List (RQSym 5 17 3))
      RQNoMk l ∧ l.length = 2 * k ∧ l.count (.inl 0) = 0 ∧ l.count (.inl 1) = k ∧
        l.count (.inl 2) = k ∧ l.count (.inl 3) = 0 ∧ l.count (.inl 4) = 0 := fun k => by
    induction k with
    | zero => simp [RQNoMk]
    | succ k ih =>
      obtain ⟨hnm, hlen, hp, hlay, hn3, hu, hw⟩ := ih
      refine ⟨fun s hs => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [List.replicate_succ, List.flatMap_cons, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false] at hs
        rcases hs with (rfl | rfl) | hs
        · intro ph h; cases h
        · intro ph h; cases h
        · exact hnm s hs
      · simp [List.replicate_succ, List.flatMap_cons, hlen]; omega
      · simp [List.replicate_succ, List.flatMap_cons, hp]
      · simp [List.replicate_succ, List.flatMap_cons, hlay]
      · simp [List.replicate_succ, List.flatMap_cons, hn3]
      · simp [List.replicate_succ, List.flatMap_cons, hu]
      · simp [List.replicate_succ, List.flatMap_cons, hw]
  obtain ⟨hnmR, hlenR, hpR, hlayR, hn3R, huR, hwR⟩ := hrep2 (3 * n)
  have hxs : RQNoMk xs := fun s hs => by
    rcases List.mem_append.mp hs with hs | hs
    · rw [(List.mem_replicate.mp hs).2]; intro ph h; cases h
    · exact hnmR s hs
  have hcp : xs.count (.inl 0) = ringSize n es.length + n := by
    simp [xs, List.count_append, hpR]
  have hcl : xs.count (.inl 1) = 3 * n := by
    simp [xs, List.count_append, List.count_replicate, hlayR]
  have hcn : xs.count (.inl 2) = 3 * n := by
    simp [xs, List.count_append, List.count_replicate, hn3R]
  have hcu : xs.count (.inl 3) = 0 := by
    simp [xs, List.count_append, List.count_replicate, huR]
  have hcw : xs.count (.inl 4) = 0 := by
    simp [xs, List.count_append, List.count_replicate, hwR]
  obtain ⟨xs', t, hxs', ht, hrun⟩ := edge_loop (3 * n) es xs [] hxs hcn hcu hcw
  rw [hcp, hcl, edgeOutLoop_eq_edgeTriples, List.nil_append] at hrun
  have hinit : rqInit edgeMachine (by omega) edgeBlocks 0
      (List.replicate (ringSize n es.length + n) true ++ false ::
        (List.replicate (3 * n) true ++ false :: edgeBits es)) =
      rqFlat edgeMachine (.inr (.ctrl 0) :: xs, edgeBits es, []) := by
    have h := rqInit_eq2 edgeMachine edgeBlocks 0 (ringSize n es.length + n) (3 * n) (edgeBits es)
    simpa [edgeBlocks, hrep, xs] using h
  have hinitLen : (rqFlat edgeMachine (.inr (.ctrl 0) :: xs, edgeBits es, [])).length =
      5 * (xs.length + 1) + 5 + (2 * (edgeBits es).length + 1) := by
    rw [rqFlat_length]; simp
  have hlenEB : 2 * es.length ≤ (edgeBits es).length := by
    induction es with
    | nil => simp [edgeBits]
    | cons e es ih => simp [edgeBits]; omega
  have hxsLen : xs.length = ringSize n es.length + n + 2 * (3 * n) := by simp [xs, hlenR]
  have hprod : es.length * (3 * n + 3) ≤ ringSize n es.length + 3 * es.length := by
    unfold ringSize; ring_nf; omega
  have htb :
      t ≤ 3 * (rqFlat edgeMachine (.inr (.ctrl 0) :: xs, edgeBits es, [])).length ^ 4 + 1 := by
    set L := (rqFlat edgeMachine (.inr (.ctrl 0) :: xs, edgeBits es, [])).length
    have hB : xs.length + es.length * (3 * n + 3) + (edgeBits es).length + 2 ≤ 2 * L := by omega
    have hEB : (edgeBits es).length ≤ L := by omega
    have hL6 : 6 ≤ L := by omega
    have h1 : (edgeBits es).length * (22 * (xs.length + es.length * (3 * n + 3) +
        (edgeBits es).length + 2)) ≤ L * (22 * (2 * L)) :=
      Nat.mul_le_mul hEB (Nat.mul_le_mul_left 22 hB)
    have hL2 : 36 ≤ L * L := by nlinarith
    have h2 : L * (22 * (2 * L)) + 1 ≤ 3 * L ^ 4 + 1 := by
      have : L ^ 4 = (L * L) * (L * L) := by ring
      nlinarith
    omega
  exact rqRun_eq edgeMachine _ _ (.inr (.ctrl 0) :: xs, edgeBits es, []) hinit
    (fun d => by fin_cases d <;> rfl) t xs' [] ((edgeTriples n es).flatMap uTriple) hxs' hrun htb

/-! ### Assembling the polynomial-time reduction from `encodeE n es` -/

private def getN : List Bool → List Bool :=
  scan (fun q b => if q then (true, []) else if b then (false, [true]) else (true, []))
    (fun _ => []) false

private def getNPred : List Bool → List Bool :=
  scan (fun (q : Fin 3) b =>
    match q with
    | 0 => if b then (1, []) else (2, [])
    | 1 => if b then (1, [true]) else (2, [])
    | 2 => (2, [])) (fun _ => []) 0

private def getM : List Bool → List Bool :=
  scan (fun (q : Fin 3) b =>
    match q with
    | 0 => if b then (0, []) else (1, [])
    | 1 => if b then (1, []) else (2, [])
    | 2 => if b then (2, []) else (1, [true])) (fun _ => []) 0

private def getEB : List Bool → List Bool :=
  scan (fun q b => if q then (true, [b]) else if b then (false, []) else (true, []))
    (fun _ => []) false

private def repU (c : ℕ) : List Bool → List Bool :=
  scan (fun (_ : Unit) _ => ((), List.replicate c true)) (fun _ => []) ()

private theorem getN_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    getN (encodeE n es) = List.replicate n true := by
  have hstop : ∀ r, scan (fun q b => if q then (true, []) else if b then (false, [true])
      else (true, [])) (fun _ => []) true r = [] := fun r => by
    induction r with | nil => rfl | cons _ _ ih => simp [scan, ih]
  rw [encodeE_eq]
  induction n with
  | zero => simp [getN, scan, hstop]
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append]
    change true :: getN (List.replicate n true ++ false :: edgeBits es) =
      true :: List.replicate n true
    rw [ih]

private theorem getNPred_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    getNPred (encodeE n es) = List.replicate (n - 1) true := by
  have h2 : ∀ r, scan (fun (q : Fin 3) b => match q with
      | 0 => if b then (1, []) else (2, [])
      | 1 => if b then (1, [true]) else (2, [])
      | 2 => (2, [])) (fun _ => []) 2 r = [] := fun r => by
    induction r with | nil => rfl | cons _ _ ih => simp [scan, ih]
  have h1 : ∀ k r, scan (fun (q : Fin 3) b => match q with
      | 0 => if b then (1, []) else (2, [])
      | 1 => if b then (1, [true]) else (2, [])
      | 2 => (2, [])) (fun _ => []) 1 (List.replicate k true ++ false :: r) =
      List.replicate k true := fun k r => by
    induction k with
    | zero => simp [scan, h2]
    | succ k ih => simp [List.replicate_succ, scan, ih]
  rw [encodeE_eq]
  cases n with
  | zero => simp [getNPred, scan, h2]
  | succ n => simp [getNPred, List.replicate_succ, scan, h1]

private theorem getM_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    getM (encodeE n es) = List.replicate es.length true := by
  let st : Fin 3 → Bool → Fin 3 × List Bool := fun q b =>
    match q with
    | 0 => if b then (0, []) else (1, [])
    | 1 => if b then (1, []) else (2, [])
    | 2 => if b then (2, []) else (1, [true])
  have hskip : ∀ (q : Fin 3) (hq : st q true = (q, [])) (k : ℕ) (r : List Bool),
      scan st (fun _ => []) q (List.replicate k true ++ r) = scan st (fun _ => []) q r := by
    intro q hq k r
    induction k with | zero => rfl | succ k ih => simp [List.replicate_succ, scan, hq, ih]
  have heb : ∀ l : List (ℕ × ℕ),
      scan st (fun _ => []) 1 (edgeBits l) = List.replicate l.length true := fun l => by
    induction l with
    | nil => rfl
    | cons e l ih =>
      simp only [edgeBits, List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append]
      rw [hskip 1 rfl e.1]
      simp only [scan, st, Bool.false_eq_true, ↓reduceIte, List.nil_append]
      rw [hskip 2 rfl e.2]
      change true :: scan st (fun _ => []) 1 (edgeBits l) = List.replicate (l.length + 1) true
      rw [ih, List.replicate_succ]
  rw [encodeE_eq]
  change scan st (fun _ => []) 0 (List.replicate n true ++ false :: edgeBits es) = _
  rw [hskip 0 rfl n]
  simp [scan, st, heb]

private theorem getEB_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    getEB (encodeE n es) = edgeBits es := by
  have hcopy : ∀ r, scan (fun q b => if q then (true, [b]) else if b then (false, [])
      else (true, [])) (fun _ => []) true r = r := fun r => by
    induction r with | nil => rfl | cons _ _ ih => simp [scan, ih]
  rw [encodeE_eq]
  induction n with
  | zero => simp [getEB, scan, hcopy]
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append]
    simpa [getEB, scan] using ih

private theorem repU_replicate (c k : ℕ) :
    repU c (List.replicate k true) = List.replicate (c * k) true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ]
    change List.replicate c true ++ repU c (List.replicate k true) = _
    rw [ih, ← List.replicate_add]
    congr 1; ring

private def u3n (x : List Bool) : List Bool := repU 3 (getN x)
private def u3nm (x : List Bool) : List Bool :=
  mulUnary (u3n x ++ (prependConst [false] (getM x ++ [false])))
private def uR (x : List Bool) : List Bool := u3nm x ++ u3n x
private def uNraw (x : List Bool) : List Bool := uR x ++ uR x
private def uNentry (x : List Bool) : List Bool := repU 2 (uNraw x) ++ [false]
private def uM0 (x : List Bool) : List Bool := uR x ++ (getN x ++ repU 3 (getM x))
private def uG (x : List Bool) : List Bool :=
  repU 2 (getN x) ++ mulUnary (repU 3 (getNPred x) ++ prependConst [false] (getM x ++ [false]))

private def specRA : Fin 6 → ℕ × ℕ × ℕ
  | 0 => (0, 1, 0) | 1 => (0, 1, 0) | 2 => (0, 2, 0)
  | 3 => (0, 1, 0) | 4 => (1, 1, 0) | 5 => (0, 2, 1)

private def specRB : Fin 6 → ℕ × ℕ × ℕ
  | 0 => (1, 1, 0) | 1 => (1, 1, 0) | 2 => (2, 2, 0)
  | 3 => (1, 1, 0) | 4 => (0, 1, 0) | 5 => (2, 2, 1)

private def specVtx : Fin 9 → ℕ × ℕ × ℕ
  | 0 => (1, 1, 0) | 1 => (1, 1, 0) | 2 => (0, 6, 1)
  | 3 => (1, 1, 0) | 4 => (1, 1, 0) | 5 => (0, 6, 3)
  | 6 => (1, 1, 0) | 7 => (1, 1, 0) | 8 => (0, 6, 5)

private def specGarb : Fin 3 → ℕ × ℕ × ℕ
  | 0 => (1, 0, 0) | 1 => (1, 0, 0) | 2 => (0, 1, 0)

private def emitRA (x : List Bool) : List Bool :=
  gridEmit (by omega) specRA (u3n x ++ prependConst [false, true, false] (u3nm x ++ [false]))

private def emitRB (x : List Bool) : List Bool :=
  gridEmit (by omega) specRB (u3nm x ++ prependConst [false, true, false] (u3n x ++ [false]))

private def emitVtx (x : List Bool) : List Bool :=
  gridEmit (by omega) specVtx (uR x ++ prependConst [false, true, false] (getN x ++ [false]))

private def emitEdg (x : List Bool) : List Bool :=
  edgeEmit (uR x ++ (getN x ++ prependConst [false] (u3n x ++ prependConst [false] (getEB x))))

private def emitGarb (x : List Bool) : List Bool :=
  gridEmit (by omega) specGarb
    (uM0 x ++ prependConst [false] (uG x ++ prependConst [false] (uNraw x ++ [false])))

private def colBitsTo3DM (x : List Bool) : List Bool :=
  unaryInstToBin (uNentry x ++ (emitRA x ++ (emitRB x ++ (emitVtx x ++ (emitEdg x ++ emitGarb x)))))

private theorem isPolyTime_colBitsTo3DM : IsPolyTime colBitsTo3DM := by
  have hN : IsPolyTime getN := polyScan _ _ _
  have hNP : IsPolyTime getNPred := polyScan _ _ _
  have hM : IsPolyTime getM := polyScan _ _ _
  have hEB : IsPolyTime getEB := polyScan _ _ _
  have hRep : ∀ c, IsPolyTime (repU c) := fun _ => polyScan _ _ _
  have hC : ∀ w, IsPolyTime (fun _ : List Bool => w) := fun w => by
    have h : scan (fun (_ : Unit) _ => ((), [])) (fun _ => w) () = fun _ => w := by
      funext y; induction y with | nil => rfl | cons _ _ ih => simp [scan, ih]
    exact h ▸ polyScan (fun (_ : Unit) _ => ((), [])) (fun _ => w) ()
  have h3n : IsPolyTime u3n := hN.comp (hRep 3)
  have h3nm : IsPolyTime u3nm :=
    (polyAppend h3n ((polyAppend hM (hC [false])).comp (isPolyTime_prependConst [false]))).comp
      isPolyTime_mulUnary
  have hR : IsPolyTime uR := polyAppend h3nm h3n
  have hNraw : IsPolyTime uNraw := polyAppend hR hR
  have hNent : IsPolyTime uNentry := polyAppend (hNraw.comp (hRep 2)) (hC [false])
  have hM0 : IsPolyTime uM0 := polyAppend hR (polyAppend hN (hM.comp (hRep 3)))
  have hG : IsPolyTime uG :=
    polyAppend (hN.comp (hRep 2))
      ((polyAppend (hNP.comp (hRep 3))
        ((polyAppend hM (hC [false])).comp (isPolyTime_prependConst [false]))).comp
        isPolyTime_mulUnary)
  have hRA : IsPolyTime emitRA :=
    (polyAppend h3n ((polyAppend h3nm (hC [false])).comp
      (isPolyTime_prependConst [false, true, false]))).comp (isPolyTime_gridEmit (by omega) specRA)
  have hRB : IsPolyTime emitRB :=
    (polyAppend h3nm ((polyAppend h3n (hC [false])).comp
      (isPolyTime_prependConst [false, true, false]))).comp (isPolyTime_gridEmit (by omega) specRB)
  have hVtx : IsPolyTime emitVtx :=
    (polyAppend hR ((polyAppend hN (hC [false])).comp
      (isPolyTime_prependConst [false, true, false]))).comp (isPolyTime_gridEmit (by omega) specVtx)
  have hEdg : IsPolyTime emitEdg :=
    (polyAppend hR (polyAppend hN
      ((polyAppend h3n (hEB.comp (isPolyTime_prependConst [false]))).comp
        (isPolyTime_prependConst [false])))).comp isPolyTime_edgeEmit
  have hGarb : IsPolyTime emitGarb :=
    (polyAppend hM0
      ((polyAppend hG ((polyAppend hNraw (hC [false])).comp
        (isPolyTime_prependConst [false]))).comp
        (isPolyTime_prependConst [false]))).comp (isPolyTime_gridEmit (by omega) specGarb)
  exact (polyAppend hNent (polyAppend hRA (polyAppend hRB
    (polyAppend hVtx (polyAppend hEdg hGarb))))).comp isPolyTime_unaryInstToBin

private theorem colBitsTo3DM_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    colBitsTo3DM (encodeE n es) = bitEncode (colTo3DM n es) := by
  set m := es.length
  have h3n : u3n (encodeE n es) = List.replicate (3 * n) true := by
    simp [u3n, getN_encodeE, repU_replicate]
  have h3nm : u3nm (encodeE n es) = List.replicate (3 * n * m) true := by
    simp [u3nm, h3n, getM_encodeE, prependConst_eq, mulUnary_eq, m]
  have hR : uR (encodeE n es) = List.replicate (ringSize n m) true := by
    simp only [uR, h3nm, h3n, ← List.replicate_add]
    rfl
  have hNraw : uNraw (encodeE n es) = List.replicate (partSize n m) true := by
    simp only [uNraw, hR, ← List.replicate_add]
    rw [partSize_eq, two_mul]
  have hNent : uNentry (encodeE n es) = uNum (partSize n m) := by
    simp [uNentry, hNraw, repU_replicate, uNum]
  have hM0 : uM0 (encodeE n es) = List.replicate (garbageBase n m) true := by
    simp only [uM0, hR, getN_encodeE, getM_encodeE, repU_replicate, ← List.replicate_add]
    congr 1; unfold garbageBase; ring
  have hG : uG (encodeE n es) = List.replicate (garbageCount n m) true := by
    simp only [uG, getN_encodeE, getNPred_encodeE, getM_encodeE, repU_replicate,
      prependConst_eq, List.singleton_append, mulUnary_eq, ← List.replicate_add, m]
    rfl
  have hRA : emitRA (encodeE n es) = (ringTriplesA n m).flatMap uTriple := by
    unfold emitRA
    rw [h3n, h3nm, prependConst_eq]
    have h1 := gridEmit_eq (K := 5) (by omega) specRA (3 * n) 1 (3 * n * m)
    simpa [List.append_assoc] using h1.trans (by
      unfold gridOut ringTriplesA
      rw [List.flatMap_assoc]
      have hfin : List.finRange 6 = [0, 1, 2, 3, 4, 5] := rfl
      simp only [List.range_one, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        Nat.add_zero, hfin, specRA]
      refine List.flatMap_congr fun i _ => ?_
      simp [uTriple, List.append_assoc, Nat.add_comm])
  have hRB : emitRB (encodeE n es) = (ringTriplesB n m).flatMap uTriple := by
    unfold emitRB
    rw [h3nm, h3n, prependConst_eq]
    have h1 := gridEmit_eq (K := 5) (by omega) specRB (3 * n * m) 1 (3 * n)
    simpa [List.append_assoc] using h1.trans (by
      unfold gridOut ringTriplesB
      rw [List.flatMap_assoc]
      have hfin : List.finRange 6 = [0, 1, 2, 3, 4, 5] := rfl
      simp only [List.range_one, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        Nat.add_zero, hfin, specRB]
      refine List.flatMap_congr fun p _ => ?_
      simp only [uTriple, Nat.one_mul, Nat.zero_mul, Nat.zero_add, List.append_assoc]
      rw [show 2 * (3 * n * m) + 2 * p = 2 * (3 * n * m + p) by ring])
  have hVtx : emitVtx (encodeE n es) = (vtxTriples n m).flatMap uTriple := by
    unfold emitVtx
    rw [hR, getN_encodeE, prependConst_eq]
    have h1 := gridEmit_eq (K := 8) (by omega) specVtx (ringSize n m) 1 n
    simpa [List.append_assoc] using h1.trans (by
      unfold gridOut vtxTriples
      rw [List.flatMap_assoc]
      have hfin : List.finRange 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] := rfl
      simp only [List.range_one, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        Nat.add_zero, hfin, specVtx]
      refine List.flatMap_congr fun v _ => ?_
      simp [uTriple, List.append_assoc])
  have hEdg : emitEdg (encodeE n es) = (edgeTriples n es).flatMap uTriple := by
    unfold emitEdg
    rw [hR, getN_encodeE, h3n, getEB_encodeE, prependConst_eq, prependConst_eq]
    have h1 : List.replicate (ringSize n m) true ++ (List.replicate n true ++
        (false :: (List.replicate (3 * n) true ++ (false :: edgeBits es)))) =
        List.replicate (ringSize n es.length + n) true ++ false ::
          (List.replicate (3 * n) true ++ false :: edgeBits es) := by
      simp [← List.append_assoc, m]
    simpa [List.append_assoc] using (congrArg edgeEmit h1).trans (edgeEmit_eq n es)
  have hGarb : emitGarb (encodeE n es) = (garbageTriples n m).flatMap uTriple := by
    unfold emitGarb
    rw [hM0, hG, hNraw, prependConst_eq, prependConst_eq]
    have h1 := gridEmit_eq (K := 2) (by omega) specGarb (garbageBase n m) (garbageCount n m)
      (partSize n m)
    simpa [List.append_assoc] using h1.trans (by
      unfold gridOut garbageTriples
      rw [List.flatMap_assoc]
      have hfin : List.finRange 3 = [0, 1, 2] := rfl
      simp only [hfin, specGarb]
      refine List.flatMap_congr fun k _ => ?_
      rw [List.flatMap_map]
      refine List.flatMap_congr fun z _ => ?_
      simp [uTriple, List.append_assoc])
  unfold colBitsTo3DM
  rw [hNent, hRA, hRB, hVtx, hEdg, hGarb]
  have hu : uNum (partSize n m) ++
      ((ringTriplesA n m).flatMap uTriple ++
        ((ringTriplesB n m).flatMap uTriple ++
          ((vtxTriples n m).flatMap uTriple ++
            ((edgeTriples n es).flatMap uTriple ++ (garbageTriples n m).flatMap uTriple)))) =
      uInst (colTo3DM n es) := by
    simp [uInst, colTo3DM, List.flatMap_append, List.append_assoc, m]
  rw [hu, unaryInstToBin_uInst]

/-- **SAT reduces to 3-DIMENSIONAL MATCHING.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: M. R. Garey and D. S. Johnson, *Computers and
Intractability* (1979), 3-DIMENSIONAL MATCHING; R. M. Karp, "Reducibility among combinatorial
problems" (1972). -/
public theorem satDec_polyManyOneRed_threeDimensionalMatching :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec threeDimensionalMatchingDec := by
  refine ⟨colBitsTo3DM ∘ Cslib.Complexity.Karp.reduceCol,
    Cslib.Complexity.Karp.isPolyTime_reduceCol.comp isPolyTime_colBitsTo3DM, ?_⟩
  intro x
  apply (Cslib.Complexity.Karp.satDec_eq_col3Dec_reduceCol x).trans
  cases hd : Cslib.CookLevin.decodeCNF x with
  | some φ =>
    simp only [Function.comp_apply, reduceCol, hd, toCol, colBitsTo3DM_encodeE]
    exact col3Dec_eq_3DM fun e he =>
      (Cslib.Complexity.Karp.colGood_colSt φ).em_lt e (List.mem_reverse.1 he)
  | none =>
    simp only [Function.comp_apply, reduceCol, hd, noCol, colBitsTo3DM_encodeE]
    exact col3Dec_eq_3DM (by decide)

end MetaMathlibExt.Complexity.NPComplete.ThreeDimensionalMatching
