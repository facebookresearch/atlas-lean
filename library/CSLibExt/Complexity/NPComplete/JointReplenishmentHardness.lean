/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.JointReplenishmentDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.FlatMapRange
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SAT reduces to JOINT REPLENISHMENT (FINITE HORIZON)

This module proves `satDec_polyManyOneRed_jointReplenishment`: a polynomial-time many-one reduction
from `Cslib.CookLevin.satDec` to `jointReplenishmentDec`. The reduction and proof are derived here,
composing `SAT ≤ CLIQUE ≤ INDEPENDENT-SET ≤ VERTEX-COVER` (`Karp.CliqueComplete`) with a reduction
from exact-size VERTEX-COVER to JOINT REPLENISHMENT (FINITE HORIZON).

## References

For the underlying NP-hardness of JOINT REPLENISHMENT (FINITE HORIZON):
- [E. Arkin, D. Joneja, and R. Roundy, *Computational complexity of uncapacitated multi-echelon
  production planning problems* (pp. 61-66)][arkin1989computational] (not read; unverified).
- [M. Bienkowski, J. Byrka, M. Chrobak, N. Dobbs, T. Nowicki, M. Sviridenko, G. Świrszcz, and
  N. E. Young, *Approximation algorithms for the joint replenishment problem with deadlines*
  (pp. 545-560)][bienkowski2015approximation] (not read; unverified).
-/

namespace MetaMathlibExt.Complexity.NPComplete.JointReplenishment

open BitstringEncoding ComplexityTheory Computability Finset
open Cslib.Complexity Cslib.Complexity.Karp
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction
open Cslib.Complexity.PolynomialEncoding StreamScan FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize)
open MetaMathlibExt.Complexity.NPComplete.CardinalitySubsetSum (polyFramedLength)

private abbrev Bits := List Bool

/-! ### The target instance -/

-- Reduction from exact-size VERTEX-COVER on `n` vertices with oriented edge list `es` (`u < v`)
-- and target size `k ≤ n` to a `2n`-period JRP instance with major cost `K₀ = 3n + 3` and budget
-- `B = 6n² + 3n + 3k + 2n(n - 1)(n + 1)`:
-- * Anchor items (`0 ≤ u < n`): unit demand at even period `2u`, holding cost `B + 1`, minor
--   cost `0`. Every demand-satisfying (non-backlogging) plan with total cost at most `B` must
--   open every even period `2u` (proved in `even_period_open`).
-- * Vertex items (`0 ≤ u < n`): unit demand at odd period `2u + 1`, holding cost `3(u + 1)`, minor
--   cost `0`. In any demand-satisfying plan, leaving `2u + 1` closed incurs holding cost at least
--   `3(u + 1)`.
-- * Pair items (`0 ≤ u < v < n`):
--   - If `(u, v) ∈ es`: unit demand at `2u + 1` and `2v + 1`, holding cost `3`, minor cost
--     `6(v - u)`. Any demand-satisfying plan pays at least
--     `12(v - u) + 3(1 - x_u) + 3(1 - x_u)(1 - x_v)` (`x_w` indicates whether `2w + 1` is open).
--   - If `(u, v) ∉ es`: unit demand at `2u + 1`, holding cost `3`, minor cost `12(v - u)`. Any
--     demand-satisfying plan pays at least `12(v - u) + 3(1 - x_u)`.
-- For a demand-satisfying plan of cost at most `B` on a valid graph with `k ≤ n`, summing over all
-- items cancels the non-uniform linear terms to `3n(n - |C|)` and makes the base pair sum equal to
-- `2n(n - 1)(n + 1)` independently of `es`, yielding `|C| + #(uncovered edges) ≤ k` and repairing
-- `C` to a vertex cover of size `≤ k` (hence exact size `k ≤ n`).

private abbrev noInst : JointReplenishmentInstance := (1, [[1]], [1], [1], 1, 0)

private def demandRow (T p q : ℕ) : List ℕ :=
  (List.range T).map fun t => if t = p ∨ t = q then 1 else 0

private def pairList (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun u => (List.range n).flatMap fun d =>
    if u + d + 1 < n then [(u, u + d + 1)] else []

private def majorOf (n : ℕ) : ℕ := 3 * n + 3

private def boundOf (n k : ℕ) : ℕ :=
  6 * n * n + 3 * n + 3 * k + 2 * n * (n - 1) * (n + 1)

private def anchorDemands (n : ℕ) : List (List ℕ) :=
  (List.range n).map fun u => demandRow (2 * n) (2 * u) (2 * u)

private def vertexDemands (n : ℕ) : List (List ℕ) :=
  (List.range n).map fun u => demandRow (2 * n) (2 * u + 1) (2 * u + 1)

private def pairDemands (n : ℕ) (es : List (ℕ × ℕ)) : List (List ℕ) :=
  (pairList n).map fun p =>
    if p ∈ es then demandRow (2 * n) (2 * p.1 + 1) (2 * p.2 + 1)
    else demandRow (2 * n) (2 * p.1 + 1) (2 * p.1 + 1)

private def anchorHolding (n k : ℕ) : List ℕ :=
  List.replicate n (boundOf n k + 1)

private def vertexHolding (n : ℕ) : List ℕ :=
  (List.range n).map fun u => 3 * (u + 1)

private def pairHolding (n : ℕ) : List ℕ :=
  List.replicate (pairList n).length 3

private def pairMinor (n : ℕ) (es : List (ℕ × ℕ)) : List ℕ :=
  (pairList n).map fun p =>
    if p ∈ es then 6 * (p.2 - p.1) else 12 * (p.2 - p.1)

private abbrev inst (n k : ℕ) (es : List (ℕ × ℕ)) : JointReplenishmentInstance :=
  (2 * n,
    anchorDemands n ++ vertexDemands n ++ pairDemands n es,
    anchorHolding n k ++ vertexHolding n ++ pairHolding n,
    List.replicate (2 * n) 0 ++ pairMinor n es,
    majorOf n,
    boundOf n k)

private theorem noInst_infeasible : ¬ JointReplenishmentFeasible noInst := by
  rintro ⟨x, hd, hc⟩
  let a0 : Fin (numItems noInst) := ⟨0, by decide⟩
  let t0 : Fin noInst.1 := ⟨0, by decide⟩
  have h0 := hd a0 t0
  have hx : x a0 t0 ≠ 0 := by
    intro h
    unfold demanded ordered at h0
    have hdem : ∑ s : Fin noInst.1 with s ≤ t0, demand noInst a0 s = 1 := by decide
    have hord : ∑ s : Fin noInst.1 with s ≤ t0, x a0 s = 0 := by
      have hflt : (Finset.univ.filter fun s : Fin noInst.1 => s ≤ t0) = {t0} := by
        ext s; simp [Fin.ext_iff, t0]
      rw [hflt, Finset.sum_singleton, h]
    omega
  unfold planCost at hc
  have hmaj : 1 ≤ ∑ t : Fin noInst.1, if ∃ a, x a t ≠ 0 then noInst.2.2.2.2.1 else 0 := by
    have hle := Finset.single_le_sum
      (f := fun t : Fin noInst.1 => if ∃ a, x a t ≠ 0 then noInst.2.2.2.2.1 else 0)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ t0)
    have hex : ∃ a, x a t0 ≠ 0 := ⟨a0, hx⟩
    simpa [hex] using hle
  change (∑ t : Fin noInst.1, if ∃ a, x a t ≠ 0 then noInst.2.2.2.2.1 else 0) + _ + _ ≤ 0 at hc
  omega

private theorem mem_pairList {n u v : ℕ} : (u, v) ∈ pairList n ↔ u < v ∧ v < n := by
  simp only [pairList, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨u', -, d, -, h⟩
    split at h
    · rename_i hlt
      simp only [List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      omega
    · simp at h
  · rintro ⟨huv, hvn⟩
    refine ⟨u, huv.trans hvn, v - u - 1, by omega, ?_⟩
    have hlt : u + (v - u - 1) + 1 < n := by omega
    simp only [hlt, ite_true, List.mem_singleton, Prod.mk.injEq, true_and]
    omega

private theorem pairList_bounds {n : ℕ} {p : ℕ × ℕ} (hp : p ∈ pairList n) :
    p.1 < p.2 ∧ p.2 < n := by
  rcases p with ⟨u, v⟩
  exact mem_pairList.mp hp

private theorem numItems_inst (n k : ℕ) (es : List (ℕ × ℕ)) :
    numItems (inst n k es) = n + n + (pairList n).length := by
  simp [numItems, anchorDemands, vertexDemands, pairDemands]
  omega

private theorem wellFormed_inst (n k : ℕ) (es : List (ℕ × ℕ)) : WellFormed (inst n k es) := by
  refine ⟨?_, ?_, ?_⟩
  · intro row hrow
    simp only [List.mem_append, anchorDemands, vertexDemands, pairDemands, List.mem_map] at hrow
    rcases hrow with (⟨u, -, rfl⟩ | ⟨u, -, rfl⟩) | ⟨p, -, rfl⟩
    · simp [demandRow]
    · simp [demandRow]
    · by_cases hp : p ∈ es <;> simp [hp, demandRow]
  · rw [numItems_inst]
    simp [anchorHolding, vertexHolding, pairHolding]
    omega
  · rw [numItems_inst]
    simp [pairMinor]
    omega

/-! ### Indexed access and sum identities -/

private def aAnchor (n k : ℕ) (es : List (ℕ × ℕ)) (u : Fin n) :
    Fin (numItems (inst n k es)) :=
  ⟨u.1, by rw [numItems_inst]; omega⟩

private def aVertex (n k : ℕ) (es : List (ℕ × ℕ)) (u : Fin n) :
    Fin (numItems (inst n k es)) :=
  ⟨n + u.1, by rw [numItems_inst]; omega⟩

private def aPair (n k : ℕ) (es : List (ℕ × ℕ)) (j : Fin (pairList n).length) :
    Fin (numItems (inst n k es)) :=
  ⟨2 * n + j.1, by rw [numItems_inst]; omega⟩

private theorem sum_items {n k : ℕ} {es : List (ℕ × ℕ)}
    (f : Fin (numItems (inst n k es)) → ℕ) :
    (∑ a, f a) =
      (∑ u : Fin n, f (aAnchor n k es u)) +
      (∑ u : Fin n, f (aVertex n k es u)) +
      (∑ j : Fin (pairList n).length, f (aPair n k es j)) := by
  let g : ℕ → ℕ := fun m => if h : m < numItems (inst n k es) then f ⟨m, h⟩ else 0
  have h1 : (∑ a, f a) = ∑ m ∈ range (numItems (inst n k es)), g m := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun a _ => by simp [g]
  rw [h1, numItems_inst, Finset.sum_range_add, Finset.sum_range_add]
  congr 1
  · congr 1
    · rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun u _ => by
        have hu : u.1 < numItems (inst n k es) := (aAnchor n k es u).isLt
        simp only [g, hu, dite_true, aAnchor]
    · rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun u _ => by
        have hu : n + u.1 < numItems (inst n k es) := (aVertex n k es u).isLt
        simp only [g, hu, dite_true, aVertex]
  · rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ => by
      have hj : n + n + j.1 < numItems (inst n k es) := by rw [numItems_inst]; omega
      simp only [g, hj, dite_true, aPair]
      congr 1
      apply Fin.ext
      dsimp only
      omega

private theorem demandRow_getD {T p q t : ℕ} (ht : t < T) :
    (demandRow T p q).getD t 0 = if t = p ∨ t = q then 1 else 0 := by
  rw [List.getD_eq_getElem _ _ (by simp [demandRow, ht])]
  simp [demandRow]

private theorem anchor_spec (n k : ℕ) (es : List (ℕ × ℕ)) (u : Fin n) :
    (∀ t : Fin (2 * n), demand (inst n k es) (aAnchor n k es u) t =
      if t.1 = 2 * u.1 then 1 else 0) ∧
    holdingCost (inst n k es) (aAnchor n k es u) = boundOf n k + 1 ∧
    minorCost (inst n k es) (aAnchor n k es u) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro t
    have hrow : (inst n k es).2.1.getD (aAnchor n k es u) [] =
        demandRow (2 * n) (2 * u.1) (2 * u.1) := by
      dsimp only [aAnchor]
      rw [List.getD_append _ _ _ _ (by simp [anchorDemands, vertexDemands]; omega),
        List.getD_append _ _ _ _ (by simp [anchorDemands]),
        List.getD_eq_getElem _ _ (by simp [anchorDemands])]
      simp [anchorDemands]
    rw [demand, hrow, demandRow_getD t.isLt]
    simp
  · unfold holdingCost aAnchor
    rw [List.getD_append _ _ _ _ (by simp [anchorHolding, vertexHolding]; omega),
      List.getD_append _ _ _ _ (by simp [anchorHolding]),
      List.getD_eq_getElem _ _ (by simp [anchorHolding])]
    simp [anchorHolding]
  · unfold minorCost aAnchor
    rw [List.getD_append _ _ _ _ (by simp; omega),
      List.getD_eq_getElem _ _ (by simp; omega)]
    simp

private theorem vertex_spec (n k : ℕ) (es : List (ℕ × ℕ)) (u : Fin n) :
    (∀ t : Fin (2 * n), demand (inst n k es) (aVertex n k es u) t =
      if t.1 = 2 * u.1 + 1 then 1 else 0) ∧
    holdingCost (inst n k es) (aVertex n k es u) = 3 * (u.1 + 1) ∧
    minorCost (inst n k es) (aVertex n k es u) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro t
    have hrow : (inst n k es).2.1.getD (aVertex n k es u) [] =
        demandRow (2 * n) (2 * u.1 + 1) (2 * u.1 + 1) := by
      dsimp only [aVertex]
      rw [List.getD_append _ _ _ _ (by simp [anchorDemands, vertexDemands]),
        List.getD_append_right _ _ _ _ (by simp [anchorDemands])]
      simp only [anchorDemands, List.length_map, List.length_range, Nat.add_sub_cancel_left]
      rw [List.getD_eq_getElem _ _ (by simp [vertexDemands])]
      simp [vertexDemands]
    rw [demand, hrow, demandRow_getD t.isLt]
    simp
  · unfold holdingCost aVertex
    rw [List.getD_append _ _ _ _ (by simp [anchorHolding, vertexHolding]),
      List.getD_append_right _ _ _ _ (by simp [anchorHolding])]
    simp only [anchorHolding, List.length_replicate, Nat.add_sub_cancel_left]
    rw [List.getD_eq_getElem _ _ (by simp [vertexHolding])]
    simp [vertexHolding]
  · unfold minorCost aVertex
    rw [List.getD_append _ _ _ _ (by simp; omega),
      List.getD_eq_getElem _ _ (by simp; omega)]
    simp

private theorem pair_spec (n k : ℕ) (es : List (ℕ × ℕ)) (j : Fin (pairList n).length) :
    (∀ t : Fin (2 * n), demand (inst n k es) (aPair n k es j) t =
      if (pairList n)[j] ∈ es then
        (if t.1 = 2 * (pairList n)[j].1 + 1 ∨ t.1 = 2 * (pairList n)[j].2 + 1 then 1 else 0)
       else (if t.1 = 2 * (pairList n)[j].1 + 1 then 1 else 0)) ∧
    holdingCost (inst n k es) (aPair n k es j) = 3 ∧
    minorCost (inst n k es) (aPair n k es j) =
      (if (pairList n)[j] ∈ es then 6 * ((pairList n)[j].2 - (pairList n)[j].1)
       else 12 * ((pairList n)[j].2 - (pairList n)[j].1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t
    have hrow : (inst n k es).2.1.getD (aPair n k es j) [] =
        if (pairList n)[j] ∈ es then
          demandRow (2 * n) (2 * (pairList n)[j].1 + 1) (2 * (pairList n)[j].2 + 1)
        else demandRow (2 * n) (2 * (pairList n)[j].1 + 1) (2 * (pairList n)[j].1 + 1) := by
      dsimp only [aPair]
      rw [List.getD_append_right _ _ _ _ (by simp [anchorDemands, vertexDemands]; omega)]
      have hidx : 2 * n + j.1 - (anchorDemands n ++ vertexDemands n).length = j.1 := by
        simp [anchorDemands, vertexDemands]; omega
      rw [hidx, List.getD_eq_getElem _ _ (by simp [pairDemands])]
      simp [pairDemands]
    rw [demand, hrow]
    by_cases hpe : (pairList n)[j] ∈ es
    · simp only [hpe, ite_true]
      exact demandRow_getD t.isLt
    · simp only [hpe, ite_false]
      rw [demandRow_getD t.isLt]
      simp
  · unfold holdingCost aPair
    rw [List.getD_append_right _ _ _ _ (by simp [anchorHolding, vertexHolding]; omega)]
    have hidx : 2 * n + j.1 - (anchorHolding n k ++ vertexHolding n).length = j.1 := by
      simp [anchorHolding, vertexHolding]; omega
    rw [hidx, List.getD_eq_getElem _ _ (by simp [pairHolding])]
    simp [pairHolding]
  · unfold minorCost aPair
    rw [List.getD_append_right _ _ _ _ (by simp)]
    simp only [List.length_replicate, Nat.add_sub_cancel_left]
    rw [List.getD_eq_getElem _ _ (by simp [pairMinor])]
    simp [pairMinor]

private theorem sum_filter_le_single {T : ℕ} (p : ℕ) (hp : p < T) (units : ℕ) (t : Fin T) :
    (∑ s : Fin T with s ≤ t, if s.1 = p then units else 0) = if p ≤ t.1 then units else 0 := by
  simpa only [Fin.ext_iff, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] using
    Finset.sum_ite_eq' (Finset.univ.filter fun s : Fin T => s ≤ t) ⟨p, hp⟩ (fun _ => units)

private theorem sum_filter_le_double {T : ℕ} {p q : ℕ} (hp : p < T) (hq : q < T) (hpq : p ≠ q)
    (t : Fin T) :
    (∑ s : Fin T with s ≤ t, if s.1 = p ∨ s.1 = q then (1 : ℕ) else 0) =
      (if p ≤ t.1 then 1 else 0) + (if q ≤ t.1 then 1 else 0) := by
  have hsplit : ∀ s : Fin T, (if s.1 = p ∨ s.1 = q then (1 : ℕ) else 0) =
      (if s.1 = p then 1 else 0) + (if s.1 = q then 1 else 0) := by
    intro s
    by_cases h1 : s.1 = p
    · simp [h1, hpq]
    · by_cases h2 : s.1 = q <;> simp [h1, h2, hpq.symm]
  simp_rw [hsplit, Finset.sum_add_distrib, sum_filter_le_single p hp 1, sum_filter_le_single q hq 1]

private theorem sum_pairList_row (n u : ℕ) (f : ℕ → ℕ → ℕ) :
    (((List.range n).flatMap fun d =>
      if u + d + 1 < n then [(u, u + d + 1)] else []).map fun p => f p.1 p.2).sum =
      ∑ d ∈ range (n - 1 - u), f u (u + d + 1) := by
  have hflt : ((List.range n).flatMap fun d =>
      if u + d + 1 < n then [(u, u + d + 1)] else []).map (fun p => f p.1 p.2) =
      (List.range n).flatMap fun d =>
        if u + d + 1 < n then [f u (u + d + 1)] else [] := by
    rw [List.map_flatMap]
    congr 1
    funext d
    split <;> rfl
  rw [hflt, List.flatMap_def, List.sum_flatten, List.map_map]
  have heq : (List.range n).map (List.sum ∘ fun d =>
      if u + d + 1 < n then [f u (u + d + 1)] else []) =
      (List.range n).map fun d => if d < n - 1 - u then f u (u + d + 1) else 0 := by
    apply List.map_congr_left
    intro d _
    by_cases h : u + d + 1 < n
    · have h' : d < n - 1 - u := by omega
      simp [h, h']
    · have h' : ¬ d < n - 1 - u := by omega
      simp [h, h']
  rw [heq, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  have hsub : n - 1 - u ≤ n := by omega
  rw [← Finset.sum_subset (Finset.range_mono hsub)]
  · exact Finset.sum_congr rfl fun d hd => by simp [Finset.mem_range.mp hd]
  · intro d _ hd
    simp [Finset.mem_range.not.mp hd]

private theorem sum_pairList_eq (n : ℕ) (f : ℕ → ℕ → ℕ) :
    (∑ j : Fin (pairList n).length, f (pairList n)[j].1 (pairList n)[j].2) =
      ∑ u ∈ range n, ∑ d ∈ range (n - 1 - u), f u (u + d + 1) := by
  change (∑ j : Fin (pairList n).length, f (pairList n)[j.1].1 (pairList n)[j.1].2) = _
  rw [Fin.sum_univ_fun_getElem (pairList n) (fun p => f p.1 p.2)]
  unfold pairList
  rw [List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]
  have : (List.range n).map (List.sum ∘ fun u =>
      ((List.range n).flatMap fun d =>
        if u + d + 1 < n then [(u, u + d + 1)] else []).map fun p => f p.1 p.2) =
      (List.range n).map (fun u => ∑ d ∈ range (n - 1 - u), f u (u + d + 1)) :=
    List.map_congr_left fun u _ => sum_pairList_row n u f
  rw [this, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]

private theorem sum_six_mul_succ (m : ℕ) :
    (∑ j ∈ range m, 6 * j * (j + 1)) = 2 * m * (m - 1) * (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    cases m with
    | zero => simp
    | succ r =>
      simp only [Nat.add_sub_cancel]
      ring

private theorem sum_pairList_dist (n : ℕ) :
    (∑ j : Fin (pairList n).length, 12 * ((pairList n)[j].2 - (pairList n)[j].1)) =
      2 * n * (n - 1) * (n + 1) := by
  rw [sum_pairList_eq n (fun u v => 12 * (v - u))]
  have hinner (m : ℕ) : (∑ d ∈ range m, 12 * (d + 1)) = 6 * m * (m + 1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  have h1 : (∑ u ∈ range n, ∑ d ∈ range (n - 1 - u), 12 * (u + d + 1 - u)) =
      ∑ u ∈ range n, 6 * (n - 1 - u) * (n - 1 - u + 1) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    have : (∑ d ∈ range (n - 1 - u), 12 * (u + d + 1 - u)) =
        ∑ d ∈ range (n - 1 - u), 12 * (d + 1) :=
      Finset.sum_congr rfl fun d _ => by omega
    rw [this, hinner]
  rw [h1]
  have hrev : (∑ u ∈ range n, 6 * (n - 1 - u) * (n - 1 - u + 1)) =
      ∑ j ∈ range n, 6 * j * (j + 1) := by
    rw [← Finset.sum_range_reflect (fun j => 6 * j * (j + 1)) n]
  rw [hrev, sum_six_mul_succ]

private def pairLeft {n : ℕ} (j : Fin (pairList n).length) : Fin n :=
  let hb := pairList_bounds (List.getElem_mem j.isLt)
  ⟨(pairList n)[j].1, hb.1.trans hb.2⟩

private theorem sum_linear_terms (n : ℕ) (S : Finset (Fin n)) :
    (∑ u : Fin n, if u ∈ S then 0 else 3 * (u.1 + 1)) +
      (∑ j : Fin (pairList n).length,
        if pairLeft j ∈ S then 0 else 3) =
      3 * n * (n - S.card) := by
  let g (u : ℕ) : ℕ := if hu : u < n then (if (⟨u, hu⟩ : Fin n) ∈ S then 0 else 3) else 0
  have hpair : (∑ j : Fin (pairList n).length,
      if pairLeft j ∈ S then 0 else 3) =
      ∑ u ∈ range n, (n - 1 - u) * g u := by
    have hcongr : (∑ j : Fin (pairList n).length,
        if pairLeft j ∈ S then 0 else 3) =
        ∑ j : Fin (pairList n).length, g (pairList n)[j].1 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hb : (pairList n)[j].1 < n := (pairLeft j).isLt
      simp only [g, hb, dite_true]
      rfl
    rw [hcongr, sum_pairList_eq n (fun u _ => g u)]
    refine Finset.sum_congr rfl fun u _ => by simp
  have hfirst : (∑ u : Fin n, if u ∈ S then 0 else 3 * (u.1 + 1)) =
      ∑ u ∈ range n,
        if hu : u < n then (if (⟨u, hu⟩ : Fin n) ∈ S then 0 else 3 * (u + 1)) else 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun u _ => by simp
  rw [hpair, hfirst, ← Finset.sum_add_distrib]
  have hcomb : (∑ u ∈ range n,
      ((if hu : u < n then (if (⟨u, hu⟩ : Fin n) ∈ S then 0 else 3 * (u + 1)) else 0) +
        (n - 1 - u) * g u)) =
      ∑ u : Fin n, if u ∈ S then 0 else 3 * n := by
    have hrhs : (∑ u : Fin n, if u ∈ S then 0 else 3 * n) =
        ∑ u ∈ range n, if hu : u < n then (if (⟨u, hu⟩ : Fin n) ∈ S then 0 else 3 * n) else 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun u _ => by simp
    rw [hrhs]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hlt : u < n := Finset.mem_range.mp hu
    simp only [g, hlt, dite_true]
    split_ifs <;> omega
  rw [hcomb]
  have hcard : (Finset.univ.filter fun u : Fin n => u ∉ S).card = n - S.card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun u => u ∈ S)
    have h2 : (Finset.univ.filter fun u : Fin n => u ∈ S) = S := by ext u; simp
    rw [h2, Finset.card_univ, Fintype.card_fin] at h1
    omega
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul, hcard]
  ring

/-! ### Item cost bounds and feasibility equivalence -/

private def itemCost (i : JointReplenishmentInstance)
    (x : Fin (numItems i) → Fin i.1 → ℕ) (a : Fin (numItems i)) : ℕ :=
  (∑ t : Fin i.1, if x a t ≠ 0 then minorCost i a else 0) +
    ∑ t : Fin i.1, holdingCost i a * (ordered i x a t - demanded i a t)

private theorem planCost_eq_major_add_items (i : JointReplenishmentInstance)
    (x : Fin (numItems i) → Fin i.1 → ℕ) :
    planCost i x =
      (∑ t : Fin i.1, if ∃ a, x a t ≠ 0 then i.2.2.2.2.1 else 0) +
        ∑ a : Fin (numItems i), itemCost i x a := by
  unfold planCost itemCost
  rw [Finset.sum_add_distrib, Nat.add_assoc]

private theorem stock_before_closed {i : JointReplenishmentInstance}
    {x : Fin (numItems i) → Fin i.1 → ℕ} {a : Fin (numItems i)} {s t : Fin i.1}
    (hst : s.1 + 1 = t.1) (hcov : demanded i a t ≤ ordered i x a t)
    (hclosed : x a t = 0) (hdem : demand i a t = 1) :
    1 ≤ ordered i x a s - demanded i a s := by
  have hflt : (Finset.univ.filter fun r => r ≤ t) =
      insert t (Finset.univ.filter fun r => r ≤ s) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
      Fin.le_def]
    omega
  have hnm : t ∉ Finset.univ.filter (fun r => r ≤ s) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
    omega
  unfold ordered demanded at hcov ⊢
  rw [hflt, Finset.sum_insert hnm, Finset.sum_insert hnm, hclosed, hdem] at hcov
  omega

private theorem holding_le_of_stock {i : JointReplenishmentInstance}
    {x : Fin (numItems i) → Fin i.1 → ℕ} {a : Fin (numItems i)} {s : Fin i.1}
    (hstock : 1 ≤ ordered i x a s - demanded i a s) :
    holdingCost i a ≤ ∑ t, holdingCost i a * (ordered i x a t - demanded i a t) := by
  have hle := Finset.single_le_sum
    (f := fun t => holdingCost i a * (ordered i x a t - demanded i a t))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
  exact le_trans (by simpa using Nat.mul_le_mul_left (holdingCost i a) hstock) hle

private theorem single_demand_lower {i : JointReplenishmentInstance}
    {x : Fin (numItems i) → Fin i.1 → ℕ} {a : Fin (numItems i)}
    {p h m : ℕ} (hp : p + 1 < i.1)
    (hdem : ∀ t : Fin i.1, demand i a t = if t.1 = p + 1 then 1 else 0)
    (hh : holdingCost i a = h) (hm : minorCost i a = m)
    (hcov : ∀ t : Fin i.1, demanded i a t ≤ ordered i x a t) :
    m + (if ∃ b, x b ⟨p + 1, hp⟩ ≠ 0 then 0 else h) ≤ itemCost i x a := by
  have hd (t : Fin i.1) : demanded i a t = if p + 1 ≤ t.1 then 1 else 0 := by
    unfold demanded
    simp_rw [hdem]
    exact sum_filter_le_single (p + 1) hp 1 t
  have h1 : 1 ≤ ordered i x a ⟨p + 1, hp⟩ := by
    have := hcov ⟨p + 1, hp⟩
    simpa [hd] using this
  have hmin : m ≤ ∑ t : Fin i.1, if x a t ≠ 0 then minorCost i a else 0 := by
    have hex : ∃ s : Fin i.1, x a s ≠ 0 := by
      by_contra! hzero
      have : ordered i x a ⟨p + 1, hp⟩ = 0 := by
        unfold ordered
        exact Finset.sum_eq_zero fun s _ => hzero s
      omega
    obtain ⟨s, hs⟩ := hex
    have hle := Finset.single_le_sum
      (f := fun t : Fin i.1 => if x a t ≠ 0 then minorCost i a else 0)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
    simpa [hs, hm] using hle
  have hhold : (if ∃ b, x b ⟨p + 1, hp⟩ ≠ 0 then 0 else h) ≤
      ∑ t : Fin i.1, holdingCost i a * (ordered i x a t - demanded i a t) := by
    split_ifs with hopen
    · exact Nat.zero_le _
    · push Not at hopen
      rw [← hh]
      exact holding_le_of_stock (s := ⟨p, by omega⟩)
        (stock_before_closed rfl (hcov ⟨p + 1, hp⟩) (hopen a) (by rw [hdem]; simp))
  exact Nat.add_le_add hmin hhold

private theorem edge_periods_card {T u v : ℕ} (hu : 2 * u + 1 < T) (hv : 2 * v + 1 < T) :
    (Finset.univ.filter fun t : Fin T => 2 * u + 1 ≤ t.1 ∧ t.1 < 2 * v + 1).card =
      2 * (v - u) := by
  change (Finset.univ.filter fun t : Fin T => ⟨2 * u + 1, hu⟩ ≤ t ∧ t < ⟨2 * v + 1, hv⟩).card = _
  rw [Finset.filter_le_lt_eq_Ico, Fin.card_Ico]
  change 2 * v + 1 - (2 * u + 1) = 2 * (v - u)
  omega

private theorem edge_demand_lower {i : JointReplenishmentInstance}
    {x : Fin (numItems i) → Fin i.1 → ℕ} {a : Fin (numItems i)}
    {u v : ℕ} (huv : u < v) (hvn : 2 * v + 1 < i.1)
    (hdem : ∀ t : Fin i.1, demand i a t =
      if t.1 = 2 * u + 1 ∨ t.1 = 2 * v + 1 then 1 else 0)
    (hh : holdingCost i a = 3) (hm : minorCost i a = 6 * (v - u))
    (hcov : ∀ t : Fin i.1, demanded i a t ≤ ordered i x a t) :
    12 * (v - u) +
      (if ∃ b, x b ⟨2 * u + 1, by omega⟩ ≠ 0 then 0 else 3) +
      (if (¬ ∃ b, x b ⟨2 * u + 1, by omega⟩ ≠ 0) ∧ (¬ ∃ b, x b ⟨2 * v + 1, hvn⟩ ≠ 0)
        then 3 else 0) ≤ itemCost i x a := by
  let Δ := 2 * (v - u)
  have hΔ : 2 ≤ Δ := by omega
  have hu1 : 2 * u + 1 < i.1 := by omega
  have hu0 : 2 * u < i.1 := by omega
  have hv0 : 2 * v < i.1 := by omega
  have hd (t : Fin i.1) : demanded i a t =
      (if 2 * u + 1 ≤ t.1 then 1 else 0) + (if 2 * v + 1 ≤ t.1 then 1 else 0) := by
    unfold demanded
    simp_rw [hdem]
    exact sum_filter_le_double hu1 hvn (by omega) t
  let nz := Finset.univ.filter fun t : Fin i.1 => x a t ≠ 0
  let H := ∑ t : Fin i.1, (ordered i x a t - demanded i a t)
  have hcost_eq : itemCost i x a = 3 * (Δ * nz.card + H) := by
    unfold itemCost
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul,
      ← Finset.mul_sum, hh, hm]
    change nz.card * (6 * (v - u)) + 3 * H = 3 * (2 * (v - u) * nz.card + H)
    ring
  rw [hcost_eq]
  suffices hmain : 2 * Δ +
      (if ∃ b, x b ⟨2 * u + 1, hu1⟩ ≠ 0 then 0 else 1) +
      (if (¬ ∃ b, x b ⟨2 * u + 1, hu1⟩ ≠ 0) ∧ (¬ ∃ b, x b ⟨2 * v + 1, hvn⟩ ≠ 0) then 1 else 0) ≤
      Δ * nz.card + H by
    split_ifs at hmain ⊢ <;> omega
  rcases (show nz.card = 0 ∨ nz.card = 1 ∨ nz.card = 2 ∨ 3 ≤ nz.card by omega) with
    h0 | h1 | h2 | h3
  · exfalso
    have he : nz = ∅ := Finset.card_eq_zero.mp h0
    have hzero (s : Fin i.1) : x a s = 0 := by
      by_contra hs
      have : s ∈ nz := Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩
      rw [he] at this
      exact Finset.notMem_empty s this
    have hlt := hcov ⟨2 * v + 1, hvn⟩
    have hord0 : ordered i x a ⟨2 * v + 1, hvn⟩ = 0 := by
      unfold ordered
      exact Finset.sum_eq_zero fun s _ => hzero s
    rw [hd ⟨2 * v + 1, hvn⟩, hord0] at hlt
    have : 2 * u + 1 ≤ 2 * v + 1 := by omega
    simp [this] at hlt
  · obtain ⟨s, hs⟩ := Finset.card_eq_one.mp h1
    have hsmem : s ∈ nz := hs ▸ Finset.mem_singleton_self s
    have hxs_ne : x a s ≠ 0 := (Finset.mem_filter.mp hsmem).2
    have hother (r : Fin i.1) (hr : r ≠ s) : x a r = 0 := by
      by_contra hne
      have hmem : r ∈ nz := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hne⟩
      rw [hs, Finset.mem_singleton] at hmem
      exact hr hmem
    have hord_of (t : Fin i.1) : ordered i x a t = if s ≤ t then x a s else 0 := by
      unfold ordered
      have hs' (r : Fin i.1) : x a r = if r.1 = s.1 then x a s else 0 := by
        by_cases he : r = s
        · simp [he]
        · simp [← Fin.ext_iff, he, hother r he]
      exact (Finset.sum_congr rfl fun r _ => hs' r).trans (sum_filter_le_single s.1 s.isLt _ t)
    have hs_le : s.1 ≤ 2 * u + 1 := by
      by_contra! hgt
      have hcovu := hcov ⟨2 * u + 1, hu1⟩
      rw [hord_of, hd] at hcovu
      have hns : ¬ s ≤ ⟨2 * u + 1, hu1⟩ := by change ¬ s.1 ≤ 2 * u + 1; omega
      simp [hns] at hcovu
    have hxs_ge2 : 2 ≤ x a s := by
      have hcovv := hcov ⟨2 * v + 1, hvn⟩
      rw [hord_of, hd] at hcovv
      have hsl : s ≤ ⟨2 * v + 1, hvn⟩ := by change s.1 ≤ 2 * v + 1; omega
      have huv1 : 2 * u + 1 ≤ 2 * v + 1 := by omega
      simp only [hsl, huv1, le_refl, ite_true] at hcovv
      omega
    let mid := Finset.univ.filter fun t : Fin i.1 => 2 * u + 1 ≤ t.1 ∧ t.1 < 2 * v + 1
    have hmid_card : mid.card = Δ := edge_periods_card hu1 hvn
    have hmid_sum : Δ ≤ ∑ t ∈ mid, (ordered i x a t - demanded i a t) := by
      rw [← hmid_card]
      calc mid.card = ∑ _t ∈ mid, 1 := by simp
        _ ≤ ∑ t ∈ mid, (ordered i x a t - demanded i a t) := by
            refine Finset.sum_le_sum fun t ht => ?_
            obtain ⟨ht1, ht2⟩ := (Finset.mem_filter.mp ht).2
            rw [hord_of, hd]
            have hsl : s ≤ t := by change s.1 ≤ t.1; omega
            simp only [hsl, ht1, Nat.not_le.mpr ht2, ite_true, ite_false]
            omega
    have hH : Δ + (if ∃ b, x b ⟨2 * u + 1, hu1⟩ ≠ 0 then 0 else 2) ≤ H := by
      split_ifs with hopen
      · rw [add_zero]
        exact hmid_sum.trans (Finset.sum_le_sum_of_subset (Finset.subset_univ mid))
      · push Not at hopen
        have hnotmid : (⟨2 * u, hu0⟩ : Fin i.1) ∉ mid := by simp [mid]
        have hs_le0 : s ≤ ⟨2 * u, hu0⟩ := by
          have hne : s ≠ ⟨2 * u + 1, hu1⟩ := fun he => hxs_ne (he ▸ hopen a)
          have hne' : s.1 ≠ 2 * u + 1 := fun he => hne (Fin.ext he)
          change s.1 ≤ 2 * u
          omega
        have hterm0 : 2 ≤ ordered i x a ⟨2 * u, hu0⟩ - demanded i a ⟨2 * u, hu0⟩ := by
          rw [hord_of, hd]
          have h1' : ¬ 2 * u + 1 ≤ 2 * u := by omega
          have h2' : ¬ 2 * v + 1 ≤ 2 * u := by omega
          simp only [hs_le0, h1', h2', ite_true, ite_false]
          omega
        have hsub : insert (⟨2 * u, hu0⟩ : Fin i.1) mid ⊆ Finset.univ := Finset.subset_univ _
        have hsum := Finset.sum_le_sum_of_subset (f := fun t : Fin i.1 =>
          ordered i x a t - demanded i a t) hsub
        rw [Finset.sum_insert hnotmid] at hsum
        change _ ≤ H at hsum
        omega
    rw [h1, mul_one]
    by_cases hopU : ∃ b, x b ⟨2 * u + 1, hu1⟩ ≠ 0
    · simp only [hopU, ite_true, not_true_eq_false, false_and, ite_false] at hH ⊢
      omega
    · simp only [hopU, ite_false, not_false_eq_true, true_and] at hH ⊢
      split_ifs <;> omega
  · rw [h2]
    suffices hH : (if ∃ b, x b ⟨2 * u + 1, hu1⟩ ≠ 0 then 0 else 1) +
        (if (¬ ∃ b, x b ⟨2 * u + 1, hu1⟩ ≠ 0) ∧ (¬ ∃ b, x b ⟨2 * v + 1, hvn⟩ ≠ 0) then 1 else 0) ≤
        H by
      omega
    by_cases hopU : ∃ b, x b ⟨2 * u + 1, hu1⟩ ≠ 0
    · simp [hopU]
    · have hxu : x a ⟨2 * u + 1, hu1⟩ = 0 := by push Not at hopU; exact hopU a
      have htu : 1 ≤ ordered i x a ⟨2 * u, hu0⟩ - demanded i a ⟨2 * u, hu0⟩ :=
        stock_before_closed rfl (hcov ⟨2 * u + 1, hu1⟩) hxu (by rw [hdem]; simp)
      by_cases hopV : ∃ b, x b ⟨2 * v + 1, hvn⟩ ≠ 0
      · simp only [hopU, hopV, ite_false, not_true_eq_false, and_false, add_zero]
        exact htu.trans (Finset.single_le_sum
          (f := fun t : Fin i.1 => ordered i x a t - demanded i a t)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨2 * u, hu0⟩ : Fin i.1)))
      · simp only [hopU, hopV, ite_false, not_false_eq_true, and_self, ite_true]
        have hxv : x a ⟨2 * v + 1, hvn⟩ = 0 := by push Not at hopV; exact hopV a
        have htv : 1 ≤ ordered i x a ⟨2 * v, hv0⟩ - demanded i a ⟨2 * v, hv0⟩ :=
          stock_before_closed rfl (hcov ⟨2 * v + 1, hvn⟩) hxv (by rw [hdem]; simp)
        have hne : (⟨2 * u, hu0⟩ : Fin i.1) ≠ ⟨2 * v, hv0⟩ := by
          intro he
          have hval : 2 * u = 2 * v := congrArg Fin.val he
          omega
        have hpair : ({⟨2 * u, hu0⟩, ⟨2 * v, hv0⟩} : Finset (Fin i.1)) ⊆ Finset.univ :=
          Finset.subset_univ _
        have hsum := Finset.sum_le_sum_of_subset
          (f := fun t : Fin i.1 => ordered i x a t - demanded i a t) hpair
        rw [Finset.sum_pair hne] at hsum
        change _ ≤ H at hsum
        omega
  · have hmul : 3 * Δ ≤ Δ * nz.card := by
      rw [mul_comm Δ]
      exact Nat.mul_le_mul_right Δ h3
    split_ifs <;> omega

private theorem even_period_open {n k : ℕ} {es : List (ℕ × ℕ)}
    {x : Fin (numItems (inst n k es)) → Fin (2 * n) → ℕ}
    (hcov : ∀ a t, demanded (inst n k es) a t ≤ ordered (inst n k es) x a t)
    (hcost : planCost (inst n k es) x ≤ boundOf n k) (u : Fin n) :
    ∃ a, x a ⟨2 * u.1, by omega⟩ ≠ 0 := by
  by_contra! hclosed
  let a := aAnchor n k es u
  obtain ⟨hd, hh, -⟩ := anchor_spec n k es u
  have hu2 : 2 * u.1 < 2 * n := by omega
  have hdem : demand (inst n k es) a (2 * u.1) = 1 := by simpa using hd ⟨2 * u.1, hu2⟩
  have hcovu := hcov a ⟨2 * u.1, hu2⟩
  cases hu : u.1 with
  | zero =>
    have hflt : (Finset.univ.filter fun s : Fin (2 * n) => s ≤ ⟨2 * u.1, hu2⟩) =
        {⟨2 * u.1, hu2⟩} := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
        Fin.le_def, hu]
      omega
    rw [ordered, demanded, hflt, Finset.sum_singleton, Finset.sum_singleton, hclosed a] at hcovu
    change demand (inst n k es) a (2 * u.1) ≤ 0 at hcovu
    omega
  | succ m =>
    have hp : 2 * u.1 - 1 < 2 * n := by omega
    have hstock : 1 ≤ ordered (inst n k es) x a ⟨2 * u.1 - 1, hp⟩ -
        demanded (inst n k es) a ⟨2 * u.1 - 1, hp⟩ :=
      stock_before_closed (by dsimp; omega) hcovu (hclosed a) hdem
    have hle1 := hh.ge.trans (holding_le_of_stock hstock)
    have hle2 := Finset.single_le_sum
      (f := fun b : Fin (numItems (inst n k es)) => ∑ t : Fin (2 * n),
        holdingCost (inst n k es) b * (ordered (inst n k es) x b t - demanded (inst n k es) b t))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
    have hle : boundOf n k + 1 ≤ planCost (inst n k es) x :=
      hle1.trans (hle2.trans (Nat.le_add_left _ _))
    exact Nat.not_succ_le_self _ (hle.trans hcost)

private theorem vertexCover_of_feasible {n k : ℕ} {bits : Bits}
    (hb : bits.length = (pairs n).length) (hkn : k ≤ n)
    (hf : JointReplenishmentFeasible (inst n k (edgesOfBits n bits))) :
    ∃ S : Finset (Fin n), S.card = k ∧ (toGraph n bits).IsVertexCover (S : Set (Fin n)) := by
  classical
  let es := edgesOfBits n bits
  change JointReplenishmentFeasible (inst n k es) at hf
  have hmem (u v : ℕ) (huv : u < v) (hvn : v < n) :
      (u, v) ∈ es ↔ adjBits n bits u v = true := mem_edges hb huv hvn
  obtain ⟨x, hcov, hcost⟩ := hf
  have hi1 : (inst n k es).1 = 2 * n := rfl
  change planCost (inst n k es) x ≤ boundOf n k at hcost
  · let openOdd : Finset (Fin n) := Finset.univ.filter fun u =>
      ∃ a, x a ⟨2 * u.1 + 1, by omega⟩ ≠ 0
    have hopenEven (u : Fin n) : ∃ a, x a ⟨2 * u.1, by omega⟩ ≠ 0 :=
      even_period_open hcov hcost u
    have hmaj : majorOf n * (n + openOdd.card) ≤
        ∑ t : Fin (2 * n), if ∃ a, x a t ≠ 0 then majorOf n else 0 := by
      have hsplit : (∑ t : Fin (2 * n), if ∃ a, x a t ≠ 0 then majorOf n else 0) =
          (∑ u : Fin n, if ∃ a, x a ⟨2 * u.1, by omega⟩ ≠ 0 then majorOf n else 0) +
          (∑ u : Fin n, if ∃ a, x a ⟨2 * u.1 + 1, by omega⟩ ≠ 0 then majorOf n else 0) := by
        let e : Fin n ⊕ Fin n ≃ Fin (2 * n) := {
          toFun := fun z => match z with
            | Sum.inl u => ⟨2 * u.1, by omega⟩
            | Sum.inr u => ⟨2 * u.1 + 1, by omega⟩
          invFun := fun t => if t.1 % 2 = 0 then Sum.inl ⟨t.1 / 2, by omega⟩
            else Sum.inr ⟨t.1 / 2, by omega⟩
          left_inv := fun z => by
            cases z with
            | inl u => simp
            | inr u =>
              simp [Fin.ext_iff]; omega
          right_inv := fun t => by
            by_cases h : t.1 % 2 = 0 <;> simp [h, Fin.ext_iff] <;> omega }
        rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
        rfl
      rw [hsplit]
      have hev : (∑ u : Fin n, if ∃ a, x a ⟨2 * u.1, by omega⟩ ≠ 0 then majorOf n else 0) =
          majorOf n * n := by
        simp_rw [hopenEven, ite_true]
        simp [mul_comm]
      have hod : (∑ u : Fin n, if ∃ a, x a ⟨2 * u.1 + 1, by omega⟩ ≠ 0 then majorOf n else 0) =
          majorOf n * openOdd.card := by
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul,
          mul_comm]
      rw [hev, hod, mul_add]
    have hverts : (∑ u : Fin n, if u ∈ openOdd then 0 else 3 * (u.1 + 1)) ≤
        ∑ u : Fin n, itemCost (inst n k es) x (aVertex n k es u) := by
      refine Finset.sum_le_sum fun u _ => ?_
      obtain ⟨hd, hh, hm⟩ := vertex_spec n k es u
      have h := single_demand_lower (i := inst n k es) (x := x) (a := aVertex n k es u)
        (p := 2 * u.1) (h := 3 * (u.1 + 1)) (m := 0) (by omega)
        hd hh hm
        (hcov (aVertex n k es u))
      simpa [openOdd] using h
    let uncov : Finset (Fin (pairList n).length) := Finset.univ.filter fun j =>
      let p := (pairList n)[j]
      let hb' := pairList_bounds (List.getElem_mem j.isLt)
      p ∈ es ∧ pairLeft j ∉ openOdd ∧
        (⟨p.2, hb'.2⟩ : Fin n) ∉ openOdd
    have hpairs : (∑ j : Fin (pairList n).length,
        (12 * ((pairList n)[j].2 - (pairList n)[j].1) +
          (if pairLeft j ∈ openOdd then 0 else 3) +
          (if j ∈ uncov then 3 else 0))) ≤
        ∑ j : Fin (pairList n).length, itemCost (inst n k es) x (aPair n k es j) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hbj : (pairList n)[j].1 < (pairList n)[j].2 ∧ (pairList n)[j].2 < n :=
        pairList_bounds (List.getElem_mem j.isLt)
      obtain ⟨hd, hh, hm⟩ := pair_spec n k es j
      by_cases hpe : (pairList n)[j] ∈ es
      · have hpe' : (pairList n)[j.1] ∈ es := hpe
        simp only [hpe, ite_true] at hd hm
        have h := edge_demand_lower (i := inst n k es) (x := x) (a := aPair n k es j)
          (u := (pairList n)[j].1) (v := (pairList n)[j].2) hbj.1 (by omega)
          hd hh hm (hcov (aPair n k es j))
        simpa [openOdd, uncov, pairLeft, hpe'] using h
      · have hpe' : (pairList n)[j.1] ∉ es := hpe
        simp only [hpe, ite_false] at hd hm
        have h := single_demand_lower (i := inst n k es) (x := x) (a := aPair n k es j)
          (p := 2 * (pairList n)[j].1) (h := 3)
          (m := 12 * ((pairList n)[j].2 - (pairList n)[j].1)) (by omega)
          hd hh hm (hcov (aPair n k es j))
        simpa [openOdd, uncov, pairLeft, hpe'] using h
    have hpairs_sum : (∑ j : Fin (pairList n).length,
        (12 * ((pairList n)[j].2 - (pairList n)[j].1) +
          (if pairLeft j ∈ openOdd then 0 else 3) +
          (if j ∈ uncov then 3 else 0))) =
        2 * n * (n - 1) * (n + 1) +
        (∑ j : Fin (pairList n).length,
          if pairLeft j ∈ openOdd then 0 else 3) +
        3 * uncov.card := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_pairList_dist]
      congr 1
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul]
      have hfu : (Finset.univ.filter fun j : Fin (pairList n).length => j ∈ uncov) = uncov := by
        ext j; simp
      rw [hfu, mul_comm]
    rw [hpairs_sum] at hpairs
    rw [planCost_eq_major_add_items, sum_items] at hcost
    have hlin := sum_linear_terms n openOdd
    have hcard_le : openOdd.card ≤ n := by
      simpa using Finset.card_le_univ openOdd
    have hbound : openOdd.card + uncov.card ≤ k := by
      have htot : majorOf n * (n + openOdd.card) + 3 * n * (n - openOdd.card) +
          2 * n * (n - 1) * (n + 1) + 3 * uncov.card ≤ boundOf n k := by
        change (∑ t : Fin (2 * n), if ∃ a, x a t ≠ 0 then majorOf n else 0) + _ ≤
          boundOf n k at hcost
        omega
      unfold majorOf boundOf at htot
      have hsub : 3 * n * (n - openOdd.card) + 3 * n * openOdd.card = 3 * n * n := by
        rw [← mul_add, Nat.sub_add_cancel hcard_le]
      nlinarith
    let repair : Finset (Fin n) := uncov.image pairLeft
    let C₁ : Finset (Fin n) := openOdd ∪ repair
    have hC₁_card : C₁.card ≤ k := by
      have h1 : C₁.card ≤ openOdd.card + repair.card := Finset.card_union_le openOdd repair
      have h2 : repair.card ≤ uncov.card := Finset.card_image_le
      omega
    have hC₁_vc : (toGraph n bits).IsVertexCover (C₁ : Set (Fin n)) := by
      intro a b hab
      obtain ⟨hne, hadj⟩ := hab
      have cover_lt {u v : Fin n} (huv : u.1 < v.1) (ha : adjBits n bits u.1 v.1 = true) :
          u ∈ C₁ ∨ v ∈ C₁ := by
        by_cases hu : u ∈ openOdd
        · exact Or.inl (Finset.mem_union_left _ hu)
        by_cases hv : v ∈ openOdd
        · exact Or.inr (Finset.mem_union_left _ hv)
        left
        apply Finset.mem_union_right
        have hmp : (u.1, v.1) ∈ pairList n := mem_pairList.mpr ⟨huv, v.isLt⟩
        obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp hmp
        have hmem_uncov : (⟨j, hj⟩ : Fin (pairList n).length) ∈ uncov := by
          simp only [uncov, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨?_, ?_, ?_⟩
          · change (pairList n)[j] ∈ es; rw [hje]; exact (hmem u.1 v.1 huv v.isLt).mpr ha
          · intro h
            apply hu
            unfold pairLeft at h
            convert h
            exact (congrArg Prod.fst hje).symm
          · intro h; apply hv; convert h; exact (congrArg Prod.snd hje).symm
        refine Finset.mem_image.mpr ⟨⟨j, hj⟩, hmem_uncov, ?_⟩
        ext
        exact congrArg Prod.fst hje
      rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
      · exact cover_lt hlt hadj
      · rw [adjBits_comm] at hadj
        exact (cover_lt hgt hadj).symm
    obtain ⟨S, hC₁S, -, hScard⟩ := Finset.exists_subsuperset_card_eq
      (Finset.subset_univ C₁) hC₁_card (by simpa using hkn)
    exact ⟨S, hScard, hC₁_vc.subset (Finset.coe_subset.mpr hC₁S)⟩

private def forwardPlan (n k : ℕ) (es : List (ℕ × ℕ)) (S : Finset (Fin n))
    (a : Fin (numItems (inst n k es))) (t : Fin (2 * n)) : ℕ :=
  if ha1 : a.1 < n then
    if t.1 = 2 * a.1 then 1 else 0
  else if ha2 : a.1 < 2 * n then
    let u : Fin n := ⟨a.1 - n, by omega⟩
    if u ∈ S then (if t.1 = 2 * u.1 + 1 then 1 else 0)
    else (if t.1 = 2 * u.1 then 1 else 0)
  else
    let j : Fin (pairList n).length := ⟨a.1 - 2 * n, by
      have hlt : a.1 < n + n + (pairList n).length := by
        rw [← numItems_inst n k es]; exact a.isLt
      omega⟩
    let p := (pairList n)[j]
    let u := pairLeft j
    if p ∈ es then
      if u ∈ S then (if t.1 = 2 * p.1 + 1 then 2 else 0)
      else (if t.1 = 2 * p.1 ∨ t.1 = 2 * p.2 + 1 then 1 else 0)
    else
      if u ∈ S then (if t.1 = 2 * p.1 + 1 then 1 else 0)
      else (if t.1 = 2 * p.1 then 1 else 0)

private theorem minorCost_single_order {T p q : ℕ} (hp : p < T) (hq : q ≠ 0)
    {orders : Fin T → ℕ} (hx : ∀ t, orders t = if t.1 = p then q else 0) (m : ℕ) :
    (∑ t, if orders t ≠ 0 then m else 0) = m := by
  simpa [hx, hq, Fin.ext_iff] using Fintype.sum_ite_eq' (⟨p, hp⟩ : Fin T) (fun _ => m)

private theorem on_time_plan_ok {i : JointReplenishmentInstance}
    {x : Fin (numItems i) → Fin i.1 → ℕ} {a : Fin (numItems i)} {p : ℕ} (hp : p < i.1)
    (hdem : ∀ t : Fin i.1, demand i a t = if t.1 = p then 1 else 0)
    (hx : ∀ t : Fin i.1, x a t = if t.1 = p then 1 else 0) :
    (∀ t : Fin i.1, demanded i a t ≤ ordered i x a t) ∧ itemCost i x a = minorCost i a := by
  have heq (t : Fin i.1) : ordered i x a t = demanded i a t := by
    unfold ordered demanded
    simp_rw [hx, hdem]
  refine ⟨fun t => (heq t).ge, ?_⟩
  simp only [itemCost, heq, Nat.sub_self, mul_zero, Finset.sum_const_zero, add_zero]
  exact minorCost_single_order hp Nat.one_ne_zero hx _

private theorem holding_one_period_early {T p : ℕ} (hp : p < T) (h : ℕ) :
    (∑ t : Fin T, h * ((if p ≤ t.1 then 1 else 0) - (if p + 1 ≤ t.1 then 1 else 0))) = h := by
  rw [Finset.sum_eq_single_of_mem (⟨p, hp⟩ : Fin T) (Finset.mem_univ _)]
  · simp
  · intro t _ ht
    have hne : t.1 ≠ p := fun e => ht (Fin.ext e)
    split_ifs <;> simp
    omega

private theorem single_plan_ok {i : JointReplenishmentInstance}
    {x : Fin (numItems i) → Fin i.1 → ℕ} {a : Fin (numItems i)}
    {p h m : ℕ} {openP : Prop} [Decidable openP] (hp : p + 1 < i.1)
    (hdem : ∀ t : Fin i.1, demand i a t = if t.1 = p + 1 then 1 else 0)
    (hh : holdingCost i a = h) (hm : minorCost i a = m)
    (hx : ∀ t : Fin i.1, x a t =
      if openP then (if t.1 = p + 1 then 1 else 0) else (if t.1 = p then 1 else 0)) :
    (∀ t : Fin i.1, demanded i a t ≤ ordered i x a t) ∧
      itemCost i x a = m + (if openP then 0 else h) := by
  by_cases hoP : openP
  · simp only [hoP, ite_true, add_zero] at hx ⊢
    rw [← hm]
    exact on_time_plan_ok hp hdem hx
  · simp only [hoP, ite_false] at hx ⊢
    have hp0 : p < i.1 := by omega
    have hd (t : Fin i.1) : demanded i a t = if p + 1 ≤ t.1 then 1 else 0 := by
      unfold demanded; simp_rw [hdem]; exact sum_filter_le_single (p + 1) hp 1 t
    have ho (t : Fin i.1) : ordered i x a t = if p ≤ t.1 then 1 else 0 := by
      unfold ordered; simp_rw [hx]; exact sum_filter_le_single p hp0 1 t
    refine ⟨fun t => by rw [hd, ho]; split_ifs <;> omega, ?_⟩
    unfold itemCost
    rw [minorCost_single_order hp0 Nat.one_ne_zero hx, hm]
    simp_rw [ho, hd, hh, holding_one_period_early hp0]

private theorem edge_plan_pos_ok {i : JointReplenishmentInstance}
    {x : Fin (numItems i) → Fin i.1 → ℕ} {a : Fin (numItems i)}
    {u v : ℕ} (huv : u < v) (hvn : 2 * v + 1 < i.1)
    (hdem : ∀ t : Fin i.1, demand i a t = if t.1 = 2 * u + 1 ∨ t.1 = 2 * v + 1 then 1 else 0)
    (hh : holdingCost i a = 3) (hm : minorCost i a = 6 * (v - u))
    (hx : ∀ t : Fin i.1, x a t = if t.1 = 2 * u + 1 then 2 else 0) :
    (∀ t : Fin i.1, demanded i a t ≤ ordered i x a t) ∧ itemCost i x a = 12 * (v - u) := by
  have hu1 : 2 * u + 1 < i.1 := by omega
  have hd (t : Fin i.1) : demanded i a t =
      (if 2 * u + 1 ≤ t.1 then 1 else 0) + (if 2 * v + 1 ≤ t.1 then 1 else 0) := by
    unfold demanded; simp_rw [hdem]; exact sum_filter_le_double hu1 hvn (by omega) t
  have ho (t : Fin i.1) : ordered i x a t = if 2 * u + 1 ≤ t.1 then 2 else 0 := by
    unfold ordered
    simp_rw [hx]
    exact sum_filter_le_single (2 * u + 1) hu1 2 t
  refine ⟨fun t => by rw [hd, ho]; split_ifs <;> omega, ?_⟩
  unfold itemCost
  rw [minorCost_single_order hu1 (by decide : 2 ≠ 0) hx, hm]
  have hhold : (∑ t : Fin i.1, holdingCost i a * (ordered i x a t - demanded i a t)) =
      6 * (v - u) := by
    rw [← Finset.mul_sum, hh]
    have hdiff (t : Fin i.1) : ordered i x a t - demanded i a t =
        if 2 * u + 1 ≤ t.1 ∧ t.1 < 2 * v + 1 then 1 else 0 := by
      rw [ho, hd]; split_ifs <;> omega
    simp_rw [hdiff]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul, mul_one]
    rw [edge_periods_card hu1 hvn]
    omega
  rw [hhold]
  omega

private theorem edge_plan_neg_ok {i : JointReplenishmentInstance}
    {x : Fin (numItems i) → Fin i.1 → ℕ} {a : Fin (numItems i)}
    {u v : ℕ} (huv : u < v) (hvn : 2 * v + 1 < i.1)
    (hdem : ∀ t : Fin i.1, demand i a t = if t.1 = 2 * u + 1 ∨ t.1 = 2 * v + 1 then 1 else 0)
    (hh : holdingCost i a = 3) (hm : minorCost i a = 6 * (v - u))
    (hx : ∀ t : Fin i.1, x a t = if t.1 = 2 * u ∨ t.1 = 2 * v + 1 then 1 else 0) :
    (∀ t : Fin i.1, demanded i a t ≤ ordered i x a t) ∧ itemCost i x a = 12 * (v - u) + 3 := by
  have hu0 : 2 * u < i.1 := by omega
  have hu1 : 2 * u + 1 < i.1 := by omega
  have hd (t : Fin i.1) : demanded i a t =
      (if 2 * u + 1 ≤ t.1 then 1 else 0) + (if 2 * v + 1 ≤ t.1 then 1 else 0) := by
    unfold demanded; simp_rw [hdem]; exact sum_filter_le_double hu1 hvn (by omega) t
  have ho (t : Fin i.1) : ordered i x a t =
      (if 2 * u ≤ t.1 then 1 else 0) + (if 2 * v + 1 ≤ t.1 then 1 else 0) := by
    unfold ordered; simp_rw [hx]; exact sum_filter_le_double hu0 hvn (by omega) t
  refine ⟨fun t => by rw [hd, ho]; split_ifs <;> omega, ?_⟩
  unfold itemCost
  have hmin : (∑ t : Fin i.1, if x a t ≠ 0 then minorCost i a else 0) = 12 * (v - u) := by
    rw [hm, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul]
    have hflt : (Finset.univ.filter fun t : Fin i.1 => x a t ≠ 0) =
        {⟨2 * u, hu0⟩, ⟨2 * v + 1, hvn⟩} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hx, ne_eq, ite_eq_right_iff,
        Nat.one_ne_zero, imp_false, not_not, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    have hne : (⟨2 * u, hu0⟩ : Fin i.1) ≠ ⟨2 * v + 1, hvn⟩ := by
      intro e; have hval : 2 * u = 2 * v + 1 := congrArg Fin.val e; omega
    rw [hflt, Finset.card_pair hne]
    omega
  rw [hmin]
  simp_rw [ho, hd, Nat.add_sub_add_right, hh, holding_one_period_early hu0]

private theorem forwardPlan_anchor (n k : ℕ) (es : List (ℕ × ℕ)) (S : Finset (Fin n))
    (u : Fin n) (t : Fin (2 * n)) :
    forwardPlan n k es S (aAnchor n k es u) t = if t.1 = 2 * u.1 then 1 else 0 := by
  simp [forwardPlan, aAnchor, u.isLt]
  rfl

private theorem forwardPlan_vertex (n k : ℕ) (es : List (ℕ × ℕ)) (S : Finset (Fin n))
    (u : Fin n) (t : Fin (2 * n)) :
    forwardPlan n k es S (aVertex n k es u) t =
      if u ∈ S then (if t.1 = 2 * u.1 + 1 then 1 else 0)
      else (if t.1 = 2 * u.1 then 1 else 0) := by
  have h1 : ¬ n + u.1 < n := by omega
  have h2 : n + u.1 < 2 * n := by omega
  simp [forwardPlan, aVertex, h1, h2]

private theorem forwardPlan_pair (n k : ℕ) (es : List (ℕ × ℕ)) (S : Finset (Fin n))
    (j : Fin (pairList n).length) (t : Fin (2 * n)) :
    forwardPlan n k es S (aPair n k es j) t =
      if (pairList n)[j] ∈ es then
        if pairLeft j ∈ S then
          (if t.1 = 2 * (pairList n)[j].1 + 1 then 2 else 0)
        else (if t.1 = 2 * (pairList n)[j].1 ∨ t.1 = 2 * (pairList n)[j].2 + 1 then 1 else 0)
      else
        if pairLeft j ∈ S then
          (if t.1 = 2 * (pairList n)[j].1 + 1 then 1 else 0)
        else (if t.1 = 2 * (pairList n)[j].1 then 1 else 0) := by
  have h1 : ¬ 2 * n + j.1 < n := by omega
  have h2 : ¬ 2 * n + j.1 < 2 * n := by omega
  simp [forwardPlan, aPair, h1, h2]

private theorem inst_item_cases {n k : ℕ} {es : List (ℕ × ℕ)}
    (a : Fin (numItems (inst n k es))) :
    (∃ u, a = aAnchor n k es u) ∨ (∃ u, a = aVertex n k es u) ∨ (∃ j, a = aPair n k es j) := by
  by_cases ha : a.1 < n
  · exact Or.inl ⟨⟨a.1, ha⟩, rfl⟩
  by_cases hv : a.1 < 2 * n
  · refine Or.inr (Or.inl ⟨⟨a.1 - n, by omega⟩, ?_⟩)
    ext; simp [aVertex]; omega
  have hlt : a.1 < n + n + (pairList n).length := by
    rw [← numItems_inst n k es]; exact a.isLt
  refine Or.inr (Or.inr ⟨⟨a.1 - 2 * n, by omega⟩, ?_⟩)
  ext; simp [aPair]; omega

private theorem forwardPlan_major_le {n k : ℕ} {bits : Bits} (hb : bits.length = (pairs n).length)
    {S : Finset (Fin n)} (hScard : S.card = k)
    (hSvc : (toGraph n bits).IsVertexCover (S : Set (Fin n))) :
    (∑ t : Fin (2 * n),
        if ∃ a, forwardPlan n k (edgesOfBits n bits) S a t ≠ 0 then majorOf n else 0) ≤
      majorOf n * (n + k) := by
  classical
  let es := edgesOfBits n bits
  let x := forwardPlan n k es S
  let allowed : Finset (Fin (2 * n)) :=
    (Finset.univ.image fun u : Fin n => (⟨2 * u.1, by omega⟩ : Fin (2 * n))) ∪
    (S.image fun u : Fin n => (⟨2 * u.1 + 1, by omega⟩ : Fin (2 * n)))
  have hsub : (Finset.univ.filter fun t : Fin (2 * n) => ∃ a, x a t ≠ 0) ⊆ allowed := by
    intro t ht
    obtain ⟨a, ha⟩ := (Finset.mem_filter.mp ht).2
    have heven (u : Fin n) (h : t.1 = 2 * u.1) : t ∈ allowed :=
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u, Finset.mem_univ _, Fin.ext h.symm⟩)
    have hodd (u : Fin n) (hu : u ∈ S) (h : t.1 = 2 * u.1 + 1) : t ∈ allowed :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u, hu, Fin.ext h.symm⟩)
    rcases inst_item_cases a with ⟨u, rfl⟩ | ⟨u, rfl⟩ | ⟨j, rfl⟩
    · apply heven u
      simpa [x, forwardPlan_anchor] using ha
    · by_cases hu : u ∈ S
      · apply hodd u hu
        simpa [x, forwardPlan_vertex, hu] using ha
      · apply heven u
        simpa [x, forwardPlan_vertex, hu] using ha
    · have hb' := pairList_bounds (List.getElem_mem j.isLt)
      let u := pairLeft j
      let v : Fin n := ⟨(pairList n)[j].2, hb'.2⟩
      simp only [x, forwardPlan_pair] at ha
      by_cases hu : pairLeft j ∈ S
      · apply hodd u hu
        simp only [hu, ite_true] at ha
        split at ha <;> simpa [u, pairLeft] using ha
      simp only [hu, ite_false] at ha
      split at ha
      · rename_i hpe
        simp only [ne_eq, ite_eq_right_iff, Nat.one_ne_zero, imp_false, not_not] at ha
        rcases ha with he | he
        · exact heven u he
        · have hadj : (toGraph n bits).Adj u v :=
            ⟨fun h => hb'.1.ne (congrArg Fin.val h), (mem_edges hb hb'.1 hb'.2).mp hpe⟩
          exact hodd v ((hSvc hadj).resolve_left hu) he
      · apply heven u
        simpa [u, pairLeft] using ha
  have hcard : allowed.card ≤ n + k := by
    calc
      _ ≤ (Finset.univ : Finset (Fin n)).card + S.card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
      _ = n + k := by rw [Finset.card_univ, Fintype.card_fin, hScard]
  change (∑ t : Fin (2 * n), if ∃ a, x a t ≠ 0 then majorOf n else 0) ≤ _
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul, mul_comm]
  exact Nat.mul_le_mul_left _ ((Finset.card_le_card hsub).trans hcard)

private theorem feasible_of_vertexCover {n k : ℕ} {bits : Bits}
    (hb : bits.length = (pairs n).length) (hkn : k ≤ n)
    (hvc : ∃ S : Finset (Fin n), S.card = k ∧ (toGraph n bits).IsVertexCover (S : Set (Fin n))) :
    JointReplenishmentFeasible (inst n k (edgesOfBits n bits)) := by
  classical
  let es := edgesOfBits n bits
  change JointReplenishmentFeasible (inst n k es)
  have hi1 : (inst n k es).1 = 2 * n := rfl
  obtain ⟨S, hScard, hSvc⟩ := hvc
  let x := forwardPlan n k es S
  have hanchor_ok (u : Fin n) :
      (∀ t : Fin (2 * n), demanded (inst n k es) (aAnchor n k es u) t ≤
          ordered (inst n k es) x (aAnchor n k es u) t) ∧
        itemCost (inst n k es) x (aAnchor n k es u) = 0 := by
    obtain ⟨hd, -, hm⟩ := anchor_spec n k es u
    rw [← hm]
    exact on_time_plan_ok (i := inst n k es) (x := x) (p := 2 * u.1) (by omega)
      hd (forwardPlan_anchor n k es S u)
  have hvertex_ok (u : Fin n) :
      (∀ t : Fin (2 * n), demanded (inst n k es) (aVertex n k es u) t ≤
          ordered (inst n k es) x (aVertex n k es u) t) ∧
        itemCost (inst n k es) x (aVertex n k es u) = if u ∈ S then 0 else 3 * (u.1 + 1) := by
    obtain ⟨hd, hh, hm⟩ := vertex_spec n k es u
    have h := single_plan_ok (i := inst n k es) (x := x) (a := aVertex n k es u)
      (p := 2 * u.1) (h := 3 * (u.1 + 1)) (m := 0) (openP := u ∈ S) (by omega)
      hd hh hm (forwardPlan_vertex n k es S u)
    simpa using h
  have hpair_ok (j : Fin (pairList n).length) :
      (∀ t : Fin (2 * n), demanded (inst n k es) (aPair n k es j) t ≤
          ordered (inst n k es) x (aPair n k es j) t) ∧
        itemCost (inst n k es) x (aPair n k es j) = 12 * ((pairList n)[j].2 - (pairList n)[j].1) +
          (if pairLeft j ∈ S then 0 else 3) := by
    have hb' : (pairList n)[j].1 < (pairList n)[j].2 ∧ (pairList n)[j].2 < n :=
      pairList_bounds (List.getElem_mem j.isLt)
    obtain ⟨hd, hh, hm⟩ := pair_spec n k es j
    have hx := forwardPlan_pair n k es S j
    by_cases hpe : (pairList n)[j] ∈ es
    · simp only [hpe, ite_true] at hd hm hx
      have hv : 2 * (pairList n)[j].2 + 1 < (inst n k es).1 := by omega
      by_cases hu : pairLeft j ∈ S
      · simp only [hu, ite_true, add_zero] at hx ⊢
        exact edge_plan_pos_ok (x := x) hb'.1 hv hd hh hm hx
      · simp only [hu, ite_false] at hx ⊢
        exact edge_plan_neg_ok (x := x) hb'.1 hv hd hh hm hx
    · simp only [hpe, ite_false] at hd hm hx
      exact single_plan_ok (x := x) (p := 2 * (pairList n)[j].1) (openP := pairLeft j ∈ S)
        (by omega) hd hh hm hx
  refine ⟨x, ?_, ?_⟩
  · intro a t
    rcases inst_item_cases a with ⟨u, rfl⟩ | ⟨u, rfl⟩ | ⟨j, rfl⟩
    · exact (hanchor_ok u).1 t
    · exact (hvertex_ok u).1 t
    · exact (hpair_ok j).1 t
  · rw [planCost_eq_major_add_items, sum_items]
    have hmaj := forwardPlan_major_le (k := k) hb hScard hSvc
    have ha_sum : (∑ u : Fin n, itemCost (inst n k es) x (aAnchor n k es u)) = 0 :=
      Finset.sum_eq_zero fun u _ => (hanchor_ok u).2
    have hv_sum : (∑ u : Fin n, itemCost (inst n k es) x (aVertex n k es u)) =
        ∑ u : Fin n, if u ∈ S then 0 else 3 * (u.1 + 1) :=
      Finset.sum_congr rfl fun u _ => (hvertex_ok u).2
    have hp_sum : (∑ j : Fin (pairList n).length, itemCost (inst n k es) x (aPair n k es j)) =
        2 * n * (n - 1) * (n + 1) +
          ∑ j : Fin (pairList n).length,
            if pairLeft j ∈ S then 0 else 3 := by
      have h1 : (∑ j : Fin (pairList n).length, itemCost (inst n k es) x (aPair n k es j)) =
          ∑ j : Fin (pairList n).length, (12 * ((pairList n)[j].2 - (pairList n)[j].1) +
            if pairLeft j ∈ S then 0 else 3) :=
        Finset.sum_congr rfl fun j _ => (hpair_ok j).2
      rw [h1, Finset.sum_add_distrib, sum_pairList_dist]
    rw [ha_sum, zero_add, hv_sum, hp_sum]
    have hlin := sum_linear_terms n S
    rw [hScard] at hlin
    have hsub : 3 * n * (n - k) + 3 * n * k = 3 * n * n := by
      rw [← mul_add, Nat.sub_add_cancel hkn]
    change (∑ t : Fin (2 * n), if ∃ a, x a t ≠ 0 then majorOf n else 0) + _ ≤ boundOf n k
    unfold majorOf at hmaj ⊢
    unfold boundOf
    nlinarith

private theorem feasible_iff_vertexCover {n k : ℕ} {bits : Bits}
    (hb : bits.length = (pairs n).length) (hkn : k ≤ n) :
    JointReplenishmentFeasible (inst n k (edgesOfBits n bits)) ↔
      ∃ S : Finset (Fin n), S.card = k ∧ (toGraph n bits).IsVertexCover (S : Set (Fin n)) :=
  ⟨vertexCover_of_feasible hb hkn, feasible_of_vertexCover hb hkn⟩

/-! ### Polynomial-time encoding of the target instance -/

private theorem bitEncode_replicate_zero (m : ℕ) :
    bitEncode (List.replicate m (0 : ℕ)) = List.replicate m false := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, List.replicate_succ]
    change delimit (encodeNat 0) ++ bitEncode (List.replicate m (0 : ℕ)) = _
    rw [ih]
    rfl

-- Extract `n` in unary (`List.replicate n false`) from `encodeKG k n bits`.
private def nUnaryStep : Fin 3 → Bool → Fin 3 × Bits
  | 0, true => (0, [])
  | 0, false => (1, [])
  | 1, true => (1, [false])
  | 1, false => (2, [])
  | 2, _ => (2, [])

private def nUnary : Bits → Bits := scan nUnaryStep (fun _ => []) 0

private theorem nUnary_encodeKG (k n : ℕ) (bits : Bits) :
    nUnary (encodeKG k n bits) = List.replicate n false := by
  have h2 (l : Bits) : scan nUnaryStep (fun _ => []) 2 l = [] := by
    induction l with
    | nil => rfl
    | cons b l ih => simp [scan, nUnaryStep, ih]
  have h1 (m : ℕ) (l : Bits) :
      scan nUnaryStep (fun _ => []) 1 (List.replicate m true ++ false :: l) =
        List.replicate m false := by
    induction m with
    | zero => simp [scan, nUnaryStep, h2]
    | succ m ih => simp [List.replicate_succ, scan, nUnaryStep, ih]
  have h0 (m : ℕ) (l : Bits) :
      scan nUnaryStep (fun _ => []) 0 (List.replicate m true ++ false :: l) =
        scan nUnaryStep (fun _ => []) 1 l := by
    induction m with
    | zero => rfl
    | succ m ih => simp [List.replicate_succ, scan, nUnaryStep, ih]
  unfold nUnary encodeKG
  rw [h0, h1]

private def packInput (x : Bits) : Bits := delimit (nUnary x) ++ cliqueToDensest x

private theorem polyPackInput : IsPolyTime packInput :=
  polyPack (polyScan nUnaryStep (fun _ => []) 0) isPolyTime_cliqueToDensest

private theorem polyUnary {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime fun s => List.replicate (f s).length false := by
  simpa [Function.comp_def] using hf.comp (polySize Polynomial.X)

private theorem polyLen {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime fun s => encodeNat (f s).length := by
  convert (hf.comp polyFramedLength).comp polyFirstFrame using 2 with s
  simpa using (firstFrame_delimit (encodeNat (f s).length) []).symm

-- Edge membership on the canonical `List (ℕ × ℕ)` encoding produced by `cliqueToDensest`.
private def edgeEq (p e : Bits) : Bool :=
  decide (decodeNat (firstFrame p) = decodeNat (firstFrame e)) &&
    decide (decodeNat (afterFrame p) = decodeNat (afterFrame e))

private def hasEdge (esBits : Bits) (u v : ℕ) : Bool :=
  anyF edgeEq (delimit (encodeNat u) ++ encodeNat v) esBits

private theorem hasEdge_bitEncode (es : List (ℕ × ℕ)) (u v : ℕ) :
    hasEdge (bitEncode es) u v = decide ((u, v) ∈ es) := by
  unfold hasEdge anyF
  change (match undelimitBlocks ((es.map bitEncode).map delimit).flatten with
    | some bs => bs.any (edgeEq (delimit (encodeNat u) ++ encodeNat v))
    | none => false) = _
  simp only [undelimitBlocks_flatten_delimit]
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons, List.any_cons, List.mem_cons]
    rw [ih]
    have he : edgeEq (delimit (encodeNat u) ++ encodeNat v) (bitEncode e) =
        decide ((u, v) = e) := by
      rcases e with ⟨a, b⟩
      change (decide (decodeNat (firstFrame (delimit (encodeNat u) ++ encodeNat v)) =
        decodeNat (firstFrame (delimit (encodeNat a) ++ encodeNat b))) &&
        decide (decodeNat (afterFrame (delimit (encodeNat u) ++ encodeNat v)) =
        decodeNat (afterFrame (delimit (encodeNat a) ++ encodeNat b)))) = _
      simp only [firstFrame_delimit, afterFrame_delimit, decode_encodeNat]
      by_cases h1 : u = a <;> by_cases h2 : v = b <;> simp [h1, h2]
    rw [he]
    by_cases h1 : (u, v) = e <;> by_cases h2 : (u, v) ∈ es <;> simp [h1, h2]

private theorem polyHasEdge {hes hu hv : Bits → Bits} (hE : IsPolyTime hes)
    (hU : IsPolyTime hu) (hV : IsPolyTime hv) :
    IsPolyTime fun s => anyF edgeEq (delimit (hu s) ++ hv s) (hes s) := by
  have hEq : IsPolyTime fun z => edgeEq (firstFrame z) (afterFrame z) :=
    IsPolyTime.combine Bool.and
      (polyNatEq (polyFirstFrame.comp polyFirstFrame) (polyAfterFrame.comp polyFirstFrame))
      (polyNatEq (polyFirstFrame.comp polyAfterFrame) (polyAfterFrame.comp polyAfterFrame))
  exact polyAnyF hEq (polyPack hU hV) hE

private theorem encode_demandRow (T p q : ℕ) :
    bitEncode (demandRow T p q) =
      (List.range T).flatMap fun t =>
        if decide (t = p) || decide (t = q) then [true, true, false] else [false] := by
  rw [bitEncode_eq_flatMap, demandRow, List.flatMap_map]
  congr 1
  funext t
  by_cases hp : t = p <;> by_cases hq : t = q <;> simp [hp, hq, delimit, encodeNat, encodeNum]
  all_goals rfl

private theorem polyFramedDemandRow {hT hp hq : Bits → Bits} (hTp : IsPolyTime hT)
    (hpp : IsPolyTime hp) (hqp : IsPolyTime hq) :
    IsPolyTime fun s => delimit (bitEncode (demandRow (hT s).length
      (decodeNat (hp s)) (decodeNat (hq s)))) := by
  have hctx : IsPolyTime fun s =>
      delimit (List.replicate (hT s).length false) ++ (delimit (hp s) ++ hq s) :=
    polyPack (polyUnary hTp) (polyPack hpp hqp)
  have hinner : IsPolyTime fun c => (List.range (firstFrame c).length).flatMap fun t =>
      if decide (t = decodeNat (firstFrame (afterFrame c))) ||
         decide (t = decodeNat (afterFrame (afterFrame c)))
      then [true, true, false] else [false] := by
    refine polyFlatMapRange (polyUnary polyFirstFrame) ?_
    have ht : IsPolyTime fun z => encodeNat (firstFrame z).length := polyLen polyFirstFrame
    have hp' : IsPolyTime fun z => firstFrame (afterFrame (afterFrame z)) :=
      (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
    have hq' : IsPolyTime fun z => afterFrame (afterFrame (afterFrame z)) :=
      (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
    have hcond : IsPolyTime fun z =>
        decide ((firstFrame z).length = decodeNat (firstFrame (afterFrame (afterFrame z)))) ||
        decide ((firstFrame z).length = decodeNat (afterFrame (afterFrame (afterFrame z)))) := by
      convert IsPolyTime.combine Bool.or (polyNatEq ht hp') (polyNatEq ht hq') using 2 with z
      simp [decode_encodeNat]
    exact polyIte hcond (polyConst [true, true, false]) (polyConst [false])
  have hcomp := (hctx.comp hinner).comp polyDelimit
  convert hcomp using 2 with s
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, List.length_replicate,
    encode_demandRow]

-- The polynomial-time encoder pairs the unary vertex count extracted from `encodeKG` with the
-- validated binary graph tuple produced by `cliqueToDensest`. The inner assembly maps below are
-- correct on well-formed encodings as produced by `packInput` on valid `encodeKG k n bits` inputs
-- with `k ≤ n`; all other inputs are routed to `noInst`.
-- Field extractors on `s = packInput x = delimit (nUnary x) ++ cliqueToDensest x`.
private def uN (s : Bits) : Bits := firstFrame s
private def dOf (s : Bits) : Bits := afterFrame s
private def nBin (s : Bits) : Bits := firstFrame (dOf s)
private def esBin (s : Bits) : Bits := firstFrame (afterFrame (dOf s))
private def kBin (s : Bits) : Bits := firstFrame (afterFrame (afterFrame (dOf s)))

private def validPacked (s : Bits) : Bool :=
  !(dOf s).isEmpty && !decide (decodeNat (nBin s) < decodeNat (kBin s))

private def tBin (s : Bits) : Bits :=
  encodeNat (decodeNat (nBin s) + decodeNat (nBin s))

private def k0Bin (s : Bits) : Bits :=
  encodeNat (3 * decodeNat (nBin s) + 3)

private def bBin (s : Bits) : Bits :=
  let n := decodeNat (nBin s)
  let k := decodeNat (kBin s)
  let n1 := (uN s).tail.length
  encodeNat (6 * n * n + 3 * n + 3 * k + 2 * n * n1 * (n + 1))

private def mBin (s : Bits) : Bits :=
  encodeNat (decodeNat (bBin s) + 1)

private def rawAnchorDemands (s : Bits) : Bits :=
  (List.range (uN s).length).flatMap fun u =>
    delimit (bitEncode (demandRow (uN s ++ uN s).length (2 * u) (2 * u)))

private def rawVertexDemands (s : Bits) : Bits :=
  (List.range (uN s).length).flatMap fun u =>
    delimit (bitEncode (demandRow (uN s ++ uN s).length (2 * u + 1) (2 * u + 1)))

private def rawPairRows (s : Bits) (row : ℕ → ℕ → Bits) : Bits :=
  (List.range (uN s).length).flatMap fun u =>
    (List.range (uN s).length).flatMap fun d =>
      if u + d + 1 < (uN s).length then row u d else []

private def rawPairDemands (s : Bits) : Bits :=
  rawPairRows s fun u d =>
    delimit (bitEncode (demandRow (uN s ++ uN s).length (2 * u + 1)
      (if hasEdge (esBin s) u (u + d + 1) then 2 * (u + d + 1) + 1 else 2 * u + 1)))

private def rawAnchorHolding (s : Bits) : Bits :=
  (List.range (uN s).length).flatMap fun _ => delimit (mBin s)

private def rawVertexHolding (s : Bits) : Bits :=
  (List.range (uN s).length).flatMap fun u => delimit (encodeNat (3 * (u + 1)))

private def rawPairHolding (s : Bits) : Bits :=
  rawPairRows s fun _ _ => delimit (encodeNat 3)

private def rawPairMinor (s : Bits) : Bits :=
  rawPairRows s fun u d =>
    delimit (encodeNat (if hasEdge (esBin s) u (u + d + 1) then 6 * (d + 1) else 12 * (d + 1)))

private def rawBuild (s : Bits) : Bits :=
  let demands := rawAnchorDemands s ++ rawVertexDemands s ++ rawPairDemands s
  let holding := rawAnchorHolding s ++ rawVertexHolding s ++ rawPairHolding s
  let minor := (uN s ++ uN s) ++ rawPairMinor s
  delimit (tBin s) ++
    (delimit demands ++
      (delimit holding ++
        (delimit minor ++
          (delimit (k0Bin s) ++ bBin s))))

private def buildFromPacked (s : Bits) : Bits :=
  if validPacked s then rawBuild s else bitEncode noInst

private def reduceJR (x : Bits) : Bits := buildFromPacked (packInput x)

private theorem poly_uN : IsPolyTime uN := polyFirstFrame
private theorem poly_dOf : IsPolyTime dOf := polyAfterFrame
private theorem poly_nBin : IsPolyTime nBin := poly_dOf.comp polyFirstFrame
private theorem poly_esBin : IsPolyTime esBin := (poly_dOf.comp polyAfterFrame).comp polyFirstFrame
private theorem poly_kBin : IsPolyTime kBin :=
  ((poly_dOf.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame

private theorem poly_validPacked : IsPolyTime validPacked :=
  IsPolyTime.combine Bool.and (polyNotB (poly_dOf.comp polyIsEmpty))
    (polyNotB (polyNatLt poly_nBin poly_kBin))

private theorem poly_tBin : IsPolyTime tBin := polyEncodeAdd poly_nBin poly_nBin

private theorem poly_k0Bin : IsPolyTime k0Bin := by
  have h3n := polyEncodeMul (polyConst (encodeNat 3)) poly_nBin
  have h := polyEncodeAdd h3n (polyConst (encodeNat 3))
  convert h using 2 with s
  simp [k0Bin, decode_encodeNat]

private theorem poly_bBin : IsPolyTime bBin := by
  have hn := poly_nBin
  have hk := poly_kBin
  have hn1 := polyLen (poly_uN.comp polyTail)
  have h6n := polyEncodeMul (polyConst (encodeNat 6)) hn
  have h6nn := polyEncodeMul h6n hn
  have h3n := polyEncodeMul (polyConst (encodeNat 3)) hn
  have h3k := polyEncodeMul (polyConst (encodeNat 3)) hk
  have h2n := polyEncodeMul (polyConst (encodeNat 2)) hn
  have h2nn1 := polyEncodeMul h2n hn1
  have hnp1 := polyEncodeAdd hn (polyConst (encodeNat 1))
  have hprod := polyEncodeMul h2nn1 hnp1
  have hsum := polyEncodeAdd (polyEncodeAdd (polyEncodeAdd h6nn h3n) h3k) hprod
  convert hsum using 2 with s
  simp [bBin, decode_encodeNat]

private theorem poly_mBin : IsPolyTime mBin := by
  have h := polyEncodeAdd poly_bBin (polyConst (encodeNat 1))
  convert h using 2 with s
  simp [mBin, decode_encodeNat]

private theorem poly_uN_rep : IsPolyTime fun s => List.replicate (uN s).length false :=
  polyUnary poly_uN

private theorem polyOddPeriod {u : Bits → ℕ} (hu : IsPolyTime fun z => encodeNat (u z)) :
    IsPolyTime fun z => encodeNat (2 * u z + 1) := by
  convert polyEncodeAdd (polyEncodeAdd hu hu) (polyConst (encodeNat 1)) using 2 with z
  simp [decode_encodeNat, two_mul]

private theorem poly_singleDemandRows {p : ℕ → ℕ}
    (hp : IsPolyTime fun z => encodeNat (p (firstFrame z).length)) :
    IsPolyTime fun s => (List.range (uN s).length).flatMap fun u =>
      delimit (bitEncode (demandRow (uN s ++ uN s).length (p u) (p u))) := by
  refine polyFlatMapRange poly_uN_rep ?_
  have hT := polyAppend (polyAfterFrame.comp poly_uN) (polyAfterFrame.comp poly_uN)
  convert polyFramedDemandRow hT hp hp using 2 with z
  simp [decode_encodeNat]

private theorem poly_rawAnchorDemands : IsPolyTime rawAnchorDemands := by
  refine poly_singleDemandRows (p := fun u => 2 * u) ?_
  have hu := polyLen polyFirstFrame
  convert polyEncodeAdd hu hu using 2 with z
  simp [decode_encodeNat, two_mul]

private theorem poly_rawVertexDemands : IsPolyTime rawVertexDemands :=
  poly_singleDemandRows (p := fun u => 2 * u + 1) (polyOddPeriod (polyLen polyFirstFrame))

-- In the inner loop the first two frames hold the offset and the left endpoint.
private theorem polyPairRight : IsPolyTime fun z =>
    encodeNat ((firstFrame (afterFrame z)).length + (firstFrame z).length + 1) := by
  have hu := polyLen (polyAfterFrame.comp polyFirstFrame)
  have hd := polyLen polyFirstFrame
  convert polyEncodeAdd (polyEncodeAdd hu hd) (polyConst (encodeNat 1)) using 2 with z
  simp [decode_encodeNat]

private theorem poly_rawPairRows {row : Bits → ℕ → ℕ → Bits}
    (hrow : IsPolyTime fun z => row (afterFrame (afterFrame z))
      (firstFrame (afterFrame z)).length (firstFrame z).length) :
    IsPolyTime fun s => rawPairRows s (row s) := by
  unfold rawPairRows
  refine polyFlatMapRange poly_uN_rep ?_
  refine polyFlatMapRange (polyAfterFrame.comp poly_uN_rep) ?_
  have hn := polyLen ((polyAfterFrame.comp polyAfterFrame).comp poly_uN)
  have hlt : IsPolyTime fun z =>
      decide ((firstFrame (afterFrame z)).length + (firstFrame z).length + 1 <
        (uN (afterFrame (afterFrame z))).length) := by
    convert polyNatLt polyPairRight hn using 2 with z
    simp [decode_encodeNat]
  convert polyIte hlt hrow (polyConst []) using 2 with z
  simp

private theorem polyPairEdge : IsPolyTime fun z =>
    hasEdge (esBin (afterFrame (afterFrame z))) (firstFrame (afterFrame z)).length
      ((firstFrame (afterFrame z)).length + (firstFrame z).length + 1) :=
  polyHasEdge ((polyAfterFrame.comp polyAfterFrame).comp poly_esBin)
    (polyLen (polyAfterFrame.comp polyFirstFrame)) polyPairRight

private theorem poly_rawPairDemands : IsPolyTime rawPairDemands := by
  refine poly_rawPairRows ?_
  have hn := (polyAfterFrame.comp polyAfterFrame).comp poly_uN
  have hu := polyOddPeriod (polyLen (polyAfterFrame.comp polyFirstFrame))
  have hq := polyIte polyPairEdge (polyOddPeriod polyPairRight) hu
  convert polyFramedDemandRow (polyAppend hn hn) hu hq using 2 with z
  simp only [Function.comp_apply, decode_encodeNat]
  split_ifs <;> simp [decode_encodeNat]

private theorem poly_rawAnchorHolding : IsPolyTime rawAnchorHolding :=
  polyFlatMapRange poly_uN_rep ((polyAfterFrame.comp poly_mBin).comp polyDelimit)

private theorem poly_rawVertexHolding : IsPolyTime rawVertexHolding := by
  refine polyFlatMapRange poly_uN_rep ?_
  have hu1 := polyEncodeAdd (polyLen polyFirstFrame) (polyConst (encodeNat 1))
  have h3 := (polyEncodeMul (polyConst (encodeNat 3)) hu1).comp polyDelimit
  convert h3 using 2 with z
  simp [decode_encodeNat]

private theorem poly_rawPairHolding : IsPolyTime rawPairHolding :=
  poly_rawPairRows (row := fun _ _ _ => delimit (encodeNat 3)) (polyConst _)

private theorem poly_rawPairMinor : IsPolyTime rawPairMinor := by
  refine poly_rawPairRows ?_
  have hdp1 := polyEncodeAdd (polyLen polyFirstFrame) (polyConst (encodeNat 1))
  have h6 := (polyEncodeMul (polyConst (encodeNat 6)) hdp1).comp polyDelimit
  have h12 := (polyEncodeMul (polyConst (encodeNat 12)) hdp1).comp polyDelimit
  convert polyIte polyPairEdge h6 h12 using 2 with z
  split_ifs <;> simp [decode_encodeNat]

private theorem poly_rawBuild : IsPolyTime rawBuild := by
  have hdem :=
    polyAppend (polyAppend poly_rawAnchorDemands poly_rawVertexDemands) poly_rawPairDemands
  have hhold :=
    polyAppend (polyAppend poly_rawAnchorHolding poly_rawVertexHolding) poly_rawPairHolding
  have hmin := polyAppend (polyAppend poly_uN poly_uN) poly_rawPairMinor
  exact polyPack poly_tBin
    (polyPack hdem
      (polyPack hhold
        (polyPack hmin
          (polyPack poly_k0Bin poly_bBin))))

private theorem polyReduceJR : IsPolyTime reduceJR :=
  polyPackInput.comp (polyIte poly_validPacked poly_rawBuild (polyConst (bitEncode noInst)))

/-! ### Correctness of the encoder on `packInput` -/

private theorem buildFromPacked_eq (n k : ℕ) (es : List (ℕ × ℕ)) :
    let s := delimit (List.replicate n false) ++ bitEncode (n, es, k, k.choose 2)
    buildFromPacked s = if k ≤ n then bitEncode (inst n k es) else bitEncode noInst := by
  intro s
  have hs_uN : uN s = List.replicate n false := firstFrame_delimit _ _
  have hs_dOf : dOf s = bitEncode (n, es, k, k.choose 2) := afterFrame_delimit _ _
  have hs_nBin : nBin s = encodeNat n := by
    simp only [nBin, hs_dOf]
    exact firstFrame_delimit _ _
  have hs_esBin : esBin s = bitEncode es := by
    simp only [esBin, hs_dOf]
    change firstFrame (afterFrame (delimit (encodeNat n) ++
      (delimit (bitEncode es) ++ (delimit (encodeNat k) ++ encodeNat (k.choose 2))))) = _
    simp
  have hs_kBin : kBin s = encodeNat k := by
    simp only [kBin, hs_dOf]
    change firstFrame (afterFrame (afterFrame (delimit (encodeNat n) ++
      (delimit (bitEncode es) ++ (delimit (encodeNat k) ++ encodeNat (k.choose 2)))))) = _
    simp
  have hd_ne : (dOf s).isEmpty = false := by
    rw [hs_dOf]
    change (delimit (encodeNat n) ++ _).isEmpty = false
    cases encodeNat n <;> simp [delimit]
  have hval : validPacked s = true ↔ k ≤ n := by
    simp [validPacked, hd_ne, hs_nBin, hs_kBin, decode_encodeNat]
  simp only [buildFromPacked, hval]
  congr 1
  have ht : tBin s = encodeNat (2 * n) := by
    simp [tBin, hs_nBin, decode_encodeNat, two_mul]
  have hk0 : k0Bin s = encodeNat (majorOf n) := by
    simp [k0Bin, majorOf, hs_nBin, decode_encodeNat]
  have hb : bBin s = encodeNat (boundOf n k) := by
    simp [bBin, boundOf, hs_uN, hs_nBin, hs_kBin, decode_encodeNat]
  have hm : mBin s = encodeNat (boundOf n k + 1) := by
    simp [mBin, hb, decode_encodeNat]
  have hlen2n : (uN s ++ uN s).length = 2 * n := by simp [hs_uN, two_mul]
  have had : rawAnchorDemands s = bitEncode (anchorDemands n) := by
    rw [rawAnchorDemands, bitEncode_eq_flatMap, anchorDemands, List.flatMap_map, hs_uN]
    simp [two_mul]
  have hvd : rawVertexDemands s = bitEncode (vertexDemands n) := by
    rw [rawVertexDemands, bitEncode_eq_flatMap, vertexDemands, List.flatMap_map, hs_uN]
    simp [two_mul]
  have hpairs (f : ℕ × ℕ → Bits) :
      (pairList n).flatMap f = rawPairRows s (fun u d => f (u, u + d + 1)) := by
    simp only [rawPairRows, hs_uN, List.length_replicate, pairList, List.flatMap_assoc]
    congr 1; funext u
    congr 1; funext d
    by_cases hlt : u + d + 1 < n <;> simp [hlt]
  have hpd : rawPairDemands s = bitEncode (pairDemands n es) := by
    rw [rawPairDemands, bitEncode_eq_flatMap, pairDemands, List.flatMap_map, hpairs, hs_esBin,
      hlen2n]
    congr 1; funext u d
    by_cases hpe : (u, u + d + 1) ∈ es <;> simp [hasEdge_bitEncode, hpe]
  have hah : rawAnchorHolding s = bitEncode (anchorHolding n k) := by
    rw [rawAnchorHolding, bitEncode_eq_flatMap, anchorHolding, hs_uN, hm, List.length_replicate]
    simp only [List.flatMap_def, List.map_const', List.length_range, List.map_replicate]
    rfl
  have hvh : rawVertexHolding s = bitEncode (vertexHolding n) := by
    rw [rawVertexHolding, bitEncode_eq_flatMap, vertexHolding, List.flatMap_map, hs_uN,
      List.length_replicate]
    rfl
  have hph : rawPairHolding s = bitEncode (pairHolding n) := by
    rw [rawPairHolding, bitEncode_eq_flatMap, pairHolding,
      ← List.map_const' (l := pairList n), List.flatMap_map, hpairs]
    rfl
  have hpm : rawPairMinor s = bitEncode (pairMinor n es) := by
    rw [rawPairMinor, bitEncode_eq_flatMap, pairMinor, List.flatMap_map, hpairs, hs_esBin]
    congr 1; funext u d
    have hsub : u + d + 1 - u = d + 1 := by omega
    by_cases hpe : (u, u + d + 1) ∈ es <;> simp [hasEdge_bitEncode, hpe, hsub]
  have hmin0 : uN s ++ uN s = bitEncode (List.replicate (2 * n) (0 : ℕ)) := by
    rw [hs_uN, bitEncode_replicate_zero, two_mul, List.replicate_add]
  unfold rawBuild
  rw [ht, hk0, hb, had, hvd, hpd, hah, hvh, hph, hpm, hmin0]
  change _ = delimit (encodeNat (2 * n)) ++
    (delimit (bitEncode (anchorDemands n ++ vertexDemands n ++ pairDemands n es)) ++
      (delimit (bitEncode (anchorHolding n k ++ vertexHolding n ++ pairHolding n)) ++
        (delimit (bitEncode (List.replicate (2 * n) 0 ++ pairMinor n es)) ++
          (delimit (encodeNat (majorOf n)) ++ encodeNat (boundOf n k)))))
  simp only [bitEncode_eq_flatMap, List.flatMap_append]

private theorem reduceJR_correct (x : Bits) :
    vertexCoverDec x = jointReplenishmentDec (reduceJR x) := by
  have hno : jointReplenishmentDec (bitEncode noInst) = false := by
    simp [jointReplenishmentDec, noInst_infeasible]
  have reject {y : Bits} (h : cliqueToDensest y = []) :
      jointReplenishmentDec (reduceJR y) = false := by
    have hd : dOf (packInput y) = [] := by rw [dOf, packInput, afterFrame_delimit, h]
    simp [reduceJR, buildFromPacked, validPacked, hd, hno]
  cases hx : decodeKG x with
  | none =>
    rw [reject (y := x) (by simp [cliqueToDensest, hx])]
    exact kgDec_of_decodeKG_eq_none hx
  | some v =>
    obtain ⟨k, n, bits⟩ := v
    rw [decodeKG_eq_some_iff] at hx
    subst x
    rw [Bool.eq_iff_iff]
    change kgDec _ _ = true ↔ _
    rw [kgDec_encodeKG_eq_true]
    by_cases hlen : bits.length = (pairs n).length
    · have hpack : packInput (encodeKG k n bits) =
          delimit (List.replicate n false) ++ bitEncode (n, edgesOfBits n bits, k, k.choose 2) := by
        simp [packInput, nUnary_encodeKG, cliqueToDensest, hlen]
      rw [reduceJR, hpack, buildFromPacked_eq]
      by_cases hkn : k ≤ n
      · simp only [hkn, ite_true, hlen, true_and, jointReplenishmentDec, bitDecode_bitEncode,
          decide_eq_true_eq, wellFormed_inst, feasible_iff_vertexCover hlen hkn]
      · simp only [hkn, ite_false, hno, Bool.false_eq_true, iff_false]
        rintro ⟨-, S, hScard, -⟩
        have hle : S.card ≤ n := by simpa using Finset.card_le_univ S
        omega
    · rw [reject (by simp [cliqueToDensest, hlen])]
      simp [hlen]

/-- **SAT reduces to JOINT REPLENISHMENT (FINITE HORIZON).** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Arkin, Joneja, and Roundy (1989); Bienkowski et al. (2015).
-/
public theorem satDec_polyManyOneRed_jointReplenishment :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec jointReplenishmentDec :=
  (satDec_polyManyOneRed_cliqueDec.trans
    (cliqueDec_polyManyOneRed_indSetDec.trans indSetDec_polyManyOneRed_vertexCoverDec)).trans
    ⟨reduceJR, polyReduceJR, reduceJR_correct⟩

end MetaMathlibExt.Complexity.NPComplete.JointReplenishment
