/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.MapFirst
import MathlibExt.Computability.TuringMachine.Iteration
import CSLibExt.Computability.Complexity.Karp.CliqueEmit
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.SatVerifierTM
import MathlibExt.Data.List.SublistSum
import Mathlib.Tactic

/-!
# SAT reduces to edge deletion into a fixed number of parts

The reduction uses PARTITION. Two distinguished colors split the input weights equally;
additional palette vertices exclude the remaining colors. Product edge weights express the
sum of the squares of the two part sums.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EdgeDeletionKPartition

/-- An instance: vertex count `n`, weighted edge list `(u, v, w)` and bound `K`. -/
abbrev EdgeDeletionKPartitionInstance := ℕ × List (ℕ × ℕ × ℕ) × ℕ

/-- The unweighted edges of an instance. -/
def edges (i : EdgeDeletionKPartitionInstance) : List (ℕ × ℕ) :=
  i.2.1.map fun e => (e.1, e.2.1)

/-- Well-formedness of an instance: the edges are distinct, in range, without loops or repeated
pairs; every weight is positive; and `0 < K`. -/
def WellFormed (i : EdgeDeletionKPartitionInstance) : Prop :=
  (edges i).Nodup ∧
    (∀ e ∈ edges i, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ edges i) ∧
    (∀ e ∈ i.2.1, 0 < e.2.2) ∧ 0 < i.2.2

/-- The weight of the edges whose endpoints get the same color under `c`. -/
def monochromaticWeight (i : EdgeDeletionKPartitionInstance) (c : List ℕ) : ℕ :=
  ((i.2.1.filter fun e => c.getD e.1 0 = c.getD e.2.1 0).map fun e => e.2.2).sum

/-- Some assignment of colors below `k` to the vertices has monochromatic weight at most `K`. -/
def EdgeDeletionKPartitionFeasible (k : ℕ) (i : EdgeDeletionKPartitionInstance) : Prop :=
  ∃ c : List ℕ, c.length = i.1 ∧ (∀ v < i.1, c.getD v 0 < k) ∧ monochromaticWeight i c ≤ i.2.2

open Classical in
/-- EDGE DELETION k-PARTITION, for the fixed `k`, as a decision problem over bitstrings. -/
noncomputable def edgeDeletionKPartitionDec (k : ℕ) :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := EdgeDeletionKPartitionInstance) x with
  | some i => decide (WellFormed i ∧ EdgeDeletionKPartitionFeasible k i)
  | none => false

open BitstringEncoding ComplexityTheory
open Cslib.Complexity
open scoped BigOperators

private abbrev WeightedEdge := ℕ × ℕ × ℕ

private def matrixEdges (n : ℕ) (w : ℕ → ℕ → ℕ) : List WeightedEdge :=
  (List.range n).flatMap fun v =>
    ((List.range v).filter fun u => 0 < w u v).map fun u => (u, v, w u v)

private theorem mem_matrixEdges {n : ℕ} {w : ℕ → ℕ → ℕ} {e : WeightedEdge} :
    e ∈ matrixEdges n w ↔ e.1 < e.2.1 ∧ e.2.1 < n ∧ 0 < e.2.2 ∧
      e.2.2 = w e.1 e.2.1 := by
  simp only [matrixEdges, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq]
  constructor
  · rintro ⟨v, hv, u, ⟨hu, hw⟩, rfl, rfl, rfl⟩
    exact ⟨hu, hv, hw, rfl⟩
  · rintro ⟨hu, hv, hw, he⟩
    exact ⟨e.2.1, hv, e.1, ⟨hu, by simpa [← he] using hw⟩, Prod.ext rfl (Prod.ext rfl he.symm)⟩

private theorem matrixEdges_pairs (n : ℕ) (w : ℕ → ℕ → ℕ) :
    ((matrixEdges n w).map fun e => (e.1, e.2.1)).Nodup := by
  induction n with
  | zero => simp [matrixEdges]
  | succ n ih =>
    simp only [matrixEdges, List.range_succ, List.flatMap_append, List.flatMap_singleton,
      List.map_append, List.map_map, Function.comp_def, List.nodup_append] at ih ⊢
    refine ⟨ih, ?_, ?_⟩
    · exact ((List.nodup_range.filter _).map fun _ _ h => (Prod.mk.inj h).1)
    · intro a ha b hb he
      obtain ⟨e, he', rfl⟩ := List.mem_map.mp ha
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hb
      have hv := (mem_matrixEdges.mp he').2.1
      have hv' := congrArg Prod.snd he
      simp only at hv'
      omega

private theorem matrix_wellFormed (n K : ℕ) (w : ℕ → ℕ → ℕ) (hK : 0 < K) :
    WellFormed (n, matrixEdges n w, K) := by
  refine ⟨matrixEdges_pairs n w, ?_, ?_, hK⟩
  · intro e he
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
    have h := mem_matrixEdges.mp ha
    refine ⟨h.1.trans h.2.1, h.2.1, h.1.ne, ?_⟩
    intro hr
    obtain ⟨b, hb, he⟩ := List.mem_map.mp hr
    have h' := (mem_matrixEdges.mp hb).1
    have he' := Prod.mk.inj he
    simp only at he'
    omega
  · intro e he
    exact (mem_matrixEdges.mp he).2.2.1

private def pairCost (n : ℕ) (w : ℕ → ℕ → ℕ) (c : ℕ → ℕ) : ℕ :=
  ∑ v ∈ Finset.range n, ∑ u ∈ Finset.range v, if c u = c v then w u v else 0

private theorem range_sum (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  simpa only [List.toFinset_range] using
    (List.sum_toFinset f (List.nodup_range (n := n))).symm

private theorem matrix_cost (n K : ℕ) (w : ℕ → ℕ → ℕ) (c : List ℕ) :
    monochromaticWeight (n, matrixEdges n w, K) c = pairCost n w (fun v => c.getD v 0) := by
  have row (v : ℕ) (us : List ℕ) :
      ((((us.filter fun u => 0 < w u v).map fun u => (u, v, w u v)).filter
        (fun e => decide (c.getD e.1 0 = c.getD e.2.1 0))).map (fun e => e.2.2)).sum =
      (us.map fun u => if c.getD u 0 = c.getD v 0 then w u v else 0).sum := by
    induction us with
    | nil => rfl
    | cons u us ih =>
      by_cases hw : 0 < w u v <;> by_cases hc : c.getD u 0 = c.getD v 0 <;>
        simp_all
  simp only [monochromaticWeight, matrixEdges, List.filter_flatMap, List.map_flatMap]
  simp only [List.flatMap_def, List.sum_flatten, List.map_map, Function.comp_def,
    row, range_sum, pairCost]

private def budget (as : List ℕ) : ℕ := 2 * as.sum ^ 2 + 1

private def edgeWeight (k : ℕ) (as : List ℕ) (u v : ℕ) : ℕ :=
  if v < k then budget as + 1
  else if u < k then
    if u < 2 then 4 * as.getD (v - k) 0 ^ 2 else budget as + 1
  else 8 * as.getD (u - k) 0 * as.getD (v - k) 0

private def partitionGraph (k : ℕ) (as : List ℕ) : EdgeDeletionKPartitionInstance :=
  (k + as.length, matrixEdges (k + as.length) (edgeWeight k as), budget as)

private theorem weight_le_cost {n u v : ℕ} {w : ℕ → ℕ → ℕ} {c : ℕ → ℕ}
    (hu : u < v) (hv : v < n) (he : c u = c v) : w u v ≤ pairCost n w c := by
  have h₁ := Finset.single_le_sum (f := fun i => if c i = c v then w i v else 0)
    (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr hu)
  have h₂ := Finset.single_le_sum
    (f := fun j => ∑ i ∈ Finset.range j, if c i = c j then w i j else 0)
    (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr hv)
  calc
    w u v ≤ ∑ i ∈ Finset.range v, if c i = c v then w i v else 0 := by
      simpa only [he, ite_true] using h₁
    _ ≤ pairCost n w c := h₂

private theorem palette_distinct {k : ℕ} {as : List ℕ} {c : ℕ → ℕ}
    (hc : pairCost (k + as.length) (edgeWeight k as) c ≤ budget as) :
    ∀ u < k, ∀ v < k, c u = c v → u = v := by
  intro u hu v hv he
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have hw := (weight_le_cost h (hv.trans_le (Nat.le_add_right _ _)) he).trans hc
    simp only [edgeWeight, ite_eq_left hv] at hw
    omega
  · have hw := (weight_le_cost h (hu.trans_le (Nat.le_add_right _ _)) he.symm).trans hc
    simp only [edgeWeight, ite_eq_left hu] at hw
    omega

private theorem two_colors {k : ℕ} {as : List ℕ} {c : ℕ → ℕ}
    (hr : ∀ v < k + as.length, c v < k)
    (hc : pairCost (k + as.length) (edgeWeight k as) c ≤ budget as) :
    ∀ i < as.length, c (k + i) = c 0 ∨ c (k + i) = c 1 := by
  let f : Fin k → Fin k := fun i => ⟨c i, hr i (by omega)⟩
  have hf : Function.Injective f := by
    intro i j he
    exact Fin.ext (palette_distinct hc i i.isLt j j.isLt (congrArg Fin.val he))
  intro i hi
  obtain ⟨a, ha⟩ := (Finite.surjective_of_injective hf) ⟨c (k + i), hr _ (by omega)⟩
  have he : c a.val = c (k + i) := congrArg Fin.val ha
  have hb : a.val < 2 := by
    by_contra hn
    have hw := (weight_le_cost (w := edgeWeight k as) (c := c)
      (show a.val < k + i by omega) (show k + i < k + as.length by omega) he).trans hc
    simp only [edgeWeight, show ¬k + i < k by omega, ite_false, a.isLt, ite_true, hn] at hw
    omega
  rcases (show a.val = 0 ∨ a.val = 1 by omega) with h | h
  · exact Or.inl (by simpa [h] using he.symm)
  · exact Or.inr (by simpa [h] using he.symm)

private def partSum (k t : ℕ) (as : List ℕ) (c : ℕ → ℕ) (m : ℕ) : ℕ :=
  ∑ i ∈ Finset.range m, if c (k + i) = c t then as.getD i 0 else 0

private theorem partSum_total {k m : ℕ} {as : List ℕ} {c : ℕ → ℕ}
    (h01 : c 0 ≠ c 1) (hc : ∀ i < m, c (k + i) = c 0 ∨ c (k + i) = c 1) :
    partSum k 0 as c m + partSum k 1 as c m =
      ∑ i ∈ Finset.range m, as.getD i 0 := by
  rw [partSum, partSum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rcases hc i (Finset.mem_range.mp hi) with h | h <;> simp [h, h01, Ne.symm h01]

private theorem cost_row {k i : ℕ} {as : List ℕ} {c : ℕ → ℕ} (hk : 2 ≤ k)
    (hd : ∀ u < k, ∀ v < k, c u = c v → u = v)
    (hi : c (k + i) = c 0 ∨ c (k + i) = c 1) :
    (∑ u ∈ Finset.range (k + i),
      if c u = c (k + i) then edgeWeight k as u (k + i) else 0) =
      4 * as.getD i 0 ^ 2 + 8 * as.getD i 0 *
        (if c (k + i) = c 0 then partSum k 0 as c i else partSum k 1 as c i) := by
  have h01 : c 0 ≠ c 1 := fun h => by have := hd 0 (by omega) 1 (by omega) h; omega
  rw [Finset.sum_range_add]
  have ha : (∑ u ∈ Finset.range k,
      if c u = c (k + i) then edgeWeight k as u (k + i) else 0) =
      4 * as.getD i 0 ^ 2 := by
    rw [show Finset.range k = Finset.range (2 + (k - 2)) by congr 1; omega,
      Finset.sum_range_add]
    have hz : (∑ u ∈ Finset.range (k - 2),
        if c (2 + u) = c (k + i) then edgeWeight k as (2 + u) (k + i) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro u hu
      have hn : c (2 + u) ≠ c (k + i) := by
        intro he
        rcases hi with h | h
        · have := hd (2 + u) (by have := Finset.mem_range.mp hu; omega) 0 (by omega)
            (he.trans h)
          omega
        · have := hd (2 + u) (by have := Finset.mem_range.mp hu; omega) 1 (by omega)
            (he.trans h)
          omega
      simp [hn]
    rw [hz, add_zero]
    rcases hi with h | h <;>
      simp [Finset.sum_range_succ, edgeWeight, h, h01, Ne.symm h01,
        show ¬k + i < k by omega, show 0 < k by omega, show 1 < k by omega]
  rw [ha]
  congr 1
  simp only [edgeWeight, show ¬k + i < k by omega, ite_false,
    show ∀ u, ¬k + u < k from fun _ => by omega, Nat.add_sub_cancel_left]
  rcases hi with h | h
  · simp only [h, ite_true, partSum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u hu
    split_ifs <;> ring
  · simp only [h, Ne.symm h01, ite_false, partSum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u hu
    split_ifs <;> ring

private theorem cost_squares {k : ℕ} {as : List ℕ} {c : ℕ → ℕ} (hk : 2 ≤ k)
    (hd : ∀ u < k, ∀ v < k, c u = c v → u = v)
    (m : ℕ) (hc : ∀ i < m, c (k + i) = c 0 ∨ c (k + i) = c 1) :
    pairCost (k + m) (edgeWeight k as) c =
      4 * (partSum k 0 as c m ^ 2 + partSum k 1 as c m ^ 2) := by
  have h01 : c 0 ≠ c 1 := fun h => by have := hd 0 (by omega) 1 (by omega) h; omega
  induction m with
  | zero =>
    simp only [partSum, Finset.range_zero, Finset.sum_empty, add_zero, pairCost]
    apply Finset.sum_eq_zero
    intro v hv
    apply Finset.sum_eq_zero
    intro u hu
    have hn : c u ≠ c v := by
      intro h
      have hv' := Finset.mem_range.mp hv
      have hu' := Finset.mem_range.mp hu
      have := hd u (by omega) v hv' h
      omega
    simp [hn]
  | succ m ih =>
    rw [Nat.add_succ, pairCost, Finset.sum_range_succ]
    change pairCost (k + m) (edgeWeight k as) c + _ = _
    rw [ih (fun i hi => hc i (by omega)), cost_row hk hd (hc m (by omega))]
    simp only [partSum, Finset.sum_range_succ]
    rcases hc m (by omega) with h | h <;>
      simp only [h, h01, Ne.symm h01, ite_true, ite_false] <;> ring

private theorem equal_parts {a b s : ℕ} (hs : a + b = s)
    (hb : 4 * (a ^ 2 + b ^ 2) ≤ 2 * s ^ 2 + 1) : a = b := by
  have h : 2 * (a ^ 2 + b ^ 2) ≤ s ^ 2 := by omega
  have h' : 2 * ((a : ℤ) ^ 2 + (b : ℤ) ^ 2) ≤ (s : ℤ) ^ 2 := by exact_mod_cast h
  have hs' : (a : ℤ) + b = s := by exact_mod_cast hs
  have hz : ((a : ℤ) - b) ^ 2 = 0 := by nlinarith [sq_nonneg ((a : ℤ) - b)]
  exact_mod_cast sub_eq_zero.mp (sq_eq_zero_iff.mp hz)

private theorem matrix_feasible (n K k : ℕ) (w : ℕ → ℕ → ℕ) :
    EdgeDeletionKPartitionFeasible k (n, matrixEdges n w, K) ↔
      ∃ c : ℕ → ℕ, (∀ v < n, c v < k) ∧ pairCost n w c ≤ K := by
  constructor
  · rintro ⟨c, _, hr, hc⟩
    exact ⟨fun v => c.getD v 0, hr, (matrix_cost n K w c) ▸ hc⟩
  · rintro ⟨c, hr, hc⟩
    let cs := List.ofFn (fun v : Fin n => c v.val)
    have he (v : ℕ) (hv : v < n) : cs.getD v 0 = c v := by
      simp [cs, List.getD_eq_getElem?_getD, hv]
    refine ⟨cs, List.length_ofFn, fun v hv => (he v hv) ▸ hr v hv, ?_⟩
    rw [matrix_cost]
    convert hc using 1
    apply Finset.sum_congr rfl
    intro v hv
    apply Finset.sum_congr rfl
    intro u hu
    dsimp only
    simp only [he v (Finset.mem_range.mp hv), he u (by
      have := Finset.mem_range.mp hv
      have := Finset.mem_range.mp hu
      omega)]

private theorem sum_weights (as : List ℕ) :
    (∑ i ∈ Finset.range as.length, as.getD i 0) = as.sum := by
  simpa only [List.toFinset_range, Cslib.Complexity.Karp.EmitClique.map_getD_range] using
    List.sum_toFinset (fun i => as.getD i 0) (List.nodup_range (n := as.length))

private theorem select_sum (as : List ℕ) (z : ℕ) :
    (∃ s : List ℕ, s.Sublist as ∧ s.sum = z) ↔
      ∃ C : Finset ℕ, (∀ i ∈ C, i < as.length) ∧ (∑ i ∈ C, as.getD i 0) = z := by
  simpa only [Cslib.Complexity.Karp.EmitClique.map_getD_range, List.mem_range] using
    List.exists_sublist_map_sum_eq_iff (List.range as.length) List.nodup_range
      (fun i => as.getD i 0) z

private theorem graph_feasible (k : ℕ) (hk : 2 ≤ k) (as : List ℕ) :
    EdgeDeletionKPartitionFeasible k (partitionGraph k as) ↔ Partition.PartitionFeasible as := by
  rw [partitionGraph, matrix_feasible]
  constructor
  · rintro ⟨c, hr, hb⟩
    have hd := palette_distinct hb
    have h01 : c 0 ≠ c 1 := fun h => by have := hd 0 (by omega) 1 (by omega) h; omega
    have htwo := two_colors hr hb
    have ht := (partSum_total h01 htwo).trans (sum_weights as)
    rw [cost_squares hk hd as.length htwo] at hb
    have he := equal_parts ht hb
    let C := (Finset.range as.length).filter fun i => c (k + i) = c 0
    have hs : (∑ i ∈ C, as.getD i 0) = partSum k 0 as c as.length := by
      simp [C, partSum, Finset.sum_filter]
    obtain ⟨s, hsub, hsum⟩ := (select_sum as _).mpr
      ⟨C, fun i hi => Finset.mem_range.mp (Finset.mem_filter.mp hi).1, hs⟩
    refine ⟨s, hsub, ?_⟩
    rw [hsum]
    omega
  · rintro ⟨s, hsub, hsum⟩
    obtain ⟨C, hC, hsumC⟩ := (select_sum as s.sum).mp ⟨s, hsub, rfl⟩
    let c (v : ℕ) := if v < k then v else if v - k ∈ C then 0 else 1
    have hpalette (v) (hv : v < k) : c v = v := by simp [c, hv]
    have hitem (i) : c (k + i) = if i ∈ C then 0 else 1 := by simp [c]
    have hd : ∀ u < k, ∀ v < k, c u = c v → u = v := by
      intro u hu v hv he
      simpa [hpalette u hu, hpalette v hv] using he
    have htwo : ∀ i < as.length, c (k + i) = c 0 ∨ c (k + i) = c 1 := by
      intro i hi
      rw [hitem, hpalette 0 (by omega), hpalette 1 (by omega)]
      split <;> simp
    have h01 : c 0 ≠ c 1 := by rw [hpalette 0 (by omega), hpalette 1 (by omega)]; decide
    have ht := (partSum_total h01 htwo).trans (sum_weights as)
    have hs : partSum k 0 as c as.length = s.sum := by
      rw [← hsumC, partSum]
      have hc : (Finset.range as.length).filter (fun i => i ∈ C) = C := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨And.right, fun hi => ⟨hC i hi, hi⟩⟩
      rw [← hc, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i hi
      rw [hitem, hpalette 0 (by omega)]
      split_ifs <;> simp_all
    refine ⟨c, ?_, ?_⟩
    · intro v hv
      dsimp [c]
      split_ifs <;> omega
    · rw [cost_squares hk hd as.length htwo]
      dsimp [budget]
      have ht' : partSum k 1 as c as.length = s.sum := by omega
      rw [hs, ht']
      nlinarith

open Cslib.Complexity.PolynomialEncoding
open FrameLoop StreamScan Computability
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
  (polyConst polySize polyLengthLe)

private abbrev Bits := List Bool

private theorem poly_identity : IsPolyTime (fun x : Bits => x) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

-- A polynomial reserve pays for every emitted block. The guard also bounds the
-- iteration on strings that do not represent an initialized loop state.
private theorem poly_enumerate {f : Bits → ℕ → Bits}
    (hf : IsPolyTime fun x => f (firstFrame x) (afterFrame x).length)
    {input count : Bits → Bits} (hi : IsPolyTime input) (hn : IsPolyTime count) :
    IsPolyTime fun x => (List.range (count x).length).flatMap (f (input x)) := by
  obtain ⟨p, hp⟩ := hf.length_bound
  let reserve (w : Bits) := List.replicate ((Polynomial.X * p).eval w.length) false
  let pack (w o : Bits) := delimit w ++ (delimit (reserve w) ++ o)
  let rest (s : Bits) := afterFrame (afterFrame s)
  let smaller (s : Bits) := delimit (firstFrame (firstFrame s)) ++
    (afterFrame (firstFrame s)).tail
  let advance (s : Bits) := pack (smaller s)
    (f (firstFrame (smaller s)) (afterFrame (smaller s)).length ++ rest s)
  let tick (s : Bits) := if (afterFrame (firstFrame s)).isEmpty then s
    else if (advance s).length ≤ s.length then advance s else s
  have hsmall : IsPolyTime smaller := polyPack (polyFirstFrame.comp polyFirstFrame)
    ((polyFirstFrame.comp polyAfterFrame).comp polyTail)
  have hpack {w o : Bits → Bits} (hw : IsPolyTime w) (ho : IsPolyTime o) :
      IsPolyTime fun x => pack (w x) (o x) :=
    polyPack hw (polyPack (hw.comp (polySize (Polynomial.X * p))) ho)
  have hadv : IsPolyTime advance := hpack hsmall
    (polyAppend (hsmall.comp hf) (polyAfterFrame.comp polyAfterFrame))
  have htick : IsPolyTime tick := by
    simpa only [tick, Function.comp_apply, decide_eq_true_eq] using
      polyIte ((polyFirstFrame.comp polyAfterFrame).comp polyIsEmpty) poly_identity
        (polyIte ((polyPair poly_identity hadv).comp polyLengthLe) hadv poly_identity)
  have hiter := htick.iterate 0 (fun x => by
    simp only [length_bitEncode_bits, tick]
    split_ifs <;> omega)
  have run (a : Bits) : ∀ (u o : Bits) (t : ℕ), u.length ≤ t →
      rest (tick^[t] (pack (delimit a ++ u) o)) = (List.range u.length).flatMap (f a) ++ o := by
    intro u
    induction u with
    | nil =>
      intro o t ht
      have he : tick (pack (delimit a ++ []) o) = pack (delimit a ++ []) o := by
        simp only [tick, pack, firstFrame_delimit, afterFrame_delimit,
          List.isEmpty_nil, ite_true]
      rw [Function.iterate_fixed he]
      simp [rest, pack]
    | cons b u ih =>
      intro o t ht
      cases t with
      | zero => simp at ht
      | succ t =>
        let w := delimit a ++ u
        have hw : (delimit a ++ b :: u).length = w.length + 1 := by simp [w, Nat.add_assoc]
        have hf' : (f a u.length).length ≤ p.eval w.length := by
          simpa [w] using hp w
        have hm := TM2Composition.eval_mono p (Nat.le_succ w.length)
        have hr : (reserve w).length + (f a u.length).length ≤
            (reserve (delimit a ++ b :: u)).length := by
          simp only [reserve, List.length_replicate, Polynomial.eval_mul, Polynomial.eval_X, hw]
          have := Nat.mul_le_mul_left w.length hm
          nlinarith
        have hb : (pack w (f a u.length ++ o)).length ≤
            (pack (delimit a ++ b :: u) o).length := by
          simp only [pack, List.length_append, length_delimit, hw]
          omega
        have he : tick (pack (delimit a ++ b :: u) o) = pack w (f a u.length ++ o) := by
          simp only [tick, advance, smaller, rest, pack, firstFrame_delimit, afterFrame_delimit,
            List.isEmpty_cons, Bool.false_eq_true, ite_false, List.tail_cons]
          exact ite_eq_left hb
        rw [Function.iterate_succ_apply, he, ih _ t (by simpa using ht)]
        simp only [List.length_cons, List.range_succ, List.flatMap_append,
          List.flatMap_singleton, List.append_assoc]
  have hinit : IsPolyTime fun x => pack (delimit (input x) ++ count x) [] :=
    hpack (polyPack hi hn) (polyConst [])
  convert (hinit.comp hiter).comp (polyAfterFrame.comp polyAfterFrame) using 2 with x
  dsimp only [Function.comp_apply]
  rw [show afterFrame (afterFrame _) = rest _ from rfl,
    run (input x) (count x) [] _ (by
      simp only [length_bitEncode_bits, pack, List.length_append, length_delimit]
      omega), List.append_nil]

private def sumBits (x : Bits) : Bits := firstFrame (Partition.reduceToSubsetSum x)

private theorem poly_sumBits : IsPolyTime sumBits :=
  Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyFirstFrame

private theorem sumBits_decode {x : Bits} {as : List ℕ} (h : bitDecode x = some as) :
    sumBits x = encodeNat as.sum := by
  simp [sumBits, Partition.reduceToSubsetSum, h, Cslib.Complexity.Karp.encodeSS]

private theorem poly_binaryLength : IsPolyTime (fun x : Bits => encodeNat x.length) := by
  have hs : IsPolyTime (fun x : Bits => bitEncode (List.replicate x.length (1 : ℕ))) := by
    convert polyScan (fun (_ : Unit) (_ : Bool) => ((), delimit (bitEncode (1 : ℕ))))
      (fun _ => []) () using 2 with x
    induction x with
    | nil => rfl
    | cons b x ih =>
      simpa only [scan, List.length_cons, List.replicate_succ,
        Cslib.Complexity.DenseSAT.Converter.bitEncode_cons] using
          congrArg (delimit (bitEncode (1 : ℕ)) ++ ·) ih
  convert hs.comp poly_sumBits using 2 with x
  rw [Function.comp_apply, sumBits_decode (bitDecode_bitEncode _)]
  simp

private theorem poly_drop (k : ℕ) : IsPolyTime (List.drop k : Bits → Bits) := by
  have eq_tail (n : ℕ) (x : Bits) : x.drop (n + 1) = (x.drop n).tail := by
    induction n generalizing x with
    | zero => cases x <;> rfl
    | succ n ih =>
      cases x with
      | nil => rfl
      | cons b x => exact ih x
  induction k with
  | zero => exact poly_identity
  | succ k ih =>
    simpa only [Function.comp_def, ← eq_tail] using ih.comp polyTail

private def weightBits (k : ℕ) (x : Bits) (u v : ℕ) : Bits :=
  let total := decodeNat (sumBits x)
  let a := decodeNat (frameAt (encodeNat (u - k)) x)
  let b := decodeNat (frameAt (encodeNat (v - k)) x)
  encodeNat (if v < k then 2 * total ^ 2 + 2
    else if u < k then if u < 2 then 4 * b ^ 2 else 2 * total ^ 2 + 2
    else 8 * a * b)

private theorem poly_weightBits (k : ℕ) : IsPolyTime fun s =>
    weightBits k (firstFrame (firstFrame s)) (afterFrame s).length
      (afterFrame (firstFrame s)).length := by
  let x (s : Bits) := firstFrame (firstFrame s)
  let u (s : Bits) := afterFrame s
  let v (s : Bits) := afterFrame (firstFrame s)
  have hx : IsPolyTime x := polyFirstFrame.comp polyFirstFrame
  have hu : IsPolyTime u := polyAfterFrame
  have hv : IsPolyTime v := polyFirstFrame.comp polyAfterFrame
  have hU := hu.comp poly_binaryLength
  have hV := hv.comp poly_binaryLength
  have hA := polyFrameAt ((hu.comp (poly_drop k)).comp poly_binaryLength) hx
  have hB := polyFrameAt ((hv.comp (poly_drop k)).comp poly_binaryLength) hx
  have hS := hx.comp poly_sumBits
  have hsq := polyEncodeMul hS hS
  have hbig := polyEncodeAdd (polyEncodeMul (polyConst (encodeNat 2)) hsq)
    (polyConst (encodeNat 2))
  have hone := polyEncodeMul (polyConst (encodeNat 4)) (polyEncodeMul hB hB)
  have hprod := polyEncodeMul (polyEncodeMul (polyConst (encodeNat 8)) hA) hB
  have h := polyIte (polyNatLt hV (polyConst (encodeNat k))) hbig
    (polyIte (polyNatLt hU (polyConst (encodeNat k)))
      (polyIte (polyNatLt hU (polyConst (encodeNat 2))) hone hbig) hprod)
  convert h using 2 with s
  simp only [weightBits, x, u, v, Function.comp_apply, List.length_drop,
    decode_encodeNat, sq, decide_eq_true_eq]
  split_ifs <;> rfl

private def edgeBits (k : ℕ) (x : Bits) (u v : ℕ) : Bits :=
  let w := weightBits k x u v
  if decodeNat w = 0 then [] else
    delimit (delimit (encodeNat u) ++ (delimit (encodeNat v) ++ w))

private theorem poly_edgeBits (k : ℕ) : IsPolyTime fun s =>
    edgeBits k (firstFrame (firstFrame s)) (afterFrame s).length
      (afterFrame (firstFrame s)).length := by
  simpa only [edgeBits, Function.comp_apply, decode_encodeNat, decide_eq_true_eq] using
    polyIte (polyNatEq (poly_weightBits k) (polyConst (encodeNat 0))) (polyConst [])
      ((polyPack (polyAfterFrame.comp poly_binaryLength)
      (polyPack ((polyFirstFrame.comp polyAfterFrame).comp poly_binaryLength)
        (poly_weightBits k))).comp polyDelimit)

private def graphBits (k : ℕ) (x : Bits) : Bits :=
  let n := k + (marks [true] x).length
  delimit (encodeNat n) ++
    (delimit ((List.range n).flatMap fun v => (List.range v).flatMap fun u => edgeBits k x u v) ++
      encodeNat (2 * decodeNat (sumBits x) ^ 2 + 1))

private theorem poly_graphBits (k : ℕ) : IsPolyTime (graphBits k) := by
  have hm : IsPolyTime fun x => List.replicate k true ++ marks [true] x :=
    polyAppend (polyConst _) (polyBlocks _ _ _)
  have rows : IsPolyTime fun s => (List.range (afterFrame s).length).flatMap
      fun u => edgeBits k (firstFrame s) u (afterFrame s).length := by
    have h := poly_enumerate
      (f := fun c u => edgeBits k (firstFrame c) u (afterFrame c).length)
      (poly_edgeBits k) poly_identity polyAfterFrame
    exact h
  have allRows := poly_enumerate
    (f := fun x v => (List.range v).flatMap fun u => edgeBits k x u v)
    rows poly_identity hm
  have hS := poly_sumBits
  have hK := polyEncodeAdd
    (polyEncodeMul (polyConst (encodeNat 2)) (polyEncodeMul hS hS)) (polyConst (encodeNat 1))
  have h := polyPack (hm.comp poly_binaryLength) (polyPack allRows hK)
  convert h using 1
  funext x
  simp only [graphBits, Function.comp_apply, List.length_append, List.length_replicate,
    decode_encodeNat, sq]

private theorem marks_decode {x : Bits} {as : List ℕ} (h : bitDecode x = some as) :
    (marks [true] x).length = as.length := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨ps, hp, ha⟩ := Option.bind_eq_some_iff.mp h
  have he := length_eq_of_mapM_eq_some bitDecode ha
  rw [blocks_decode_sound hp, marks_frames, List.flatten_replicate_singleton,
    List.length_replicate, he]

private theorem weightBits_decode {k : ℕ} {x : Bits} {as : List ℕ}
    (h : bitDecode x = some as) {u v : ℕ} (hu : u < v) (hv : v < k + as.length) :
    weightBits k x u v = encodeNat (edgeWeight k as u v) := by
  have val (i : ℕ) (hi : i < as.length) :
      decodeNat (frameAt (encodeNat i) x) = as.getD i 0 := by
    have hp := frameAt_decode h (j := encodeNat i) (by simpa using hi)
    change some (decodeNat (frameAt (encodeNat i) x)) = some _ at hp
    simpa [List.getD_eq_getElem?_getD, hi] using Option.some.inj hp
  simp only [weightBits, sumBits_decode h, decode_encodeNat, edgeWeight, budget]
  by_cases hvk : v < k
  · simp [hvk, Nat.add_assoc]
  · rw [ite_eq_right hvk, ite_eq_right hvk, val (v - k) (by omega)]
    by_cases huk : u < k
    · simp [huk, Nat.add_assoc]
    · rw [ite_eq_right huk, ite_eq_right huk, val (u - k) (by omega)]

private theorem graphBits_decode {k : ℕ} {x : Bits} {as : List ℕ}
    (h : bitDecode x = some as) : graphBits k x = bitEncode (partitionGraph k as) := by
  have row (v : ℕ) (hv : v < k + as.length) (us : List ℕ) (hu : ∀ u ∈ us, u < v) :
      us.flatMap (fun u => edgeBits k x u v) =
        bitEncode ((us.filter fun u => 0 < edgeWeight k as u v).map
          fun u => (u, v, edgeWeight k as u v)) := by
    induction us with
    | nil => rfl
    | cons u us ih =>
      have hw := weightBits_decode h (hu u (by simp)) hv
      have ht := ih (fun j hj => hu j (List.mem_cons_of_mem _ hj))
      rw [List.flatMap_cons, ht]
      unfold edgeBits
      rw [hw]
      dsimp only
      rw [decode_encodeNat]
      by_cases hz : edgeWeight k as u v = 0
      · simp [hz]
      · have hp : 0 < edgeWeight k as u v := Nat.pos_of_ne_zero hz
        simp only [hz, ite_false, List.filter_cons, hp, decide_true, ite_true, List.map_cons,
          Cslib.Complexity.DenseSAT.Converter.bitEncode_cons]
        rfl
  have he : ((List.range (k + as.length)).flatMap fun v =>
      (List.range v).flatMap fun u => edgeBits k x u v) =
      bitEncode (matrixEdges (k + as.length) (edgeWeight k as)) := by
    rw [matrixEdges, Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, List.flatMap_assoc]
    apply List.flatMap_congr
    intro v hv
    simpa only [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap] using
      row v (List.mem_range.mp hv) (List.range v) (fun u hu => List.mem_range.mp hu)
  simp only [graphBits, marks_decode h, sumBits_decode h, decode_encodeNat, he]
  rfl

private def reducePartition (k : ℕ) (x : Bits) : Bits :=
  if (bitDecode (α := List ℕ) x).isSome then graphBits k x else []

private theorem poly_reducePartition (k : ℕ) : IsPolyTime (reducePartition k) :=
  polyIte (polyDecodable_list polyDecodable_nat _ poly_identity) (poly_graphBits k) (polyConst [])

private theorem reducePartition_correct (k : ℕ) (hk : 2 ≤ k) (x : Bits) :
    Partition.partitionDec x = edgeDeletionKPartitionDec k (reducePartition k x) := by
  cases h : bitDecode (α := List ℕ) x with
  | none => simp [Partition.partitionDec, reducePartition, h]; rfl
  | some as =>
    simp only [Partition.partitionDec, reducePartition, h, Option.isSome_some, ite_true,
      graphBits_decode h, edgeDeletionKPartitionDec, bitDecode_bitEncode]
    apply decide_eq_decide.mpr
    have hw : WellFormed (partitionGraph k as) := matrix_wellFormed _ _ _ (by
      simp [budget])
    exact (graph_feasible k hk as).symm.trans (and_iff_right hw).symm

/-- **SAT reduces to EDGE DELETION k-PARTITION for every fixed `k ≥ 2`.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Crescenzi and Kann, MINIMUM EDGE DELETION K-PARTITION;
Kann, Khanna, Lagergren and Panconesi (1997); Garey and Johnson (1979), [ND16]. -/
public theorem satDec_polyManyOneRed_edgeDeletionKPartition (k : ℕ) (_hk : 2 ≤ k) :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec (edgeDeletionKPartitionDec k)
     := by
  exact (Partition.partition_npComplete.2 _
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP).trans
      ⟨reducePartition k, poly_reducePartition k, reducePartition_correct k _hk⟩

end MetaMathlibExt.Complexity.NPComplete.EdgeDeletionKPartition
