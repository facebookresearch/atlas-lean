/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RatioCutDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.CliqueEmit
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.Karp.PartitionSizes
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatGcd
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.SatVerifierTM
import MathlibExt.Data.List.SublistSum

/-!
# SAT reduces to RATIO-CUT

`satDec_polyManyOneRed_ratioCut` states that SAT reduces to RATIO-CUT; the definitions are from
`CSLibExt.Complexity.NPComplete.RatioCutDefs`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RatioCut

open Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding

/-! ### The instance built from a list of weights -/

/-- The edges from the hub `h` to the items `i < |ws|`, of capacity `T · ws[i]`. -/
private def hubEdges (h T : ℕ) (ws : List ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range ws.length).map fun i => (h, i, T * ws.getD i 0)

/-- The commodities `(i, j, ws[i] · ws[j])` for the ordered pairs of distinct items. -/
private def itemDemands (ws : List ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range ws.length).flatMap fun i => (List.range ws.length).flatMap fun j =>
    if i = j then [] else [(i, j, ws.getD i 0 * ws.getD j 0)]

-- The reduction goes through PARTITION. For weights `a_0, …, a_{n-1}` with an even positive total
-- `T = 2S`, the instance has the `n` items as vertices and two hubs; each hub is joined to each
-- item `i` by an edge of capacity `T a_i`; every ordered pair `(i, j)` of distinct items is a
-- commodity of demand `a_i a_j`, the two hubs form a commodity of demand `T S`, and the bound is
-- `K = 1`.
/-- The instance for weights with an even positive total `T`: items `0, …, n - 1`, hubs `n` and
`n + 1`, edges `hubEdges`, commodities `itemDemands` and the hub commodity of demand `T · T / 2`,
and bound `1`. -/
private def mainInstance (ws : List ℕ) : RatioCutInstance :=
  (ws.length + 2, hubEdges ws.length ws.sum ws ++ hubEdges (ws.length + 1) ws.sum ws,
    itemDemands ws ++ [(ws.length, ws.length + 1, ws.sum * (ws.sum / 2))], 1)

/-- A fixed feasible instance: one edge and one commodity of value `1` between two vertices. -/
private def yesInstance : RatioCutInstance := (2, [(0, 1, 1)], [(0, 1, 1)], 1)

/-- A fixed malformed instance: its bound is `0`. -/
private def noInstance : RatioCutInstance := (0, [], [], 0)

-- A zero total gives a fixed feasible instance and an odd total a fixed malformed one.
/-- The RATIO-CUT instance for a PARTITION instance. -/
private def toRatioCut (ws : List ℕ) : RatioCutInstance :=
  if ws.sum = 0 then yesInstance else if ws.sum % 2 = 1 then noInstance else mainInstance ws

/-! ### Capacity and demand of a cut -/

/-- The total weight of the items in `V`. -/
private def inWeight (ws : List ℕ) (V : Finset ℕ) : ℕ :=
  ∑ i ∈ Finset.range ws.length, if i ∈ V then ws.getD i 0 else 0

/-- The total weight of the items outside `V`. -/
private def outWeight (ws : List ℕ) (V : Finset ℕ) : ℕ :=
  ∑ i ∈ Finset.range ws.length, if i ∈ V then 0 else ws.getD i 0

private theorem inWeight_add_outWeight (ws : List ℕ) (V : Finset ℕ) :
    inWeight ws V + outWeight ws V = ws.sum := by
  rw [inWeight, outWeight, ← Finset.sum_add_distrib, ← Fin.sum_univ_getElem,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [List.getD_eq_getElem _ _ i.isLt]
  split_ifs <;> simp

private theorem hub_sum (ws : List ℕ) (V : Finset ℕ) (h T : ℕ) :
    ∑ i ∈ Finset.range ws.length, (if (h ∈ V ↔ i ∈ V) then 0 else T * ws.getD i 0) =
      T * (if h ∈ V then outWeight ws V else inWeight ws V) := by
  by_cases hh : h ∈ V
  · simp only [hh, ↓reduceIte, outWeight, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by by_cases hi : i ∈ V <;> simp [hi]
  · simp only [hh, ↓reduceIte, inWeight, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by by_cases hi : i ∈ V <;> simp [hi]

private theorem cross_sum (ws : List ℕ) (V : Finset ℕ) :
    ∑ i ∈ Finset.range ws.length, ∑ j ∈ Finset.range ws.length,
        (if (i ∈ V ↔ j ∈ V) then 0 else ws.getD i 0 * ws.getD j 0) =
      2 * inWeight ws V * outWeight ws V := by
  have inner : ∀ i, ∑ j ∈ Finset.range ws.length,
      (if (i ∈ V ↔ j ∈ V) then 0 else ws.getD i 0 * ws.getD j 0) =
        (if i ∈ V then ws.getD i 0 else 0) * outWeight ws V +
          (if i ∈ V then 0 else ws.getD i 0) * inWeight ws V := by
    intro i
    by_cases hi : i ∈ V
    · simp only [hi, true_iff, ↓reduceIte, zero_mul, add_zero, outWeight, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    · simp only [hi, false_iff, ↓reduceIte, zero_mul, zero_add, inWeight, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
  rw [Finset.sum_congr rfl fun i _ => inner i, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.sum_mul]
  change inWeight ws V * outWeight ws V + outWeight ws V * inWeight ws V = _
  ring

private theorem capacity_mainInstance (ws : List ℕ) (V : Finset ℕ) :
    capacity (mainInstance ws) V =
      ws.sum * (if ws.length ∈ V then outWeight ws V else inWeight ws V) +
        ws.sum * (if ws.length + 1 ∈ V then outWeight ws V else inWeight ws V) := by
  have key : ∀ h,
      (((hubEdges h ws.sum ws).filter fun e => decide (e.1 ∈ V) ≠ decide (e.2.1 ∈ V)).map
        fun e => e.2.2).sum = ws.sum * (if h ∈ V then outWeight ws V else inWeight ws V) := by
    intro h
    rw [← hub_sum, hubEdges, List.filter_map, List.map_map,
      ← List.sum_toFinset _ (List.nodup_range.filter _), List.toFinset_filter,
      List.toFinset_range, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hh : h ∈ V <;> by_cases hi : i ∈ V <;> simp [hh, hi]
  simp only [capacity, mainInstance, List.filter_append, List.map_append, List.sum_append, key]

private theorem demand_mainInstance (ws : List ℕ) (V : Finset ℕ) :
    demand (mainInstance ws) V = 2 * inWeight ws V * outWeight ws V +
      (if (ws.length ∈ V ↔ ws.length + 1 ∈ V) then 0 else ws.sum * (ws.sum / 2)) := by
  have hrange : ∀ g : ℕ → ℕ,
      ((List.range ws.length).map g).sum = ∑ i ∈ Finset.range ws.length, g i :=
    fun g => by rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  simp only [demand, mainInstance, List.filter_append, List.map_append, List.sum_append,
    itemDemands, List.filter_flatMap, List.map_flatMap]
  simp only [List.flatMap_def, List.sum_flatten, List.map_map, Function.comp_def, hrange]
  rw [← cross_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · subst hij
      simp
    · by_cases hi : i ∈ V <;> by_cases hj : j ∈ V <;> simp [hij, hi, hj]
  · by_cases h1 : ws.length ∈ V <;> by_cases h2 : ws.length + 1 ∈ V <;> simp [h1, h2]

/-! ### Well-formedness -/

private theorem mem_hubEdges {h T : ℕ} {ws : List ℕ} {e : ℕ × ℕ × ℕ} :
    e ∈ hubEdges h T ws ↔ e.1 = h ∧ e.2.1 < ws.length ∧ e.2.2 = T * ws.getD e.2.1 0 := by
  obtain ⟨a, b, c⟩ := e
  simp only [hubEdges, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨i, hi, rfl, rfl, rfl⟩
    exact ⟨rfl, hi, rfl⟩
  · rintro ⟨rfl, hb, rfl⟩
    exact ⟨b, hb, rfl, rfl, rfl⟩

private theorem nodup_hubEdges (h T : ℕ) (ws : List ℕ) : (hubEdges h T ws).Nodup :=
  List.Nodup.map (fun i j hij => by simpa using congrArg (fun e => e.2.1) hij) List.nodup_range

private theorem mem_itemDemands {ws : List ℕ} {q : ℕ × ℕ × ℕ} (hq : q ∈ itemDemands ws) :
    q.1 < ws.length ∧ q.2.1 < ws.length ∧ q.1 ≠ q.2.1 := by
  simp only [itemDemands, List.mem_flatMap, List.mem_range] at hq
  obtain ⟨i, hi, j, hj, hq⟩ := hq
  split_ifs at hq with hij
  · simp at hq
  · rw [List.mem_singleton] at hq
    subst hq
    exact ⟨hi, hj, hij⟩

private theorem mem_edges {ws : List ℕ} {e : ℕ × ℕ × ℕ}
    (he : e ∈ hubEdges ws.length ws.sum ws ++ hubEdges (ws.length + 1) ws.sum ws) :
    (e.1 = ws.length ∨ e.1 = ws.length + 1) ∧ e.2.1 < ws.length ∧
      e.2.2 = ws.sum * ws.getD e.2.1 0 := by
  rcases List.mem_append.mp he with he | he <;> rw [mem_hubEdges] at he <;> omega

private theorem wellFormed_mainInstance (ws : List ℕ) : WellFormed (mainInstance ws) := by
  unfold WellFormed mainInstance
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, Nat.one_pos⟩
  · refine List.Nodup.append (nodup_hubEdges _ _ _) (nodup_hubEdges _ _ _) fun e h1 h2 => ?_
    rw [mem_hubEdges] at h1 h2
    omega
  · intro e he
    have := mem_edges he
    omega
  · intro e1 h1 e2 h2 hor
    have k1 := mem_edges h1
    have k2 := mem_edges h2
    rcases hor with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · obtain ⟨a1, b1, c1⟩ := e1
      obtain ⟨a2, b2, c2⟩ := e2
      simp only at ha hb k1 k2
      subst ha hb
      rw [k1.2.2, k2.2.2]
    · omega
  · intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · have := mem_itemDemands hq
      omega
    · rw [List.mem_singleton] at hq
      subst hq
      simp

/-! ### Feasibility -/

private theorem partitionFeasible_iff (ws : List ℕ) :
    Partition.PartitionFeasible ws ↔
      ∃ P : Finset ℕ, (∀ j ∈ P, j < ws.length) ∧ 2 * ∑ j ∈ P, ws.getD j 0 = ws.sum := by
  have key := fun z => List.exists_sublist_map_sum_eq_iff (List.range ws.length)
    List.nodup_range (fun i => ws.getD i 0) z
  simp only [Cslib.Complexity.Karp.EmitClique.map_getD_range ws 0, List.mem_range] at key
  constructor
  · rintro ⟨s, hs, hsum⟩
    obtain ⟨P, hP, hPs⟩ := (key s.sum).mp ⟨s, hs, rfl⟩
    exact ⟨P, hP, by omega⟩
  · rintro ⟨P, hP, hPs⟩
    obtain ⟨s, hs, hsum⟩ := (key _).mpr ⟨P, hP, rfl⟩
    exact ⟨s, hs, by omega⟩

private theorem inWeight_insert (ws : List ℕ) {P : Finset ℕ} (hP : ∀ j ∈ P, j < ws.length) :
    inWeight ws (insert ws.length P) = ∑ j ∈ P, ws.getD j 0 := by
  have h : ∀ i ∈ Finset.range ws.length, (if i ∈ insert ws.length P then ws.getD i 0 else 0) =
      if i ∈ P then ws.getD i 0 else 0 := fun i hi => by
    have : i ≠ ws.length := (Finset.mem_range.mp hi).ne
    simp [Finset.mem_insert, this]
  rw [inWeight, Finset.sum_congr rfl h, Finset.sum_ite_mem, Finset.inter_eq_right.mpr]
  exact fun j hj => Finset.mem_range.mpr (hP j hj)

-- If the items on the two sides of a cut weigh `w₁` and `w₂`, a cut separating the hubs has
-- capacity `T²` and demand `2 w₁ w₂ + T S`, so its ratio is at most `1` exactly when
-- `w₁ = w₂ = S`; a cut with both hubs on one side and positive demand has ratio greater than `1`.
private theorem feasible_mainInstance_iff (ws : List ℕ) (hT : 0 < ws.sum)
    (he : ws.sum % 2 = 0) :
    RatioCutFeasible (mainInstance ws) ↔
      ∃ P : Finset ℕ, (∀ j ∈ P, j < ws.length) ∧ 2 * ∑ j ∈ P, ws.getD j 0 = ws.sum := by
  obtain ⟨S, hS⟩ : ∃ S, ws.sum = 2 * S := ⟨ws.sum / 2, by omega⟩
  have hdiv : ws.sum / 2 = S := by omega
  have hK : (mainInstance ws).2.2.2 = 1 := rfl
  constructor
  · rintro ⟨V, -, hpos, hle⟩
    have hAB := inWeight_add_outWeight ws V
    rw [hK, one_mul, capacity_mainInstance, demand_mainInstance] at hle
    rw [demand_mainInstance] at hpos
    refine ⟨(Finset.range ws.length).filter (· ∈ V), fun j hj => ?_, ?_⟩
    · exact Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    rw [Finset.sum_filter]
    change 2 * inWeight ws V = ws.sum
    generalize inWeight ws V = A at hle hpos hAB ⊢
    generalize outWeight ws V = B at hle hpos hAB ⊢
    rw [hdiv] at hle hpos
    rw [hS] at hle hpos hAB ⊢
    by_cases h1 : ws.length ∈ V <;> by_cases h2 : ws.length + 1 ∈ V <;>
      simp only [h1, h2, ↓reduceIte, iff_self, iff_true, iff_false, not_true_eq_false,
        add_zero] at hle hpos
    · have hBB : B * B = 0 := by nlinarith
      rw [mul_self_eq_zero.mp hBB] at hpos
      simp at hpos
    · have hle' : (2 * S : ℤ) * B + 2 * S * A ≤ 2 * A * B + 2 * S * S := by exact_mod_cast hle
      have hA : (A : ℤ) = 2 * S - B := by omega
      rw [hA] at hle'
      have hsq : ((S : ℤ) - B) ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hsq
      omega
    · have hle' : (2 * S : ℤ) * A + 2 * S * B ≤ 2 * A * B + 2 * S * S := by exact_mod_cast hle
      have hA : (A : ℤ) = 2 * S - B := by omega
      rw [hA] at hle'
      have hsq : ((S : ℤ) - B) ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hsq
      omega
    · have hAA : A * A = 0 := by nlinarith
      rw [mul_self_eq_zero.mp hAA] at hpos
      simp at hpos
  · rintro ⟨P, hP, hPs⟩
    have hin := inWeight_insert ws hP
    have hout : outWeight ws (insert ws.length P) = S := by
      have := inWeight_add_outWeight ws (insert ws.length P)
      omega
    have hn : ws.length ∈ insert ws.length P := Finset.mem_insert_self _ _
    have hn1 : ws.length + 1 ∉ insert ws.length P := by
      rw [Finset.mem_insert]
      rintro (h | h)
      · omega
      · exact absurd (hP _ h) (by omega)
    refine ⟨insert ws.length P, fun v hv => ?_, ?_, ?_⟩
    · change v < ws.length + 2
      rcases Finset.mem_insert.mp hv with rfl | hv
      · omega
      · exact (hP v hv).trans (by omega)
    · have hiff : ¬(ws.length ∈ insert ws.length P ↔ ws.length + 1 ∈ insert ws.length P) := by
        simp only [hn, hn1, iff_false, not_true_eq_false, not_false_eq_true]
      rw [demand_mainInstance]
      simp only [hiff, ↓reduceIte]
      rw [hdiv, hS]
      have : 0 < S := by omega
      positivity
    · have hP2 : ∑ j ∈ P, ws.getD j 0 = S := by omega
      rw [hK, one_mul, capacity_mainInstance, demand_mainInstance, hin, hout, hP2]
      simp only [hn, hn1, iff_false, not_true_eq_false, ↓reduceIte]
      rw [hdiv, hS]

private theorem yesInstance_correct : WellFormed yesInstance ∧ RatioCutFeasible yesInstance :=
  ⟨by unfold WellFormed yesInstance; decide, ⟨{0}, by decide, by decide, by decide⟩⟩

private theorem toRatioCut_correct (ws : List ℕ) :
    Partition.PartitionFeasible ws ↔
      WellFormed (toRatioCut ws) ∧ RatioCutFeasible (toRatioCut ws) := by
  rw [partitionFeasible_iff]
  unfold toRatioCut
  split_ifs with h0 h1
  · exact iff_of_true ⟨∅, by simp, by simp [h0]⟩ yesInstance_correct
  · exact iff_of_false (fun ⟨P, _, hP⟩ => by omega) fun h => Nat.lt_irrefl 0 h.1.2.2.2.2
  · rw [feasible_mainInstance_iff ws (by omega) (by omega)]
    exact ⟨fun h => ⟨wellFormed_mainInstance ws, h⟩, fun h => h.2⟩

/-! ### Polynomial time -/

open Cslib.Complexity.PolynomialEncoding.BinaryNatArith
  (natAdd_raw natMul_raw natDiv_raw natMod_raw)
open Cslib.Complexity.PolynomialEncoding.FrameLoop (polyDecodable_list polyDecodable_nat)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)
open Cslib.Complexity.PolynomialEncoding.BinaryNatGcd (raw_getD)

private theorem polyRaw_sum : PolyRaw (fun l : List ℕ => l.sum) := by
  have hf : PolyRaw (fun p : ℕ × ℕ => p.1 + p.2) := natAdd_raw
  have hfold : ∀ (c : ℕ) (l : List ℕ),
      l.foldl (fun c a => (c, a).1 + (c, a).2) c = (c :: l).sum :=
    fun c l => by rw [List.sum_eq_foldl, List.foldl_cons, Nat.zero_add]
  have h := PolyRaw.foldl hf Polynomial.X fun c l => by
    rw [hfold, Polynomial.eval_X, PolyRaw.encode_pair, ← PolyRaw.encode_cons, PolyRaw.encode_nat]
    exact Partition.sum_encoding_length_le (c :: l)
  exact (PolyRaw.comp (PolyRaw.pair (PolyRaw.const 0) PolyRaw.id) h).congr fun l => by
    rw [hfold, List.sum_cons, Nat.zero_add]

private theorem polyRaw_hubEdges {h : List ℕ → ℕ} (hh : PolyRaw h) :
    PolyRaw (fun ws : List ℕ => hubEdges (h ws) ws.sum ws) := by
  have hmul : PolyRaw (fun p : ℕ × ℕ => p.1 * p.2) := natMul_raw
  exact PolyRaw.listMap (h := fun ws : List ℕ => List.range ws.length)
    (f := fun ws i => (h ws, i, ws.sum * ws.getD i 0)) PolyRaw.rangeLength
    (PolyRaw.pair (PolyRaw.comp PolyRaw.fst hh) (PolyRaw.pair PolyRaw.snd
      (PolyRaw.comp (PolyRaw.pair (PolyRaw.comp PolyRaw.fst polyRaw_sum) (raw_getD 0)) hmul)))

private theorem polyRaw_itemDemands : PolyRaw itemDemands := by
  have hmul : PolyRaw (fun p : ℕ × ℕ => p.1 * p.2) := natMul_raw
  have hpair : PolyRaw (fun q : (List ℕ × ℕ) × ℕ =>
      if decide (q.1.2 = q.2) then ([] : List (ℕ × ℕ × ℕ))
      else [(q.1.2, q.2, q.1.1.getD q.1.2 0 * q.1.1.getD q.2 0)]) :=
    PolyRaw.ite (PolyRaw.comp (PolyRaw.pair (PolyRaw.comp PolyRaw.fst PolyRaw.snd) PolyRaw.snd)
      PolyRaw.natEq) PolyRaw.nil
      (PolyRaw.singleton (PolyRaw.pair (PolyRaw.comp PolyRaw.fst PolyRaw.snd)
        (PolyRaw.pair PolyRaw.snd (PolyRaw.comp (PolyRaw.pair
          (PolyRaw.comp (PolyRaw.pair (PolyRaw.comp PolyRaw.fst PolyRaw.fst)
            (PolyRaw.comp PolyRaw.fst PolyRaw.snd)) (raw_getD 0))
          (PolyRaw.comp (PolyRaw.pair (PolyRaw.comp PolyRaw.fst PolyRaw.fst) PolyRaw.snd)
            (raw_getD 0))) hmul))))
  have hrow : PolyRaw (fun p : List ℕ × ℕ => (List.range p.1.length).flatMap fun j =>
      if p.2 = j then [] else [(p.2, j, p.1.getD p.2 0 * p.1.getD j 0)]) :=
    (PolyRaw.listFlatMap (h := fun p : List ℕ × ℕ => List.range p.1.length)
      (f := fun p j => if decide (p.2 = j) then ([] : List (ℕ × ℕ × ℕ))
        else [(p.2, j, p.1.getD p.2 0 * p.1.getD j 0)])
      (PolyRaw.comp (f := fun p : List ℕ × ℕ => p.1) (g := fun l : List ℕ => List.range l.length)
        PolyRaw.fst PolyRaw.rangeLength) hpair).congr fun p => by simp
  exact PolyRaw.listFlatMap (h := fun ws : List ℕ => List.range ws.length)
    (f := fun ws i => (List.range ws.length).flatMap fun j =>
      if i = j then [] else [(i, j, ws.getD i 0 * ws.getD j 0)])
    PolyRaw.rangeLength hrow

private theorem polyRaw_mainInstance : PolyRaw mainInstance := by
  have hmul : PolyRaw (fun p : ℕ × ℕ => p.1 * p.2) := natMul_raw
  have hn : PolyRaw (fun ws : List ℕ => ws.length) := PolyRaw.length
  have hn1 : PolyRaw (fun ws : List ℕ => ws.length + 1) := PolyRaw.comp hn PolyRaw.succ
  have hn2 : PolyRaw (fun ws : List ℕ => ws.length + 2) := PolyRaw.comp hn1 PolyRaw.succ
  have hhalf : PolyRaw (fun ws : List ℕ => ws.sum / 2) :=
    PolyRaw.comp (PolyRaw.pair polyRaw_sum (PolyRaw.const 2)) natDiv_raw
  have hhub : PolyRaw (fun ws : List ℕ => (ws.length, ws.length + 1, ws.sum * (ws.sum / 2))) :=
    PolyRaw.pair hn (PolyRaw.pair hn1 (PolyRaw.comp (PolyRaw.pair polyRaw_sum hhalf) hmul))
  exact PolyRaw.pair hn2 (PolyRaw.pair (PolyRaw.append (polyRaw_hubEdges hn) (polyRaw_hubEdges hn1))
    (PolyRaw.pair (PolyRaw.append polyRaw_itemDemands (PolyRaw.singleton hhub))
      (PolyRaw.const 1)))

private theorem polyRaw_toRatioCut : PolyRaw toRatioCut := by
  have h0 : PolyRaw (fun ws : List ℕ => decide (ws.sum = 0)) :=
    PolyRaw.comp (PolyRaw.pair polyRaw_sum (PolyRaw.const 0)) PolyRaw.natEq
  have hodd : PolyRaw (fun ws : List ℕ => decide (ws.sum % 2 = 1)) :=
    PolyRaw.comp (PolyRaw.pair (PolyRaw.comp (PolyRaw.pair polyRaw_sum (PolyRaw.const 2))
      natMod_raw) (PolyRaw.const 1)) PolyRaw.natEq
  exact (PolyRaw.ite h0 (PolyRaw.const yesInstance)
    (PolyRaw.ite hodd (PolyRaw.const noInstance) polyRaw_mainInstance)).congr fun ws => by
      simp [toRatioCut]

private theorem isPolyTime_reduce : IsPolyTime fun x : List Bool =>
    bitEncode ((bitDecode (α := List ℕ) x).elim noInstance toRatioCut) :=
  (PolyRaw.decodeElim (polyCanonical_list polyCanonical_nat) (polyDecodable_list polyDecodable_nat)
    polyRaw_toRatioCut noInstance).comp polyEncode

/-! ### The reduction -/

/-- **SAT reduces to RATIO-CUT.** The reduction is polynomial-time and preserves the decision on
every bit string.

For the underlying NP-hardness result: Crescenzi and Kann, MINIMUM RATIO-CUT; Matula and Shahrokhi
(1990); Gupta, Talwar and Witmer (2013). -/
public theorem satDec_polyManyOneRed_ratioCut :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec ratioCutDec := by
  refine PolyManyOneRed.trans (Partition.partition_npComplete.2 _ SatVerifier.Machine.satDec_mem_NP)
    ⟨_, isPolyTime_reduce, fun x => ?_⟩
  simp only [Partition.partitionDec, ratioCutDec, bitDecode_bitEncode]
  cases bitDecode (α := List ℕ) x with
  | none => simp [noInstance, WellFormed]
  | some ws => exact decide_eq_decide.mpr (toRatioCut_correct ws)

end MetaMathlibExt.Complexity.NPComplete.RatioCut
