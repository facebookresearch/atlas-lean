/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipleDepotVehicleSchedulingDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolynomialEncoding.Tabulate
import Mathlib.Data.List.Flatten

/-!
# SAT reduces to MULTIPLE-DEPOT VEHICLE SCHEDULING

This module proves `satDec_polyManyOneRed_multipleDepotVehicleScheduling`, establishing a
polynomial-time many-one reduction from `Cslib.CookLevin.satDec` to
`multipleDepotVehicleSchedulingDec`. The reduction and proof are derived here.

## References

- [E. F. Olariu and C. Frăsinaru, *Multiple-Depot Vehicle Scheduling Problem Heuristics*
  (§1, p. 2)][olariu2020mdvspv1]: defines the multiple-depot vehicle scheduling model and records
  NP-hardness for at least two depots, citing Bertossi, Carraresi and Gallo.
- [A. A. Bertossi, P. Carraresi and G. Gallo, *On some matching problems arising in vehicle
  scheduling models*][bertossi1987matching] (not read; unverified): cited for NP-hardness of the
  multiple-depot vehicle scheduling problem with at least two depots.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipleDepotVehicleScheduling

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons bitEncode_eq_flatMap)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

/-! ### Construction of the MDVSP instance from a 3-COLOR graph -/

-- Given a loop-free graph on n vertices with m edges e_0, ..., e_{m-1}, construct an instance
-- with N = n + (m + 1) * 3n + 3m trips, n + 2 depots, all travel times zero and cost bound 0:
--   * Selector trips sel(i) = i at time (0, 1) for i < n.
--   * Wire trips wire(i, c, j) at time (2j + 2, 2j + 3) for i < n, c in {0, 1, 2}, j <= m,
--     representing vertex i having color c at edge layer j.
--   * Conflict trips conf(j, c) at time (2m + 4, 2m + 5) for j < m, c in {0, 1, 2}.
private def numV (n m : ℕ) : ℕ := n + (m + 1) * (3 * n) + 3 * m

private def edgeBase (n m : ℕ) : ℕ := n + (m + 1) * (3 * n)

private def wire (n i c j : ℕ) : ℕ := n + j * (3 * n) + 3 * i + c

private def conf (n m j c : ℕ) : ℕ := edgeBase n m + 3 * j + c

private def row2 (N p₁ p₂ : ℕ) : List ℕ :=
  (List.range N).map fun b => if b = p₁ ∨ b = p₂ then 0 else 1

private def row3 (N p : ℕ) : List ℕ :=
  (List.range N).map fun b => if p ≤ b ∧ b < p + 3 then 0 else 1

private def tripsOf (n m : ℕ) : List (ℕ × ℕ) :=
  List.replicate n (0, 1) ++
    ((List.range (m + 1)).flatMap fun j => List.replicate (3 * n) (2 * j + 2, 2 * j + 3)) ++
    List.replicate (3 * m) (2 * m + 4, 2 * m + 5)

private def thetaOf (n m : ℕ) : List (List ℕ) :=
  List.replicate (numV n m) (List.replicate (numV n m) 0)

private def wireRow (n : ℕ) (es : List (ℕ × ℕ)) (j i c : ℕ) : List ℕ :=
  let e := es.getD j (0, 0)
  let b₁ := wire n i c (j + 1)
  let b₂ := if i = e.1 ∨ i = e.2 then conf n es.length j c else b₁
  row2 (numV n es.length) b₁ b₂

-- Zero-cost consecutive pairs are (sel(i), wire(i, c, 0)),
-- (wire(i, c, j), wire(i, c, j + 1)) for j < m, and
-- (wire(i, c, j), conf(j, c)) whenever i is an endpoint of e_j.
private def costOf (n : ℕ) (es : List (ℕ × ℕ)) : List (List ℕ) :=
  let m := es.length
  let N := numV n m
  ((List.range n).map fun i => row3 N (n + 3 * i)) ++
    ((List.range m).flatMap fun j =>
      (List.range n).flatMap fun i =>
        [wireRow n es j i 0, wireRow n es j i 1, wireRow n es j i 2]) ++
    List.replicate (3 * n + 3 * m) (List.replicate N 1)

-- Depot 0 (capacity N) may start at any wire trip and end at any wire or conflict trip.
-- Depot 1 (capacity 0, all pull-out and pull-in costs 1) ensures at least two depots even
-- when n = 0. Each depot 2 + i (i < n, capacity 1) may start only at sel(i) and end only at
-- wire(i, c, m) for c in {0, 1, 2}.
private def depotsOf (n m : ℕ) : List (ℕ × List ℕ × List ℕ) :=
  let N := numV n m
  let o₀ := List.replicate n 1 ++ List.replicate ((m + 1) * (3 * n)) 0 ++ List.replicate (3 * m) 1
  let e₀ := List.replicate n 1 ++ List.replicate ((m + 1) * (3 * n) + 3 * m) 0
  let ones := List.replicate N 1
  (N, o₀, e₀) :: (0, ones, ones) ::
    (List.range n).map fun i =>
      (1, row2 N i i, row3 N (n + m * (3 * n) + 3 * i))

private def target (n : ℕ) (es : List (ℕ × ℕ)) : MultipleDepotVehicleSchedulingInstance :=
  (tripsOf n es.length, thetaOf n es.length, costOf n es, depotsOf n es.length, 0)

/-! ### Bounds, lengths and matrix lookup lemmas -/

private theorem wire_lt_edgeBase {n m i c j : ℕ} (hi : i < n) (hc : c < 3) (hj : j ≤ m) :
    wire n i c j < edgeBase n m := by
  unfold wire edgeBase
  have h1 : j * (3 * n) + 3 * i + c < (j + 1) * (3 * n) := by
    rw [Nat.add_mul, one_mul]
    omega
  have h2 : (j + 1) * (3 * n) ≤ (m + 1) * (3 * n) := Nat.mul_le_mul_right _ (by omega)
  omega

private theorem wire_lt_numV {n m i c j : ℕ} (hi : i < n) (hc : c < 3) (hj : j ≤ m) :
    wire n i c j < numV n m := by
  have := wire_lt_edgeBase hi hc hj
  unfold numV edgeBase at *
  omega

private theorem wire_lt_last {n m i c j : ℕ} (hi : i < n) (hc : c < 3) (hj : j < m) :
    wire n i c j < n + m * (3 * n) := by
  unfold wire
  have h1 : j * (3 * n) + 3 * i + c < (j + 1) * (3 * n) := by
    rw [Nat.add_mul, one_mul]
    omega
  have h2 : (j + 1) * (3 * n) ≤ m * (3 * n) := Nat.mul_le_mul_right _ hj
  omega

private theorem conf_lt_numV {n m j c : ℕ} (hj : j < m) (hc : c < 3) :
    conf n m j c < numV n m := by
  unfold conf numV edgeBase
  omega

private theorem wire_inj {n i₁ c₁ j₁ i₂ c₂ j₂ : ℕ}
    (hi₁ : i₁ < n) (hc₁ : c₁ < 3) (hi₂ : i₂ < n) (hc₂ : c₂ < 3)
    (h : wire n i₁ c₁ j₁ = wire n i₂ c₂ j₂) : i₁ = i₂ ∧ c₁ = c₂ ∧ j₁ = j₂ := by
  unfold wire at h
  have hj : j₁ = j₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (j₁ + 1) * (3 * n) ≤ j₂ * (3 * n) := Nat.mul_le_mul_right _ hlt
      rw [Nat.add_mul, one_mul] at h1
      omega
    · have h1 : (j₂ + 1) * (3 * n) ≤ j₁ * (3 * n) := Nat.mul_le_mul_right _ hgt
      rw [Nat.add_mul, one_mul] at h1
      omega
  subst hj
  omega

private theorem length_flatMap_range {α : Type} (s : ℕ) (g : ℕ → List α)
    (k : ℕ) (hg : ∀ j < k, (g j).length = s) : ((List.range k).flatMap g).length = k * s := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
      ih (fun j hj => hg j (Nat.lt_succ_of_lt hj)), hg k (Nat.lt_succ_self k), Nat.add_mul, one_mul]

private theorem flatMap_range_getD {α : Type} (d : α) (s : ℕ) (g : ℕ → List α)
    (hg : ∀ j, (g j).length = s) (k j r : ℕ) (hj : j < k) (hr : r < s) :
    ((List.range k).flatMap g).getD (j * s + r) d = (g j).getD r d := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hlen := length_flatMap_range s g k (fun j _ => hg j)
    by_cases hjk : j < k
    · have hlt : j * s + r < ((List.range k).flatMap g).length := by
        rw [hlen]
        have := Nat.mul_le_mul_right s hjk
        rw [Nat.succ_mul] at this
        omega
      rw [List.getD_append _ _ _ _ hlt]
      exact ih hjk
    · have hjeq : j = k := by omega
      subst hjeq
      have hge : ((List.range j).flatMap g).length ≤ j * s + r := by rw [hlen]; omega
      rw [List.getD_append_right _ _ _ _ hge, hlen, Nat.add_sub_cancel_left]

private theorem length_tripsOf (n m : ℕ) : (tripsOf n m).length = numV n m := by
  unfold tripsOf numV
  rw [List.length_append, List.length_append, List.length_replicate, List.length_replicate,
    length_flatMap_range (3 * n) _ (m + 1) (fun _ _ => List.length_replicate)]

private theorem length_costOf (n : ℕ) (es : List (ℕ × ℕ)) :
    (costOf n es).length = numV n es.length := by
  unfold costOf numV
  rw [List.length_append, List.length_append, List.length_map, List.length_range,
    List.length_replicate]
  rw [length_flatMap_range (3 * n) _ es.length (fun _ _ => by
    rw [length_flatMap_range 3 _ n (fun _ _ => rfl), Nat.mul_comm])]
  rw [Nat.add_mul, one_mul]
  omega

private theorem wellFormed_target (n : ℕ) (es : List (ℕ × ℕ)) : WellFormed (target n es) := by
  let m := es.length
  let N := numV n m
  have hN : numTrips (target n es) = N := length_tripsOf n m
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [target, depots, depotsOf]
  · intro p hp
    simp only [target, tripsOf, List.mem_append, List.mem_replicate, List.mem_flatMap,
      List.mem_range] at hp
    rcases hp with (⟨-, rfl⟩ | ⟨j, -, -, rfl⟩) | ⟨-, rfl⟩ <;> omega
  · rw [hN]
    simp [target, thetaOf, N, m]
  · intro r hr
    simp only [target, thetaOf, List.mem_replicate] at hr
    rw [hr.2, List.length_replicate, hN]
  · rw [hN]
    exact length_costOf n es
  · intro r hr
    rw [hN]
    simp only [target, costOf, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap,
      List.mem_cons, List.not_mem_nil, or_false, List.mem_replicate] at hr
    rcases hr with (⟨i, -, rfl⟩ | ⟨j, -, i, -, hr⟩) | ⟨-, rfl⟩
    · simp [row3, N, m]
    · rcases hr with rfl | rfl | rfl <;> simp [wireRow, row2, N, m]
    · simp [N, m]
  · intro d hd
    rw [hN]
    simp only [target, depots, depotsOf, List.mem_cons, List.mem_map, List.mem_range] at hd
    rcases hd with rfl | rfl | ⟨i, -, rfl⟩
    · simp [N, numV, m, Nat.add_assoc]
    · simp [N, m]
    · simp [row2, row3, N, m]

private theorem row2_getD {N p₁ p₂ b : ℕ} (hb : b < N) :
    (row2 N p₁ p₂).getD b 0 = if b = p₁ ∨ b = p₂ then 0 else 1 := by
  rw [row2, List.getD_eq_getElem _ _ (by simp [hb]), List.getElem_map, List.getElem_range]

private theorem row3_getD {N p b : ℕ} (hb : b < N) :
    (row3 N p).getD b 0 = if p ≤ b ∧ b < p + 3 then 0 else 1 := by
  rw [row3, List.getD_eq_getElem _ _ (by simp [hb]), List.getElem_map, List.getElem_range]

private theorem tripsOf_sel {n m i : ℕ} (hi : i < n) :
    (tripsOf n m).getD i (0, 0) = (0, 1) := by
  unfold tripsOf
  rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_append _ _ _ _ (by simp [hi]),
    List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_replicate]

private theorem tripsOf_wire {n m i c j : ℕ} (hi : i < n) (hc : c < 3) (hj : j ≤ m) :
    (tripsOf n m).getD (wire n i c j) (0, 0) = (2 * j + 2, 2 * j + 3) := by
  unfold tripsOf
  have hmid : ((List.range (m + 1)).flatMap fun j =>
      List.replicate (3 * n) (2 * j + 2, 2 * j + 3)).length = (m + 1) * (3 * n) :=
    length_flatMap_range (3 * n) _ (m + 1) (fun _ _ => List.length_replicate)
  have hlt1 : wire n i c j < (List.replicate n (0, 1) ++
      ((List.range (m + 1)).flatMap fun j =>
        List.replicate (3 * n) (2 * j + 2, 2 * j + 3))).length := by
    rw [List.length_append, List.length_replicate, hmid]
    exact wire_lt_edgeBase hi hc hj
  rw [List.getD_append _ _ _ _ hlt1,
    List.getD_append_right _ _ _ _ (by simp [wire]; omega)]
  simp only [List.length_replicate, wire, show n + j * (3 * n) + 3 * i + c - n =
    j * (3 * n) + (3 * i + c) by omega]
  rw [flatMap_range_getD (0, 0) (3 * n) _ (fun _ => List.length_replicate) (m + 1) j (3 * i + c)
    (by omega) (by omega), List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]

private theorem tripsOf_conf {n m j c : ℕ} (hj : j < m) (hc : c < 3) :
    (tripsOf n m).getD (conf n m j c) (0, 0) = (2 * m + 4, 2 * m + 5) := by
  unfold tripsOf
  have hmid : ((List.range (m + 1)).flatMap fun j =>
      List.replicate (3 * n) (2 * j + 2, 2 * j + 3)).length = (m + 1) * (3 * n) :=
    length_flatMap_range (3 * n) _ (m + 1) (fun _ _ => List.length_replicate)
  have hge : (List.replicate n (0, 1) ++
      ((List.range (m + 1)).flatMap fun j =>
        List.replicate (3 * n) (2 * j + 2, 2 * j + 3))).length ≤ conf n m j c := by
    rw [List.length_append, List.length_replicate, hmid]
    unfold conf edgeBase
    omega
  rw [List.getD_append_right _ _ _ _ hge, List.length_append, List.length_replicate, hmid,
    List.getD_eq_getElem _ _ (by simp [conf, edgeBase]; omega), List.getElem_replicate]

private theorem thetaOf_getD {n m a b : ℕ} (ha : a < numV n m) (hb : b < numV n m) :
    ((thetaOf n m).getD a []).getD b 0 = 0 := by
  have h1 : (thetaOf n m).getD a [] = List.replicate (numV n m) 0 := by
    rw [thetaOf, List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact ha),
      List.getElem_replicate]
  rw [h1, List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact hb),
    List.getElem_replicate]

private theorem costOf_sel {n : ℕ} {es : List (ℕ × ℕ)} {i : ℕ} (hi : i < n) :
    (costOf n es).getD i [] = row3 (numV n es.length) (n + 3 * i) := by
  unfold costOf
  rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_append _ _ _ _ (by simp [hi]),
    List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_range]

private theorem costOf_wire {n : ℕ} {es : List (ℕ × ℕ)} {j i c : ℕ}
    (hj : j < es.length) (hi : i < n) (hc : c < 3) :
    (costOf n es).getD (wire n i c j) [] = wireRow n es j i c := by
  unfold costOf
  have hmid : ((List.range es.length).flatMap fun j => (List.range n).flatMap fun i =>
      [wireRow n es j i 0, wireRow n es j i 1, wireRow n es j i 2]).length =
      es.length * (3 * n) := length_flatMap_range (3 * n) _ es.length
    (fun _ _ => by rw [length_flatMap_range 3 _ n (fun _ _ => rfl), Nat.mul_comm])
  have hlt : wire n i c j < ((List.range n).map (fun i => row3 (numV n es.length) (n + 3 * i)) ++
      ((List.range es.length).flatMap fun j => (List.range n).flatMap fun i =>
        [wireRow n es j i 0, wireRow n es j i 1, wireRow n es j i 2])).length := by
    rw [List.length_append, List.length_map, List.length_range, hmid]
    exact wire_lt_last hi hc hj
  rw [List.getD_append _ _ _ _ hlt,
    List.getD_append_right _ _ _ _ (by simp [wire]; omega)]
  simp only [List.length_map, List.length_range, wire,
    show n + j * (3 * n) + 3 * i + c - n = j * (3 * n) + (i * 3 + c) by omega]
  rw [flatMap_range_getD [] (3 * n) _
    (fun _ => by rw [length_flatMap_range 3 _ n (fun _ _ => rfl), Nat.mul_comm])
    es.length j (i * 3 + c) hj (by omega)]
  rw [flatMap_range_getD [] 3 _ (fun _ => rfl) n i c hi hc]
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 by omega) with rfl | rfl | rfl <;> rfl

private theorem costOf_tail {n : ℕ} {es : List (ℕ × ℕ)} {a : ℕ}
    (ha₁ : n + es.length * (3 * n) ≤ a) (ha₂ : a < numV n es.length) :
    (costOf n es).getD a [] = List.replicate (numV n es.length) 1 := by
  unfold costOf
  have hmid : ((List.range es.length).flatMap fun j => (List.range n).flatMap fun i =>
      [wireRow n es j i 0, wireRow n es j i 1, wireRow n es j i 2]).length =
      es.length * (3 * n) := length_flatMap_range (3 * n) _ es.length
    (fun _ _ => by rw [length_flatMap_range 3 _ n (fun _ _ => rfl), Nat.mul_comm])
  have hge : ((List.range n).map (fun i => row3 (numV n es.length) (n + 3 * i)) ++
      ((List.range es.length).flatMap fun j => (List.range n).flatMap fun i =>
        [wireRow n es j i 0, wireRow n es j i 1, wireRow n es j i 2])).length ≤ a := by
    rw [List.length_append, List.length_map, List.length_range, hmid]
    exact ha₁
  rw [List.getD_append_right _ _ _ _ hge, List.length_append, List.length_map, List.length_range,
    hmid, List.getD_eq_getElem _ _ (by
      rw [List.length_replicate]
      unfold numV at ha₂
      rw [Nat.add_mul, one_mul] at ha₂
      omega), List.getElem_replicate]

private theorem cost_eq_zero_iff {n : ℕ} {es : List (ℕ × ℕ)} {a b : ℕ}
    (ha : a < numV n es.length) (hb : b < numV n es.length) :
    ((costOf n es).getD a []).getD b 0 = 0 ↔
      (a < n ∧ ∃ c < 3, b = wire n a c 0) ∨
      (∃ j < es.length, ∃ i < n, ∃ c < 3, a = wire n i c j ∧
        (b = wire n i c (j + 1) ∨
          ((i = (es.getD j (0, 0)).1 ∨ i = (es.getD j (0, 0)).2) ∧ b = conf n es.length j c))) := by
  by_cases ha1 : a < n
  · rw [costOf_sel ha1, row3_getD hb]
    constructor
    · intro h
      split at h
      · rename_i hr
        left
        exact ⟨ha1, b - (n + 3 * a), by omega, by unfold wire; omega⟩
      · omega
    · rintro (⟨-, c, hc, rfl⟩ | ⟨j, -, i, -, c, -, hw, -⟩)
      · unfold wire
        split
        · rfl
        · omega
      · unfold wire at hw
        omega
  · by_cases ha2 : a < n + es.length * (3 * n)
    · have hn : 0 < n := by
        by_contra h0
        have : n = 0 := by omega
        subst this
        omega
      let t := a - n
      let j := t / (3 * n)
      let rem := t % (3 * n)
      let i := rem / 3
      let c := rem % 3
      have hj : j < es.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
      have hrem : rem < 3 * n := Nat.mod_lt t (by omega)
      have hi : i < n := Nat.div_lt_of_lt_mul (by omega)
      have hc : c < 3 := Nat.mod_lt rem (by omega)
      have haeq : a = wire n i c j := by
        unfold wire
        have h1 : 3 * n * j + rem = t := Nat.div_add_mod t (3 * n)
        have h2 : 3 * i + c = rem := Nat.div_add_mod rem 3
        rw [Nat.mul_comm] at h1
        omega
      rw [haeq, costOf_wire hj hi hc, wireRow, row2_getD hb]
      by_cases hmem : i = (es.getD j (0, 0)).1 ∨ i = (es.getD j (0, 0)).2
      · simp only [hmem, ite_true]
        constructor
        · intro h
          split at h
          · rename_i hdisj
            right
            refine ⟨j, hj, i, hi, c, hc, rfl, ?_⟩
            rcases hdisj with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr ⟨hmem, rfl⟩
          · omega
        · rintro (⟨hlt, -⟩ | ⟨j', hj', i', hi', c', hc', hw, hrest⟩)
          · unfold wire at hlt; omega
          · obtain ⟨rfl, rfl, rfl⟩ := wire_inj hi hc hi' hc' hw
            rcases hrest with rfl | ⟨-, rfl⟩ <;> simp
      · simp only [hmem, ite_false]
        constructor
        · intro h
          split at h
          · rename_i hdisj
            right
            refine ⟨j, hj, i, hi, c, hc, rfl, Or.inl ?_⟩
            rcases hdisj with rfl | rfl <;> rfl
          · omega
        · rintro (⟨hlt, -⟩ | ⟨j', hj', i', hi', c', hc', hw, hrest⟩)
          · unfold wire at hlt; omega
          · obtain ⟨rfl, rfl, rfl⟩ := wire_inj hi hc hi' hc' hw
            rcases hrest with rfl | ⟨hmem', -⟩
            · simp
            · exact (hmem hmem').elim
    · rw [costOf_tail (le_of_not_gt ha2) ha, List.getD_eq_getElem _ _ (by simp [hb]),
        List.getElem_replicate]
      constructor
      · intro h; omega
      · rintro (⟨hlt, -⟩ | ⟨j, hj, i, hi, c, hc, rfl, -⟩)
        · omega
        · exact (ha2 (wire_lt_last hi hc hj)).elim

private theorem pullOut_zero_iff {n m d b : ℕ}
    (hd : d < (depotsOf n m).length) (hb : b < numV n m) :
    (((depotsOf n m).getD d (0, [], [])).2.1).getD b 0 = 0 ↔
      (d = 0 ∧ n ≤ b ∧ b < edgeBase n m) ∨ (2 ≤ d ∧ b = d - 2) := by
  have hlen : (depotsOf n m).length = n + 2 := by simp [depotsOf]
  cases d with
  | zero =>
    simp only [depotsOf, List.getD_cons_zero]
    by_cases h1 : b < n
    · rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_append _ _ _ _ (by simp [h1]),
        List.getD_eq_getElem _ _ (by simp [h1]), List.getElem_replicate]
      omega
    · by_cases h2 : b < edgeBase n m
      · rw [List.getD_append _ _ _ _
            (by rw [List.length_append, List.length_replicate, List.length_replicate]; exact h2),
          List.getD_append_right _ _ _ _ (by simp; omega),
          List.getD_eq_getElem _ _ (by simp [edgeBase] at h2 ⊢; omega), List.getElem_replicate]
        simp [show n ≤ b by omega, h2]
      · rw [List.getD_append_right _ _ _ _ (by simp [edgeBase] at h2 ⊢; omega),
          List.getD_eq_getElem _ _ (by simp [edgeBase, numV] at h2 hb ⊢; omega),
          List.getElem_replicate]
        omega
  | succ d =>
    cases d with
    | zero =>
      simp only [depotsOf, List.getD_cons_succ, List.getD_cons_zero]
      rw [List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact hb),
        List.getElem_replicate]
      omega
    | succ i =>
      have hi : i < n := by omega
      have hrow : ((List.range n).map fun k =>
          (1, row2 (numV n m) k k, row3 (numV n m) (n + m * (3 * n) + 3 * k))).getD i (0, [], []) =
          (1, row2 (numV n m) i i, row3 (numV n m) (n + m * (3 * n) + 3 * i)) := by
        rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_range]
      simp only [depotsOf, List.getD_cons_succ, hrow]
      rw [row2_getD hb]
      split <;> omega

private theorem pullIn_zero_iff {n m d b : ℕ}
    (hd : d < (depotsOf n m).length) (hb : b < numV n m) :
    (((depotsOf n m).getD d (0, [], [])).2.2).getD b 0 = 0 ↔
      (d = 0 ∧ n ≤ b) ∨ (2 ≤ d ∧ ∃ c < 3, b = wire n (d - 2) c m) := by
  have hlen : (depotsOf n m).length = n + 2 := by simp [depotsOf]
  cases d with
  | zero =>
    simp only [depotsOf, List.getD_cons_zero]
    by_cases h1 : b < n
    · rw [List.getD_append _ _ _ _ (by simp [h1]), List.getD_eq_getElem _ _ (by simp [h1]),
        List.getElem_replicate]
      omega
    · rw [List.getD_append_right _ _ _ _ (by simp; omega),
        List.getD_eq_getElem _ _ (by simp [numV] at hb ⊢; omega), List.getElem_replicate]
      simp [show n ≤ b by omega]
  | succ d =>
    cases d with
    | zero =>
      simp only [depotsOf, List.getD_cons_succ, List.getD_cons_zero]
      rw [List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact hb),
        List.getElem_replicate]
      omega
    | succ i =>
      have hi : i < n := by omega
      have hrow : ((List.range n).map fun k =>
          (1, row2 (numV n m) k k, row3 (numV n m) (n + m * (3 * n) + 3 * k))).getD i (0, [], []) =
          (1, row2 (numV n m) i i, row3 (numV n m) (n + m * (3 * n) + 3 * i)) := by
        rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_range]
      simp only [depotsOf, List.getD_cons_succ, hrow]
      rw [row3_getD hb]
      split
      · rename_i hr
        simp only [true_iff]
        right
        refine ⟨by omega, b - (n + m * (3 * n) + 3 * i), by omega, by unfold wire; omega⟩
      · rename_i hr
        simp only [one_ne_zero, false_iff, not_or, not_and, not_exists]
        refine ⟨by omega, fun _ c hc h => hr ?_⟩
        unfold wire at h
        omega

/-! ### Forward direction: 3-coloring to MDVSP schedule -/

private def pickVertex (col : ℕ → Fin 3) (es : List (ℕ × ℕ)) (j c : ℕ) : ℕ :=
  let e := es.getD j (0, 0)
  if (col e.1).val ≠ c then e.1 else e.2

private theorem pickVertex_spec {n : ℕ} {es : List (ℕ × ℕ)} {col : ℕ → Fin 3}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) (hc : ColProper col es)
    {j : ℕ} (hj : j < es.length) (c : ℕ) :
    let e := es.getD j (0, 0)
    let w := pickVertex col es j c
    (w = e.1 ∨ w = e.2) ∧ w < n ∧ (col w).val ≠ c := by
  have hmem : es.getD j (0, 0) ∈ es := by
    rw [List.getD_eq_getElem _ _ hj]
    exact List.getElem_mem hj
  obtain ⟨h1, h2, -⟩ := hb _ hmem
  have hne := hc _ hmem
  dsimp only [pickVertex]
  split
  · rename_i h
    exact ⟨Or.inl rfl, h1, h⟩
  · rename_i h
    refine ⟨Or.inr rfl, h2, fun heq => hne (Fin.ext ?_)⟩
    omega

private def blueDuties (n m : ℕ) (col : ℕ → Fin 3) : List (ℕ × List ℕ) :=
  (List.range n).map fun i =>
    (2 + i, i :: (List.range (m + 1)).map fun j => wire n i (col i).val j)

private def redWireDuties (n : ℕ) (es : List (ℕ × ℕ)) (col : ℕ → Fin 3) : List (ℕ × List ℕ) :=
  (List.range es.length).flatMap fun j =>
    (List.range n).flatMap fun i =>
      (List.range 3).flatMap fun c =>
        if c = (col i).val then []
        else if i = pickVertex col es j c then [(0, [wire n i c j, conf n es.length j c])]
        else [(0, [wire n i c j])]

private def redLastDuties (n m : ℕ) (col : ℕ → Fin 3) : List (ℕ × List ℕ) :=
  (List.range n).flatMap fun i =>
    (List.range 3).flatMap fun c =>
      if c = (col i).val then [] else [(0, [wire n i c m])]

-- A proper 3-coloring determines each depot-(2 + i) duty along color col(i), while depot-0
-- duties cover each conf(j, c) from an endpoint of e_j whose color differs from c and cover
-- all remaining unused wire trips individually.
private theorem feasible_of_colProper {n : ℕ} {es : List (ℕ × ℕ)} {col : ℕ → Fin 3}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) (hc : ColProper col es) :
    MultipleDepotVehicleSchedulingFeasible (target n es) := by
  let m := es.length
  let N := numV n m
  let duties := blueDuties n m col ++ redWireDuties n es col ++ redLastDuties n m col
  have hmem_duties : ∀ D ∈ duties,
      (D.1 < (depots (target n es)).length ∧ D.2 ≠ [] ∧ D.2.IsChain (FeasiblePair (target n es))) ∧
      scheduleCost (target n es) D.1 D.2 = 0 := by
    intro D hD
    simp only [duties, List.mem_append] at hD
    rcases hD with (hD | hD) | hD
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hD
      rw [List.mem_range] at hi
      let xs := i :: (List.range (m + 1)).map fun j => wire n i (col i).val j
      have hd : 2 + i < (depotsOf n m).length := by simp [depotsOf]; omega
      have hzip : ∀ p ∈ xs.zip xs.tail,
          FeasiblePair (target n es) p.1 p.2 ∧ ((costOf n es).getD p.1 []).getD p.2 0 = 0 := by
        intro p hp
        have hstep : p = (i, wire n i (col i).val 0) ∨
            ∃ j < m, p = (wire n i (col i).val j, wire n i (col i).val (j + 1)) := by
          obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hp
          rw [List.length_zip, List.length_tail] at hk
          have hlen : xs.length = m + 2 := by simp [xs]
          rw [List.getElem_zip, List.getElem_tail] at hget
          cases k with
          | zero =>
            left
            simpa [xs] using hget.symm
          | succ j =>
            right
            refine ⟨j, by omega, ?_⟩
            simpa [xs, List.getElem_cons_succ, List.getElem_map, List.getElem_range] using hget.symm
        rcases hstep with rfl | ⟨j, hj, rfl⟩
        · refine ⟨?_, (cost_eq_zero_iff (by unfold numV; omega)
            (wire_lt_numV hi (col i).isLt (Nat.zero_le m))).mpr
            (Or.inl ⟨hi, (col i).val, (col i).isLt, rfl⟩)⟩
          unfold FeasiblePair target
          rw [tripsOf_sel hi, tripsOf_wire hi (col i).isLt (Nat.zero_le m),
            thetaOf_getD (by unfold numV; omega) (wire_lt_numV hi (col i).isLt (Nat.zero_le m))]
          omega
        · refine ⟨?_, (cost_eq_zero_iff (wire_lt_numV hi (col i).isLt (by omega))
            (wire_lt_numV hi (col i).isLt (by omega))).mpr
            (Or.inr ⟨j, hj, i, hi, (col i).val, (col i).isLt, rfl, Or.inl rfl⟩)⟩
          unfold FeasiblePair target
          rw [tripsOf_wire hi (col i).isLt (by omega), tripsOf_wire hi (col i).isLt (by omega),
            thetaOf_getD (wire_lt_numV hi (col i).isLt (by omega))
              (wire_lt_numV hi (col i).isLt (by omega))]
          omega
      have hchain : xs.IsChain (FeasiblePair (target n es)) := by
        rw [List.isChain_iff_getElem]
        intro k hk
        have hk' : k < (xs.zip xs.tail).length := by
          rw [List.length_zip, List.length_tail]
          omega
        have hmem : (xs[k], xs[k + 1]) ∈ xs.zip xs.tail := by
          have := List.getElem_mem hk'
          simpa [List.getElem_zip, List.getElem_tail] using this
        exact (hzip _ hmem).1
      refine ⟨⟨hd, List.cons_ne_nil _ _, hchain⟩, ?_⟩
      unfold scheduleCost
      have hhead : xs.headD 0 = i := rfl
      have hlast : xs.getLastD 0 = wire n i (col i).val m := by
        simp only [xs, List.getLastD_eq_getLast?, List.getLast?_cons]
        have hne : ((List.range (m + 1)).map fun j => wire n i (col i).val j) ≠ [] := by simp
        rw [List.getLast?_eq_some_getLast hne, List.getLast_map hne,
          List.getLast_range (by simp)]
        simp
      have ho : (((depotsOf n m).getD (2 + i) (0, [], [])).2.1).getD i 0 = 0 :=
        (pullOut_zero_iff hd (by unfold numV; omega)).mpr (Or.inr ⟨by omega, by omega⟩)
      have he :
          (((depotsOf n m).getD (2 + i) (0, [], [])).2.2).getD (wire n i (col i).val m) 0 = 0 :=
        (pullIn_zero_iff hd (wire_lt_numV hi (col i).isLt le_rfl)).mpr
          (Or.inr ⟨by omega, (col i).val, (col i).isLt, by simp⟩)
      have hsum : ((xs.zip xs.tail).map fun p => ((costOf n es).getD p.1 []).getD p.2 0).sum = 0 :=
        List.sum_eq_zero_iff.mpr fun z hz => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz
          exact (hzip p hp).2
      change (((depotsOf n m).getD (2 + i) (0, [], [])).2.1).getD (xs.headD 0) 0 +
          ((xs.zip xs.tail).map fun p => ((costOf n es).getD p.1 []).getD p.2 0).sum +
          (((depotsOf n m).getD (2 + i) (0, [], [])).2.2).getD (xs.getLastD 0) 0 = 0
      rw [hhead, hlast, ho, he, hsum]
    · simp only [redWireDuties, List.mem_flatMap, List.mem_range] at hD
      obtain ⟨j, hj, i, hi, c, hclt, hD⟩ := hD
      have hd0 : 0 < (depotsOf n m).length := by simp [depotsOf]
      split at hD
      · simp at hD
      · split at hD
        · rename_i hne hpick
          simp only [List.mem_singleton] at hD
          subst hD
          have hps := pickVertex_spec hb hc hj c
          have hmem_e : i = (es.getD j (0, 0)).1 ∨ i = (es.getD j (0, 0)).2 := hpick ▸ hps.1
          have hfp : FeasiblePair (target n es) (wire n i c j) (conf n m j c) := by
            unfold FeasiblePair target
            rw [tripsOf_wire hi hclt (by omega), tripsOf_conf hj hclt,
              thetaOf_getD (wire_lt_numV hi hclt (by omega)) (conf_lt_numV hj hclt)]
            omega
          have hcost_e : ((costOf n es).getD (wire n i c j) []).getD (conf n m j c) 0 = 0 :=
            (cost_eq_zero_iff (wire_lt_numV hi hclt (by omega)) (conf_lt_numV hj hclt)).mpr
              (Or.inr ⟨j, hj, i, hi, c, hclt, rfl, Or.inr ⟨hmem_e, rfl⟩⟩)
          have ho : (((depotsOf n m).getD 0 (0, [], [])).2.1).getD (wire n i c j) 0 = 0 :=
            (pullOut_zero_iff hd0 (wire_lt_numV hi hclt (by omega))).mpr
              (Or.inl ⟨rfl, by unfold wire; omega, wire_lt_edgeBase hi hclt (by omega)⟩)
          have he : (((depotsOf n m).getD 0 (0, [], [])).2.2).getD (conf n m j c) 0 = 0 :=
            (pullIn_zero_iff hd0 (conf_lt_numV hj hclt)).mpr
              (Or.inl ⟨rfl, by unfold conf edgeBase; omega⟩)
          refine ⟨⟨hd0, List.cons_ne_nil _ _, List.isChain_pair.mpr hfp⟩, ?_⟩
          change (((depotsOf n m).getD 0 (0, [], [])).2.1).getD (wire n i c j) 0 +
              (((costOf n es).getD (wire n i c j) []).getD (conf n m j c) 0 + 0) +
              (((depotsOf n m).getD 0 (0, [], [])).2.2).getD (conf n m j c) 0 = 0
          rw [ho, hcost_e, he]
        · simp only [List.mem_singleton] at hD
          subst hD
          have ho : (((depotsOf n m).getD 0 (0, [], [])).2.1).getD (wire n i c j) 0 = 0 :=
            (pullOut_zero_iff hd0 (wire_lt_numV hi hclt (by omega))).mpr
              (Or.inl ⟨rfl, by unfold wire; omega, wire_lt_edgeBase hi hclt (by omega)⟩)
          have he : (((depotsOf n m).getD 0 (0, [], [])).2.2).getD (wire n i c j) 0 = 0 :=
            (pullIn_zero_iff hd0 (wire_lt_numV hi hclt (by omega))).mpr
              (Or.inl ⟨rfl, by unfold wire; omega⟩)
          refine ⟨⟨hd0, List.cons_ne_nil _ _, List.isChain_singleton _⟩, ?_⟩
          change (((depotsOf n m).getD 0 (0, [], [])).2.1).getD (wire n i c j) 0 + 0 +
              (((depotsOf n m).getD 0 (0, [], [])).2.2).getD (wire n i c j) 0 = 0
          rw [ho, he]
    · simp only [redLastDuties, List.mem_flatMap, List.mem_range] at hD
      obtain ⟨i, hi, c, hclt, hD⟩ := hD
      have hd0 : 0 < (depotsOf n m).length := by simp [depotsOf]
      split at hD
      · simp at hD
      · simp only [List.mem_singleton] at hD
        subst hD
        have ho : (((depotsOf n m).getD 0 (0, [], [])).2.1).getD (wire n i c m) 0 = 0 :=
          (pullOut_zero_iff hd0 (wire_lt_numV hi hclt le_rfl)).mpr
            (Or.inl ⟨rfl, by unfold wire; omega, wire_lt_edgeBase hi hclt le_rfl⟩)
        have he : (((depotsOf n m).getD 0 (0, [], [])).2.2).getD (wire n i c m) 0 = 0 :=
          (pullIn_zero_iff hd0 (wire_lt_numV hi hclt le_rfl)).mpr
            (Or.inl ⟨rfl, by unfold wire; omega⟩)
        refine ⟨⟨hd0, List.cons_ne_nil _ _, List.isChain_singleton _⟩, ?_⟩
        change (((depotsOf n m).getD 0 (0, [], [])).2.1).getD (wire n i c m) 0 + 0 +
            (((depotsOf n m).getD 0 (0, [], [])).2.2).getD (wire n i c m) 0 = 0
        rw [ho, he]
  have hperm : (duties.flatMap Prod.snd).Perm (List.range N) := by
    have hsub : ∀ a ∈ List.range N, a ∈ duties.flatMap Prod.snd := by
      intro a ha
      rw [List.mem_range] at ha
      rw [List.mem_flatMap]
      by_cases h1 : a < n
      · refine ⟨(2 + a, a :: (List.range (m + 1)).map fun j => wire n a (col a).val j), ?_, by simp⟩
        exact List.mem_append_left _ (List.mem_append_left _
          (List.mem_map.mpr ⟨a, List.mem_range.mpr h1, rfl⟩))
      · by_cases h2 : a < edgeBase n m
        · have hn : 0 < n := by
            by_contra h0
            have : n = 0 := by omega
            subst this
            unfold edgeBase at h2
            omega
          let t := a - n
          let j := t / (3 * n)
          let rem := t % (3 * n)
          let i := rem / 3
          let c := rem % 3
          have hj : j < m + 1 :=
            Nat.div_lt_of_lt_mul (by unfold edgeBase at h2; rw [Nat.mul_comm]; omega)
          have hrem : rem < 3 * n := Nat.mod_lt t (by omega)
          have hi : i < n := Nat.div_lt_of_lt_mul (by omega)
          have hclt : c < 3 := Nat.mod_lt rem (by omega)
          have haeq : a = wire n i c j := by
            unfold wire
            have hdiv1 : 3 * n * j + rem = t := Nat.div_add_mod t (3 * n)
            have hdiv2 : 3 * i + c = rem := Nat.div_add_mod rem 3
            rw [Nat.mul_comm] at hdiv1
            omega
          rw [haeq]
          by_cases hcol : c = (col i).val
          · refine ⟨(2 + i, i :: (List.range (m + 1)).map fun j => wire n i (col i).val j), ?_, ?_⟩
            · exact List.mem_append_left _ (List.mem_append_left _
                (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))
            · rw [hcol]
              exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
          · by_cases hjm : j < m
            · by_cases hpick : i = pickVertex col es j c
              · refine ⟨(0, [wire n i c j, conf n m j c]), ?_, by simp⟩
                refine List.mem_append_left _ (List.mem_append_right _ ?_)
                simp only [redWireDuties, List.mem_flatMap, List.mem_range]
                exact ⟨j, hjm, i, hi, c, hclt, by
                  have hcol' : c ≠ (col (pickVertex col es j c)).val := hpick ▸ hcol
                  simp [hpick, hcol', m]⟩
              · refine ⟨(0, [wire n i c j]), ?_, by simp⟩
                refine List.mem_append_left _ (List.mem_append_right _ ?_)
                simp only [redWireDuties, List.mem_flatMap, List.mem_range]
                exact ⟨j, hjm, i, hi, c, hclt, by simp [hcol, hpick]⟩
            · have hjeq : j = m := by omega
              rw [hjeq]
              refine ⟨(0, [wire n i c m]), ?_, by simp⟩
              refine List.mem_append_right _ ?_
              simp only [redLastDuties, List.mem_flatMap, List.mem_range]
              exact ⟨i, hi, c, hclt, by simp [hcol]⟩
        · let t := a - edgeBase n m
          let j := t / 3
          let c := t % 3
          have hj : j < m := Nat.div_lt_of_lt_mul (by
            unfold t
            unfold N numV at ha
            unfold edgeBase at h2 ⊢
            omega)
          have hclt : c < 3 := Nat.mod_lt t (by omega)
          have haeq : a = conf n m j c := by
            unfold conf
            have := Nat.div_add_mod t 3
            omega
          rw [haeq]
          let w := pickVertex col es j c
          have hps := pickVertex_spec hb hc hj c
          refine ⟨(0, [wire n w c j, conf n m j c]), ?_, by simp⟩
          refine List.mem_append_left _ (List.mem_append_right _ ?_)
          simp only [redWireDuties, List.mem_flatMap, List.mem_range]
          exact ⟨j, hj, w, hps.2.1, c, hclt, by simp [Ne.symm hps.2.2, w, m]⟩
    have hlen : (duties.flatMap Prod.snd).length = N := by
      have h1 : ((blueDuties n m col).flatMap Prod.snd).length = n * (m + 2) := by
        unfold blueDuties
        rw [List.flatMap_map]
        exact length_flatMap_range (m + 2) _ n (fun _ _ => by simp)
      have h3 : ((redLastDuties n m col).flatMap Prod.snd).length = 2 * n := by
        unfold redLastDuties
        rw [List.flatMap_assoc]
        rw [length_flatMap_range 2 _ n (fun i _ => by
          rw [List.flatMap_assoc]
          have hci := (col i).isLt
          rcases (show (col i).val = 0 ∨ (col i).val = 1 ∨ (col i).val = 2 by omega) with h | h | h
          · simp [show List.range 3 = [0, 1, 2] from rfl, h]
          · simp [show List.range 3 = [0, 1, 2] from rfl, h]
          · simp [show List.range 3 = [0, 1, 2] from rfl, h])]
        omega
      have h2 : ((redWireDuties n es col).flatMap Prod.snd).length = m * (2 * n + 3) := by
        unfold redWireDuties
        rw [List.flatMap_assoc]
        refine length_flatMap_range (2 * n + 3) _ m (fun j hj => ?_)
        have hper : ∀ i, (((List.range 3).flatMap fun c =>
            if c = (col i).val then []
            else if i = pickVertex col es j c then [(0, [wire n i c j, conf n m j c])]
            else [(0, [wire n i c j])]).flatMap Prod.snd).length =
            2 + (if i = pickVertex col es j 0 then 1 else 0) +
                (if i = pickVertex col es j 1 then 1 else 0) +
                (if i = pickVertex col es j 2 then 1 else 0) := by
          intro i
          have h0 := (pickVertex_spec hb hc hj 0).2.2
          have h1 := (pickVertex_spec hb hc hj 1).2.2
          have h2 := (pickVertex_spec hb hc hj 2).2.2
          have hci := (col i).isLt
          simp only [show List.range 3 = [0, 1, 2] from rfl, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, List.flatMap_append, List.length_append]
          by_cases hp0 : i = pickVertex col es j 0 <;>
            by_cases hp1 : i = pickVertex col es j 1 <;>
            by_cases hp2 : i = pickVertex col es j 2 <;>
            rcases (show (col i).val = 0 ∨ (col i).val = 1 ∨ (col i).val = 2 by omega) with
              hc0 | hc1 | hc2 <;>
            simp_all
        have hflat : (((List.range n).flatMap fun i => (List.range 3).flatMap fun c =>
            if c = (col i).val then []
            else if i = pickVertex col es j c then [(0, [wire n i c j, conf n m j c])]
            else [(0, [wire n i c j])]).flatMap Prod.snd).length =
            ((List.range n).map fun i =>
              2 + (if i = pickVertex col es j 0 then 1 else 0) +
                  (if i = pickVertex col es j 1 then 1 else 0) +
                  (if i = pickVertex col es j 2 then 1 else 0)).sum := by
          rw [List.flatMap_assoc, List.length_flatMap]
          congr 1
          apply List.map_congr_left
          intro i _
          exact hper i
        rw [hflat]
        have hone (w : ℕ) (hw : w < n) :
            ((List.range n).map fun i => if i = w then 1 else 0).sum = 1 := by
          have hstep : ∀ k, ((List.range k).map fun i => if i = w then 1 else 0).sum =
              if w < k then 1 else 0 := by
            intro k
            induction k with
            | zero => simp
            | succ k ih =>
              rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
                List.sum_singleton, ih]
              split <;> split <;> split <;> omega
          rw [hstep n, ite_eq_left hw]
        have hadd (f g : ℕ → ℕ) : ∀ l : List ℕ,
            (l.map fun i => f i + g i).sum = (l.map f).sum + (l.map g).sum := by
          intro l
          induction l with
          | nil => simp
          | cons x l ih => simp [ih]; omega
        rw [hadd, hadd, hadd, List.map_const', List.sum_replicate, List.length_range,
          hone _ (pickVertex_spec hb hc hj 0).2.1,
          hone _ (pickVertex_spec hb hc hj 1).2.1,
          hone _ (pickVertex_spec hb hc hj 2).2.1]
        simp [Nat.mul_comm]
      simp only [duties, List.flatMap_append, List.length_append, h1, h2, h3, N, numV]
      ring
    exact ((List.nodup_range.subperm hsub).perm_of_length_le (by simp [hlen])).symm
  refine ⟨duties, fun D hD => (hmem_duties D hD).1,
    by rw [numTrips, target, length_tripsOf]; exact hperm, ?_, ?_⟩
  · intro d hd
    have hlen_d : (depotsOf n m).length = n + 2 := by simp [depotsOf]
    cases d with
    | zero =>
      change (duties.filter fun D => D.1 = 0).length ≤ N
      have hpos : (duties.filter fun D => D.1 = 0).length ≤
          ((duties.filter fun D => D.1 = 0).flatMap Prod.snd).length := by
        rw [List.length_flatMap]
        have hle := List.sum_le_sum (l := duties.filter fun D => D.1 = 0)
          (f := fun _ => 1) (g := fun D => D.2.length) fun D hD =>
            List.length_pos_iff.mpr (hmem_duties D (List.mem_of_mem_filter hD)).1.2.1
        simpa [List.map_const', List.sum_replicate] using hle
      have hsub_len : ((duties.filter fun D => D.1 = 0).flatMap Prod.snd).length ≤
          (duties.flatMap Prod.snd).length :=
        (List.Sublist.flatMap (List.filter_sublist) _).length_le
      have htot : (duties.flatMap Prod.snd).length = N := by simpa using hperm.length_eq
      omega
    | succ d =>
      cases d with
      | zero =>
        change (duties.filter fun D => D.1 = 1).length ≤ 0
        have hnil : duties.filter (fun D => D.1 = 1) = [] := by
          rw [List.filter_eq_nil_iff]
          intro D hD
          simp only [duties, List.mem_append] at hD
          rcases hD with (hD | hD) | hD
          · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hD
            simp only [decide_eq_true_eq]
            omega
          · simp only [redWireDuties, List.mem_flatMap] at hD
            obtain ⟨_, _, _, _, _, _, hD'⟩ := hD
            split at hD'
            · simp at hD'
            · split at hD' <;> (simp only [List.mem_singleton] at hD'; subst hD'; simp)
          · simp only [redLastDuties, List.mem_flatMap] at hD
            obtain ⟨_, _, _, _, hD'⟩ := hD
            split at hD'
            · simp at hD'
            · simp only [List.mem_singleton] at hD'; subst hD'; simp
        rw [hnil]
        simp
      | succ i =>
        have hi : i < n := by
          change i + 1 + 1 < (depotsOf n m).length at hd
          omega
        rw [show i + 1 + 1 = 2 + i by omega]
        change (duties.filter fun D => D.1 = 2 + i).length ≤
          (((depotsOf n m).getD (2 + i) (0, [], [])).1)
        have hcap : ((depotsOf n m).getD (2 + i) (0, [], [])).1 = 1 := by
          have hrow : ((List.range n).map fun k => (1, row2 (numV n m) k k,
              row3 (numV n m) (n + m * (3 * n) + 3 * k))).getD i (0, [], []) =
              (1, row2 (numV n m) i i, row3 (numV n m) (n + m * (3 * n) + 3 * i)) := by
            rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_range]
          simp only [depotsOf, show 2 + i = i + 1 + 1 by omega, List.getD_cons_succ, hrow]
        rw [hcap]
        have hred1 : (redWireDuties n es col).filter (fun D => D.1 = 2 + i) = [] := by
          rw [List.filter_eq_nil_iff]
          intro D hD
          simp only [redWireDuties, List.mem_flatMap] at hD
          obtain ⟨_, _, _, _, _, _, hD'⟩ := hD
          split at hD'
          · simp at hD'
          · split at hD' <;>
              (simp only [List.mem_singleton] at hD'; subst hD';
               simp only [decide_eq_true_eq]; omega)
        have hred2 : (redLastDuties n m col).filter (fun D => D.1 = 2 + i) = [] := by
          rw [List.filter_eq_nil_iff]
          intro D hD
          simp only [redLastDuties, List.mem_flatMap] at hD
          obtain ⟨_, _, _, _, hD'⟩ := hD
          split at hD'
          · simp at hD'
          · simp only [List.mem_singleton] at hD'; subst hD'; simp only [decide_eq_true_eq]; omega
        simp only [duties, List.filter_append, hred1, hred2, List.append_nil]
        unfold blueDuties
        rw [List.filter_map]
        have hfi : (List.range n).filter (fun k => decide (2 + k = 2 + i)) = [i] := by
          have hstep : ∀ m', (List.range m').filter (fun k => decide (2 + k = 2 + i)) =
              if i < m' then [i] else [] := by
            intro m'
            induction m' with
            | zero => simp
            | succ m' ih =>
              rw [List.range_succ, List.filter_append, List.filter_singleton, ih]
              by_cases hlt : i < m'
              · simp [hlt, show m' ≠ i by omega, show i < m' + 1 by omega]
              · by_cases heq : m' = i
                · subst heq
                  simp
                · simp [hlt, heq, show ¬ (i < m' + 1) by omega]
          rw [hstep n, ite_eq_left hi]
        rw [List.length_map]
        exact (by simpa [Function.comp_def] using congrArg List.length hfi : _ = 1).le
  · change (duties.map fun D => scheduleCost (target n es) D.1 D.2).sum ≤ 0
    have h0 : (duties.map fun D => scheduleCost (target n es) D.1 D.2).sum = 0 :=
      List.sum_eq_zero_iff.mpr fun z hz => by
        obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hz
        exact (hmem_duties D hD).2
    omega

/-! ### Backward direction: MDVSP schedule to 3-coloring -/

private theorem head_or_pred {xs : List ℕ} {a : ℕ} (ha : a ∈ xs) :
    a = xs.headD 0 ∨ ∃ u, (u, a) ∈ xs.zip xs.tail := by
  induction xs with
  | nil => cases ha
  | cons x l ih =>
    cases l with
    | nil =>
      simp only [List.mem_singleton] at ha
      exact Or.inl ha
    | cons y l' =>
      rcases List.mem_cons.mp ha with rfl | ha
      · exact Or.inl rfl
      · rcases ih ha with rfl | ⟨u, hu⟩
        · exact Or.inr ⟨x, by simp⟩
        · exact Or.inr ⟨u, List.mem_cons_of_mem _ hu⟩

private theorem last_or_succ {xs : List ℕ} {a : ℕ} (ha : a ∈ xs) :
    a = xs.getLastD 0 ∨ ∃ v, (a, v) ∈ xs.zip xs.tail := by
  induction xs with
  | nil => cases ha
  | cons x l ih =>
    cases l with
    | nil =>
      simp only [List.mem_singleton] at ha
      exact Or.inl ha
    | cons y l' =>
      rcases List.mem_cons.mp ha with rfl | ha
      · exact Or.inr ⟨y, by simp⟩
      · rcases ih ha with hlast | ⟨v, hv⟩
        · exact Or.inl (by simpa [List.getLastD_cons] using hlast)
        · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv⟩

-- In any zero-cost schedule, depot 2 + i must start at sel(i), pick one color c_i in {0, 1, 2},
-- and cover the entire wire wire(i, c_i, 0), ..., wire(i, c_i, m). Every conflict trip
-- conf(j, c) must be entered from one of its two endpoint wires by a depot-0 vehicle, forcing
-- at least one endpoint of e_j to avoid color c; thus i |-> c_i is a proper 3-coloring.
private theorem colProper_of_feasible {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    (h : MultipleDepotVehicleSchedulingFeasible (target n es)) :
    ∃ col, ColProper col es := by
  classical
  let N := numV n es.length
  obtain ⟨duties, hvalid, hperm, -, hcost⟩ := h
  rw [numTrips, target, length_tripsOf] at hperm
  have hnodup : (duties.flatMap Prod.snd).Nodup := hperm.nodup_iff.mpr List.nodup_range
  have hlt_of_mem : ∀ D ∈ duties, ∀ a ∈ D.2, a < N := fun D hD a ha =>
    List.mem_range.mp (hperm.subset (List.mem_flatMap.mpr ⟨D, hD, ha⟩))
  have hzero : ∀ D ∈ duties,
      (((depotsOf n es.length).getD D.1 (0, [], [])).2.1).getD (D.2.headD 0) 0 = 0 ∧
      (((depotsOf n es.length).getD D.1 (0, [], [])).2.2).getD (D.2.getLastD 0) 0 = 0 ∧
      ∀ p ∈ D.2.zip D.2.tail, ((costOf n es).getD p.1 []).getD p.2 0 = 0 := by
    intro D hD
    have hD0 : scheduleCost (target n es) D.1 D.2 = 0 := by
      have hs : (duties.map fun D => scheduleCost (target n es) D.1 D.2).sum = 0 :=
        Nat.eq_zero_of_le_zero hcost
      exact List.sum_eq_zero_iff.mp hs _ (List.mem_map.mpr ⟨D, hD, rfl⟩)
    change (((depotsOf n es.length).getD D.1 (0, [], [])).2.1).getD (D.2.headD 0) 0 +
      ((D.2.zip D.2.tail).map fun p => ((costOf n es).getD p.1 []).getD p.2 0).sum +
      (((depotsOf n es.length).getD D.1 (0, [], [])).2.2).getD (D.2.getLastD 0) 0 = 0 at hD0
    have h1 : (((depotsOf n es.length).getD D.1 (0, [], [])).2.1).getD (D.2.headD 0) 0 = 0 := by
      omega
    have h2 : (((depotsOf n es.length).getD D.1 (0, [], [])).2.2).getD (D.2.getLastD 0) 0 = 0 := by
      omega
    have h3 : ((D.2.zip D.2.tail).map fun p => ((costOf n es).getD p.1 []).getD p.2 0).sum = 0 := by
      omega
    exact ⟨h1, h2, fun p hp => List.sum_eq_zero_iff.mp h3 _ (List.mem_map.mpr ⟨p, hp, rfl⟩)⟩
  have hzip_mem : ∀ {xs : List ℕ} {a b : ℕ}, (a, b) ∈ xs.zip xs.tail → a ∈ xs ∧ b ∈ xs := by
    intro xs a b hp
    exact ⟨(List.of_mem_zip hp).1, List.mem_of_mem_tail (List.of_mem_zip hp).2⟩
  -- Every vertex `i < n` has a unique color `c < 3` whose entire wire is covered by depot `2 + i`.
  have hwire_cover : ∀ i < n, ∃ c : Fin 3, ∃ D ∈ duties, D.1 = 2 + i ∧
      ∀ j ≤ es.length, wire n i c.val j ∈ D.2 := by
    intro i hi
    have hiN : i < N := by unfold N numV; omega
    obtain ⟨D, hD, hiD⟩ := List.mem_flatMap.mp (hperm.symm.subset (List.mem_range.mpr hiN))
    have hd : D.1 < (depotsOf n es.length).length := (hvalid D hD).1
    obtain ⟨ho, he, hzc⟩ := hzero D hD
    have hhead : i = D.2.headD 0 := by
      rcases head_or_pred hiD with hhead | ⟨u, hu⟩
      · exact hhead
      · have huN := hlt_of_mem D hD u (hzip_mem hu).1
        have hce := (cost_eq_zero_iff huN hiN).mp (hzc _ hu)
        rcases hce with ⟨_, c, _, hw⟩ | ⟨_, _, _, _, _, _, _, (hw | ⟨_, hw⟩)⟩
        · unfold wire at hw; omega
        · unfold wire at hw; omega
        · unfold conf edgeBase at hw; omega
    have hdepot : D.1 = 2 + i := by
      rw [← hhead] at ho
      rcases (pullOut_zero_iff hd hiN).mp ho with ⟨-, hge, -⟩ | ⟨hge, heq⟩
      · omega
      · omega
    have hsucc : ∃ b, (i, b) ∈ D.2.zip D.2.tail := by
      rcases last_or_succ hiD with hlast | hs
      · rw [← hlast] at he
        rcases (pullIn_zero_iff hd hiN).mp he with ⟨h0, -⟩ | ⟨_, c, _, hw⟩
        · omega
        · unfold wire at hw; omega
      · exact hs
    obtain ⟨b, hbp⟩ := hsucc
    have hbN := hlt_of_mem D hD b (hzip_mem hbp).2
    have hcb : ∃ c < 3, b = wire n i c 0 := by
      rcases (cost_eq_zero_iff hiN hbN).mp (hzc _ hbp) with ⟨_, c, hclt, rfl⟩ |
          ⟨_, _, _, _, _, _, hw, _⟩
      · exact ⟨c, hclt, rfl⟩
      · unfold wire at hw; omega
    obtain ⟨c, hclt, rfl⟩ := hcb
    refine ⟨⟨c, hclt⟩, D, hD, hdepot, fun j hj => ?_⟩
    induction j with
    | zero => exact (hzip_mem hbp).2
    | succ j ih =>
      have hmem_j : wire n i c j ∈ D.2 := ih (by omega)
      have hlt_j : wire n i c j < N := wire_lt_numV hi hclt (by omega)
      have hsucc_j : ∃ v, (wire n i c j, v) ∈ D.2.zip D.2.tail := by
        rcases last_or_succ hmem_j with hlast | hs
        · rw [← hlast] at he
          rcases (pullIn_zero_iff hd hlt_j).mp he with ⟨h0, -⟩ | ⟨_, c', hc', hw⟩
          · omega
          · have hltm := wire_lt_last hi hclt (show j < es.length by omega)
            unfold wire at hltm hw
            omega
        · exact hs
      obtain ⟨v, hvp⟩ := hsucc_j
      have hvN := hlt_of_mem D hD v (hzip_mem hvp).2
      rcases (cost_eq_zero_iff hlt_j hvN).mp (hzc _ hvp) with ⟨hlt, -⟩ |
          ⟨j', hj', i', hi', c', hc', hw, (hv_eq | ⟨-, hv_eq⟩)⟩
      · unfold wire at hlt; omega
      · obtain ⟨rfl, rfl, rfl⟩ := wire_inj hi hclt hi' hc' hw
        rw [← hv_eq]
        exact (hzip_mem hvp).2
      · obtain ⟨rfl, rfl, rfl⟩ := wire_inj hi hclt hi' hc' hw
        have hcmem : conf n es.length j c ∈ D.2 := hv_eq ▸ (hzip_mem hvp).2
        have hcN : conf n es.length j c < N := conf_lt_numV hj' hclt
        rcases last_or_succ hcmem with hlast | ⟨w, hwp⟩
        · rw [← hlast] at he
          rcases (pullIn_zero_iff hd hcN).mp he with ⟨h0, -⟩ | ⟨-, c'', hc'', hwe⟩
          · omega
          · have hlt1 : wire n (D.1 - 2) c'' es.length < edgeBase n es.length :=
              wire_lt_edgeBase (by omega) hc'' le_rfl
            unfold conf at hwe
            omega
        · have hwN := hlt_of_mem D hD w (hzip_mem hwp).2
          rcases (cost_eq_zero_iff hcN hwN).mp (hzc _ hwp) with ⟨hlt, -⟩ |
              ⟨j'', hj'', i'', hi'', c'', hc'', hwe, -⟩
          · unfold conf edgeBase at hlt; omega
          · have := wire_lt_edgeBase hi'' hc'' (by omega : j'' ≤ es.length)
            unfold conf at hwe
            omega
  let col : ℕ → Fin 3 := fun i => if hi : i < n then (hwire_cover i hi).choose else 0
  have hcol_cover : ∀ i (hi : i < n), ∃ D ∈ duties, D.1 = 2 + i ∧
      ∀ j ≤ es.length, wire n i (col i).val j ∈ D.2 := by
    intro i hi
    simp only [col, dite_eq_left hi]
    exact (hwire_cover i hi).choose_spec
  refine ⟨col, fun e he => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
  intro heq
  let u := es[j].1
  let v := es[j].2
  have huv : u < n ∧ v < n ∧ u ≠ v := hb es[j] (List.getElem_mem hj)
  let c := (col u).val
  have hclt : c < 3 := (col u).isLt
  have hcN : conf n es.length j c < N := conf_lt_numV hj hclt
  obtain ⟨D', hD', hcD'⟩ := List.mem_flatMap.mp (hperm.symm.subset (List.mem_range.mpr hcN))
  have hd' : D'.1 < (depotsOf n es.length).length := (hvalid D' hD').1
  have hd'lt : D'.1 < n + 2 := by
    have hlen : (depotsOf n es.length).length = n + 2 := by simp [depotsOf]
    omega
  obtain ⟨ho', he', hzc'⟩ := hzero D' hD'
  have hpred : ∃ a, (a, conf n es.length j c) ∈ D'.2.zip D'.2.tail := by
    rcases head_or_pred hcD' with hhead | hp
    · rw [← hhead] at ho'
      rcases (pullOut_zero_iff hd' hcN).mp ho' with ⟨-, -, hlt⟩ | ⟨-, heq'⟩
      · unfold conf at hlt; omega
      · unfold conf edgeBase at heq'; omega
    · exact hp
  have hd'0 : D'.1 = 0 := by
    rcases last_or_succ hcD' with hlast | ⟨w, hwp⟩
    · rw [← hlast] at he'
      rcases (pullIn_zero_iff hd' hcN).mp he' with ⟨h0, -⟩ | ⟨hge, c'', hc'', hwe⟩
      · exact h0
      · have hlt1 : wire n (D'.1 - 2) c'' es.length < edgeBase n es.length :=
          wire_lt_edgeBase (by omega) hc'' le_rfl
        unfold conf at hwe
        omega
    · have hwN := hlt_of_mem D' hD' w (hzip_mem hwp).2
      rcases (cost_eq_zero_iff hcN hwN).mp (hzc' _ hwp) with ⟨hlt, -⟩ |
          ⟨j'', hj'', i'', hi'', c'', hc'', hwe, -⟩
      · unfold conf edgeBase at hlt; omega
      · have := wire_lt_edgeBase hi'' hc'' (by omega : j'' ≤ es.length)
        unfold conf at hwe
        omega
  obtain ⟨a, hap⟩ := hpred
  have haN := hlt_of_mem D' hD' a (hzip_mem hap).1
  rcases (cost_eq_zero_iff haN hcN).mp (hzc' _ hap) with ⟨ha_lt, c'', hc'', hw⟩ |
      ⟨j', hj', i', hi', c', hc', rfl, (hw | ⟨hmem, hce⟩)⟩
  · have := wire_lt_edgeBase ha_lt hc'' (Nat.zero_le es.length)
    unfold conf at hw
    omega
  · have := wire_lt_edgeBase hi' hc' (by omega : j' + 1 ≤ es.length)
    unfold conf at hw
    omega
  · unfold conf at hce
    have hj'eq : j' = j := by omega
    have hc'eq : c' = c := by omega
    subst j'
    subst c'
    rw [List.getD_eq_getElem _ _ hj] at hmem
    have hsymm : Std.Symm (Function.onFun List.Disjoint (Prod.snd : ℕ × List ℕ → List ℕ)) :=
      ⟨fun _ _ h _ ha hb => h hb ha⟩
    have hdisj := (List.nodup_flatMap.mp hnodup).2
    rcases hmem with rfl | rfl
    · obtain ⟨Du, hDu, hDu1, hDuW⟩ := hcol_cover u huv.1
      have hne : D' ≠ Du := fun hEq => by have := congrArg Prod.fst hEq; omega
      exact (hdisj.forall hD' hDu hne (hzip_mem hap).1 (hDuW j (by omega))).elim
    · obtain ⟨Dv, hDv, hDv1, hDvW⟩ := hcol_cover v huv.2.1
      have hcv : (col v).val = c := by rw [← heq]
      have hmemv : wire n v c j ∈ Dv.2 := hcv ▸ hDvW j (by omega)
      have hne : D' ≠ Dv := fun hEq => by have := congrArg Prod.fst hEq; omega
      exact (hdisj.forall hD' hDv hne (hzip_mem hap).1 hmemv).elim

private theorem target_iff {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    multipleDepotVehicleSchedulingDec (bitEncode (target n es)) = true ↔
      (edgeGraph n es).Colorable 3 := by
  rw [colorable_iff_exists_colProper hb]
  simp only [multipleDepotVehicleSchedulingDec, bitDecode_bitEncode, decide_eq_true_eq,
    wellFormed_target, true_and]
  exact ⟨colProper_of_feasible hb, fun ⟨col, hcol⟩ => feasible_of_colProper hb hcol⟩

/-! ### Polynomial-time bitstring encoder for `encodeE n es` -/

-- Helper bitstring encoders below are correct on unary graph encodings `encodeE n es` as
-- produced by `Cslib.Complexity.Karp.reduceCol`.
private abbrev Bits := List Bool

private def unary (k : ℕ) : Bits := List.replicate k false

private theorem unary_add (a b : ℕ) : unary a ++ unary b = unary (a + b) := by
  simp [unary]

private theorem unary_three (a : ℕ) : unary a ++ unary a ++ unary a = unary (3 * a) := by
  rw [unary_add, unary_add]
  congr 1
  omega

private theorem polyToBin : IsPolyTime (fun u : Bits => encodeNat u.length) := by
  have h := CardinalitySubsetSum.polyFramedLength.comp polyFirstFrame
  convert h using 2 with u
  rw [Function.comp_apply, ← List.append_nil (delimit (encodeNat u.length)), firstFrame_delimit]

private def vUnaryStep : Bool → Bool → Bool × Bits
  | false, true => (false, [false])
  | false, false => (true, [])
  | true, _ => (true, [])

private def vUnary : Bits → Bits := scan vUnaryStep (fun _ => []) false

private theorem vUnary_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    vUnary (encodeE n es) = unary n := by
  have hdone : ∀ r, scan vUnaryStep (fun _ => []) true r = [] := by
    intro r; induction r with | nil => rfl | cons b r ih => simpa [scan, vUnaryStep] using ih
  rw [encodeE_eq, vUnary]
  induction n with
  | zero => simp [scan, vUnaryStep, hdone, unary]
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, scan, vUnaryStep, ih]
    simp [unary, List.replicate_succ]

private def eUnaryStep : Fin 3 → Bool → Fin 3 × Bits
  | 0, true => (0, [])
  | 0, false => (1, [])
  | 1, true => (1, [])
  | 1, false => (2, [])
  | 2, true => (2, [])
  | 2, false => (1, [false])

private def eUnary : Bits → Bits := scan eUnaryStep (fun _ => []) 0

private theorem eUnary_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    eUnary (encodeE n es) = unary es.length := by
  have hq : ∀ q : Fin 3, eUnaryStep q true = (q, []) := fun q => by fin_cases q <;> rfl
  have hskip : ∀ k (q : Fin 3) r,
      scan eUnaryStep (fun _ => []) q (List.replicate k true ++ r) =
      scan eUnaryStep (fun _ => []) q r := by
    intro k q r
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ, List.cons_append, scan, hq, List.nil_append, ih]
  rw [encodeE_eq, eUnary, hskip n 0]
  simp only [scan, eUnaryStep, List.nil_append]
  induction es with
  | nil => rfl
  | cons e es ih =>
    have he : edgeBits (e :: es) = List.replicate e.1 true ++ false ::
        (List.replicate e.2 true ++ false :: edgeBits es) := by
      simp [edgeBits, List.append_assoc]
    rw [he, hskip e.1 1]
    simp only [scan, eUnaryStep, List.nil_append]
    rw [hskip e.2 2]
    simp only [scan, eUnaryStep, List.singleton_append, ih, unary, List.length_cons,
      List.replicate_succ]

private def eFramesStep : Bool → Bool → Bool × Bits
  | false, true => (false, [])
  | false, false => (true, [])
  | true, true => (true, [true, false])
  | true, false => (true, [false])

private def eFrames : Bits → Bits := scan eFramesStep (fun _ => []) false

private def edgeUnaryList (es : List (ℕ × ℕ)) : List Bits :=
  es.flatMap fun e => [unary e.1, unary e.2]

private theorem eFrames_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    eFrames (encodeE n es) = ((edgeUnaryList es).map delimit).flatten := by
  have hskip : ∀ k r, scan eFramesStep (fun _ => []) false (List.replicate k true ++ r) =
      scan eFramesStep (fun _ => []) false r := by
    intro k r
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, scan, eFramesStep, ih]
  have hnum : ∀ k r, scan eFramesStep (fun _ => []) true (List.replicate k true ++ false :: r) =
      delimit (unary k) ++ scan eFramesStep (fun _ => []) true r := by
    intro k r
    induction k with
    | zero => simp [scan, eFramesStep, unary, delimit]
    | succ k ih =>
      simp [List.replicate_succ, scan, eFramesStep, ih, unary, delimit]
  rw [encodeE_eq, eFrames, hskip n]
  simp only [scan, eFramesStep, List.nil_append]
  induction es with
  | nil => rfl
  | cons e es ih =>
    have he : edgeBits (e :: es) = List.replicate e.1 true ++ false ::
        (List.replicate e.2 true ++ false :: edgeBits es) := by
      simp [edgeBits, List.append_assoc]
    rw [he, hnum, hnum, ih]
    simp [edgeUnaryList]

private theorem frameAt_eFrames {n : ℕ} {es : List (ℕ × ℕ)} {j : ℕ} (hj : j < es.length) :
    frameAt (encodeNat (2 * j)) (eFrames (encodeE n es)) = unary (es.getD j (0, 0)).1 ∧
    frameAt (encodeNat (2 * j + 1)) (eFrames (encodeE n es)) = unary (es.getD j (0, 0)).2 := by
  rw [eFrames_encodeE, frameAt, frameAt, undelimitBlocks_flatten_delimit, decode_encodeNat,
    decode_encodeNat]
  induction es generalizing j with
  | nil => simp at hj
  | cons e es ih =>
    cases j with
    | zero => simp [edgeUnaryList]
    | succ j =>
      simp only [edgeUnaryList, List.flatMap_cons, List.cons_append, List.nil_append,
        show 2 * (j + 1) = (2 * j) + 2 by omega, List.getD_cons_succ]
      exact ih (by simpa using hj)

private def allOnesBits : Bits → Bits :=
  scan (fun (_ : Unit) _ => ((), [true, true, false])) (fun _ => []) ()

private theorem allOnesBits_unary (k : ℕ) :
    allOnesBits (unary k) = bitEncode (List.replicate k (1 : ℕ)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [unary, List.replicate_succ, allOnesBits, scan]
    change [true, true, false] ++ allOnesBits (unary k) = _
    rw [ih, List.replicate_succ, bitEncode_cons]
    rfl

private theorem unary_eq_bitEncode_zeros (k : ℕ) :
    unary k = bitEncode (List.replicate k (0 : ℕ)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [unary, List.replicate_succ, List.replicate_succ, bitEncode_cons, ← ih]
    rfl

private def unaryMul (a b : Bits) : Bits :=
  (List.range a.length).flatMap fun _ => b

private theorem polyUnaryMul {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => unaryMul (a s) (b s) :=
  polyTabulate ha hb (f := fun _ ctx => ctx) polyAfterFrame

private theorem unaryMul_eq (a b : ℕ) : unaryMul (unary a) (unary b) = unary (a * b) := by
  unfold unaryMul unary
  rw [List.length_replicate]
  induction a with
  | zero => simp
  | succ a ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih, Nat.succ_mul,
      List.replicate_add]

private def row2Bits (N p₁ p₂ : Bits) : Bits :=
  (List.range N.length).flatMap fun b =>
    if decide (decodeNat (encodeNat b) = decodeNat p₁) ||
       decide (decodeNat (encodeNat b) = decodeNat p₂)
    then [false] else [true, true, false]

private theorem polyRow2Bits {N p₁ p₂ : Bits → Bits}
    (hN : IsPolyTime N) (hp₁ : IsPolyTime p₁) (hp₂ : IsPolyTime p₂) :
    IsPolyTime fun s => row2Bits (N s) (p₁ s) (p₂ s) := by
  let cell (b ctx : Bits) : Bits :=
    if decide (decodeNat (encodeNat b.length) = decodeNat (firstFrame ctx)) ||
       decide (decodeNat (encodeNat b.length) = decodeNat (afterFrame ctx))
    then [false] else [true, true, false]
  have hbody : IsPolyTime fun s => cell (firstFrame s) (afterFrame s) := by
    have hb := polyFirstFrame.comp polyToBin
    have hcond := IsPolyTime.combine Bool.or
      (polyNatEq hb (polyAfterFrame.comp polyFirstFrame))
      (polyNatEq hb (polyAfterFrame.comp polyAfterFrame))
    exact polyIte hcond (polyConst [false]) (polyConst [true, true, false])
  have h := polyTabulate hN (polyPack hp₁ hp₂) (f := cell) hbody
  convert h using 2 with s
  simp only [row2Bits, cell, firstFrame_delimit, afterFrame_delimit, List.length_replicate]

private theorem row2Bits_eq (N p₁ p₂ : ℕ) :
    row2Bits (unary N) (encodeNat p₁) (encodeNat p₂) = bitEncode (row2 N p₁ p₂) := by
  rw [row2Bits, unary, List.length_replicate, row2, bitEncode_eq_flatMap, List.flatMap_map]
  apply List.flatMap_congr
  intro b _
  simp only [decode_encodeNat]
  by_cases h : b = p₁ ∨ b = p₂
  · rcases h with rfl | rfl
    · simp only [decide_true, Bool.true_or, ite_true, true_or]; rfl
    · simp only [decide_true, Bool.or_true, ite_true, or_true]; rfl
  · simp only [not_or] at h
    simp only [h.1, h.2, decide_false, Bool.or_self, Bool.false_eq_true, ite_false, or_self]
    rfl

private def row3Bits (N lo hi : Bits) : Bits :=
  (List.range N.length).flatMap fun b =>
    if !(decide (decodeNat (encodeNat b) < decodeNat lo)) &&
       decide (decodeNat (encodeNat b) < decodeNat hi)
    then [false] else [true, true, false]

private theorem polyRow3Bits {N lo hi : Bits → Bits}
    (hN : IsPolyTime N) (hlo : IsPolyTime lo) (hhi : IsPolyTime hi) :
    IsPolyTime fun s => row3Bits (N s) (lo s) (hi s) := by
  let cell (b ctx : Bits) : Bits :=
    if !(decide (decodeNat (encodeNat b.length) < decodeNat (firstFrame ctx))) &&
       decide (decodeNat (encodeNat b.length) < decodeNat (afterFrame ctx))
    then [false] else [true, true, false]
  have hbody : IsPolyTime fun s => cell (firstFrame s) (afterFrame s) := by
    have hb := polyFirstFrame.comp polyToBin
    have hcond := IsPolyTime.combine Bool.and
      (polyNotB (polyNatLt hb (polyAfterFrame.comp polyFirstFrame)))
      (polyNatLt hb (polyAfterFrame.comp polyAfterFrame))
    exact polyIte hcond (polyConst [false]) (polyConst [true, true, false])
  have h := polyTabulate hN (polyPack hlo hhi) (f := cell) hbody
  convert h using 2 with s
  simp only [row3Bits, cell, firstFrame_delimit, afterFrame_delimit, List.length_replicate]

private theorem row3Bits_eq (N p : ℕ) :
    row3Bits (unary N) (encodeNat p) (encodeNat (p + 3)) = bitEncode (row3 N p) := by
  rw [row3Bits, unary, List.length_replicate, row3, bitEncode_eq_flatMap, List.flatMap_map]
  apply List.flatMap_congr
  intro b _
  simp only [decode_encodeNat]
  by_cases h : p ≤ b ∧ b < p + 3
  · simp only [show ¬ (b < p) by omega, decide_false, Bool.not_false, h.2, decide_true,
      Bool.and_self, ite_true, h.1, and_self]
    rfl
  · by_cases h1 : b < p
    · simp only [h1, decide_true, Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false, h]
      rfl
    · simp only [h1, decide_false, Bool.not_false, show ¬ (b < p + 3) by omega, Bool.and_false,
        Bool.false_eq_true, ite_false, and_false]
      rfl

private def selTripsBits : Bits → Bits :=
  scan (fun (_ : Unit) _ => ((), delimit (bitEncode ((0, 1) : ℕ × ℕ)))) (fun _ => []) ()

private theorem selTripsBits_unary (n : ℕ) :
    selTripsBits (unary n) = bitEncode (List.replicate n ((0, 1) : ℕ × ℕ)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [unary, List.replicate_succ, selTripsBits, scan]
    change delimit (bitEncode ((0, 1) : ℕ × ℕ)) ++ selTripsBits (unary n) = _
    rw [ih, List.replicate_succ, bitEncode_cons]

private def repEntryBits (k entry : Bits) : Bits :=
  (List.range k.length).flatMap fun _ => delimit entry

private theorem polyRepEntryBits {k entry : Bits → Bits}
    (hk : IsPolyTime k) (he : IsPolyTime entry) :
    IsPolyTime fun s => repEntryBits (k s) (entry s) :=
  polyTabulate hk he (f := fun _ ctx => delimit ctx) (polyAfterFrame.comp polyDelimit)

private theorem repEntryBits_eq {α : Type} [BitstringEncoding α] (k : ℕ) (a : α) :
    repEntryBits (unary k) (bitEncode a) = bitEncode (List.replicate k a) := by
  unfold repEntryBits unary
  rw [List.length_replicate]
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih, List.replicate_succ']
    simp [bitEncode_eq_flatMap]

private def tripsBits (n m : Bits) : Bits :=
  let n3 := n ++ n ++ n
  let m3 := m ++ m ++ m
  selTripsBits n ++
    ((List.range (false :: m).length).flatMap fun j =>
      repEntryBits n3 (delimit (encodeNat (2 * j + 2)) ++ encodeNat (2 * j + 3))) ++
    repEntryBits m3 (delimit (encodeNat (2 * m.length + 4)) ++ encodeNat (2 * m.length + 5))

private theorem polyTripsBits {n m : Bits → Bits} (hn : IsPolyTime n) (hm : IsPolyTime m) :
    IsPolyTime fun s => tripsBits (n s) (m s) := by
  have hsel : IsPolyTime selTripsBits := polyScan _ _ _
  have hn3 := polyAppend (polyAppend hn hn) hn
  have hm3 := polyAppend (polyAppend hm hm) hm
  let layer (j ctx : Bits) : Bits :=
    repEntryBits ctx
      (delimit (encodeNat ([false, false] ++ (j ++ j)).length) ++
        encodeNat ([false, false, false] ++ (j ++ j)).length)
  have hlayer : IsPolyTime fun s => layer (firstFrame s) (afterFrame s) := by
    have h2j := polyAppend polyFirstFrame polyFirstFrame
    have hj2 := (polyAppend (polyConst [false, false]) h2j).comp polyToBin
    have hj3 := (polyAppend (polyConst [false, false, false]) h2j).comp polyToBin
    exact polyRepEntryBits polyAfterFrame (polyPack hj2 hj3)
  have hmid := polyTabulate (polyAppend (polyConst [false]) hm) hn3 (f := layer) hlayer
  have h2m := polyAppend hm hm
  have hm4 := (polyAppend (polyConst [false, false, false, false]) h2m).comp polyToBin
  have hm5 := (polyAppend (polyConst [false, false, false, false, false]) h2m).comp polyToBin
  have htail := polyRepEntryBits hm3 (polyPack hm4 hm5)
  have hall := polyAppend (polyAppend (hn.comp hsel) hmid) htail
  convert hall using 2 with s
  simp only [tripsBits, layer, Function.comp_apply, List.length_append, List.length_cons,
    List.length_nil, List.length_replicate,
    show 0 + 1 + (m s).length = (m s).length + 1 by omega,
    show ∀ k : ℕ, 2 + (k + k) = 2 * k + 2 by intro; omega,
    show ∀ k : ℕ, 3 + (k + k) = 2 * k + 3 by intro; omega,
    show ∀ k : ℕ, 4 + (k + k) = 2 * k + 4 by intro; omega,
    show ∀ k : ℕ, 5 + (k + k) = 2 * k + 5 by intro; omega]

private theorem tripsBits_eq (n m : ℕ) :
    tripsBits (unary n) (unary m) = bitEncode (tripsOf n m) := by
  dsimp only [tripsBits]
  rw [unary_three, unary_three, selTripsBits_unary,
    show (false :: unary m).length = m + 1 by simp [unary],
    show (unary m).length = m by simp [unary]]
  have hmid : ((List.range (m + 1)).flatMap fun j =>
      repEntryBits (unary (3 * n)) (delimit (encodeNat (2 * j + 2)) ++ encodeNat (2 * j + 3))) =
      bitEncode ((List.range (m + 1)).flatMap fun j =>
        List.replicate (3 * n) (2 * j + 2, 2 * j + 3)) := by
    rw [bitEncode_eq_flatMap, List.flatMap_assoc]
    apply List.flatMap_congr
    intro j _
    rw [← bitEncode_eq_flatMap]
    exact repEntryBits_eq (3 * n) (2 * j + 2, 2 * j + 3)
  rw [hmid, show delimit (encodeNat (2 * m + 4)) ++ encodeNat (2 * m + 5) =
    bitEncode ((2 * m + 4, 2 * m + 5) : ℕ × ℕ) from rfl, repEntryBits_eq, tripsOf]
  simp only [bitEncode_eq_flatMap, List.flatMap_append]

private def wireRowsForLayer (N n layerBase confBase uBin vBin : Bits) : Bits :=
  (List.range n.length).flatMap fun i =>
    let b0 := layerBase.length + 3 * i
    let hit := decide (decodeNat (encodeNat i) = decodeNat uBin) ||
      decide (decodeNat (encodeNat i) = decodeNat vBin)
    let c0 := confBase.length
    delimit (row2Bits N (encodeNat b0) (if hit then encodeNat c0 else encodeNat b0)) ++
      delimit (row2Bits N (encodeNat (b0 + 1))
        (if hit then encodeNat (c0 + 1) else encodeNat (b0 + 1))) ++
      delimit (row2Bits N (encodeNat (b0 + 2))
        (if hit then encodeNat (c0 + 2) else encodeNat (b0 + 2)))

private theorem polyWireRowsForLayer {N n lb cb uB vB : Bits → Bits}
    (hN : IsPolyTime N) (hn : IsPolyTime n) (hlb : IsPolyTime lb) (hcb : IsPolyTime cb)
    (huB : IsPolyTime uB) (hvB : IsPolyTime vB) :
    IsPolyTime fun s => wireRowsForLayer (N s) (n s) (lb s) (cb s) (uB s) (vB s) := by
  let ctx := polyPack hN (polyPack hlb (polyPack hcb (polyPack huB hvB)))
  let body (gi c : Bits) : Bits :=
    let gN := firstFrame c
    let r1 := afterFrame c
    let glb := firstFrame r1
    let r2 := afterFrame r1
    let gcb := firstFrame r2
    let r3 := afterFrame r2
    let guB := firstFrame r3
    let gvB := afterFrame r3
    let gb0 := glb ++ (gi ++ gi ++ gi)
    let gb1 := [false] ++ gb0
    let gb2 := [false, false] ++ gb0
    let gc0 := gcb
    let gc1 := [false] ++ gc0
    let gc2 := [false, false] ++ gc0
    let hhit := decide (decodeNat (encodeNat gi.length) = decodeNat guB) ||
      decide (decodeNat (encodeNat gi.length) = decodeNat gvB)
    delimit (row2Bits gN (encodeNat gb0.length)
        (if hhit then encodeNat gc0.length else encodeNat gb0.length)) ++
      delimit (row2Bits gN (encodeNat gb1.length)
        (if hhit then encodeNat gc1.length else encodeNat gb1.length)) ++
      delimit (row2Bits gN (encodeNat gb2.length)
        (if hhit then encodeNat gc2.length else encodeNat gb2.length))
  have hbody : IsPolyTime fun s => body (firstFrame s) (afterFrame s) := by
    have gN := polyAfterFrame.comp polyFirstFrame
    have r1 := polyAfterFrame.comp polyAfterFrame
    have glb := r1.comp polyFirstFrame
    have r2 := r1.comp polyAfterFrame
    have gcb := r2.comp polyFirstFrame
    have r3 := r2.comp polyAfterFrame
    have guB := r3.comp polyFirstFrame
    have gvB := r3.comp polyAfterFrame
    have gi := polyFirstFrame
    have gi3 := polyAppend (polyAppend gi gi) gi
    have gb0 := polyAppend glb gi3
    have gb1 := polyAppend (polyConst [false]) gb0
    have gb2 := polyAppend (polyConst [false, false]) gb0
    have gc0 := gcb
    have gc1 := polyAppend (polyConst [false]) gc0
    have gc2 := polyAppend (polyConst [false, false]) gc0
    have hhit := IsPolyTime.combine Bool.or
      (polyNatEq (gi.comp polyToBin) guB) (polyNatEq (gi.comp polyToBin) gvB)
    have r0 := (polyRow2Bits gN (gb0.comp polyToBin)
      (polyIte hhit (gc0.comp polyToBin) (gb0.comp polyToBin))).comp polyDelimit
    have r1' := (polyRow2Bits gN (gb1.comp polyToBin)
      (polyIte hhit (gc1.comp polyToBin) (gb1.comp polyToBin))).comp polyDelimit
    have r2' := (polyRow2Bits gN (gb2.comp polyToBin)
      (polyIte hhit (gc2.comp polyToBin) (gb2.comp polyToBin))).comp polyDelimit
    exact polyAppend (polyAppend r0 r1') r2'
  have h := polyTabulate hn ctx (f := body) hbody
  convert h using 2 with s
  simp only [wireRowsForLayer, body, firstFrame_delimit, afterFrame_delimit,
    List.length_append, List.length_cons, List.length_nil, List.length_replicate]
  apply List.flatMap_congr
  intro i _
  have e0 : (lb s).length + (i + i + i) = (lb s).length + 3 * i := by omega
  have e1 : 0 + 1 + ((lb s).length + 3 * i) = (lb s).length + 3 * i + 1 := by omega
  have e2 : 0 + 1 + 1 + ((lb s).length + 3 * i) = (lb s).length + 3 * i + 2 := by omega
  have ec1 : 0 + 1 + (cb s).length = (cb s).length + 1 := by omega
  have ec2 : 0 + 1 + 1 + (cb s).length = (cb s).length + 2 := by omega
  rw [e0, e1, e2, ec1, ec2]

private def costBits (N n m eb ef : Bits) : Bits :=
  let n3 := n ++ n ++ n
  let m3 := m ++ m ++ m
  let sel := (List.range n.length).flatMap fun i =>
    delimit (row3Bits N (encodeNat (n.length + 3 * i)) (encodeNat (n.length + 3 * i + 3)))
  let mid := (List.range m.length).flatMap fun j =>
    let uB := encodeNat (frameAt (encodeNat (2 * j)) ef).length
    let vB := encodeNat (frameAt (encodeNat (2 * j + 1)) ef).length
    let lb := n ++ unaryMul (false :: unary j) n3
    let cb := eb ++ unary j ++ unary j ++ unary j
    wireRowsForLayer N n lb cb uB vB
  let tail := repEntryBits (n3 ++ m3) (allOnesBits N)
  sel ++ mid ++ tail

private theorem polyCostBits {N n m eb ef : Bits → Bits}
    (hN : IsPolyTime N) (hn : IsPolyTime n) (hm : IsPolyTime m)
    (heb : IsPolyTime eb) (hef : IsPolyTime ef) :
    IsPolyTime fun s => costBits (N s) (n s) (m s) (eb s) (ef s) := by
  have hn3 := polyAppend (polyAppend hn hn) hn
  have hm3 := polyAppend (polyAppend hm hm) hm
  have hones : IsPolyTime allOnesBits := polyScan _ _ _
  have hsel : IsPolyTime fun s => (List.range (n s).length).flatMap fun i =>
      delimit (row3Bits (N s) (encodeNat ((n s).length + 3 * i))
        (encodeNat ((n s).length + 3 * i + 3))) := by
    let sBody (gi c : Bits) : Bits :=
      let gN := firstFrame c
      let gn := afterFrame c
      let gp := gn ++ (gi ++ gi ++ gi)
      let gp3 := [false, false, false] ++ gp
      delimit (row3Bits gN (encodeNat gp.length) (encodeNat gp3.length))
    have hsBody : IsPolyTime fun s => sBody (firstFrame s) (afterFrame s) := by
      have gi := polyFirstFrame
      have gN := polyAfterFrame.comp polyFirstFrame
      have gn := polyAfterFrame.comp polyAfterFrame
      have gp := polyAppend gn (polyAppend (polyAppend gi gi) gi)
      have gp3 := polyAppend (polyConst [false, false, false]) gp
      exact (polyRow3Bits gN (gp.comp polyToBin) (gp3.comp polyToBin)).comp polyDelimit
    have h := polyTabulate hn (polyPack hN hn) (f := sBody) hsBody
    convert h using 2 with s
    simp only [sBody, firstFrame_delimit, afterFrame_delimit, List.length_append,
      List.length_cons, List.length_nil, List.length_replicate]
    apply List.flatMap_congr
    intro i _
    rw [show (n s).length + (i + i + i) = (n s).length + 3 * i by omega,
      show 3 + ((n s).length + 3 * i) = (n s).length + 3 * i + 3 by omega]
  have hmid : IsPolyTime fun s => (List.range (m s).length).flatMap fun j =>
      let uB := encodeNat (frameAt (encodeNat (2 * j)) (ef s)).length
      let vB := encodeNat (frameAt (encodeNat (2 * j + 1)) (ef s)).length
      let lb := n s ++ unaryMul (false :: unary j) (n s ++ n s ++ n s)
      let cb := eb s ++ unary j ++ unary j ++ unary j
      wireRowsForLayer (N s) (n s) lb cb uB vB := by
    let ctx := polyPack hN (polyPack hn (polyPack heb hef))
    let mBody (gj c : Bits) : Bits :=
      let gN := firstFrame c
      let r1 := afterFrame c
      let gn := firstFrame r1
      let r2 := afterFrame r1
      let geb := firstFrame r2
      let gef := afterFrame r2
      let gn3 := gn ++ gn ++ gn
      let g2j := gj ++ gj
      let guB := encodeNat (frameAt (encodeNat g2j.length) gef).length
      let gvB := encodeNat (frameAt (encodeNat ([false] ++ g2j).length) gef).length
      let glb := gn ++ unaryMul ([false] ++ gj) gn3
      let gcb := geb ++ gj ++ gj ++ gj
      wireRowsForLayer gN gn glb gcb guB gvB
    have hmBody : IsPolyTime fun s => mBody (firstFrame s) (afterFrame s) := by
      have gj := polyFirstFrame
      have gN := polyAfterFrame.comp polyFirstFrame
      have r1 := polyAfterFrame.comp polyAfterFrame
      have gn := r1.comp polyFirstFrame
      have r2 := r1.comp polyAfterFrame
      have geb := r2.comp polyFirstFrame
      have gef := r2.comp polyAfterFrame
      have gn3 := polyAppend (polyAppend gn gn) gn
      have g2j := polyAppend gj gj
      have guB := (polyFrameAt (g2j.comp polyToBin) gef).comp polyToBin
      have gvB :=
        (polyFrameAt ((polyAppend (polyConst [false]) g2j).comp polyToBin) gef).comp polyToBin
      have glb := polyAppend gn (polyUnaryMul (polyAppend (polyConst [false]) gj) gn3)
      have gcb := polyAppend (polyAppend (polyAppend geb gj) gj) gj
      exact polyWireRowsForLayer gN gn glb gcb guB gvB
    have h := polyTabulate hm ctx (f := mBody) hmBody
    convert h using 2 with s
    simp only [mBody, firstFrame_delimit, afterFrame_delimit, List.length_append,
      List.length_cons, List.length_nil, List.length_replicate, unary]
    apply List.flatMap_congr
    intro j _
    rw [show j + j = 2 * j by omega, show 1 + 2 * j = 2 * j + 1 by omega]
    rfl
  have htail := polyRepEntryBits (polyAppend hn3 hm3) (hN.comp hones)
  exact polyAppend (polyAppend hsel hmid) htail

private theorem costBits_eq (n : ℕ) (es : List (ℕ × ℕ)) :
    costBits (unary (numV n es.length)) (unary n) (unary es.length)
      (unary (edgeBase n es.length)) (eFrames (encodeE n es)) = bitEncode (costOf n es) := by
  let m := es.length
  let N := numV n m
  have hsel : ((List.range (unary n).length).flatMap fun i =>
      delimit (row3Bits (unary N) (encodeNat ((unary n).length + 3 * i))
        (encodeNat ((unary n).length + 3 * i + 3)))) =
      bitEncode ((List.range n).map fun i => row3 N (n + 3 * i)) := by
    rw [bitEncode_eq_flatMap, List.flatMap_map]
    simp only [unary, List.length_replicate]
    apply List.flatMap_congr
    intro i _
    exact congrArg delimit (row3Bits_eq N (n + 3 * i))
  have hmid : ((List.range (unary m).length).flatMap fun j =>
      let uB := encodeNat (frameAt (encodeNat (2 * j)) (eFrames (encodeE n es))).length
      let vB := encodeNat (frameAt (encodeNat (2 * j + 1)) (eFrames (encodeE n es))).length
      let lb := unary n ++ unaryMul (false :: unary j) (unary n ++ unary n ++ unary n)
      let cb := unary (edgeBase n m) ++ unary j ++ unary j ++ unary j
      wireRowsForLayer (unary N) (unary n) lb cb uB vB) =
      bitEncode ((List.range m).flatMap fun j => (List.range n).flatMap fun i =>
        [wireRow n es j i 0, wireRow n es j i 1, wireRow n es j i 2]) := by
    rw [bitEncode_eq_flatMap, List.flatMap_assoc, show (unary m).length = m by simp [unary]]
    apply List.flatMap_congr
    intro j hj
    rw [List.mem_range] at hj
    have hfr := frameAt_eFrames (n := n) hj
    have hlb : (unary n ++ unaryMul (false :: unary j) (unary n ++ unary n ++ unary n)).length =
        n + (j + 1) * (3 * n) := by
      rw [unary_three, show false :: unary j = unary (j + 1) from rfl, unaryMul_eq]
      simp [unary]
    have hcb : (unary (edgeBase n m) ++ unary j ++ unary j ++ unary j).length =
        edgeBase n m + 3 * j := by
      simp [unary]; omega
    rw [List.flatMap_assoc]
    dsimp only [wireRowsForLayer]
    rw [show (unary n).length = n by simp [unary]]
    apply List.flatMap_congr
    intro i _
    rw [hfr.1, hfr.2, show (unary (es.getD j (0, 0)).1).length = (es.getD j (0, 0)).1 by
      simp [unary], show (unary (es.getD j (0, 0)).2).length = (es.getD j (0, 0)).2 by
      simp [unary], hlb, hcb]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, decode_encodeNat]
    have hhit : (decide (i = (es.getD j (0, 0)).1) || decide (i = (es.getD j (0, 0)).2)) =
        decide (i = (es.getD j (0, 0)).1 ∨ i = (es.getD j (0, 0)).2) := by
      by_cases h1 : i = (es.getD j (0, 0)).1 <;>
        by_cases h2 : i = (es.getD j (0, 0)).2 <;> simp [h1, h2]
    rw [hhit]
    have hrow (c : ℕ) :
        row2Bits (unary N) (encodeNat (n + (j + 1) * (3 * n) + 3 * i + c))
          (if decide (i = (es.getD j (0, 0)).1 ∨ i = (es.getD j (0, 0)).2) = true
            then encodeNat (edgeBase n m + 3 * j + c)
            else encodeNat (n + (j + 1) * (3 * n) + 3 * i + c)) =
        bitEncode (wireRow n es j i c) := by
      by_cases hmem : i = (es.getD j (0, 0)).1 ∨ i = (es.getD j (0, 0)).2
      · simp only [hmem, decide_true, ite_true, wireRow, wire, conf]
        exact row2Bits_eq N _ _
      · simp only [hmem, decide_false, Bool.false_eq_true, ite_false, wireRow, wire]
        exact row2Bits_eq N _ _
    have h0 := hrow 0
    have h1 := hrow 1
    have h2 := hrow 2
    simp only [Nat.add_zero] at h0
    rw [h0, h1, h2, List.append_assoc]
  have htail : repEntryBits ((unary n ++ unary n ++ unary n) ++ (unary m ++ unary m ++ unary m))
      (allOnesBits (unary N)) =
      bitEncode (List.replicate (3 * n + 3 * m) (List.replicate N 1)) := by
    rw [unary_three, unary_three, unary_add, allOnesBits_unary, repEntryBits_eq]
  dsimp only [costBits]
  rw [hsel, hmid, htail, costOf]
  simp only [bitEncode_eq_flatMap, List.flatMap_append]
  rfl

private def depotsBits (N n m : Bits) : Bits :=
  let n3 := n ++ n ++ n
  let m3 := m ++ m ++ m
  let wireCount := unaryMul (false :: m) n3
  let o₀ := allOnesBits n ++ wireCount ++ allOnesBits m3
  let e₀ := allOnesBits n ++ (wireCount ++ m3)
  let ones := allOnesBits N
  let d0 := delimit (delimit (encodeNat N.length) ++ (delimit o₀ ++ e₀))
  let d1 := delimit (delimit [] ++ (delimit ones ++ ones))
  let lastBase := n ++ unaryMul m n3
  let blue := (List.range n.length).flatMap fun i =>
    delimit (delimit [true] ++
      (delimit (row2Bits N (encodeNat i) (encodeNat i)) ++
        row3Bits N (encodeNat (lastBase.length + 3 * i))
          (encodeNat (lastBase.length + 3 * i + 3))))
  d0 ++ d1 ++ blue

private theorem polyDepotsBits {N n m : Bits → Bits}
    (hN : IsPolyTime N) (hn : IsPolyTime n) (hm : IsPolyTime m) :
    IsPolyTime fun s => depotsBits (N s) (n s) (m s) := by
  have hones : IsPolyTime allOnesBits := polyScan _ _ _
  have hn3 := polyAppend (polyAppend hn hn) hn
  have hm3 := polyAppend (polyAppend hm hm) hm
  have hwc := polyUnaryMul (polyAppend (polyConst [false]) hm) hn3
  have ho0 := polyAppend (polyAppend (hn.comp hones) hwc) (hm3.comp hones)
  have he0 := polyAppend (hn.comp hones) (polyAppend hwc hm3)
  have hN1 := hN.comp hones
  have hd0 := (polyPack (hN.comp polyToBin) (polyPack ho0 he0)).comp polyDelimit
  have hd1 := (polyPack (polyConst []) (polyPack hN1 hN1)).comp polyDelimit
  have hlb := polyAppend hn (polyUnaryMul hm hn3)
  have hblue : IsPolyTime fun s => (List.range (n s).length).flatMap fun i =>
      delimit (delimit [true] ++
        (delimit (row2Bits (N s) (encodeNat i) (encodeNat i)) ++
          row3Bits (N s) (encodeNat ((n s ++ unaryMul (m s) (n s ++ n s ++ n s)).length + 3 * i))
            (encodeNat ((n s ++ unaryMul (m s) (n s ++ n s ++ n s)).length + 3 * i + 3)))) := by
    let bBody (gi c : Bits) : Bits :=
      let gN := firstFrame c
      let glb := afterFrame c
      let giB := encodeNat gi.length
      let gp := glb ++ (gi ++ gi ++ gi)
      let gp3 := [false, false, false] ++ gp
      delimit (delimit [true] ++
        (delimit (row2Bits gN giB giB) ++ row3Bits gN (encodeNat gp.length) (encodeNat gp3.length)))
    have hbBody : IsPolyTime fun s => bBody (firstFrame s) (afterFrame s) := by
      have gi := polyFirstFrame
      have gN := polyAfterFrame.comp polyFirstFrame
      have glb := polyAfterFrame.comp polyAfterFrame
      have giB := gi.comp polyToBin
      have gp := polyAppend glb (polyAppend (polyAppend gi gi) gi)
      have gp3 := polyAppend (polyConst [false, false, false]) gp
      exact (polyPack (polyConst [true])
        (polyPack (polyRow2Bits gN giB giB)
          (polyRow3Bits gN (gp.comp polyToBin) (gp3.comp polyToBin)))).comp polyDelimit
    have h := polyTabulate hn (polyPack hN hlb) (f := bBody) hbBody
    convert h using 2 with s
    simp only [bBody, firstFrame_delimit, afterFrame_delimit, List.length_append,
      List.length_cons, List.length_nil, List.length_replicate]
    apply List.flatMap_congr
    intro i _
    rw [show (n s).length + (unaryMul (m s) (n s ++ n s ++ n s)).length + (i + i + i) =
      (n s).length + (unaryMul (m s) (n s ++ n s ++ n s)).length + 3 * i by omega,
      show 3 + ((n s).length + (unaryMul (m s) (n s ++ n s ++ n s)).length + 3 * i) =
      (n s).length + (unaryMul (m s) (n s ++ n s ++ n s)).length + 3 * i + 3 by omega]
  exact polyAppend (polyAppend hd0 hd1) hblue

private theorem depotsBits_eq (n m : ℕ) :
    depotsBits (unary (numV n m)) (unary n) (unary m) = bitEncode (depotsOf n m) := by
  let N := numV n m
  have hwc : unaryMul (false :: unary m) (unary (3 * n)) = unary ((m + 1) * (3 * n)) :=
    unaryMul_eq (m + 1) (3 * n)
  have ho0 : allOnesBits (unary n) ++ unary ((m + 1) * (3 * n)) ++ allOnesBits (unary (3 * m)) =
      bitEncode (List.replicate n 1 ++ List.replicate ((m + 1) * (3 * n)) 0 ++
        List.replicate (3 * m) 1) := by
    rw [allOnesBits_unary, allOnesBits_unary, unary_eq_bitEncode_zeros]
    simp only [bitEncode_eq_flatMap, List.flatMap_append]
  have he0 : allOnesBits (unary n) ++ (unary ((m + 1) * (3 * n)) ++ unary (3 * m)) =
      bitEncode (List.replicate n 1 ++ List.replicate ((m + 1) * (3 * n) + 3 * m) 0) := by
    rw [allOnesBits_unary, unary_add, unary_eq_bitEncode_zeros]
    simp only [bitEncode_eq_flatMap, List.flatMap_append]
  have hlb : (unary n ++ unaryMul (unary m) (unary (3 * n))).length = n + m * (3 * n) := by
    rw [unaryMul_eq]
    simp [unary]
  dsimp only [depotsBits]
  rw [unary_three, unary_three, hwc, ho0, he0, allOnesBits_unary, hlb,
    show (unary N).length = N by simp [unary],
    show (unary n).length = n by simp [unary]]
  unfold depotsOf
  rw [bitEncode_cons, bitEncode_cons, List.append_assoc]
  congr 1
  congr 1
  rw [bitEncode_eq_flatMap, List.flatMap_map]
  apply List.flatMap_congr
  intro i _
  rw [row2Bits_eq N i i, row3Bits_eq N (n + m * (3 * n) + 3 * i)]
  have h1 : ([true] : Bits) = bitEncode (1 : ℕ) := by decide
  rw [h1]
  rfl

private def reduceFromCol (x : Bits) : Bits :=
  let n := vUnary x
  let m := eUnary x
  let ef := eFrames x
  let n3 := n ++ n ++ n
  let m3 := m ++ m ++ m
  let eb := n ++ unaryMul (false :: m) n3
  let N := eb ++ m3
  delimit (tripsBits n m) ++
    (delimit (repEntryBits N N) ++
      (delimit (costBits N n m eb ef) ++
        (delimit (depotsBits N n m) ++ [])))

private theorem polyReduceFromCol : IsPolyTime reduceFromCol := by
  have hn : IsPolyTime vUnary := polyScan _ _ _
  have hm : IsPolyTime eUnary := polyScan _ _ _
  have hef : IsPolyTime eFrames := polyScan _ _ _
  have hn3 := polyAppend (polyAppend hn hn) hn
  have hm3 := polyAppend (polyAppend hm hm) hm
  have heb := polyAppend hn (polyUnaryMul (polyAppend (polyConst [false]) hm) hn3)
  have hN := polyAppend heb hm3
  exact polyPack (polyTripsBits hn hm)
    (polyPack (polyRepEntryBits hN hN)
      (polyPack (polyCostBits hN hn hm heb hef)
        (polyPack (polyDepotsBits hN hn hm) (polyConst []))))

private theorem reduceFromCol_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    reduceFromCol (encodeE n es) = bitEncode (target n es) := by
  let m := es.length
  have heb : unary n ++ unaryMul (false :: unary m) (unary (3 * n)) = unary (edgeBase n m) := by
    rw [show false :: unary m = unary (m + 1) from rfl, unaryMul_eq, unary_add]
    rfl
  have hN : unary (edgeBase n m) ++ unary (3 * m) = unary (numV n m) := by
    rw [unary_add]
    rfl
  have htheta : repEntryBits (unary (numV n m)) (unary (numV n m)) = bitEncode (thetaOf n m) := by
    rw [thetaOf, ← repEntryBits_eq, ← unary_eq_bitEncode_zeros]
  dsimp only [reduceFromCol]
  rw [vUnary_encodeE, eUnary_encodeE, unary_three, unary_three, heb, hN, tripsBits_eq, htheta,
    costBits_eq, depotsBits_eq]
  rfl

/-- **SAT reduces to MULTIPLE-DEPOT VEHICLE SCHEDULING.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Bertossi, Carraresi and Gallo (1987); Olariu and Frăsinaru
(2020). -/
public theorem satDec_polyManyOneRed_multipleDepotVehicleScheduling :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec multipleDepotVehicleSchedulingDec := by
  refine ⟨reduceFromCol ∘ reduceCol, isPolyTime_reduceCol.comp polyReduceFromCol, fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  have hr : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, hx, reduceFromCol_encodeE,
    Bool.eq_iff_iff, col3Dec_encodeE_eq_true, and_iff_right hr, target_iff hb]

end MetaMathlibExt.Complexity.NPComplete.MultipleDepotVehicleScheduling
