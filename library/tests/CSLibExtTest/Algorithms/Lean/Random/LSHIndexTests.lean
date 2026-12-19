/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Random.LSHIndex
import Mathlib.Tactic.NormNum

/-!
# Tests for the locality-sensitive hashing index

* With the cutoff `0` the index answers nothing, and every answer it gives is a point of `P`
  within distance `c * r` of the query.
* A query that is itself the only point of `P` is found by one table with a constant hash, and
  that answer is a valid approximate near-neighbour response.
* The standard parameters for one point with `p₁ = 1/2` and `p₂ = 1/4`: `ρ = 1/2`, `k = 0` and
  `L = 2`. The standard index then finds the query when it is the only point.
* The filter and the cutoff matter: for the points `2` and `10` of the real line and the query
  `0`, with two tables in which `0` collides only with `10` and only with `2` respectively, the
  near point `2` comes second. So the index answers nothing with the cutoff `1` and finds `2`
  with the cutoff `2`.
-/

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.LocalitySensitiveHashing

variable {Ω X Y : Type*}

-- With the cutoff `0` the index answers nothing.
example [MetricSpace X] [DecidableEq Y] (g : Ω → X → Y) {L : ℕ} (r c : ℝ) (P : Finset X)
    (ω : Fin L → Ω) (q : X) : lshQuery g 0 r c P ω q = none := by
  simp [lshQuery]

-- Every answer is within distance `c * r` of the query.
example [MetricSpace X] [DecidableEq Y] (g : Ω → X → Y) {L : ℕ} (T : ℕ) (r c : ℝ)
    (P : Finset X) (ω : Fin L → Ω) (q : X) (p : ↥P) (h : lshQuery g T r c P ω q = some p) :
    dist q (p : X) ≤ c * r := by
  simpa using List.find?_some h

-- A query that is the only point of `P` is found as soon as there are a table and a candidate
-- to look at.
private theorem lshQuery_singleton [MetricSpace X] [DecidableEq Y] (g : Ω → X → Y) {L T : ℕ}
    (hL : 0 < L) (hT : 0 < T) (q : X) (r c : ℝ) (hrc : 0 ≤ c * r) (ω : Fin L → Ω) :
    lshQuery g T r c {q} ω q = some ⟨q, Finset.mem_singleton_self q⟩ := by
  have ha : ({q} : Finset X).attach = {⟨q, Finset.mem_singleton_self q⟩} :=
    Finset.eq_singleton_iff_unique_mem.2
      ⟨Finset.mem_attach _ _, fun x _ => Subtype.ext (Finset.mem_singleton.1 x.2)⟩
  have hl : ({q} : Finset X).attach.toList = [⟨q, Finset.mem_singleton_self q⟩] := by
    rw [ha, Finset.toList_singleton]
  obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  obtain ⟨T', rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
  simp [lshQuery, hl, hrc, List.finRange_succ]

-- That answer is a valid approximate near-neighbour response.
example [MetricSpace X] (q : X) (r : Set.Ioi (0 : ℝ)) (c : Set.Ioi (1 : ℝ)) :
    IsApproximateNearNeighborResponse {q} r c q
      (lshQuery (fun (_ : Unit) (_ : X) => ()) 1 r c {q} (fun _ : Fin 1 => ()) q) := by
  have hr := r.2
  have hc := c.2
  have hrc : 0 ≤ (c : ℝ) * r := by
    simp only [Set.mem_Ioi] at hr hc
    positivity
  rw [lshQuery_singleton _ one_pos one_pos q r c hrc]
  exact fun _ => ⟨⟨q, Finset.mem_singleton_self q⟩, rfl, by simpa using hrc⟩

-- The standard parameters for one point with `p₁ = 1/2` and `p₂ = 1/4`.
example : lshRho (1 / 2) (1 / 4) = 1 / 2 := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  simp only [lshRho, one_div, inv_inv]
  rw [h4]
  field_simp

example : lshK 1 (1 / 4) = 0 := by
  simp [lshK]

example : lshL 1 (1 / 2) (1 / 4) = 2 := by
  simp [lshL]

-- The standard index finds the query when it is the only point.
example [MetricSpace X] [DecidableEq Y] (h : Ω → X → Y) (q : X) (r c : ℝ) (hrc : 0 ≤ c * r)
    (ω : Fin (lshL ({q} : Finset X).card (1 / 2) (1 / 4)) →
      Fin (lshK ({q} : Finset X).card (1 / 4)) → Ω) :
    lshIndexQuery h (1 / 2) (1 / 4) r c {q} ω q = some ⟨q, Finset.mem_singleton_self q⟩ := by
  have hL : 0 < lshL ({q} : Finset X).card (1 / 2) (1 / 4) := by
    rw [Finset.card_singleton]
    simp [lshL]
  exact lshQuery_singleton _ hL (by omega) q r c hrc ω

/-! ### Two points and two tables -/

-- A list without repeats whose elements all equal `a`, and which contains `a`, is `[a]`.
private theorem eq_singleton_of_nodup {α : Type*} {l : List α} {a : α} (hl : l.Nodup)
    (ha : a ∈ l) (h : ∀ x ∈ l, x = a) : l = [a] := by
  match l, hl, ha, h with
  | [], _, ha, _ => simp at ha
  | x :: t, hl, _, h =>
    have hx : x = a := h x List.mem_cons_self
    cases t with
    | nil => rw [hx]
    | cons y t' =>
      have hy : y = a := h y (by simp)
      exact absurd (by rw [hx, ← hy]; exact List.mem_cons_self : x ∈ y :: t')
        (List.nodup_cons.1 hl).1

-- Table `false` lets the query `0` collide with the points other than `2`, table `true` with the
-- points other than `10`.
private noncomputable def twoTables : Bool → ℝ → Bool := fun b x =>
  if b then decide (x ≠ 10) else decide (x ≠ 2)

private noncomputable def twoPoints : Finset ℝ := {2, 10}

private theorem mem_twoPoints {x : ℝ} : x ∈ twoPoints ↔ x = 2 ∨ x = 10 := by
  simp [twoPoints]

private theorem two_mem : (2 : ℝ) ∈ twoPoints := mem_twoPoints.2 (Or.inl rfl)

private theorem ten_mem : (10 : ℝ) ∈ twoPoints := mem_twoPoints.2 (Or.inr rfl)

-- The candidates of table `false` are `[10]`.
private theorem candidates_false :
    (twoPoints.attach.toList.filter fun p : ↥twoPoints =>
      twoTables false (p : ℝ) = twoTables false 0) = [⟨10, ten_mem⟩] := by
  refine eq_singleton_of_nodup ((Finset.nodup_toList _).filter _) ?_ fun x hx => ?_
  · simp [twoTables]
  · obtain ⟨hx1, hx2⟩ := List.mem_filter.1 hx
    have hx2 : (x : ℝ) ≠ 2 := by simpa [twoTables] using hx2
    rcases mem_twoPoints.1 x.2 with h | h
    · exact absurd h hx2
    · exact Subtype.ext h

-- The candidates of table `true` are `[2]`.
private theorem candidates_true :
    (twoPoints.attach.toList.filter fun p : ↥twoPoints =>
      twoTables true (p : ℝ) = twoTables true 0) = [⟨2, two_mem⟩] := by
  refine eq_singleton_of_nodup ((Finset.nodup_toList _).filter _) ?_ fun x hx => ?_
  · simp [twoTables]
  · obtain ⟨hx1, hx2⟩ := List.mem_filter.1 hx
    have hx2 : (x : ℝ) ≠ 10 := by simpa [twoTables] using hx2
    rcases mem_twoPoints.1 x.2 with h | h
    · exact Subtype.ext h
    · exact absurd h hx2

-- The candidates over both tables, in order.
private theorem candidates :
    ((List.finRange 2).flatMap fun j => twoPoints.attach.toList.filter fun p : ↥twoPoints =>
      twoTables (![false, true] j) (p : ℝ) = twoTables (![false, true] j) 0) =
      [⟨10, ten_mem⟩, ⟨2, two_mem⟩] := by
  have h0 : (twoPoints.attach.toList.filter fun p : ↥twoPoints =>
      twoTables (![false, true] 0) (p : ℝ) = twoTables (![false, true] 0) 0) =
      [⟨10, ten_mem⟩] := candidates_false
  have h1 : (twoPoints.attach.toList.filter fun p : ↥twoPoints =>
      twoTables (![false, true] 1) (p : ℝ) = twoTables (![false, true] 1) 0) =
      [⟨2, two_mem⟩] := candidates_true
  simp only [List.finRange_succ, List.finRange_zero, List.flatMap_cons, List.flatMap_nil,
    List.map_cons, List.map_nil, Fin.succ_zero_eq_one]
  rw [h0, h1]
  rfl

-- With the cutoff `1` only the far point `10` is examined, so there is no answer.
example : lshQuery twoTables 1 1 3 twoPoints ![false, true] 0 = none := by
  simp only [lshQuery, candidates]
  norm_num [Real.dist_eq]

-- With the cutoff `2` the near point `2` is examined and returned.
example : lshQuery twoTables 2 1 3 twoPoints ![false, true] 0 = some ⟨2, two_mem⟩ := by
  simp only [lshQuery, candidates]
  norm_num [Real.dist_eq]
