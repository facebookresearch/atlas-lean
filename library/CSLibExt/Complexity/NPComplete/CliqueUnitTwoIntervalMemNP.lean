/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CliqueUnitTwoIntervalDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Algebra.Order.Floor.Ring

/-!
# CLIQUE on unit 2-interval graphs belongs to NP

This module proves `cliqueUnitTwoInterval_mem_NP`: CLIQUE on unit 2-interval graphs belongs to
`Cslib.Complexity.NP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CliqueUnitTwoInterval

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open UnitTwoIntervalGraphRecognition (IsUnitTwoIntervalGraph)
open GraphColoring.Verification (ok)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

-- A certificate for an instance `(n, E, K)` is a tuple `(C, Q, D, L)`: colors for the endpoints
-- of every edge of `E` (the GRAPH COLORING certificate `GraphColoring.Verification.ok` with `n`
-- colors, which certifies that `E` is a simple edge list), a list `Q` of the `K` vertices of a
-- clique, a scale `D > 0`, and rows `(v, (a₀, b₀), (a₁, b₁))` giving each edge endpoint `v` the
-- two closed intervals `[a₀ / D, b₀ / D]` and `[a₁ / D, b₁ / D]`, with `aⱼ + D = bⱼ`. Vertices
-- that are no edge endpoint get no row.

-- Unfolding the definitions of `CliqueUnitTwoIntervalDefs` and of
-- `UnitTwoIntervalGraphRecognitionDefs`.
private theorem isUnitTwoIntervalGraph_def {n : ℕ} (H : SimpleGraph (Fin n)) :
    IsUnitTwoIntervalGraph H ↔ ∃ l : Fin n → Fin 2 → ℝ,
      (∀ v, Set.Icc (l v 0) (l v 0 + 1) ∩ Set.Icc (l v 1) (l v 1 + 1) = ∅) ∧
        ∀ u v, u ≠ v →
          (H.Adj u v ↔
            ((⋃ j, Set.Icc (l u j) (l u j + 1)) ∩
              (⋃ j, Set.Icc (l v j) (l v j + 1))).Nonempty) :=
  Iff.rfl

private theorem graph_def (i : CliqueUnitTwoIntervalInstance) :
    Graph i = Cslib.Complexity.Karp.edgeGraph i.1 i.2.1 :=
  rfl

private theorem wellFormed_def (i : CliqueUnitTwoIntervalInstance) :
    WellFormed i ↔
      (i.2.1.Nodup ∧ ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.1) ∧
        0 < i.2.2 ∧ i.2.2 ≤ i.1 ∧ IsUnitTwoIntervalGraph (Graph i) :=
  Iff.rfl

private theorem cliqueUnitTwoIntervalFeasible_def (i : CliqueUnitTwoIntervalInstance) :
    CliqueUnitTwoIntervalFeasible i ↔
      ∃ S : Finset (Fin i.1), i.2.2 ≤ S.card ∧ (Graph i).IsClique (S : Set (Fin i.1)) :=
  Iff.rfl

open Classical in
private theorem cliqueUnitTwoIntervalDec_def (x : List Bool) :
    cliqueUnitTwoIntervalDec x =
      match bitDecode (α := CliqueUnitTwoIntervalInstance) x with
      | some i => decide (WellFormed i ∧ CliqueUnitTwoIntervalFeasible i)
      | none => false :=
  rfl

private abbrev Edge := ℕ × ℕ

-- A closed interval `[a, b]`, in units of `1 / D`.
private abbrev Iv := ℕ × ℕ

-- A vertex and its two intervals.
private abbrev Row := ℕ × Iv × Iv

-- Edge colors, clique vertices, scale, rows.
private abbrev Cert := List Edge × List ℕ × ℕ × List Row

/-! ### The decoded check -/

private def joinsEdge (u v : ℕ) (e : Edge) : Bool :=
  decide (e.1 = u) && decide (e.2 = v) || decide (e.1 = v) && decide (e.2 = u)

private def meet (p q : Iv) : Bool := !decide (p.2 < q.1) && !decide (q.2 < p.1)

private def cross (x y : Row) : Bool :=
  meet x.2.1 y.2.1 || meet x.2.1 y.2.2 || meet x.2.2 y.2.1 || meet x.2.2 y.2.2

private def rowOk (D : ℕ) (E : List Edge) (L : List Row) (x : Row) : Bool :=
  decide (x.2.1.1 + D = x.2.1.2) && decide (x.2.2.1 + D = x.2.2.2) &&
    (decide (x.2.1.2 < x.2.2.1) || decide (x.2.2.2 < x.2.1.1)) &&
    L.all fun y => decide (x.1 = y.1) || (cross x y == E.any (joinsEdge x.1 y.1))

private def covered (L : List Row) (e : Edge) : Bool :=
  L.any (fun x => decide (x.1 = e.1)) && L.any (fun x => decide (x.1 = e.2))

private def check (n K : ℕ) (E C : List Edge) (Q : List ℕ) (D : ℕ) (L : List Row) : Bool :=
  ok n n E C && !decide (K = 0) && !decide (n < K) && decide Q.Nodup &&
    Q.all (fun q => decide (q < n)) && decide (Q.length = K) &&
    Q.all (fun p => Q.all fun q => decide (p = q) || E.any (joinsEdge p q)) &&
    !decide (D = 0) && E.all (covered L) && L.all (rowOk D E L)

private theorem check_iff (n K : ℕ) (E C : List Edge) (Q : List ℕ) (D : ℕ) (L : List Row) :
    check n K E C Q D L = true ↔ ok n n E C = true ∧ 0 < K ∧ K ≤ n ∧ Q.Nodup ∧
      (∀ q ∈ Q, q < n) ∧ Q.length = K ∧
      (∀ p ∈ Q, ∀ q ∈ Q, p = q ∨ E.any (joinsEdge p q) = true) ∧ 0 < D ∧
      (∀ e ∈ E, covered L e = true) ∧ ∀ x ∈ L, rowOk D E L x = true := by
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, not_lt, and_assoc,
    Nat.pos_iff_ne_zero]

private theorem any_joinsEdge (E : List Edge) (u v : ℕ) :
    E.any (joinsEdge u v) = true ↔ (u, v) ∈ E ∨ (v, u) ∈ E := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨⟨a, b⟩, he, h⟩
    simp only [joinsEdge, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [Or.inl he, Or.inr he]
  · rintro (h | h)
    · exact ⟨_, h, by simp [joinsEdge]⟩
    · exact ⟨_, h, by simp [joinsEdge]⟩

private theorem edgeGraph_adj_iff {n : ℕ} {E : List Edge} {u v : Fin n} (huv : u ≠ v) :
    (Cslib.Complexity.Karp.edgeGraph n E).Adj u v ↔ (u.1, v.1) ∈ E ∨ (v.1, u.1) ∈ E :=
  and_iff_right huv

-- Intervals of length `D` starting at `p` and `q` meet exactly when `p ≤ q + D` and `q ≤ p + D`.
private def near (D p q : ℕ) : Prop := p ≤ q + D ∧ q ≤ p + D

private theorem cross_iff {D : ℕ} {x y : Row} (hx₁ : x.2.1.1 + D = x.2.1.2)
    (hx₂ : x.2.2.1 + D = x.2.2.2) (hy₁ : y.2.1.1 + D = y.2.1.2) (hy₂ : y.2.2.1 + D = y.2.2.2) :
    cross x y = true ↔ ∃ j k : Fin 2, near D (if j = 0 then x.2.1.1 else x.2.2.1)
      (if k = 0 then y.2.1.1 else y.2.2.1) := by
  simp only [cross, meet, Fin.exists_fin_two, near, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, not_lt, ite_true, Fin.isValue,
    show ((1 : Fin 2) = 0) = False from by decide, ite_false]
  omega

/-! ### Soundness: a unit 2-interval model -/

private theorem real_near {D : ℕ} (hD : 0 < D) (p q : ℕ) :
    (p : ℝ) / D ≤ q / D + 1 ↔ p ≤ q + D := by
  have hD' : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  rw [show (q : ℝ) / D + 1 = ((q + D : ℕ) : ℝ) / D by push_cast; field_simp,
    div_le_div_iff_of_pos_right hD', Nat.cast_le]

private theorem unit_union (a c : Fin 2 → ℝ) :
    ((⋃ j, Set.Icc (a j) (a j + 1)) ∩ (⋃ k, Set.Icc (c k) (c k + 1))).Nonempty ↔
      ∃ j k, a j ≤ c k + 1 ∧ c k ≤ a j + 1 := by
  constructor
  · rintro ⟨t, ht, ht'⟩
    rw [Set.mem_iUnion] at ht ht'
    obtain ⟨j, hj₁, hj₂⟩ := ht
    obtain ⟨k, hk₁, hk₂⟩ := ht'
    exact ⟨j, k, by linarith, by linarith⟩
  · rintro ⟨j, k, h₁, h₂⟩
    refine ⟨max (a j) (c k), Set.mem_iUnion.mpr ⟨j, ?_, ?_⟩, Set.mem_iUnion.mpr ⟨k, ?_, ?_⟩⟩
    · exact le_max_left _ _
    · exact max_le (by linarith) h₂
    · exact le_max_right _ _
    · exact max_le h₁ (by linarith)

private theorem unit_disjoint (a c : ℝ) :
    Set.Icc a (a + 1) ∩ Set.Icc c (c + 1) = ∅ ↔ ¬ (a ≤ c + 1 ∧ c ≤ a + 1) := by
  rw [← Set.not_nonempty_iff_eq_empty, not_iff_not]
  constructor
  · rintro ⟨t, ⟨h₁, h₂⟩, h₃, h₄⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨max a c, ⟨le_max_left _ _, max_le (by linarith) h₂⟩, le_max_right _ _,
      max_le h₁ (by linarith)⟩

-- Every row ends below `far L`.
private def far (L : List Row) : ℕ := (L.map fun x => x.2.1.2 + x.2.2.2).sum + 1

private theorem lt_far {L : List Row} {x : Row} (hx : x ∈ L) :
    x.2.1.2 < far L ∧ x.2.2.2 < far L := by
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun x : Row => x.2.1.2 + x.2.2.2) hx)
  unfold far
  omega

-- The scaled left end of interval `j` of vertex `v`: from its row, else far to the right.
private def start (D : ℕ) (L : List Row) (v : ℕ) (j : Fin 2) : ℕ :=
  match L.find? (fun x => decide (x.1 = v)) with
  | some x => if j = 0 then x.2.1.1 else x.2.2.1
  | none => far L + 4 * (v * D) + if j = 0 then 0 else 2 * D

private theorem model_of_rows {n D : ℕ} {E : List Edge} {L : List Row} (hD : 0 < D)
    (hc : ∀ e ∈ E, covered L e = true) (hr : ∀ x ∈ L, rowOk D E L x = true) :
    IsUnitTwoIntervalGraph (Cslib.Complexity.Karp.edgeGraph n E) := by
  have hrow (x : Row) (hx : x ∈ L) : x.2.1.1 + D = x.2.1.2 ∧ x.2.2.1 + D = x.2.2.2 ∧
      (x.2.1.2 < x.2.2.1 ∨ x.2.2.2 < x.2.1.1) ∧ ∀ y ∈ L, x.1 ≠ y.1 →
        (cross x y = true ↔ (x.1, y.1) ∈ E ∨ (y.1, x.1) ∈ E) := by
    have h := hr x hx
    simp only [rowOk, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, List.all_eq_true,
      beq_iff_eq] at h
    obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := h
    refine ⟨h₁, h₂, h₃, fun y hy hne => ?_⟩
    rw [← any_joinsEdge]
    rcases h₄ y hy with h | h
    · exact absurd h hne
    · rw [h]
  have hfind {v : ℕ} {x : Row} (h : L.find? (fun x => decide (x.1 = v)) = some x) :
      x ∈ L ∧ x.1 = v := ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩
  -- A vertex without a row is no edge endpoint.
  have hlone {v : ℕ} (h : L.find? (fun x => decide (x.1 = v)) = none) (w : ℕ) :
      ¬ ((v, w) ∈ E ∨ (w, v) ∈ E) := by
    have hno (e : Edge) (he : e ∈ E) (hv : e.1 = v ∨ e.2 = v) : False := by
      have h' := hc e he
      simp only [covered, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at h'
      obtain ⟨⟨x, hx, hx₁⟩, ⟨y, hy, hy₁⟩⟩ := h'
      rcases hv with hv | hv
      · exact List.find?_eq_none.mp h x hx (by simp [hx₁, hv])
      · exact List.find?_eq_none.mp h y hy (by simp [hy₁, hv])
    rintro (h' | h')
    · exact hno _ h' (Or.inl rfl)
    · exact hno _ h' (Or.inr rfl)
  -- The two intervals of a vertex are disjoint.
  have hown (v : ℕ) : ¬ near D (start D L v 0) (start D L v 1) := by
    unfold start near
    cases h : L.find? (fun x => decide (x.1 = v)) with
    | none => simp only [ite_true, Fin.isValue, show ((1 : Fin 2) = 0) = False from by decide,
        ite_false]; omega
    | some x =>
      obtain ⟨h₁, h₂, h₃, -⟩ := hrow x (hfind h).1
      simp only [ite_true, Fin.isValue, show ((1 : Fin 2) = 0) = False from by decide, ite_false]
      omega
  -- Distinct vertices have meeting intervals exactly when they are adjacent.
  have hpair (u v : ℕ) (huv : u ≠ v) :
      (∃ j k : Fin 2, near D (start D L u j) (start D L v k)) ↔ (u, v) ∈ E ∨ (v, u) ∈ E := by
    have hfar (w : ℕ) (j : Fin 2) (h : L.find? (fun x => decide (x.1 = w)) = none) :
        far L + 4 * (w * D) ≤ start D L w j ∧ start D L w j ≤ far L + 4 * (w * D) + 2 * D := by
      unfold start
      rw [h]
      by_cases hj : j = 0 <;> simp [hj]
    have hnear (w : ℕ) (x : Row) (j : Fin 2) (h : L.find? (fun x => decide (x.1 = w)) = some x) :
        start D L w j + D < far L := by
      obtain ⟨h₁, h₂, -, -⟩ := hrow x (hfind h).1
      have := lt_far (hfind h).1
      unfold start
      rw [h]
      by_cases hj : j = 0 <;> simp [hj] <;> omega
    cases hu : L.find? (fun x => decide (x.1 = u)) with
    | none =>
      refine iff_of_false ?_ (hlone hu v)
      rintro ⟨j, k, h₁, h₂⟩
      have := hfar u j hu
      cases hv : L.find? (fun x => decide (x.1 = v)) with
      | none =>
        have := hfar v k hv
        rcases Nat.lt_or_gt_of_ne huv with h | h
        · have := Nat.mul_le_mul_right D (Nat.succ_le_of_lt h)
          rw [Nat.succ_mul] at this
          omega
        · have := Nat.mul_le_mul_right D (Nat.succ_le_of_lt h)
          rw [Nat.succ_mul] at this
          omega
      | some y =>
        have := hnear v y k hv
        omega
    | some x =>
      cases hv : L.find? (fun x => decide (x.1 = v)) with
      | none =>
        refine iff_of_false ?_ (fun h => hlone hv u h.symm)
        rintro ⟨j, k, h₁, h₂⟩
        have := hfar v k hv
        have := hnear u x j hu
        omega
      | some y =>
        obtain ⟨hx, hxu⟩ := hfind hu
        obtain ⟨hy, hyv⟩ := hfind hv
        obtain ⟨h₁, h₂, -, h₄⟩ := hrow x hx
        obtain ⟨h₁', h₂', -, -⟩ := hrow y hy
        have h := h₄ y hy (by rw [hxu, hyv]; exact huv)
        rw [cross_iff h₁ h₂ h₁' h₂', hxu, hyv] at h
        rw [← h]
        unfold start
        rw [hu, hv]
  rw [isUnitTwoIntervalGraph_def]
  refine ⟨fun v j => (start D L v j : ℝ) / D, fun v => ?_, fun u v huv => ?_⟩
  · rw [unit_disjoint, real_near hD, real_near hD]
    exact hown v
  · have hne : (u : ℕ) ≠ v := fun h => huv (Fin.ext h)
    rw [edgeGraph_adj_iff huv, unit_union]
    simp only [real_near hD]
    exact (hpair u v hne).symm

private theorem sound {n K D : ℕ} {E C : List Edge} {Q : List ℕ} {L : List Row}
    (h : check n K E C Q D L = true) :
    WellFormed (n, E, K) ∧ CliqueUnitTwoIntervalFeasible (n, E, K) := by
  obtain ⟨hok, hK, hKn, hnd, hlt, hKQ, hpairs, hD, hc, hr⟩ := (check_iff n K E C Q D L).1 h
  obtain ⟨hE₁, hE₂⟩ := (GraphColoring.Verification.sound hok).1
  refine ⟨(wellFormed_def _).2 ⟨⟨hE₁, hE₂⟩, hK, hKn, ?_⟩,
    (cliqueUnitTwoIntervalFeasible_def _).2 ?_⟩
  · rw [graph_def]
    exact model_of_rows hD hc hr
  · let S : Finset (Fin n) := Finset.univ.filter fun v => (v : ℕ) ∈ Q
    have hmap : S.map Fin.valEmbedding = Q.toFinset := by
      ext q
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, S,
        Fin.valEmbedding_apply, List.mem_toFinset]
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact hv
      · intro hq
        exact ⟨⟨q, hlt q hq⟩, hq, rfl⟩
    refine ⟨S, ?_, fun u hu v hv huv => ?_⟩
    · rw [← Finset.card_map, hmap, List.toFinset_card_of_nodup hnd, hKQ]
    · simp only [Finset.coe_filter, Finset.mem_univ, true_and, S] at hu hv
      rw [graph_def, edgeGraph_adj_iff huv]
      rcases hpairs _ hu _ hv with h | h
      · exact absurd (Fin.ext h) huv
      · exact (any_joinsEdge E _ _).1 h

/-! ### Completeness: rounding a real model -/

-- Whether `x ≤ y + 1` depends only on the integer parts and on the order of the fractional parts.
private theorem le_add_one_iff (x y : ℝ) : x ≤ y + 1 ↔
    ⌊x⌋ < ⌊y⌋ + 1 ∨ (⌊x⌋ = ⌊y⌋ + 1 ∧ Int.fract x ≤ Int.fract y) := by
  have hx := Int.floor_add_fract x
  have hy := Int.floor_add_fract y
  have h₁ := Int.fract_nonneg x
  have h₂ := Int.fract_lt_one x
  have h₃ := Int.fract_nonneg y
  have h₄ := Int.fract_lt_one y
  rcases lt_trichotomy ⌊x⌋ (⌊y⌋ + 1) with h | h | h
  · have : (⌊x⌋ : ℝ) + 1 ≤ ⌊y⌋ + 1 := by exact_mod_cast h
    exact iff_of_true (by linarith) (Or.inl h)
  · have : (⌊x⌋ : ℝ) = ⌊y⌋ + 1 := by exact_mod_cast h
    constructor
    · intro hxy
      exact Or.inr ⟨h, by linarith⟩
    · rintro (h' | ⟨-, h'⟩)
      · omega
      · linarith
  · have : (⌊y⌋ : ℝ) + 2 ≤ ⌊x⌋ := by exact_mod_cast (show ⌊y⌋ + 2 ≤ ⌊x⌋ by omega)
    refine iff_of_false (by linarith) ?_
    omega

-- The same shape for scaled natural numbers `D * a + r` with `r < D`.
private theorem scaled_le_iff {D a b r s : ℕ} (hr : r < D) (hs : s < D) :
    D * a + r ≤ D * b + s + D ↔ a < b + 1 ∨ (a = b + 1 ∧ r ≤ s) := by
  rcases lt_trichotomy a (b + 1) with h | h | h
  · have := Nat.mul_le_mul_left D (Nat.le_of_lt_succ h)
    exact iff_of_true (by omega) (Or.inl h)
  · subst h
    rw [Nat.mul_succ]
    omega
  · have := Nat.mul_le_mul_left D (show b + 2 ≤ a by omega)
    rw [Nat.mul_add] at this
    exact iff_of_false (by omega) (by omega)

-- Integer parts, with every gap of two or more between consecutive values shrunk to two.
private def squeeze (T : Finset ℤ) (t : ℤ) : ℕ :=
  2 * (T.filter (· < t)).card - (T.filter fun s => s < t ∧ s + 1 ∈ T).card

private theorem squeeze_step {T : Finset ℤ} {s t : ℤ} (hst : s ≤ t) :
    ∃ a b, (T.filter (· < t)).card = (T.filter (· < s)).card + a ∧
      (T.filter fun r => r < t ∧ r + 1 ∈ T).card =
        (T.filter fun r => r < s ∧ r + 1 ∈ T).card + b ∧
      b ≤ a ∧ a = (T.filter fun r => s ≤ r ∧ r < t).card ∧
      b = (T.filter fun r => s ≤ r ∧ r < t ∧ r + 1 ∈ T).card := by
  refine ⟨_, _, ?_, ?_, ?_, rfl, rfl⟩
  · rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext r
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hr, hrt⟩
        by_cases h : r < s
        · exact Or.inl ⟨hr, h⟩
        · exact Or.inr ⟨hr, not_lt.mp h, hrt⟩
      · rintro (⟨hr, h⟩ | ⟨hr, -, h⟩)
        · exact ⟨hr, lt_of_lt_of_le h hst⟩
        · exact ⟨hr, h⟩
    · rw [Finset.disjoint_filter]
      intro r _ h₁ h₂
      exact absurd h₂.1 (not_le.mpr h₁)
  · rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext r
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hr, hrt, hr1⟩
        by_cases h : r < s
        · exact Or.inl ⟨hr, h, hr1⟩
        · exact Or.inr ⟨hr, not_lt.mp h, hrt, hr1⟩
      · rintro (⟨hr, h, hr1⟩ | ⟨hr, -, h, hr1⟩)
        · exact ⟨hr, lt_of_lt_of_le h hst, hr1⟩
        · exact ⟨hr, h, hr1⟩
    · rw [Finset.disjoint_filter]
      intro r _ h₁ h₂
      exact absurd h₂.1 (not_le.mpr h₁.1)
  · exact Finset.card_le_card fun r hr => by
      simp only [Finset.mem_filter] at hr ⊢
      exact ⟨hr.1, hr.2.1, hr.2.2.1⟩

private theorem squeeze_le (T : Finset ℤ) (t : ℤ) :
    (T.filter fun s => s < t ∧ s + 1 ∈ T).card ≤ (T.filter (· < t)).card :=
  Finset.card_le_card fun r hr => by
    simp only [Finset.mem_filter] at hr ⊢
    exact ⟨hr.1, hr.2.1⟩

private theorem squeeze_mono {T : Finset ℤ} {s t : ℤ} (hst : s ≤ t) :
    squeeze T s ≤ squeeze T t := by
  obtain ⟨a, b, ha, hb, hab, -, -⟩ := squeeze_step (T := T) hst
  have := squeeze_le T s
  unfold squeeze
  omega

private theorem squeeze_succ {T : Finset ℤ} {s : ℤ} (hs : s ∈ T) (hs' : s + 1 ∈ T) :
    squeeze T (s + 1) = squeeze T s + 1 := by
  obtain ⟨a, b, ha, hb, hab, rfl, rfl⟩ := squeeze_step (T := T) (show s ≤ s + 1 by omega)
  have h₁ : (T.filter fun r => s ≤ r ∧ r < s + 1) = {s} := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨-, h₁, h₂⟩
      omega
    · rintro rfl
      exact ⟨hs, le_rfl, by omega⟩
  have h₂ : (T.filter fun r => s ≤ r ∧ r < s + 1 ∧ r + 1 ∈ T) = {s} := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨-, h₁, h₂, -⟩
      omega
    · rintro rfl
      exact ⟨hs, le_rfl, by omega, hs'⟩
  rw [h₁, Finset.card_singleton] at ha
  rw [h₂, Finset.card_singleton] at hb
  have := squeeze_le T s
  unfold squeeze
  omega

private theorem squeeze_gap {T : Finset ℤ} {s t : ℤ} (hs : s ∈ T) (hst : s + 2 ≤ t) :
    squeeze T s + 2 ≤ squeeze T t := by
  obtain ⟨a, b, ha, hb, hab, rfl, rfl⟩ := squeeze_step (T := T) (show s ≤ t by omega)
  have hsA : s ∈ T.filter fun r => s ≤ r ∧ r < t :=
    Finset.mem_filter.mpr ⟨hs, le_rfl, by omega⟩
  have := squeeze_le T s
  by_cases h1 : s + 1 ∈ T
  · -- Two values in the window.
    have h2 : 2 ≤ (T.filter fun r => s ≤ r ∧ r < t).card := by
      have hsub : ({s, s + 1} : Finset ℤ) ⊆ T.filter fun r => s ≤ r ∧ r < t := by
        intro r hr
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl
        · exact hsA
        · exact Finset.mem_filter.mpr ⟨h1, by omega, by omega⟩
      have := Finset.card_le_card hsub
      rwa [Finset.card_pair (by omega)] at this
    unfold squeeze
    omega
  · -- The window value `s` is not followed by a value.
    have h2 : (T.filter fun r => s ≤ r ∧ r < t ∧ r + 1 ∈ T).card + 1 ≤
        (T.filter fun r => s ≤ r ∧ r < t).card := by
      have hsub : insert s (T.filter fun r => s ≤ r ∧ r < t ∧ r + 1 ∈ T) ⊆
          T.filter fun r => s ≤ r ∧ r < t := by
        intro r hr
        rcases Finset.mem_insert.mp hr with rfl | hr
        · exact hsA
        · simp only [Finset.mem_filter] at hr ⊢
          exact ⟨hr.1, hr.2.1, hr.2.2.1⟩
      have := Finset.card_le_card hsub
      rwa [Finset.card_insert_of_notMem (by simp [h1])] at this
    have h3 := Finset.card_pos.mpr ⟨s, hsA⟩
    unfold squeeze
    omega

private theorem squeeze_lt_iff {T : Finset ℤ} {s t : ℤ} (hs : s ∈ T) (ht : t ∈ T) :
    squeeze T s < squeeze T t + 1 ↔ s < t + 1 := by
  constructor
  · intro h
    by_contra h'
    rcases (show s = t + 1 ∨ t + 2 ≤ s by omega) with rfl | h''
    · have := squeeze_succ ht hs
      omega
    · have := squeeze_gap ht h''
      omega
  · intro h
    have := squeeze_mono (T := T) (show s ≤ t by omega)
    omega

private theorem squeeze_eq_iff {T : Finset ℤ} {s t : ℤ} (hs : s ∈ T) (ht : t ∈ T) :
    squeeze T s = squeeze T t + 1 ↔ s = t + 1 := by
  constructor
  · intro h
    by_contra h'
    rcases (show s ≤ t ∨ t + 2 ≤ s by omega) with h'' | h''
    · have := squeeze_mono (T := T) h''
      omega
    · have := squeeze_gap ht h''
      omega
  · rintro rfl
    exact squeeze_succ ht hs

private theorem squeeze_le_card (T : Finset ℤ) (t : ℤ) : squeeze T t ≤ 2 * T.card := by
  have := Finset.card_filter_le T (· < t)
  unfold squeeze
  omega

-- The position of a fractional part among all of them.
private noncomputable def fracRank (F : Finset ℝ) (f : ℝ) : ℕ :=
  if h : f ∈ F then ((F.orderIsoOfFin rfl).symm ⟨f, h⟩ : ℕ) else 0

private theorem fracRank_le_iff {F : Finset ℝ} {f g : ℝ} (hf : f ∈ F) (hg : g ∈ F) :
    fracRank F f ≤ fracRank F g ↔ f ≤ g := by
  simp only [fracRank, hf, hg, dite_true]
  rw [← Fin.le_iff_val_le_val, OrderIso.le_iff_le, Subtype.mk_le_mk]

private theorem fracRank_lt (F : Finset ℝ) (f : ℝ) : fracRank F f < F.card + 1 := by
  by_cases h : f ∈ F
  · simp only [fracRank, h, dite_true]
    exact Nat.lt_succ_of_lt (Fin.isLt _)
  · simp [fracRank, h]

-- The rounded position of a real number, in units of `1 / (|F| + 1)`.
private noncomputable def place (T : Finset ℤ) (F : Finset ℝ) (x : ℝ) : ℕ :=
  (F.card + 1) * squeeze T ⌊x⌋ + fracRank F (Int.fract x)

private theorem place_le_iff {X : Finset ℝ} {x y : ℝ} (hx : x ∈ X) (hy : y ∈ X) :
    place (X.image Int.floor) (X.image Int.fract) x ≤
        place (X.image Int.floor) (X.image Int.fract) y + ((X.image Int.fract).card + 1) ↔
      x ≤ y + 1 := by
  unfold place
  rw [scaled_le_iff (fracRank_lt _ _) (fracRank_lt _ _), le_add_one_iff,
    squeeze_lt_iff (Finset.mem_image_of_mem _ hx) (Finset.mem_image_of_mem _ hy),
    squeeze_eq_iff (Finset.mem_image_of_mem _ hx) (Finset.mem_image_of_mem _ hy),
    fracRank_le_iff (Finset.mem_image_of_mem _ hx) (Finset.mem_image_of_mem _ hy)]

-- Both endpoints of every edge, in order.
private def touched (E : List Edge) : List ℕ := E.flatMap fun e => [e.1, e.2]

private theorem touched_length (E : List Edge) : (touched E).length = 2 * E.length := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    simp only [touched, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    omega

private theorem complete_math {n K : ℕ} {E : List Edge} (hw : WellFormed (n, E, K))
    (hf : CliqueUnitTwoIntervalFeasible (n, E, K)) :
    ∃ (C : List Edge) (Q : List ℕ) (D : ℕ) (L : List Row), check n K E C Q D L = true ∧
      C.length = E.length ∧ (∀ c ∈ C, c.1 < 2 * E.length ∧ c.2 < 2 * E.length) ∧
      Q.length ≤ 2 * E.length + 1 ∧ (∀ q ∈ Q, q < n) ∧ D ≤ 4 * E.length + 1 ∧
      L.length = 2 * E.length ∧ ∀ z ∈ L, z.1 < n ∧
        z.2.1.1 < (4 * E.length + 1) * (8 * E.length + 2) ∧
        z.2.1.2 < (4 * E.length + 1) * (8 * E.length + 2) ∧
        z.2.2.1 < (4 * E.length + 1) * (8 * E.length + 2) ∧
        z.2.2.2 < (4 * E.length + 1) * (8 * E.length + 2) := by
  classical
  obtain ⟨⟨hnd, hE⟩, hK, hKn, hU⟩ := (wellFormed_def _).1 hw
  dsimp only at hnd hE hK hKn
  rw [graph_def] at hU
  obtain ⟨l, hdisj, hadj⟩ := (isUnitTwoIntervalGraph_def _).1 hU
  obtain ⟨S, hKS, hS⟩ := (cliqueUnitTwoIntervalFeasible_def _).1 hf
  rw [graph_def] at hS
  dsimp only at hKS hS hadj hdisj
  -- Edge colors with `n` colors.
  obtain ⟨C, hok, hClen, hCb⟩ := GraphColoring.Verification.complete (n := n) (K := n) (es := E)
    ⟨hnd, hE⟩ (by
      unfold GraphColoring.GraphColoringFeasible
      simpa using (GraphColoring.Graph (n, E, n)).colorable_of_fintype)
  -- The vertices that are edge endpoints.
  let vs : List ℕ := touched E
  have hvs_lt {u : ℕ} (hu : u ∈ vs) : u < n := by
    obtain ⟨e, he, hmem⟩ := List.mem_flatMap.mp hu
    rcases List.mem_pair.mp hmem with h | h <;> rw [h]
    exacts [(hE e he).1, (hE e he).2.1]
  have hin {u v : ℕ} (h : (u, v) ∈ E ∨ (v, u) ∈ E) : u ∈ vs := by
    rcases h with h | h
    · exact List.mem_flatMap.mpr ⟨_, h, by simp⟩
    · exact List.mem_flatMap.mpr ⟨_, h, by simp⟩
  -- A clique of exactly `K` vertices.
  obtain ⟨S', hS'S, hS'K⟩ := Finset.exists_subset_card_eq hKS
  let Q : List ℕ := (S'.map Fin.valEmbedding).toList
  have hQ {q : ℕ} : q ∈ Q ↔ ∃ v ∈ S', (v : ℕ) = q := by
    simp [Q]
  have hQlen : Q.length = K := by simp [Q, hS'K]
  have hQsupp (h2 : 2 ≤ K) {q : ℕ} (hq : q ∈ Q) : q ∈ vs := by
    obtain ⟨v, hv, rfl⟩ := hQ.mp hq
    obtain ⟨w, hw, hwv⟩ := Finset.exists_mem_ne (by omega : 1 < S'.card) v
    exact hin ((edgeGraph_adj_iff (Ne.symm hwv)).1 (hS (hS'S hv) (hS'S hw) (Ne.symm hwv)))
  have hQbound : Q.length ≤ 2 * E.length + 1 := by
    by_cases h2 : 2 ≤ K
    · have hsub : Q.toFinset ⊆ vs.toFinset := fun q hq =>
        List.mem_toFinset.mpr (hQsupp h2 (List.mem_toFinset.mp hq))
      have := (Finset.card_le_card hsub).trans (List.toFinset_card_le vs)
      rw [List.toFinset_card_of_nodup (Finset.nodup_toList _), touched_length] at this
      exact this.trans (Nat.le_succ _)
    · omega
  -- The rounded model.
  let lv : ℕ → Fin 2 → ℝ := fun u j => if h : u < n then l ⟨u, h⟩ j else 0
  let X : Finset ℝ := (vs.flatMap fun u => [lv u 0, lv u 1]).toFinset
  let D : ℕ := (X.image Int.fract).card + 1
  let pos : ℝ → ℕ := place (X.image Int.floor) (X.image Int.fract)
  have hX {u : ℕ} (hu : u ∈ vs) (j : Fin 2) : lv u j ∈ X := by
    refine List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨u, hu, ?_⟩)
    fin_cases j <;> simp
  have hpos {u v : ℕ} (hu : u ∈ vs) (hv : v ∈ vs) (j k : Fin 2) :
      pos (lv u j) ≤ pos (lv v k) + D ↔ lv u j ≤ lv v k + 1 :=
    place_le_iff (hX hu j) (hX hv k)
  have hXcard : X.card ≤ 4 * E.length := by
    have h₁ := List.toFinset_card_le (vs.flatMap fun u => [lv u 0, lv u 1])
    have h₂ : (vs.flatMap fun u => [lv u 0, lv u 1]).length = 2 * vs.length := by
      clear * -
      induction vs with
      | nil => rfl
      | cons w ws ih => rw [List.flatMap_cons, List.length_append, ih]; simp; ring
    have h₃ : vs.length = 2 * E.length := touched_length E
    change (vs.flatMap fun u => [lv u 0, lv u 1]).toFinset.card ≤ _
    omega
  have hD : D ≤ 4 * E.length + 1 := by
    have := Finset.card_image_le (s := X) (f := Int.fract)
    change (X.image Int.fract).card + 1 ≤ _
    omega
  have hposb (x : ℝ) : pos x + D < (4 * E.length + 1) * (8 * E.length + 2) := by
    have h₁ := squeeze_le_card (X.image Int.floor) ⌊x⌋
    have h₂ := Finset.card_image_le (s := X) (f := Int.floor)
    have h₃ : fracRank (X.image Int.fract) (Int.fract x) < D := fracRank_lt _ _
    have h₄ : squeeze (X.image Int.floor) ⌊x⌋ ≤ 8 * E.length := by omega
    have h₅ := Nat.mul_le_mul_left D h₄
    have h₆ := Nat.mul_le_mul_right (8 * E.length + 2) hD
    change D * squeeze (X.image Int.floor) ⌊x⌋ + fracRank (X.image Int.fract) (Int.fract x) + D < _
    nlinarith
  let row : ℕ → Row := fun u =>
    (u, (pos (lv u 0), pos (lv u 0) + D), (pos (lv u 1), pos (lv u 1) + D))
  have hstart (u : ℕ) (j : Fin 2) :
      (if j = 0 then (row u).2.1.1 else (row u).2.2.1) = pos (lv u j) := by
    fin_cases j <;> rfl
  let L : List Row := vs.map row
  refine ⟨C, Q, D, L, ?_, hClen, hCb, hQbound, fun q hq => ?_, hD, ?_, ?_⟩
  · rw [check_iff]
    refine ⟨hok, hK, hKn, Finset.nodup_toList _, fun q hq => ?_, hQlen, ?_, by omega, ?_, ?_⟩
    · obtain ⟨v, -, rfl⟩ := hQ.mp hq
      exact v.isLt
    · intro p hp q hq
      by_cases hpq : p = q
      · exact Or.inl hpq
      refine Or.inr ((any_joinsEdge E p q).2 ?_)
      obtain ⟨u, hu, rfl⟩ := hQ.mp hp
      obtain ⟨v, hv, rfl⟩ := hQ.mp hq
      have huv : u ≠ v := fun h => hpq (by rw [h])
      exact (edgeGraph_adj_iff huv).1 (hS (hS'S hu) (hS'S hv) huv)
    · intro e he
      have h₁ : row e.1 ∈ L := List.mem_map_of_mem (List.mem_flatMap.mpr ⟨e, he, by simp⟩)
      have h₂ : row e.2 ∈ L := List.mem_map_of_mem (List.mem_flatMap.mpr ⟨e, he, by simp⟩)
      simp only [covered, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq]
      exact ⟨⟨_, h₁, rfl⟩, _, h₂, rfl⟩
    · intro x hx
      simp only [L, List.mem_map] at hx
      obtain ⟨u, hu, hxu⟩ := hx
      subst hxu
      have hun := hvs_lt hu
      have hown := (unit_disjoint _ _).1 (hdisj ⟨u, hun⟩)
      rw [← show lv u 0 = l ⟨u, hun⟩ 0 by simp [lv, hun],
        ← show lv u 1 = l ⟨u, hun⟩ 1 by simp [lv, hun], ← hpos hu hu, ← hpos hu hu] at hown
      simp only [rowOk, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, List.all_eq_true,
        beq_iff_eq]
      refine ⟨⟨⟨rfl, rfl⟩, by simp only [row]; omega⟩, fun y hy => ?_⟩
      simp only [L, List.mem_map] at hy
      obtain ⟨v, hv, hyv⟩ := hy
      subst hyv
      have hvn := hvs_lt hv
      by_cases huv : u = v
      · exact Or.inl huv
      refine Or.inr ?_
      have hne : (⟨u, hun⟩ : Fin n) ≠ ⟨v, hvn⟩ := fun h => huv (Fin.mk.inj h)
      have hA := hadj _ _ hne
      rw [edgeGraph_adj_iff hne, unit_union] at hA
      rw [Bool.eq_iff_iff, any_joinsEdge, cross_iff rfl rfl rfl rfl]
      rw [show (row u).1 = u from rfl, show (row v).1 = v from rfl, hA]
      refine exists_congr fun j => exists_congr fun k => ?_
      rw [hstart, hstart, near, hpos hu hv, hpos hv hu]
      simp only [lv, hun, hvn, dite_true]
  · obtain ⟨v, -, rfl⟩ := hQ.mp hq
    exact v.isLt
  · simp only [L, List.length_map]
    exact touched_length E
  · intro z hz
    simp only [L, List.mem_map] at hz
    obtain ⟨u, hu, rfl⟩ := hz
    have h₀ := hposb (lv u 0)
    have h₁ := hposb (lv u 1)
    have hD1 : 0 < D := Nat.succ_pos _
    exact ⟨hvs_lt hu, by simp only [row]; omega, by simp only [row]; omega,
      by simp only [row]; omega, by simp only [row]; omega⟩

/-! ### The check on bit strings -/

private abbrev Bits := List Bool

private def edgeOf (b : Bits) : Edge := (decodeNat (firstFrame b), decodeNat (afterFrame b))

-- A row `(v, (a₀, b₀), (a₁, b₁))`.
private def rowOf (b : Bits) : Row :=
  (decodeNat (firstFrame b),
    (decodeNat (firstFrame (firstFrame (afterFrame b))),
      decodeNat (afterFrame (firstFrame (afterFrame b)))),
    (decodeNat (firstFrame (afterFrame (afterFrame b))),
      decodeNat (afterFrame (afterFrame (afterFrame b)))))

-- With context `delimit u ++ v`: the edge `e` joins `u` and `v`.
private def joinsRaw (c e : Bits) : Bool :=
  joinsEdge (decodeNat (firstFrame c)) (decodeNat (afterFrame c)) (edgeOf e)

-- With context `n`: the vertex `q` is below `n`.
private def belowRaw (n q : Bits) : Bool := decide (decodeNat q < decodeNat n)

-- With context `delimit p ++ E`: the clique vertices `p` and `q` are equal or adjacent.
private def adjRaw (c q : Bits) : Bool :=
  decide (decodeNat (firstFrame c) = decodeNat q) ||
    anyF joinsRaw (delimit (firstFrame c) ++ q) (afterFrame c)

-- With context `delimit E ++ Q`: the clique vertex `p` against every clique vertex.
private def cliqueRaw (c p : Bits) : Bool := allF adjRaw (delimit p ++ firstFrame c) (afterFrame c)

private def keyRaw (v x : Bits) : Bool := decide ((rowOf x).1 = decodeNat v)

private def coveredRaw (L e : Bits) : Bool :=
  anyF keyRaw (firstFrame e) L && anyF keyRaw (afterFrame e) L

-- With context `delimit E ++ x`: the row `y` against the row `x`.
private def pairRowRaw (c y : Bits) : Bool :=
  decide ((rowOf (afterFrame c)).1 = (rowOf y).1) ||
    (cross (rowOf (afterFrame c)) (rowOf y) ==
      anyF joinsRaw (delimit (firstFrame (afterFrame c)) ++ firstFrame y) (firstFrame c))

-- With context `delimit D ++ (delimit E ++ L)`.
private def rowOkRaw (c x : Bits) : Bool :=
  decide ((rowOf x).2.1.1 + decodeNat (firstFrame c) = (rowOf x).2.1.2) &&
    decide ((rowOf x).2.2.1 + decodeNat (firstFrame c) = (rowOf x).2.2.2) &&
    (decide ((rowOf x).2.1.2 < (rowOf x).2.2.1) || decide ((rowOf x).2.2.2 < (rowOf x).2.1.1)) &&
    allF pairRowRaw (delimit (firstFrame (afterFrame c)) ++ x) (afterFrame (afterFrame c))

private def checkRaw (N E K C Q D L : Bits) : Bool :=
  GraphColoring.Verification.gcCheck (delimit N ++ (delimit E ++ N)) C && !K.isEmpty &&
    !decide (decodeNat N < decodeNat K) &&
    (bitDecode (α := List ℕ) Q).any (fun l => decide l.Nodup) && allF belowRaw N Q &&
    frameCountEq K Q && allF cliqueRaw (delimit E ++ Q) Q && !D.isEmpty &&
    allF coveredRaw L E && allF rowOkRaw (delimit D ++ (delimit E ++ L)) L

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := CliqueUnitTwoIntervalInstance) q.1).isSome &&
    (bitDecode (α := Cert) q.2).isSome &&
    checkRaw (firstFrame q.1) (firstFrame (afterFrame q.1)) (afterFrame (afterFrame q.1))
      (firstFrame q.2) (firstFrame (afterFrame q.2)) (firstFrame (afterFrame (afterFrame q.2)))
      (afterFrame (afterFrame (afterFrame q.2)))

/-! ### Reading the bit-string check on decoded data -/

private theorem nat_eq {b : Bits} {a : ℕ} (h : bitDecode b = some a) : decodeNat b = a :=
  Option.some.inj h

private theorem edgeOf_eq {b : Bits} {e : Edge} (h : bitDecode b = some e) : edgeOf b = e :=
  Prod.ext (nat_eq (decode_pair_fields h).1) (nat_eq (decode_pair_fields h).2)

private theorem rowOf_eq {b : Bits} {x : Row} (h : bitDecode b = some x) : rowOf b = x := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  obtain ⟨h₃, h₄⟩ := decode_pair_fields h₂
  obtain ⟨h₅, h₆⟩ := decode_pair_fields h₃
  obtain ⟨h₇, h₈⟩ := decode_pair_fields h₄
  simp only [rowOf, nat_eq h₁, nat_eq h₅, nat_eq h₆, nat_eq h₇, nat_eq h₈]

private theorem joinsAny_eq {E u v : Bits} {es : List Edge} (hE : bitDecode E = some es) :
    anyF joinsRaw (delimit u ++ v) E = es.any (joinsEdge (decodeNat u) (decodeNat v)) :=
  anyF_decode hE fun e p he => by
    simp only [joinsRaw, firstFrame_delimit, afterFrame_delimit, edgeOf_eq he]

private theorem cliqueRaw_eq {E Q p : Bits} {es : List Edge} {qs : List ℕ} {a : ℕ}
    (hE : bitDecode E = some es) (hQ : bitDecode Q = some qs) (hp : bitDecode p = some a) :
    cliqueRaw (delimit E ++ Q) p = qs.all fun q => decide (a = q) || es.any (joinsEdge a q) := by
  simp only [cliqueRaw, firstFrame_delimit, afterFrame_delimit]
  refine allF_decode hQ fun q b hq => ?_
  simp only [adjRaw, firstFrame_delimit, afterFrame_delimit, joinsAny_eq hE, nat_eq hp,
    nat_eq hq]

private theorem coveredRaw_eq {L e : Bits} {rows : List Row} {p : Edge}
    (hL : bitDecode L = some rows) (he : bitDecode e = some p) :
    coveredRaw L e = covered rows p := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields he
  have k₁ : anyF keyRaw (firstFrame e) L = rows.any fun x => decide (x.1 = p.1) :=
    anyF_decode hL fun x a hx => by simp only [keyRaw, rowOf_eq hx, nat_eq h₁]
  have k₂ : anyF keyRaw (afterFrame e) L = rows.any fun x => decide (x.1 = p.2) :=
    anyF_decode hL fun x a hx => by simp only [keyRaw, rowOf_eq hx, nat_eq h₂]
  simp only [coveredRaw, covered, k₁, k₂]

private theorem rowOkRaw_eq {Db E L x : Bits} {d : ℕ} {es : List Edge} {rows : List Row} {a : Row}
    (hD : bitDecode Db = some d) (hE : bitDecode E = some es) (hL : bitDecode L = some rows)
    (hx : bitDecode x = some a) :
    rowOkRaw (delimit Db ++ (delimit E ++ L)) x = rowOk d es rows a := by
  have hk := (decode_pair_fields hx).1
  simp only [rowOkRaw, rowOk, firstFrame_delimit, afterFrame_delimit, rowOf_eq hx, nat_eq hD]
  congr 1
  refine allF_decode hL fun y b hy => ?_
  simp only [pairRowRaw, firstFrame_delimit, afterFrame_delimit, rowOf_eq hx, rowOf_eq hy,
    joinsAny_eq hE, nat_eq hk, nat_eq (decode_pair_fields hy).1]

private theorem verify_eq {x w : Bits} {n K D : ℕ} {E C : List Edge} {Q : List ℕ}
    {L : List Row} (hx : bitDecode x = some (n, E, K)) (hw : bitDecode w = some (C, Q, D, L)) :
    verify (x, w) = check n K E C Q D L := by
  obtain ⟨hn₀, hek⟩ := decode_pair_fields hx
  obtain ⟨he₀, hk₀⟩ := decode_pair_fields hek
  obtain ⟨hc₀, hqdl⟩ := decode_pair_fields hw
  obtain ⟨hq₀, hdl⟩ := decode_pair_fields hqdl
  obtain ⟨hd₀, hl₀⟩ := decode_pair_fields hdl
  have hcol : bitDecode (α := GraphColoring.GraphColoringInstance) (delimit (firstFrame x) ++
      (delimit (firstFrame (afterFrame x)) ++ firstFrame x)) = some (n, E, n) := by
    simp only [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
      hn₀, he₀, Option.bind_some, Option.map_some]
  have hz {b : Bits} {m : ℕ} (h : bitDecode b = some m) : b.isEmpty = decide (m = 0) := by
    rw [Bool.eq_iff_iff, List.isEmpty_iff, decide_eq_true_eq, ← nat_eq h, decodeNat_eq_zero_iff]
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, checkRaw, check,
    GraphColoring.Verification.gcCheck, hcol, hc₀, hz hk₀, hz hd₀, nat_eq hn₀, nat_eq hk₀, hq₀,
    Option.any_some, frameCountEq_decode hq₀]
  have hbelow : allF belowRaw (firstFrame x) (firstFrame (afterFrame w)) =
      Q.all fun q => decide (q < n) :=
    allF_decode hq₀ fun _ _ h => by simp only [belowRaw, nat_eq h, nat_eq hn₀]
  rw [hbelow, allF_decode hq₀ fun _ _ h => cliqueRaw_eq he₀ hq₀ h,
    allF_decode he₀ fun _ _ h => coveredRaw_eq hl₀ h,
    allF_decode hl₀ fun _ _ h => rowOkRaw_eq hd₀ he₀ hl₀ h]

/-! ### Polynomial time -/

-- The fields of a row given by a polynomial-time map, in the order of `rowOf`.
private theorem polyRowOf {b : Bits → Bits} (hb : IsPolyTime b) :
    IsPolyTime (fun s => firstFrame (b s)) ∧
      IsPolyTime (fun s => firstFrame (firstFrame (afterFrame (b s)))) ∧
      IsPolyTime (fun s => afterFrame (firstFrame (afterFrame (b s)))) ∧
      IsPolyTime (fun s => firstFrame (afterFrame (afterFrame (b s)))) ∧
      IsPolyTime (fun s => afterFrame (afterFrame (afterFrame (b s)))) := by
  have r₁ := hb.comp polyAfterFrame
  have r₂ := r₁.comp polyAfterFrame
  exact ⟨hb.comp polyFirstFrame, (r₁.comp polyFirstFrame).comp polyFirstFrame,
    (r₁.comp polyFirstFrame).comp polyAfterFrame, r₂.comp polyFirstFrame,
    r₂.comp polyAfterFrame⟩

private theorem polyCross {x y : Bits → Bits} (hx : IsPolyTime x) (hy : IsPolyTime y) :
    IsPolyTime fun s => cross (rowOf (x s)) (rowOf (y s)) := by
  obtain ⟨-, a₀, b₀, a₁, b₁⟩ := polyRowOf hx
  obtain ⟨-, c₀, d₀, c₁, d₁⟩ := polyRowOf hy
  have m {p q u v : Bits → Bits} (hp : IsPolyTime p) (hq : IsPolyTime q) (hu : IsPolyTime u)
      (hv : IsPolyTime v) : IsPolyTime fun s =>
        meet (decodeNat (p s), decodeNat (q s)) (decodeNat (u s), decodeNat (v s)) :=
    combine Bool.and (polyNotB (polyNatLt hq hu)) (polyNotB (polyNatLt hv hp))
  exact combine Bool.or (combine Bool.or (combine Bool.or (m a₀ b₀ c₀ d₀) (m a₀ b₀ c₁ d₁))
    (m a₁ b₁ c₀ d₀)) (m a₁ b₁ c₁ d₁)

private theorem polyJoinsRaw : IsPolyTime fun s => joinsRaw (firstFrame s) (afterFrame s) := by
  have p₁ := polyFirstFrame
  have p₂ := polyAfterFrame
  exact combine Bool.or
    (combine Bool.and (polyNatEq (p₂.comp p₁) (p₁.comp p₁)) (polyNatEq (p₂.comp p₂) (p₁.comp p₂)))
    (combine Bool.and (polyNatEq (p₂.comp p₁) (p₁.comp p₂)) (polyNatEq (p₂.comp p₂) (p₁.comp p₁)))

private theorem polyCliqueRaw : IsPolyTime fun s => cliqueRaw (firstFrame s) (afterFrame s) := by
  have p₁ := polyFirstFrame
  have p₂ := polyAfterFrame
  have hadj : IsPolyTime fun s => adjRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNatEq (p₁.comp p₁) p₂)
      (polyAnyF polyJoinsRaw (polyPack (p₁.comp p₁) p₂) (p₁.comp p₂))
  exact polyAllF hadj (polyPack p₂ (p₁.comp p₁)) (p₁.comp p₂)

private theorem polyCoveredRaw : IsPolyTime fun s => coveredRaw (firstFrame s) (afterFrame s) := by
  have p₁ := polyFirstFrame
  have p₂ := polyAfterFrame
  have hk : IsPolyTime fun s => keyRaw (firstFrame s) (afterFrame s) := polyNatEq (p₂.comp p₁) p₁
  exact combine Bool.and (polyAnyF hk (p₂.comp p₁) p₁) (polyAnyF hk (p₂.comp p₂) p₁)

private theorem polyRowOkRaw : IsPolyTime fun s => rowOkRaw (firstFrame s) (afterFrame s) := by
  have p₁ := polyFirstFrame
  have p₂ := polyAfterFrame
  -- In `pairRowRaw` the context row is `x` and the compared row is `p₂`.
  have x := p₁.comp p₂
  have hpair : IsPolyTime fun s => pairRowRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNatEq (polyRowOf x).1 (polyRowOf p₂).1)
      (combine (· == ·) (polyCross x p₂)
        (polyAnyF polyJoinsRaw (polyPack (polyRowOf x).1 (polyRowOf p₂).1) (p₁.comp p₁)))
  obtain ⟨-, a₀, b₀, a₁, b₁⟩ := polyRowOf p₂
  have d := p₁.comp p₁
  exact combine Bool.and (combine Bool.and (combine Bool.and
    (MaximumWeightConnectedSubgraph.polyNatAdd a₀ d b₀)
    (MaximumWeightConnectedSubgraph.polyNatAdd a₁ d b₁))
    (combine Bool.or (polyNatLt b₀ a₁) (polyNatLt b₁ a₀)))
    (polyAllF hpair (polyPack ((p₁.comp p₂).comp p₁) p₂) ((p₁.comp p₂).comp p₂))

private theorem polyCheckRaw {N E K C Q D L : Bits → Bits} (hN : IsPolyTime N)
    (hE : IsPolyTime E) (hK : IsPolyTime K) (hC : IsPolyTime C) (hQ : IsPolyTime Q)
    (hD : IsPolyTime D) (hL : IsPolyTime L) :
    IsPolyTime fun s => checkRaw (N s) (E s) (K s) (C s) (Q s) (D s) (L s) := by
  have hcol := (StreamScan.polyPair (polyPack hN (polyPack hE hN)) hC).comp
    GraphColoring.Verification.isPolyTime_gcCheck
  have hbelow : IsPolyTime fun s => belowRaw (firstFrame s) (afterFrame s) :=
    polyNatLt polyAfterFrame polyFirstFrame
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and hcol
    (polyNotB (hK.comp polyIsEmpty))) (polyNotB (polyNatLt hN hK)))
    (BanksWinner.polyNodupNat hQ)) (polyAllF hbelow hN hQ))
    (polyFrameCountEq hK hQ)) (polyAllF polyCliqueRaw (polyPack hE hQ) hQ))
    (polyNotB (hD.comp polyIsEmpty))) (polyAllF polyCoveredRaw hL hE))
    (polyAllF polyRowOkRaw (polyPack hD (polyPack hE hL)) hL)

private theorem polyVerify : IsPolyTime verify := by
  have dn := polyDecodable_nat
  have de := polyDecodable_list (polyDecodable_prod dn dn)
  have dInst : PolyDecodable CliqueUnitTwoIntervalInstance :=
    polyDecodable_prod dn (polyDecodable_prod de dn)
  have dRow : PolyDecodable Row :=
    polyDecodable_prod dn (polyDecodable_prod (polyDecodable_prod dn dn) (polyDecodable_prod dn dn))
  have dCert : PolyDecodable Cert := polyDecodable_prod de (polyDecodable_prod
    (polyDecodable_list dn) (polyDecodable_prod dn (polyDecodable_list dRow)))
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have p₁ := polyFirstFrame
  have p₂ := polyAfterFrame
  have hcheck := polyCheckRaw (hx.comp p₁) ((hx.comp p₂).comp p₁) ((hx.comp p₂).comp p₂)
    (hw.comp p₁) ((hw.comp p₂).comp p₁) (((hw.comp p₂).comp p₂).comp p₁)
    (((hw.comp p₂).comp p₂).comp p₂)
  refine polyFromRaw (combine Bool.and (combine Bool.and (dInst _ hx) (dCert _ hw)) hcheck)
    fun ⟨u, v⟩ => ?_
  have hpair : bitEncode (u, v) = delimit (bitEncode u) ++ bitEncode v := rfl
  simp only [Function.comp_apply, hpair, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode]
  rfl

/-! ### The certificate is short -/

private theorem short {x : Bits} {n K D : ℕ} {E : List Edge}
    (hx : bitDecode x = some (n, E, K)) {C : List Edge} {Q : List ℕ} {L : List Row}
    (hC : C.length = E.length) (hC' : ∀ c ∈ C, c.1 < 2 * E.length ∧ c.2 < 2 * E.length)
    (hQ : Q.length ≤ 2 * E.length + 1) (hQ' : ∀ q ∈ Q, q < n) (hD : D ≤ 4 * E.length + 1)
    (hL : L.length = 2 * E.length)
    (hL' : ∀ z ∈ L, z.1 < n ∧ z.2.1.1 < (4 * E.length + 1) * (8 * E.length + 2) ∧
        z.2.1.2 < (4 * E.length + 1) * (8 * E.length + 2) ∧
        z.2.2.1 < (4 * E.length + 1) * (8 * E.length + 2) ∧
        z.2.2.2 < (4 * E.length + 1) * (8 * E.length + 2)) :
    (bitEncode (C, Q, D, L)).length ≤ 4096 * (x.length + 1) ^ 3 := by
  have hm := decoded_middle_list_length_le hx
  -- The binary vertex count is a frame of the input.
  have hn : n.size ≤ x.length + 1 := by
    obtain ⟨u, v, hxuv, hu, -⟩ := decoded_pair_parts hx
    have := MaximumWeightConnectedSubgraph.size_decodeNat_le u
    rw [nat_eq hu] at this
    have : x.length = 2 * u.length + 1 + v.length := by
      rw [hxuv, List.length_append, length_delimit]
    omega
  have sizeBound {a m : ℕ} (ha : a < m) : a.size ≤ m :=
    Nat.size_le.mpr (ha.trans Nat.lt_two_pow_self)
  set B := (4 * E.length + 1) * (8 * E.length + 2) with hBdef
  have hB : B ≤ 32 * (x.length + 1) ^ 2 := by
    rw [hBdef]
    nlinarith
  have eC := GraphColoring.Verification.witness_length_le C _ hC'
  have eQ := list_nat_encode_length_le Q (x.length + 1) fun q hq =>
    (Nat.size_le_size (hQ' q hq).le).trans hn
  have eD : (bitEncode D).length ≤ 4 * E.length + 1 := by
    rw [BinaryNatEncoding.length_bitEncode]
    exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans hD
  -- Each row costs at most `2 (2 (|x| + 1) + 9 B + 7) + 1` bits.
  have row_cost (z : Row) (hz : z ∈ L) :
      (delimit (bitEncode z)).length ≤ 2 * (2 * (x.length + 1) + 9 * B + 7) + 1 := by
    obtain ⟨hv, h₁, h₂, h₃, h₄⟩ := hL' z hz
    have := (Nat.size_le_size hv.le).trans hn
    have := sizeBound h₁
    have := sizeBound h₂
    have := sizeBound h₃
    have := sizeBound h₄
    change (delimit (delimit (bitEncode z.1) ++ (delimit (delimit (bitEncode z.2.1.1) ++
      bitEncode z.2.1.2) ++ (delimit (bitEncode z.2.2.1) ++ bitEncode z.2.2.2)))).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    omega
  have eL : (bitEncode L).length ≤ L.length * (2 * (2 * (x.length + 1) + 9 * B + 7) + 1) := by
    change ((L.map bitEncode).map delimit).flatten.length ≤ _
    rw [List.length_flatten, List.map_map, List.map_map]
    refine (List.sum_le_length_nsmul _ (2 * (2 * (x.length + 1) + 9 * B + 7) + 1)
      fun c hc => ?_).trans (by simp)
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hc
    exact row_cost z hz
  change (delimit (bitEncode C) ++ (delimit (bitEncode Q) ++ (delimit (bitEncode D) ++
    bitEncode L))).length ≤ _
  simp only [List.length_append, length_delimit]
  rw [hC] at eC
  rw [hL] at eL
  have f₁ : (bitEncode C).length ≤ x.length * (12 * x.length + 3) :=
    eC.trans (Nat.mul_le_mul hm (by omega))
  have f₂ : (bitEncode Q).length ≤ (2 * x.length + 1) * (2 * x.length + 3) :=
    eQ.trans (Nat.mul_le_mul (by omega) (by omega))
  have f₃ : (bitEncode L).length ≤ 2 * x.length * (2 * (2 * (x.length + 1) +
      9 * (32 * (x.length + 1) ^ 2) + 7) + 1) :=
    eL.trans (Nat.mul_le_mul (by omega) (by omega))
  nlinarith [Nat.zero_le (x.length ^ 3), Nat.zero_le (x.length ^ 2)]

/-- **CLIQUE on unit 2-interval graphs belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem cliqueUnitTwoInterval_mem_NP :
    cliqueUnitTwoIntervalDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 4096 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  rw [cliqueUnitTwoIntervalDec_def]
  match hx : bitDecode (α := CliqueUnitTwoIntervalInstance) x with
  | none =>
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro w _ hw
    simp [verify, hx] at hw
  | some (n, E, K) =>
    simp only [decide_eq_true_eq]
    refine ⟨fun ⟨hwf, hfeas⟩ => ?_, fun ⟨w, _, hw⟩ => ?_⟩
    · obtain ⟨C, Q, D, L, hok, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := complete_math hwf hfeas
      have hcert := bitDecode_bitEncode (C, Q, D, L)
      exact ⟨_, by simpa using short hx h₁ h₂ h₃ h₄ h₅ h₆ h₇, (verify_eq hx hcert).trans hok⟩
    · match hc : bitDecode (α := Cert) w with
      | none => simp [verify, hc] at hw
      | some (C, Q, D, L) => exact sound ((verify_eq hx hc).symm.trans hw)

end MetaMathlibExt.Complexity.NPComplete.CliqueUnitTwoInterval
