/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CliqueUnitTwoIntervalDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring

/-!
# CLIQUE on unit 2-interval graphs belongs to NP

This module proves `cliqueUnitTwoInterval_mem_NP`: CLIQUE on unit 2-interval graphs belongs to
`Cslib.Complexity.NP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CliqueUnitTwoInterval

open MetaMathlibExt BitstringEncoding
open UnitTwoIntervalGraphRecognition (IsUnitTwoIntervalGraph)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit

-- A certificate for an instance `(n, E, K)` is a triple `(Q, D, L)`: a list `Q` of the `K`
-- vertices of a clique, a scale `D > 0`, and rows `(v, (a₀, b₀), (a₁, b₁))` giving each edge
-- endpoint `v` the two closed intervals `[a₀ / D, b₀ / D]` and `[a₁ / D, b₁ / D]`, with
-- `aⱼ + D = bⱼ`. Vertices that are no edge endpoint get no row.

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

-- Clique vertices, scale, rows.
private abbrev Cert := List ℕ × ℕ × List Row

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

private def check (n K : ℕ) (E : List Edge) (Q : List ℕ) (D : ℕ) (L : List Row) : Bool :=
  decide E.Nodup && E.all (fun e => decide (e.1 < n) && decide (e.2 < n) && !decide (e.1 = e.2) &&
    !decide ((e.2, e.1) ∈ E)) && !decide (K = 0) && !decide (n < K) && decide Q.Nodup &&
    Q.all (fun q => decide (q < n)) && decide (Q.length = K) &&
    Q.all (fun p => Q.all fun q => decide (p = q) || E.any (joinsEdge p q)) &&
    !decide (D = 0) && E.all (covered L) && L.all (rowOk D E L)

private theorem check_iff (n K : ℕ) (E : List Edge) (Q : List ℕ) (D : ℕ) (L : List Row) :
    check n K E Q D L = true ↔ E.Nodup ∧
      (∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E) ∧ 0 < K ∧ K ≤ n ∧ Q.Nodup ∧
      (∀ q ∈ Q, q < n) ∧ Q.length = K ∧
      (∀ p ∈ Q, ∀ q ∈ Q, p = q ∨ E.any (joinsEdge p q) = true) ∧ 0 < D ∧
      (∀ e ∈ E, covered L e = true) ∧ ∀ x ∈ L, rowOk D E L x = true := by
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, not_lt, and_assoc,
    Nat.pos_iff_ne_zero, ne_eq]

private theorem polyRaw_check : PolyRaw fun z : CliqueUnitTwoIntervalInstance × Cert =>
    check z.1.1 z.1.2.2 z.1.2.1 z.2.1 z.2.2.1 z.2.2.2 := by
  unfold check covered rowOk cross meet joinsEdge
  simp only [← List.dedup_eq_self, Bool.beq_eq_decide_eq]
  fun_prop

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

private theorem sound {n K D : ℕ} {E : List Edge} {Q : List ℕ} {L : List Row}
    (h : check n K E Q D L = true) :
    WellFormed (n, E, K) ∧ CliqueUnitTwoIntervalFeasible (n, E, K) := by
  obtain ⟨hE₁, hE₂, hK, hKn, hnd, hlt, hKQ, hpairs, hD, hc, hr⟩ := (check_iff n K E Q D L).1 h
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

-- The number of elements of `S` below `a`.
private def rank {α : Type} [LinearOrder α] (S : Finset α) (a : α) : ℕ := (S.filter (· < a)).card

private theorem rank_lt {α : Type} [LinearOrder α] (S : Finset α) (a : α) :
    rank S a < S.card + 1 :=
  Nat.lt_succ_of_le (Finset.card_filter_le _ _)

private theorem rank_le_iff {α : Type} [LinearOrder α] {S : Finset α} {a b : α} (hb : b ∈ S) :
    rank S a ≤ rank S b ↔ a ≤ b := by
  refine ⟨fun h => not_lt.1 fun hba => h.not_gt (Finset.card_lt_card ?_), fun h =>
    Finset.card_le_card fun c hc => ?_⟩
  · refine Finset.ssubset_iff_of_subset (fun c hc => ?_) |>.2 ⟨b, by simp [hb, hba], by simp⟩
    simp only [Finset.mem_filter] at hc ⊢
    exact ⟨hc.1, hc.2.trans hba⟩
  · simp only [Finset.mem_filter] at hc ⊢
    exact ⟨hc.1, hc.2.trans_le h⟩

private theorem rank_add_one {U : Finset ℤ} {t : ℤ} (ht : t ∈ U) :
    rank U (t + 1) = rank U t + 1 := by
  have h : U.filter (· < t + 1) = insert t (U.filter (· < t)) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hr, h⟩
      exact (show r = t ∨ r < t by omega).imp_right fun h => ⟨hr, h⟩
    · rintro (rfl | ⟨hr, h⟩)
      exacts [⟨ht, by omega⟩, ⟨hr, by omega⟩]
  rw [rank, h, Finset.card_insert_of_notMem (by simp), rank]

-- The rounded position of a real number, in units of `1 / (|F| + 1)`. Its integer part counts the
-- elements of `T` and their successors below `⌊x⌋`, which shrinks long gaps in `T`.
private noncomputable def place (T : Finset ℤ) (F : Finset ℝ) (x : ℝ) : ℕ :=
  (F.card + 1) * rank (T ∪ T.image (· + 1)) ⌊x⌋ + rank F (Int.fract x)

private theorem place_le_iff {X : Finset ℝ} {x y : ℝ} (hx : x ∈ X) (hy : y ∈ X) :
    place (X.image Int.floor) (X.image Int.fract) x ≤
        place (X.image Int.floor) (X.image Int.fract) y + ((X.image Int.fract).card + 1) ↔
      x ≤ y + 1 := by
  have hx' := Finset.mem_image_of_mem Int.floor hx
  have hy' := Finset.mem_image_of_mem Int.floor hy
  have hU := Finset.mem_union_left ((X.image Int.floor).image (· + 1)) hy'
  unfold place
  rw [scaled_le_iff (rank_lt _ _) (rank_lt _ _), le_add_one_iff,
    rank_le_iff (Finset.mem_image_of_mem _ hy), Nat.lt_succ_iff, Int.lt_add_one_iff,
    rank_le_iff hU, ← rank_add_one hU, le_antisymm_iff (a := rank _ _),
    rank_le_iff (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy')),
    rank_le_iff (Finset.mem_union_left _ hx'), ← le_antisymm_iff]

-- Both endpoints of every edge, in order.
private def touched (E : List Edge) : List ℕ := E.flatMap fun e => [e.1, e.2]

private theorem touched_length (E : List Edge) : (touched E).length = 2 * E.length := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    simp only [touched, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    omega

private theorem complete {n K : ℕ} {E : List Edge} (hw : WellFormed (n, E, K))
    (hf : CliqueUnitTwoIntervalFeasible (n, E, K)) :
    ∃ w : Cert, check n K E w.1 w.2.1 w.2.2 = true ∧ (bitEncode w).length ≤
      4096 * ((bitEncode ((n, E, K) : CliqueUnitTwoIntervalInstance)).length + 1) ^ 3 := by
  classical
  obtain ⟨⟨hnd, hE⟩, hK, hKn, hU⟩ := (wellFormed_def _).1 hw
  dsimp only at hnd hE hK hKn
  rw [graph_def] at hU
  obtain ⟨l, hdisj, hadj⟩ := (isUnitTwoIntervalGraph_def _).1 hU
  obtain ⟨S, hKS, hS⟩ := (cliqueUnitTwoIntervalFeasible_def _).1 hf
  rw [graph_def] at hS
  dsimp only at hKS hS hadj hdisj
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
    let U := X.image Int.floor ∪ (X.image Int.floor).image (· + 1)
    have h₁ := rank_lt U ⌊x⌋
    have h₂ : U.card ≤ _ := Finset.card_union_le _ _
    have h₃ := Finset.card_image_le (s := X.image Int.floor) (f := (· + 1))
    have h₄ := Finset.card_image_le (s := X) (f := Int.floor)
    have h₅ : rank (X.image Int.fract) (Int.fract x) < D := rank_lt _ _
    have h₆ := Nat.mul_le_mul_left D (show rank U ⌊x⌋ ≤ 8 * E.length by omega)
    have h₇ := Nat.mul_le_mul_right (8 * E.length + 2) hD
    change D * rank U ⌊x⌋ + rank (X.image Int.fract) (Int.fract x) + D < _
    nlinarith
  let row : ℕ → Row := fun u =>
    (u, (pos (lv u 0), pos (lv u 0) + D), (pos (lv u 1), pos (lv u 1) + D))
  have hstart (u : ℕ) (j : Fin 2) :
      (if j = 0 then (row u).2.1.1 else (row u).2.2.1) = pos (lv u j) := by
    fin_cases j <;> rfl
  let L : List Row := vs.map row
  refine ⟨(Q, D, L), ?_, ?_⟩
  · rw [check_iff]
    refine ⟨hnd, hE, hK, hKn, Finset.nodup_toList _, fun q hq => ?_, hQlen, ?_, Nat.succ_pos _,
      ?_, ?_⟩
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
  · -- The length of this certificate, in terms of the encoding length `N` of the instance.
    set N := (bitEncode ((n, E, K) : CliqueUnitTwoIntervalInstance)).length with hN
    have hE' := PolyRaw.length_le_encode_list E
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode] at hN
    set B := (4 * E.length + 1) * (8 * E.length + 2) with hBdef
    have hB : B ≤ 32 * (N + 1) ^ 2 := by
      have : E.length ≤ N := by omega
      rw [hBdef]
      nlinarith
    have eQ := length_bitEncode_list_le (l := Q) (m := N) fun q hq => by
      obtain ⟨v, -, rfl⟩ := hQ.mp hq
      have := Nat.size_le_size v.isLt.le
      rw [BinaryNatEncoding.length_bitEncode]
      omega
    have eL := length_bitEncode_list_le (l := L) (m := 2 * N + 9 * B + 7) fun z hz => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz
      have := Nat.size_le_size (hvs_lt hu).le
      have h₀ := hposb (lv u 0)
      have h₁ := hposb (lv u 1)
      have := size_le_self (pos (lv u 0))
      have := size_le_self (pos (lv u 0) + D)
      have := size_le_self (pos (lv u 1))
      have := size_le_self (pos (lv u 1) + D)
      simp only [row, length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
      omega
    have hL : L.length = 2 * E.length := (List.length_map _).trans (touched_length E)
    have := size_le_self D
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    have f₁ : (bitEncode Q).length ≤ (2 * N + 1) * (2 * N + 1) :=
      eQ.trans (Nat.mul_le_mul_right _ (by omega))
    have f₂ : (bitEncode L).length ≤ 2 * N * (2 * (2 * N + 9 * (32 * (N + 1) ^ 2) + 7) + 1) :=
      eL.trans (Nat.mul_le_mul (by omega) (by omega))
    nlinarith

/-- **CLIQUE on unit 2-interval graphs belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem cliqueUnitTwoInterval_mem_NP :
    cliqueUnitTwoIntervalDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ CliqueUnitTwoIntervalFeasible i)
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn cn)) cn))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dn)) dn))
    (polyCanonical_prod (polyCanonical_list cn) (polyCanonical_prod cn (polyCanonical_list
      (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_prod cn cn)
        (polyCanonical_prod cn cn))))))
    (polyDecodable_prod (polyDecodable_list dn) (polyDecodable_prod dn (polyDecodable_list
      (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_prod dn dn)
        (polyDecodable_prod dn dn))))))
    (fun x => ?_) polyRaw_check (fun _ _ => sound)
    (Polynomial.C 4096 * (Polynomial.X + 1) ^ 3) fun _ h => by simpa using complete h.1 h.2
  cases hx : bitDecode (α := CliqueUnitTwoIntervalInstance) x <;>
    simp [cliqueUnitTwoIntervalDec_def, hx]

end MetaMathlibExt.Complexity.NPComplete.CliqueUnitTwoInterval
