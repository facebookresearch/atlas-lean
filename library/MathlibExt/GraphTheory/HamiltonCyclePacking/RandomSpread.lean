/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.Jumbled
public import MathlibExt.GraphTheory.HamiltonCyclePacking.ProductLaw
public import MathlibExt.GraphTheory.HamiltonCyclePacking.HostHam
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import MathlibExt.GraphTheory.HamiltonCyclePacking.Balance
import MathlibExt.GraphTheory.HamiltonCyclePacking.Deviation
import MathlibExt.GraphTheory.HamiltonCyclePacking.Thinning
import Mathlib.Tactic

/-!
# The pairs of a random graph are evenly distributed
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset MathlibExt.Combinatorics.HamiltonicityGameCriticalBiasOWR1782Problem013Wanted

/-- The pairs `{x, y}` with `x ∈ X`, `y ∈ Y` and `x < y`. -/
def upPairs {n : ℕ} (X Y : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  ((X ×ˢ Y).filter fun e => e.1 < e.2).image fun e => s(e.1, e.2)

private theorem upPairs_injOn {n : ℕ} (X Y : Finset (Fin n)) :
    Set.InjOn (fun e : Fin n × Fin n => s(e.1, e.2))
      (((X ×ˢ Y).filter fun e => e.1 < e.2) : Finset (Fin n × Fin n)) := by
  intro e he e' he' h
  have h1 := (mem_filter.mp he).2
  have h2 := (mem_filter.mp he').2
  rcases Sym2.eq_iff.mp h with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact Prod.ext h3 h4
  · rw [h3, h4] at h1
    exact absurd h1 (not_lt.mpr h2.le)

private theorem card_upPairs {n : ℕ} (X Y : Finset (Fin n)) :
    #(upPairs X Y) = #((X ×ˢ Y).filter fun e => e.1 < e.2) :=
  card_image_of_injOn (upPairs_injOn X Y)

private theorem upPairs_subset {n : ℕ} (X Y : Finset (Fin n)) : upPairs X Y ⊆ completeBoard n := by
  intro e he
  obtain ⟨e, h, rfl⟩ := mem_image.mp he
  exact mem_completeBoard.mpr (mem_filter.mp h).2.ne

private theorem card_upPairs_add {n : ℕ} (X Y : Finset (Fin n)) :
    #X * #Y ≤ #(upPairs X Y) + #(upPairs Y X) + #X := by
  classical
  rw [card_upPairs, card_upPairs, ← card_product]
  have h1 : X ×ˢ Y ⊆ ((X ×ˢ Y).filter fun e => e.1 < e.2) ∪
      (((Y ×ˢ X).filter fun e => e.1 < e.2).image Prod.swap ∪ X.image fun x => (x, x)) := by
    intro e he
    obtain ⟨h2, h3⟩ := mem_product.mp he
    rw [mem_union, mem_union, mem_filter, mem_image, mem_image]
    rcases lt_trichotomy e.1 e.2 with h | h | h
    · exact .inl ⟨he, h⟩
    · exact .inr (.inr ⟨e.1, h2, Prod.ext rfl h⟩)
    · exact .inr (.inl ⟨e.swap, mem_filter.mpr ⟨mem_product.mpr ⟨h3, h2⟩, h⟩, Prod.swap_swap e⟩)
  refine (card_le_card h1).trans ((card_union_le _ _).trans ?_)
  have h2 := card_union_le (((Y ×ˢ X).filter fun e => e.1 < e.2).image Prod.swap)
    (X.image fun x => (x, x))
  have h3 : #(((Y ×ˢ X).filter fun e => e.1 < e.2).image Prod.swap) ≤
    #((Y ×ˢ X).filter fun e => e.1 < e.2) := card_image_le
  have h4 : #(X.image fun x => (x, x)) ≤ #X := card_image_le
  omega

open Classical in
/- Pairs of an oriented relation, counted by the two underlying sets of pairs. -/
private theorem card_up_le_pairCount {n : ℕ} {B : Fin n → Fin n → Prop}
    {S₁ S₂ : Finset (Sym2 (Fin n))}
    (h1 : ∀ x y, x < y → s(x, y) ∈ S₁ → B x y) (h2 : ∀ x y, y < x → s(x, y) ∈ S₂ → B x y)
    (X Y : Finset (Fin n)) :
    #(S₁ ∩ upPairs X Y) + #(S₂ ∩ upPairs Y X) ≤ pairCount B X Y := by
  let F₁ : Finset (Fin n × Fin n) := (X ×ˢ Y).filter fun e => e.1 < e.2 ∧ s(e.1, e.2) ∈ S₁
  let F₂ : Finset (Fin n × Fin n) := (X ×ˢ Y).filter fun e => e.2 < e.1 ∧ s(e.1, e.2) ∈ S₂
  have e1 : #(S₁ ∩ upPairs X Y) ≤ #F₁ := by
    refine le_trans (card_le_card (t := F₁.image fun e => s(e.1, e.2)) fun e he => ?_) card_image_le
    obtain ⟨h3, h4⟩ := mem_inter.mp he
    obtain ⟨e, h5, rfl⟩ := mem_image.mp h4
    obtain ⟨h6, h7⟩ := mem_filter.mp h5
    exact mem_image.mpr ⟨e, mem_filter.mpr ⟨h6, h7, h3⟩, rfl⟩
  have e2 : #(S₂ ∩ upPairs Y X) ≤ #F₂ := by
    refine le_trans (card_le_card (t := F₂.image fun e => s(e.1, e.2)) fun e he => ?_) card_image_le
    obtain ⟨h3, h4⟩ := mem_inter.mp he
    obtain ⟨e, h5, rfl⟩ := mem_image.mp h4
    obtain ⟨h6, h7⟩ := mem_filter.mp h5
    obtain ⟨h8, h9⟩ := mem_product.mp h6
    exact mem_image.mpr ⟨(e.2, e.1), mem_filter.mpr ⟨mem_product.mpr ⟨h9, h8⟩, h7, by
      rw [Sym2.eq_swap]; exact h3⟩, Sym2.eq_swap⟩
  have hdis : Disjoint F₁ F₂ := by
    rw [disjoint_left]
    intro e he he'
    exact absurd (mem_filter.mp he).2.1 (not_lt.mpr (mem_filter.mp he').2.1.le)
  refine (Nat.add_le_add e1 e2).trans ?_
  rw [← card_union_of_disjoint hdis]
  refine card_le_card fun e he => ?_
  rcases mem_union.mp he with h | h
  · obtain ⟨h3, h4, h5⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨h3, h1 _ _ h4 h5⟩
  · obtain ⟨h3, h4, h5⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨h3, h2 _ _ h4 h5⟩

/-- The sets of increasing pairs between two large sets. -/
noncomputable def largeUp (n : ℕ) (κ : ℝ) : Finset (Finset (Sym2 (Fin n))) := by
  classical
  exact ((univ : Finset (Finset (Fin n) × Finset (Fin n))).filter fun P =>
    3 / 8 * κ ^ 2 ≤ #(upPairs P.1 P.2)).image fun P => upPairs P.1 P.2

/-- The sets of increasing pairs at a vertex. -/
noncomputable def starUp (n : ℕ) : Finset (Finset (Sym2 (Fin n))) := by
  classical
  exact ((univ : Finset (Fin n)).image (fun v => upPairs {v} univ) ∪
    (univ : Finset (Fin n)).image fun v => upPairs univ {v}).filter fun T =>
      ((n : ℝ) - 1) / 2 ≤ #T

/-- A set of pairs that meets all large families of increasing pairs in at least half of the
expected number of pairs. -/
def Even₂ (n : ℕ) (q κ : ℝ) (S : Finset (Sym2 (Fin n))) : Prop :=
  (∀ T ∈ largeUp n κ, q / 2 * #T ≤ (#(S ∩ T) : ℝ)) ∧ ∀ T ∈ starUp n, q / 2 * #T ≤ (#(S ∩ T) : ℝ)

/-- For `n ≥ 10`, `0 < q ≤ 1` and `κ > 0` with `q κ² ≥ 400n` and `qn ≥ 400 log n`, a random board
subset of density `q` fails `Even₂` with probability at most `6 / n³`. -/
theorem pr_not_even_le {n : ℕ} (hn : 10 ≤ n) {q κ : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (hκ : 0 < κ)
    (h1 : 400 * (n : ℝ) ≤ q * κ ^ 2) (h2 : 400 * Real.log n ≤ q * n) :
    pr (completeBoard n) q (fun S => ¬ Even₂ n q κ S) ≤ 6 / (n : ℝ) ^ 3 := by
  classical
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (10 : ℝ) ≤ n := by exact_mod_cast hn
  have e1 : pr (completeBoard n) q (fun S => ∃ T ∈ largeUp n κ, (#(S ∩ T) : ℝ) < q / 2 * #T) ≤
      2 / (n : ℝ) ^ 3 := by
    refine (pr_lower_family (m := 3 / 8 * κ ^ 2) hq hq1 _ (fun T hT => ?_) (fun T hT => ?_)
      (by positivity)).trans ?_
    · unfold largeUp at hT
      obtain ⟨P, -, rfl⟩ := mem_image.mp hT
      exact upPairs_subset _ _
    · unfold largeUp at hT
      obtain ⟨P, hP, rfl⟩ := mem_image.mp hT
      exact (mem_filter.mp hP).2
    · have h3 : (#(largeUp n κ) : ℝ) ≤ 4 ^ n := by
        have h4 : #(largeUp n κ) ≤ 4 ^ n := by
          unfold largeUp
          refine card_image_le.trans ((card_filter_le _ _).trans ?_)
          rw [card_univ, Fintype.card_prod, Fintype.card_finset, Fintype.card_fin, ← mul_pow]
          norm_num
        exact_mod_cast h4
      have h4 : (4 : ℝ) ^ n ≤ Real.exp (2 * n) := by
        have h5 : (4 : ℝ) ≤ Real.exp 2 := by
          have h6 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
          have h7 := Real.add_one_le_exp (1 : ℝ)
          rw [h6]; nlinarith
        calc (4 : ℝ) ^ n ≤ Real.exp 2 ^ n := by gcongr
          _ = _ := by rw [← Real.exp_nat_mul]; ring_nf
      have h5 : Real.exp (-(q * (3 / 8 * κ ^ 2) / 16)) ≤ Real.exp (-(5 * n)) :=
        Real.exp_le_exp.mpr (by linarith)
      have h6 : (n : ℝ) ^ 3 ≤ Real.exp (3 * n) := by
        have h7 : (n : ℝ) ≤ Real.exp n := by linarith [Real.add_one_le_exp (n : ℝ)]
        calc (n : ℝ) ^ 3 ≤ Real.exp n ^ 3 := by gcongr
          _ = _ := by rw [← Real.exp_nat_mul]; norm_num
      calc (#(largeUp n κ) : ℝ) * (2 * Real.exp (-(q * (3 / 8 * κ ^ 2) / 16))) ≤
          Real.exp (2 * n) * (2 * Real.exp (-(5 * n))) := by gcongr; exact h3.trans h4
        _ = 2 * Real.exp (-(3 * n)) := by
            rw [mul_left_comm, ← Real.exp_add]; ring_nf
        _ = 2 / Real.exp (3 * n) := by rw [Real.exp_neg]; rfl
        _ ≤ _ := by gcongr
  have e2 : pr (completeBoard n) q (fun S => ∃ T ∈ starUp n, (#(S ∩ T) : ℝ) < q / 2 * #T) ≤
      4 / (n : ℝ) ^ 3 := by
    refine (pr_lower_family (m := ((n : ℝ) - 1) / 2) hq hq1 _ (fun T hT => ?_) (fun T hT => ?_)
      (by linarith)).trans ?_
    · unfold starUp at hT
      rcases mem_union.mp (mem_filter.mp hT).1 with h | h
      · obtain ⟨v, -, rfl⟩ := mem_image.mp h; exact upPairs_subset _ _
      · obtain ⟨v, -, rfl⟩ := mem_image.mp h; exact upPairs_subset _ _
    · unfold starUp at hT
      exact (mem_filter.mp hT).2
    · have h3 : (#(starUp n) : ℝ) ≤ 2 * n := by
        have h4 : #(starUp n) ≤ 2 * n := by
          unfold starUp
          refine (card_filter_le _ _).trans ((card_union_le _ _).trans ?_)
          have h5 : #((univ : Finset (Fin n)).image fun v => upPairs {v} univ) ≤ n := by
            simpa using card_image_le (s := (univ : Finset (Fin n)))
              (f := fun v => upPairs {v} univ)
          have h6 : #((univ : Finset (Fin n)).image fun v => upPairs univ {v}) ≤ n := by
            simpa using card_image_le (s := (univ : Finset (Fin n)))
              (f := fun v => upPairs univ {v})
          omega
        exact_mod_cast h4
      have h4 : Real.exp (-(q * (((n : ℝ) - 1) / 2) / 16)) ≤ 1 / (n : ℝ) ^ 4 := by
        have h5 : Real.exp (-(4 * Real.log n)) = 1 / (n : ℝ) ^ 4 := by
          rw [Real.exp_neg, one_div]
          congr 1
          rw [mul_comm, Real.exp_mul, Real.exp_log hn0]
          norm_cast
        rw [← h5]
        refine Real.exp_le_exp.mpr ?_
        nlinarith
      calc (#(starUp n) : ℝ) * (2 * Real.exp (-(q * (((n : ℝ) - 1) / 2) / 16))) ≤
          2 * n * (2 * (1 / (n : ℝ) ^ 4)) := by gcongr
        _ = _ := by field_simp; norm_num
  refine le_trans (pr_mono hq.le hq1 (B := fun S =>
    (∃ T ∈ largeUp n κ, (#(S ∩ T) : ℝ) < q / 2 * #T) ∨
      ∃ T ∈ starUp n, (#(S ∩ T) : ℝ) < q / 2 * #T) fun S _ h => ?_)
    ((pr_or_le hq.le hq1).trans ((add_le_add e1 e2).trans (le_of_eq (by ring))))
  unfold Even₂ at h
  rw [not_and_or] at h
  push Not at h
  exact h

/-- Under the stated distribution and size hypotheses, the arc count from `X` to `Y` is at least
`3 q * #X * #Y / 16`. -/
theorem lowerPairs_of_even {n : ℕ} {q κ : ℝ} (hq : 0 < q) (hκ : 4 ≤ κ)
    {B : Fin n → Fin n → Prop} {S₁ S₂ : Finset (Sym2 (Fin n))} (e1 : Even₂ n q κ S₁)
    (e2 : Even₂ n q κ S₂) (h1 : ∀ x y, x < y → s(x, y) ∈ S₁ → B x y)
    (h2 : ∀ x y, y < x → s(x, y) ∈ S₂ → B x y) (X Y : Finset (Fin n)) (hX : κ ≤ #X)
    (hY : κ ≤ #Y) : 3 / 16 * q * #X * #Y ≤ (pairCount B X Y : ℝ) := by
  classical
  have h3 := card_upPairs_add X Y
  have h4 := card_up_le_pairCount h1 h2 X Y
  have h3' : (#X : ℝ) * #Y ≤ #(upPairs X Y) + #(upPairs Y X) + #X := by exact_mod_cast h3
  have h4' : (#(S₁ ∩ upPairs X Y) : ℝ) + #(S₂ ∩ upPairs Y X) ≤ pairCount B X Y := by
    exact_mod_cast h4
  have hX0 : (0 : ℝ) < #X := by linarith
  have h5 : (#X : ℝ) * 4 ≤ #X * #Y := by gcongr; linarith
  have h6 : κ ^ 2 ≤ #X * #Y := by
    rw [sq]; gcongr
  have hmem : ∀ X Y : Finset (Fin n), 3 / 8 * κ ^ 2 ≤ (#(upPairs X Y) : ℝ) →
      upPairs X Y ∈ largeUp n κ := by
    intro X Y h
    unfold largeUp
    exact mem_image.mpr ⟨(X, Y), mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩
  have c0 : (0 : ℝ) ≤ #(S₁ ∩ upPairs X Y) := Nat.cast_nonneg _
  have c1 : (0 : ℝ) ≤ #(S₂ ∩ upPairs Y X) := Nat.cast_nonneg _
  rcases le_total (3 / 8 * ((#X : ℝ) * #Y)) #(upPairs X Y) with h7 | h7
  · have h8 := e1.1 _ (hmem X Y (by linarith))
    have h9 : q / 2 * (3 / 8 * ((#X : ℝ) * #Y)) ≤ q / 2 * #(upPairs X Y) := by gcongr
    linarith
  · have h7' : 3 / 8 * ((#X : ℝ) * #Y) ≤ #(upPairs Y X) := by linarith
    have h8 := e2.1 _ (hmem Y X (by linarith))
    have h9 : q / 2 * (3 / 8 * ((#X : ℝ) * #Y)) ≤ q / 2 * #(upPairs Y X) := by gcongr
    linarith

open Classical in
/-- If `q > 0` and a relation includes the increasing and decreasing arcs of two respective `Even₂`
pair sets at rate `q`, both directed degrees at each vertex are at least `q (n - 1) / 4`. -/
theorem degree_of_even {n : ℕ} {q κ : ℝ} (hq : 0 < q) {B : Fin n → Fin n → Prop}
    {S₁ S₂ : Finset (Sym2 (Fin n))} (e1 : Even₂ n q κ S₁) (e2 : Even₂ n q κ S₂)
    (h1 : ∀ x y, x < y → s(x, y) ∈ S₁ → B x y) (h2 : ∀ x y, y < x → s(x, y) ∈ S₂ → B x y)
    (v : Fin n) : q * ((n : ℝ) - 1) / 4 ≤ #{y | B v y} ∧ q * ((n : ℝ) - 1) / 4 ≤ #{x | B x v} := by
  have h3 := card_upPairs_add ({v} : Finset (Fin n)) univ
  rw [card_singleton, one_mul, card_univ, Fintype.card_fin] at h3
  have h3' : (n : ℝ) ≤ #(upPairs {v} (univ : Finset (Fin n))) +
      #(upPairs (univ : Finset (Fin n)) {v}) + 1 := by exact_mod_cast h3
  have m1 : ((n : ℝ) - 1) / 2 ≤ #(upPairs {v} (univ : Finset (Fin n))) →
      upPairs {v} (univ : Finset (Fin n)) ∈ starUp n := fun h => by
    unfold starUp
    exact mem_filter.mpr ⟨mem_union_left _ (mem_image_of_mem _ (mem_univ v)), h⟩
  have m2 : ((n : ℝ) - 1) / 2 ≤ #(upPairs (univ : Finset (Fin n)) {v}) →
      upPairs (univ : Finset (Fin n)) {v} ∈ starUp n := fun h => by
    unfold starUp
    exact mem_filter.mpr ⟨mem_union_right _ (mem_image_of_mem _ (mem_univ v)), h⟩
  have key : ∀ x y : ℝ, q / 2 * x ≤ y → ((n : ℝ) - 1) / 2 ≤ x → q * ((n : ℝ) - 1) / 4 ≤ y := by
    intro x y hxy hx
    have : q / 2 * (((n : ℝ) - 1) / 2) ≤ q / 2 * x := by gcongr
    linarith
  constructor
  · have h4 := card_up_le_pairCount h1 h2 {v} univ
    rw [pairCount_eq_sum, sum_singleton] at h4
    have h4' : (#(S₁ ∩ upPairs {v} univ) : ℝ) + #(S₂ ∩ upPairs univ {v}) ≤ #{y | B v y} := by
      exact_mod_cast h4
    have c0 : (0 : ℝ) ≤ #(S₁ ∩ upPairs {v} univ) := Nat.cast_nonneg _
    have c1 : (0 : ℝ) ≤ #(S₂ ∩ upPairs univ {v}) := Nat.cast_nonneg _
    rcases le_total (((n : ℝ) - 1) / 2) #(upPairs {v} (univ : Finset (Fin n))) with h | h
    · linarith [key _ _ (e1.2 _ (m1 h)) h]
    · have h' : ((n : ℝ) - 1) / 2 ≤ #(upPairs (univ : Finset (Fin n)) {v}) := by linarith
      linarith [key _ _ (e2.2 _ (m2 h')) h']
  · have h4 := card_up_le_pairCount h1 h2 univ {v}
    rw [pairCount_eq_sum', sum_singleton] at h4
    have h4' : (#(S₁ ∩ upPairs univ {v}) : ℝ) + #(S₂ ∩ upPairs {v} univ) ≤ #{x | B x v} := by
      exact_mod_cast h4
    have c0 : (0 : ℝ) ≤ #(S₁ ∩ upPairs univ {v}) := Nat.cast_nonneg _
    have c1 : (0 : ℝ) ≤ #(S₂ ∩ upPairs {v} univ) := Nat.cast_nonneg _
    rcases le_total (((n : ℝ) - 1) / 2) #(upPairs {v} (univ : Finset (Fin n))) with h | h
    · linarith [key _ _ (e2.2 _ (m1 h)) h]
    · have h' : ((n : ℝ) - 1) / 2 ≤ #(upPairs (univ : Finset (Fin n)) {v}) := by linarith
      linarith [key _ _ (e1.2 _ (m2 h')) h']

/-- For `n ≥ 10` and `0 ≤ q ≤ 1`, the probability that a random board subset of density `q` fails
`UpperPairs` with parameters `4q` and `48 log n` is at most `8 / n³`. -/
theorem pr_not_upper_le {n : ℕ} (hn : 10 ≤ n) {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    pr (completeBoard n) q (fun S => ¬ UpperPairs (fun x y => s(x, y) ∈ S) (4 * q)
      (48 * Real.log n)) ≤ 8 / (n : ℝ) ^ 3 := by
  classical
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (10 : ℝ) ≤ n := by exact_mod_cast hn
  have hl0 : 0 < Real.log n := Real.log_pos (by linarith)
  let F : Finset (Fin n) × Finset (Fin n) → Finset (Sym2 (Fin n)) := fun P =>
    (P.1 ×ˢ P.2).image (fun e => s(e.1, e.2)) ∩ completeBoard n
  let M : Finset (Fin n) × Finset (Fin n) → ℝ := fun P =>
    q * (#P.1 * #P.2) + 24 * Real.log n * (#P.1 + #P.2)
  let I : Finset (Finset (Fin n) × Finset (Fin n)) :=
    ((univ : Finset (Finset (Fin n))).erase ∅) ×ˢ ((univ : Finset (Finset (Fin n))).erase ∅)
  have hFc : ∀ P, (#(F P) : ℝ) ≤ #P.1 * #P.2 := by
    intro P
    have h1 : #(F P) ≤ #P.1 * #P.2 := by
      rw [← card_product]
      exact (card_le_card inter_subset_left).trans card_image_le
    exact_mod_cast h1
  -- failure gives a large deviation
  have hsub : ∀ S ⊆ completeBoard n, ¬ UpperPairs (fun x y => s(x, y) ∈ S) (4 * q)
      (48 * Real.log n) → ∃ P ∈ I, M P ≤ |(#(S ∩ F P) : ℝ) - q * #(F P)| := by
    intro S hS h
    unfold UpperPairs at h
    push Not at h
    obtain ⟨X, Y, hXY⟩ := h
    have hc : pairCount (fun x y => s(x, y) ∈ S) X Y ≤ 2 * #(S ∩ F (X, Y)) :=
      pairCount_le_of_mem fun x hx y hy h1 => mem_inter.mpr ⟨h1, mem_inter.mpr
        ⟨mem_image.mpr ⟨(x, y), mem_product.mpr ⟨hx, hy⟩, rfl⟩, hS h1⟩⟩
    have hc' : (pairCount (fun x y => s(x, y) ∈ S) X Y : ℝ) ≤ 2 * #(S ∩ F (X, Y)) := by
      exact_mod_cast hc
    have h0 : (0 : ℝ) < pairCount (fun x y => s(x, y) ∈ S) X Y := lt_of_le_of_lt (by positivity) hXY
    have hne : X ≠ ∅ ∧ Y ≠ ∅ := by
      constructor
      · rintro rfl; simp [pairCount] at h0
      · rintro rfl; simp [pairCount] at h0
    refine ⟨(X, Y), mem_product.mpr ⟨mem_erase.mpr ⟨hne.1, mem_univ _⟩,
      mem_erase.mpr ⟨hne.2, mem_univ _⟩⟩, ?_⟩
    refine le_trans ?_ (le_abs_self _)
    have h1 := mul_le_mul_of_nonneg_left (hFc (X, Y)) hq
    simp only [M] at h1 ⊢
    linarith
  -- one pair of sets
  set z := Real.exp (-(6 * Real.log n)) with hz
  have hz0 : 0 < z := Real.exp_pos _
  have hz1 : z = 1 / (n : ℝ) ^ 6 := by
    rw [hz, Real.exp_neg, one_div]
    congr 1
    rw [mul_comm, Real.exp_mul, Real.exp_log hn0]
    norm_cast
  have hone : ∀ P ∈ I, pr (completeBoard n) q (fun S => M P ≤ |(#(S ∩ F P) : ℝ) - q * #(F P)|) ≤
      2 * (z ^ #P.1 * z ^ #P.2) := by
    intro P hP
    have h1 : 0 < #P.1 := card_pos.mpr (nonempty_iff_ne_empty.mpr
      (ne_of_mem_erase (mem_product.mp hP).1))
    have h1' : (0 : ℝ) < #P.1 := by exact_mod_cast h1
    have hM : 0 < M P := by
      have : 0 < 24 * Real.log n * ((#P.1 : ℝ) + #P.2) := by positivity
      have h2 : 0 ≤ q * ((#P.1 : ℝ) * #P.2) := by positivity
      simp only [M]; linarith
    refine (pr_card_deviation inter_subset_right hq hq1 hM ?_ hM (by linarith)).trans ?_
    · have h2 := mul_le_mul_of_nonneg_left (hFc P) hq
      have : 0 ≤ 24 * Real.log n * ((#P.1 : ℝ) + #P.2) := by positivity
      simp only [M]; linarith
    · have h2 : (M P) ^ 2 / (4 * M P) = M P / 4 := by field_simp
      rw [h2, ← pow_add, hz, ← Real.exp_nat_mul]
      have h3 : Real.exp (-(M P / 4)) ≤ Real.exp (((#P.1 + #P.2 : ℕ) : ℝ) * -(6 * Real.log n)) := by
        refine Real.exp_le_exp.mpr ?_
        have h4 : 0 ≤ q * ((#P.1 : ℝ) * #P.2) := by positivity
        simp only [M]
        push_cast
        linarith
      linarith
  have hsum : ∑ X ∈ (univ : Finset (Finset (Fin n))).erase ∅, z ^ #X ≤ 2 * n * z := by
    have h1 : ∑ X : Finset (Fin n), z ^ #X = (z + 1) ^ n := by
      have h2 := sum_pow_mul_eq_add_pow z 1 (univ : Finset (Fin n))
      rw [powerset_univ, card_univ, Fintype.card_fin] at h2
      simpa using h2
    have h2 := add_sum_erase (univ : Finset (Finset (Fin n))) (fun X => z ^ #X) (mem_univ ∅)
    simp only [card_empty, pow_zero] at h2
    have hnz : n * z ≤ 1 := by
      rw [hz1, mul_one_div, div_le_one (by positivity)]
      exact le_self_pow₀ (by linarith) (by norm_num)
    have h3 : (z + 1) ^ n ≤ 1 + 2 * (n * z) := by
      calc (z + 1) ^ n ≤ Real.exp z ^ n := by gcongr; exact Real.add_one_le_exp z
        _ = Real.exp (n * z) := by rw [← Real.exp_nat_mul]
        _ ≤ 1 + 2 * (n * z) := by
            have h4 := abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x := n * z)
              (by rw [abs_of_pos (by positivity)]; exact hnz))
            have h5 : (n * z) ^ 2 ≤ n * z := by
              have : 0 < n * z := by positivity
              nlinarith
            linarith [h4.2]
    linarith
  calc _ ≤ pr (completeBoard n) q (fun S => ∃ P ∈ I, M P ≤ |(#(S ∩ F P) : ℝ) - q * #(F P)|) :=
        pr_mono hq hq1 hsub
    _ ≤ ∑ P ∈ I, 2 * (z ^ #P.1 * z ^ #P.2) :=
        (pr_exists_le _ _ hq hq1).trans (sum_le_sum hone)
    _ = 2 * ((∑ X ∈ (univ : Finset (Finset (Fin n))).erase ∅, z ^ #X) *
          ∑ X ∈ (univ : Finset (Finset (Fin n))).erase ∅, z ^ #X) := by
        rw [← mul_sum, sum_product, sum_mul_sum]
    _ ≤ 2 * ((2 * n * z) * (2 * n * z)) := by
        have h0 : 0 ≤ ∑ X ∈ (univ : Finset (Finset (Fin n))).erase ∅, z ^ #X :=
          sum_nonneg fun _ _ => by positivity
        gcongr
    _ = 8 / (n : ℝ) ^ 10 := by rw [hz1]; field_simp; norm_num
    _ ≤ _ := by gcongr <;> [linarith; norm_num]

end MathlibExt.GraphTheory.HamiltonCyclePacking
