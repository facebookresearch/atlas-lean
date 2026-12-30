/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

/-!
# Moments of the total selected hyperedge weight

Nonnegative real weights are attached to the edges of a uniform hypergraph. For a random vertex
subset with independent Bernoulli coordinates, weighted link bounds control every integer moment
of the sum of the weights of edges entirely contained in the subset.
-/

@[expose] public section

namespace FourFiveColouring

namespace WeightedHypergraphMoment

open Finset

private theorem subset_term_le {α : Type*} [DecidableEq α] {e U : Finset α} {k : ℕ}
    (he : e.card = k) {q : ℝ} (hq : 0 ≤ q) :
    q ^ (e \ U).card ≤ ∑ j ∈ range (k + 1), ∑ T ∈ U.powersetCard j,
      if T ⊆ e then q ^ (k - j) else 0 := by
  let T := e ∩ U
  have hT : T ∈ U.powersetCard T.card := mem_powersetCard.mpr ⟨inter_subset_right, rfl⟩
  have hTk : T.card ≤ k := he ▸ card_le_card (inter_subset_left (s₁ := e) (s₂ := U))
  have hcard : (e \ U).card = k - T.card := by
    have h := card_sdiff_add_card_inter e U
    dsimp [T]
    omega
  have hnonneg (j : ℕ) (s : Finset α) : 0 ≤ (if s ⊆ e then q ^ (k - j) else 0) := by
    split <;> positivity
  rw [hcard]
  exact (show q ^ (k - T.card) = (if T ⊆ e then q ^ (k - T.card) else 0) by
    rw [ite_eq_left (inter_subset_left (s₁ := e) (s₂ := U))]).le.trans <|
    (single_le_sum (fun s _ => hnonneg T.card s) hT).trans <|
      single_le_sum (fun j _ => sum_nonneg (s := U.powersetCard j) (fun s _ => hnonneg j s))
        (mem_range.mpr (Nat.lt_succ_of_le hTk))

private theorem extension_bound {α : Type*} [DecidableEq α] (F : Finset (Finset α))
    (a : Finset α → ℝ) (ha : ∀ e ∈ F, 0 ≤ a e) {k b : ℕ} (hF : ∀ e ∈ F, e.card = k)
    {q : ℝ} (hq : 0 ≤ q) (M : ℕ → ℝ) (hM : ∀ j ≤ k, 0 ≤ M j)
    (hlink : ∀ T : Finset α, T.card ≤ k →
      (∑ e ∈ F with T ⊆ e, a e) * q ^ (k - T.card) ≤ M T.card)
    (U : Finset α) (hU : U.card ≤ b) :
    ∑ e ∈ F, a e * q ^ (e \ U).card ≤ ∑ j ∈ range (k + 1), (b : ℝ) ^ j * M j := by
  calc
    _ ≤ ∑ e ∈ F, a e * (∑ j ∈ range (k + 1), ∑ T ∈ U.powersetCard j,
        if T ⊆ e then q ^ (k - j) else 0) :=
      sum_le_sum fun e he => mul_le_mul_of_nonneg_left (subset_term_le (hF e he) hq) (ha e he)
    _ = ∑ j ∈ range (k + 1), ∑ T ∈ U.powersetCard j, ∑ e ∈ F,
        if T ⊆ e then a e * q ^ (k - j) else 0 := by
      simp only [mul_sum, mul_ite, mul_zero]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ j ∈ range (k + 1), ∑ _T ∈ U.powersetCard j, M j := by
      refine sum_le_sum fun j hj => sum_le_sum fun T hT => ?_
      obtain ⟨_, hcard⟩ := mem_powersetCard.mp hT
      have hjk : j ≤ k := Nat.le_of_lt_succ (mem_range.mp hj)
      rw [← sum_filter, ← sum_mul]
      simpa only [hcard] using hlink T (hcard ▸ hjk)
    _ ≤ _ := by
      refine sum_le_sum fun j hj => ?_
      simp only [sum_const, nsmul_eq_mul, card_powersetCard]
      apply mul_le_mul_of_nonneg_right _ (hM j (Nat.le_of_lt_succ (mem_range.mp hj)))
      exact_mod_cast (Nat.choose_le_pow U.card j).trans (Nat.pow_le_pow_left hU j)

private noncomputable def rootedMoment {α Ω : Type*} [DecidableEq α] [Fintype Ω]
    (F : Finset (Finset α)) (a : Finset α → ℝ) (w : Ω → ℝ) (X : Ω → Finset α)
    (m : ℕ) (U : Finset α) : ℝ :=
  ∑ ω, if U ⊆ X ω then w ω * (∑ e ∈ F with e ⊆ X ω, a e) ^ m else 0

private theorem moment_step {α Ω : Type*} [DecidableEq α] [Fintype Ω]
    (F : Finset (Finset α)) (a : Finset α → ℝ) (w : Ω → ℝ) (X : Ω → Finset α)
    (m : ℕ) (U : Finset α) :
    rootedMoment F a w X (m + 1) U = ∑ e ∈ F, a e * rootedMoment F a w X m (U ∪ e) := by
  classical
  unfold rootedMoment
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  by_cases hu : U ⊆ X ω
  · simp only [union_subset_iff, hu, true_and, ite_true, mul_ite, mul_zero, ← sum_filter,
      ← sum_mul, pow_succ]
    ac_rfl
  · simp [union_subset_iff, hu]

/- For a `k`-uniform family with nonnegative edge weights, suppose the joint inclusion mass
of each set `T` is `q ^ T.card` and the total weight on edges containing `T`, multiplied by
`q ^ (k - T.card)`, is at most `M T.card`. The `r`th moment of the selected weight is at most
`(∑ j ≤ k, (k * r) ^ j * M j) ^ r`. -/
private theorem moment_le {α Ω : Type*} [DecidableEq α] [Fintype Ω] (F : Finset (Finset α))
    (a : Finset α → ℝ) (ha : ∀ e ∈ F, 0 ≤ a e) (X : Ω → Finset α) (w : Ω → ℝ)
    {q : ℝ} (hq : 0 ≤ q) (hlaw : ∀ T : Finset α, (∑ ω, if T ⊆ X ω then w ω else 0) = q ^ T.card)
    {k : ℕ} (hF : ∀ e ∈ F, e.card = k) (M : ℕ → ℝ) (hM : ∀ j ≤ k, 0 ≤ M j)
    (hlink : ∀ T : Finset α, T.card ≤ k →
      (∑ e ∈ F with T ⊆ e, a e) * q ^ (k - T.card) ≤ M T.card) (r : ℕ) :
    (∑ ω, w ω * (∑ e ∈ F with e ⊆ X ω, a e) ^ r) ≤
      (∑ j ∈ range (k + 1), ((k * r : ℕ) : ℝ) ^ j * M j) ^ r := by
  let B := ∑ j ∈ range (k + 1), ((k * r : ℕ) : ℝ) ^ j * M j
  have hB : 0 ≤ B := sum_nonneg fun j hj =>
    mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (hM j (Nat.le_of_lt_succ (mem_range.mp hj)))
  have bound (m : ℕ) (U : Finset α) (hsize : U.card + k * m ≤ k * r) :
      rootedMoment F a w X m U ≤ q ^ U.card * B ^ m := by
    induction m generalizing U with
    | zero => simpa only [rootedMoment, pow_zero, mul_one] using (hlaw U).le
    | succ m ih =>
      rw [moment_step]
      calc
        _ ≤ ∑ e ∈ F, a e * (q ^ (U ∪ e).card * B ^ m) := by
          refine sum_le_sum fun e he => mul_le_mul_of_nonneg_left (ih (U ∪ e) ?_) (ha e he)
          have hcard := (card_union_le (s := U) (t := e)).trans_eq (congrArg (U.card + ·) (hF e he))
          rw [Nat.mul_succ] at hsize
          omega
        _ = q ^ U.card * (∑ e ∈ F, a e * q ^ (e \ U).card) * B ^ m := by
          rw [mul_sum, sum_mul]
          refine sum_congr rfl fun e _ => ?_
          have hc : U.card + (e \ U).card = (U ∪ e).card := by
            rw [← card_union_of_disjoint disjoint_sdiff, union_sdiff_self_eq_union]
          rw [← hc, pow_add]
          ac_rfl
        _ ≤ q ^ U.card * B * B ^ m := by
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg hB _)
          apply mul_le_mul_of_nonneg_left _ (pow_nonneg hq _)
          exact extension_bound F a ha hF hq M hM hlink U (by omega)
        _ = q ^ U.card * B ^ (m + 1) := by rw [pow_succ]; ac_rfl
  simpa [rootedMoment, B] using bound r ∅ (by simp)

/-- **Moment bound for a weighted uniform family.** In a finite nonnegative law with inclusion
masses $q^{|T|}$, $q\geq0$, let $F$ be $k$-uniform with nonnegative edge weights. Suppose every
link at $T$, weighted and multiplied by $q^{k-|T|}$, is at most $M_{|T|}\geq0$ for $|T|\leq k$.
The mass of completed weight at least $t>0$ is at most $(t^{-1}\sum_{j=0}^k(kr)^j M_j)^r$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
theorem upperTail_le {α Ω : Type*} [DecidableEq α] [Fintype Ω] (F : Finset (Finset α))
    (a : Finset α → ℝ) (ha : ∀ e ∈ F, 0 ≤ a e) (X : Ω → Finset α) (w : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) {q : ℝ} (hq : 0 ≤ q)
    (hlaw : ∀ T : Finset α, (∑ ω, if T ⊆ X ω then w ω else 0) = q ^ T.card)
    {k : ℕ} (hF : ∀ e ∈ F, e.card = k) (M : ℕ → ℝ) (hM : ∀ j ≤ k, 0 ≤ M j)
    (hlink : ∀ T : Finset α, T.card ≤ k →
      (∑ e ∈ F with T ⊆ e, a e) * q ^ (k - T.card) ≤ M T.card) (r : ℕ) {t : ℝ} (ht : 0 < t) :
    (∑ ω, if t ≤ ∑ e ∈ F with e ⊆ X ω, a e then w ω else 0) ≤
      ((∑ j ∈ range (k + 1), ((k * r : ℕ) : ℝ) ^ j * M j) / t) ^ r := by
  rw [div_pow, le_div_iff₀ (pow_pos ht r), sum_mul]
  refine le_trans (sum_le_sum (g := fun ω => w ω * (∑ e ∈ F with e ⊆ X ω, a e) ^ r) ?_)
    (moment_le F a ha X w hq hlaw hF M hM hlink r)
  intro ω _
  split
  · rename_i hc
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le hc r) (hw ω)
  · rw [zero_mul]
    exact mul_nonneg (hw ω) (pow_nonneg (sum_nonneg fun e he => ha e (mem_filter.mp he).1) _)

end WeightedHypergraphMoment

end FourFiveColouring
