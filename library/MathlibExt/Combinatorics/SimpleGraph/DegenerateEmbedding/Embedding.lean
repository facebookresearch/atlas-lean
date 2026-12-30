/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.DegenerateEmbedding.GreedyEmbedding
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Embedding from a positive density of seeds

Average the necessary inequality for a blocked tree over both the seed and the initial
permutation. The reference assignments are independent of these two random choices.
The swap bound applies separately to each vertex, even when the reservoirs are dependent.
-/

@[expose] public section

noncomputable section

open Finset Function
open scoped BigOperators

namespace MathlibExt.Combinatorics.SimpleGraph.DegenerateEmbedding

open Equiv

variable {V J I X : Type*} [Fintype V] [LinearOrder J] [Fintype I] [DecidableEq I]
  [Fintype X] [Nonempty X] [DecidableEq X]
  {H : SimpleGraph V} {r : V → J} {a : V → I} {pool : V → Finset X} {G : SimpleGraph X}
  {D : ℕ}

/-- Cost multiplier for batches with at most `D` parents per vertex. The factors
account for redistribution of the weights, successive squaring and the permutation
moment of order `2 ^ D`. -/
def multiplier (D : ℕ) : ℝ :=
  2 * ((2 * (D : ℝ) + 1) ^ (2 ^ D) * ((2 : ℝ) ^ (2 ^ D)) ^ (2 ^ D))

omit [DecidableEq I] [Fintype I] [Nonempty X] in
private lemma obstruction [DecidableEq V] (hr : ∀ v u, H.Adj v u → r v ≠ r u)
    (ha : ∀ v u, H.Adj v u → a v ≠ a u) (hp : ∀ v, (pool v).Nonempty)
    (sep : ∀ v u, r v ≠ r u → Disjoint (pool v) (pool u)) (fail : ¬H.IsContained G)
    {b : ℝ} (hb : 0 < b) {s : ℕ} (z : I → Fin s → X) (σ : Perm X) (f : V → X) :
    seedWeight G z ≤ ∑ v, (weights (earlier H r) (charge pool) b (Fintype.card V) v *
      b ^ (2 ^ (earlier H r v).card - 1)) * (𝔼 u ∈ Fintype.piFinset pool,
        seedWeight G z * cost G z (a v) (earlier H r v) (pool v) σ u ^
          (2 ^ (earlier H r v).card)) := by
  have h := Blocked.one_le (w := charge pool) (P := earlier H r)
    (cost := fun v => cost G z (a v) (earlier H r v) (pool v) σ) hp
    (fun v => by unfold charge; positivity) hb (fun _ _ => cost_nonneg _ _ _ _ _ _ _)
    (fun _ _ _ h => cost_congr h) (blocked_of_not_contained hr ha hp sep fail z σ f)
  have hz : 0 ≤ seedWeight G z := by unfold seedWeight; split <;> simp
  apply (le_mul_of_one_le_right hz h).trans
  rw [mul_sum]
  refine le_of_eq (sum_congr rfl fun v _ => ?_)
  simp_rw [← mul_expect]
  ring

variable [DecidableEq V]

private lemma average_cost (hp : ∀ v, (pool v).Nonempty)
    (sep : ∀ v u, r v ≠ r u → Disjoint (pool v) (pool u))
    (hD : ∀ v, (earlier H r v).card ≤ D) (G : SimpleGraph X) (a : V → I) (v : V) :
    (𝔼 z : I → Fin (2 ^ D) → X, 𝔼 σ : Perm X, 𝔼 u ∈ Fintype.piFinset pool,
      seedWeight G z * cost G z (a v) (earlier H r v) (pool v) σ u ^
        (2 ^ (earlier H r v).card)) ≤ ((2 : ℝ) ^ (2 ^ D)) ^ (2 ^ D) := by
  simp_rw [expect_comm (univ : Finset (Perm X)) (Fintype.piFinset pool)]
  rw [expect_comm]
  refine expect_le (Fintype.piFinset_nonempty.mpr hp) fun f hf =>
    reference_bound (hp v) ?_ (by positivity) (Nat.pow_le_pow_right (by decide) (hD v)) G (a v)
  intro u hu
  exact disjoint_left.mp (sep u v (mem_earlier.mp hu).2.ne) (Fintype.mem_piFinset.mp hf u)

omit [DecidableEq V] [DecidableEq X] in
/-- Suppose adjacent vertices have different ranks and different colours and each
vertex has at most `D` neighbours of lower rank. Assign nonempty position pools in
the finite nonempty host, disjoint for vertices of distinct ranks. An average
cross-edge indicator for rows of length `2 ^ D` strictly above `multiplier D` times
the total terminal weight guarantees a copy, with no inducedness requirement. -/
theorem embed_of_density (hr : ∀ v u, H.Adj v u → r v ≠ r u)
    (ha : ∀ v u, H.Adj v u → a v ≠ a u) (hp : ∀ v, (pool v).Nonempty)
    (sep : ∀ v u, r v ≠ r u → Disjoint (pool v) (pool u))
    (hD : ∀ v, (earlier H r v).card ≤ D)
    (h : multiplier D * (∑ v, charge pool v) <
      𝔼 z : I → Fin (2 ^ D) → X, seedWeight G z) : H.IsContained G := by
  classical
  by_contra fail
  let b := 2 * (D : ℝ) + 1
  have hb : 1 ≤ b := le_add_of_nonneg_left (by positivity)
  have hb' : 0 < b := zero_lt_one.trans_le hb
  have hw (v) : 0 ≤ charge pool v := by unfold charge; positivity
  let W := weights (earlier H r) (charge pool) b (Fintype.card V)
  let K := ((2 : ℝ) ^ (2 ^ D)) ^ (2 ^ D)
  obtain ⟨f, -⟩ := Fintype.piFinset_nonempty.mpr hp
  apply h.not_ge
  calc
    _ ≤ 𝔼 z : I → Fin (2 ^ D) → X, 𝔼 σ : Perm X, ∑ v,
        (W v * b ^ (2 ^ (earlier H r v).card - 1)) * (𝔼 u ∈ Fintype.piFinset pool,
          seedWeight G z * cost G z (a v) (earlier H r v) (pool v) σ u ^
            (2 ^ (earlier H r v).card)) := by
      refine expect_le_expect fun z _ => ?_
      conv_lhs => rw [← expect_const (univ_nonempty (α := Perm X)) (seedWeight G z)]
      exact expect_le_expect fun σ _ => obstruction hr ha hp sep fail hb' z σ f
    _ ≤ ∑ v, W v * (b ^ (2 ^ D) * K) := by
      simp_rw [expect_sum_comm]
      refine sum_le_sum fun v _ => ?_
      simp_rw [← mul_expect _ _ (W v * _)]
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (weights_mono hw hb' _ _).1
      apply (mul_le_mul_of_nonneg_left (average_cost hp sep hD G a v) (by positivity)).trans
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb ((Nat.sub_le _ _).trans
        (Nat.pow_le_pow_right (by decide) (hD v)))) (by positivity)
    _ ≤ _ := by
      rw [← sum_mul]
      have hpar (v) : 2 * ((earlier H r v).card : ℝ) ≤ b := by
        unfold b
        linarith [show ((earlier H r v).card : ℝ) ≤ D by exact_mod_cast hD v]
      apply (mul_le_mul_of_nonneg_right (sum_weights_le hw hb' hpar (Fintype.card V))
        (show 0 ≤ b ^ (2 ^ D) * K by unfold K; positivity)).trans
      exact le_of_eq (by unfold K multiplier b; ring)

end MathlibExt.Combinatorics.SimpleGraph.DegenerateEmbedding
