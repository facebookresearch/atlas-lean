/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Inverse moments for a randomly permuted reservoir

A supply of good values may depend on the permutation, provided it is unchanged when
a good value is brought into the reservoir by swapping two positions. Double counting
these swaps controls every inverse moment without conditioning on the other reservoirs.
-/

@[expose] public section

noncomputable section

open Finset Function
open scoped BigOperators

namespace MathlibExt.Combinatorics.SimpleGraph.DegenerateEmbedding

open Equiv

variable {X : Type*}

/-- The size of the position pool `B` divided by the number of candidates `C`.
For an empty candidate set charge the entire pool size. -/
def deficit (B C : Finset X) : ℝ := B.card / (max 1 C.card : ℕ)

/-- The deficit is nonnegative for any pool and candidate set by `div_nonneg`. -/
lemma deficit_nonneg (B C : Finset X) : 0 ≤ deficit B C := by
  exact div_nonneg (by positivity) (by positivity)

variable [DecidableEq X]

/-- Positions in `B` whose images under `σ` belong to the good set `G`. -/
def available (B : Finset X) (σ : Perm X) (G : Finset X) : Finset X :=
  B.filter fun i => σ i ∈ G

private def cap (B : Finset X) (σ : Perm X) (G : Finset X) : ℝ :=
  (max 1 (available B σ G).card : ℕ)

private lemma cap_pos (B : Finset X) (σ : Perm X) (G : Finset X) :
    0 < cap B σ G := by
  unfold cap
  positivity

/-- By `Finset.card_insert_le`, a swap bringing a good value into `i` adds at most
one usable position. The truncated denominator therefore at most doubles. -/
private lemma cap_swap (B : Finset X) (σ : Perm X) (G : Finset X)
    (i j : X) (hj : σ j ∈ G) :
    cap B (σ * swap i j) G ≤ 2 * cap B σ G := by
  have sub : available B (σ * swap i j) G ⊆ insert i (available B σ G) := by
    intro x hx
    obtain ⟨hb, hg⟩ := mem_filter.mp hx
    by_cases hi : x = i
    · exact mem_insert.mpr (Or.inl hi)
    refine mem_insert.mpr (Or.inr (mem_filter.mpr ⟨hb, ?_⟩))
    by_cases h : x = j
    · exact h.symm ▸ hj
    · simpa [Perm.mul_apply, swap_apply_of_ne_of_ne hi h] using hg
  have h := (card_le_card sub).trans (card_insert_le i (available B σ G))
  unfold cap
  exact_mod_cast (show max 1 (available B (σ * swap i j) G).card ≤
    2 * max 1 (available B σ G).card by omega)

variable [Fintype X]

private def ratio (B : Finset X) (G : Perm X → Finset X) (σ : Perm X) : ℝ :=
  ((G σ).card / (Fintype.card X : ℝ)) * deficit B (available B σ (G σ))

private lemma ratio_nonneg (B : Finset X) (G : Perm X → Finset X) (σ : Perm X) :
    0 ≤ ratio B G σ := mul_nonneg (by positivity) (deficit_nonneg _ _)

variable {B : Finset X} {G : Perm X → Finset X}

private lemma swap_charge
    (stable : ∀ σ i, i ∈ B → ∀ j, σ j ∈ G σ → G (σ * swap i j) = G σ)
    (k : ℕ) (i : X) (hi : i ∈ B) (j : X) :
    (𝔼 σ : Perm X, if σ j ∈ G σ then ratio B G σ ^ k / cap B σ (G σ) else 0) ≤
      𝔼 σ : Perm X, if σ i ∈ G σ then
        2 ^ (k + 1) * ratio B G σ ^ k / cap B σ (G σ) else 0 := by
  let g (σ : Perm X) := if σ i ∈ G σ then
    2 ^ (k + 1) * ratio B G σ ^ k / cap B σ (G σ) else 0
  refine le_trans (b := 𝔼 σ : Perm X, g (σ * swap i j)) ?_
    (le_of_eq (Fintype.expect_equiv (Equiv.mulRight (swap i j)) _ g fun _ => rfl))
  refine expect_le_expect fun σ _ => ?_
  let τ := σ * swap i j
  by_cases h : σ j ∈ G σ
  · have he : G τ = G σ := stable σ i hi j h
    have hd : cap B τ (G τ) ≤ 2 * cap B σ (G σ) := he.symm ▸ cap_swap B σ (G σ) i j h
    have hp := cap_pos B σ (G σ)
    have hq := cap_pos B τ (G τ)
    have r : ratio B G σ ≤ 2 * ratio B G τ := by
      change ((G σ).card / (Fintype.card X : ℝ)) * (B.card / cap B σ (G σ)) ≤
        2 * (((G τ).card / (Fintype.card X : ℝ)) * (B.card / cap B τ (G τ)))
      rw [mul_left_comm, he]
      rw [he] at hd hq
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) B.card)]
    have hpow := pow_le_pow_left₀ (ratio_nonneg _ _ _) r k
    rw [mul_pow] at hpow
    have ht : τ i ∈ G τ := by rw [he]; simpa [τ] using h
    change _ ≤ g τ
    simp only [h, g, ht, ↓reduceIte]
    rw [div_le_div_iff₀ hp hq, pow_succ]
    apply (mul_le_mul hpow hd hq.le
      (mul_nonneg (by positivity) (pow_nonneg (ratio_nonneg _ _ _) _))).trans
    exact le_of_eq (by ring)
  simp only [h, ↓reduceIte]
  unfold g
  split
  · exact div_nonneg (mul_nonneg (by positivity) (pow_nonneg (ratio_nonneg _ _ _) _))
      (cap_pos _ _ _).le
  · exact le_rfl

private lemma ratio_succ [Nonempty X]
    (stable : ∀ σ i, i ∈ B → ∀ j, σ j ∈ G σ → G (σ * swap i j) = G σ) (k : ℕ) :
    (𝔼 σ, ratio B G σ ^ (k + 1)) ≤ 2 ^ (k + 1) * 𝔼 σ, ratio B G σ ^ k := by
  let N : ℝ := Fintype.card X
  have hn : 0 < N := by unfold N; positivity
  apply (mul_le_mul_iff_right₀ hn).mp
  calc
    _ = 𝔼 σ : Perm X, ∑ _i ∈ B, ∑ j : X, if σ j ∈ G σ then
        ratio B G σ ^ k / cap B σ (G σ) else 0 := by
      rw [mul_expect]
      refine expect_congr rfl fun σ _ => ?_
      have e : (∑ j : X, if σ j ∈ G σ then ratio B G σ ^ k / cap B σ (G σ) else 0) =
          (G σ).card * (ratio B G σ ^ k / cap B σ (G σ)) := by
        rw [Equiv.sum_comp σ (fun y => if y ∈ G σ then ratio B G σ ^ k / cap B σ (G σ)
          else 0), sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
      rw [e, sum_const, nsmul_eq_mul, pow_succ]
      conv_lhs =>
        rhs
        rhs
        change ((G σ).card / N) * (B.card / cap B σ (G σ))
      field_simp
    _ ≤ 𝔼 σ : Perm X, ∑ i ∈ B, ∑ _j : X, if σ i ∈ G σ then
        2 ^ (k + 1) * ratio B G σ ^ k / cap B σ (G σ) else 0 := by
      simp_rw [expect_sum_comm]
      exact sum_le_sum fun i hi => sum_le_sum fun j _ => swap_charge stable k i hi j
    _ ≤ _ := by
      rw [mul_expect, mul_expect]
      refine expect_le_expect fun σ _ => ?_
      simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_left _ hn.le
      change ((available B σ (G σ)).card : ℝ) * _ ≤ _
      have hcap : ((available B σ (G σ)).card : ℝ) ≤ cap B σ (G σ) := by
        unfold cap
        exact_mod_cast le_max_right _ _
      apply (mul_le_mul_of_nonneg_right hcap (div_nonneg
        (mul_nonneg (by positivity) (pow_nonneg (ratio_nonneg _ _ _) _)) (cap_pos _ _ _).le)).trans
      exact le_of_eq (mul_div_cancel₀ _ (cap_pos _ _ _).ne')

/-- For a uniform permutation of a nonempty finite type and any position pool `B`,
the `s`-th moment of the product of the deficit and the fraction of good values is
at most `(2 ^ s) ^ s` for every natural `s`. The set of good values `G σ` may depend on the
permutation but must be unchanged on swapping a good value into any position of `B`. -/
theorem reservoir_moment [Nonempty X]
    (stable : ∀ σ i, i ∈ B → ∀ j, σ j ∈ G σ → G (σ * swap i j) = G σ) (s : ℕ) :
    (𝔼 σ : Perm X, (((G σ).card / (Fintype.card X : ℝ)) *
      deficit B (available B σ (G σ))) ^ s) ≤ ((2 : ℝ) ^ s) ^ s := by
  suffices ∀ k ≤ s, (𝔼 σ, ratio B G σ ^ k) ≤ ((2 : ℝ) ^ s) ^ k from this s le_rfl
  intro k hk
  induction k with
  | zero => simp [expect_const univ_nonempty]
  | succ k ih =>
    rw [pow_succ' ((2 : ℝ) ^ s)]
    exact (ratio_succ stable k).trans (mul_le_mul
      (pow_le_pow_right₀ (by norm_num) hk) (ih (by omega))
      (expect_nonneg fun _ _ => pow_nonneg (ratio_nonneg _ _ _) _) (by positivity))

end MathlibExt.Combinatorics.SimpleGraph.DegenerateEmbedding
