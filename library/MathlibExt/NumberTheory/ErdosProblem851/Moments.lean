/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ErdosProblem851.ShiftSieve
import Mathlib.MeasureTheory.Measure.Count
import MathlibExt.NumberTheory.DuffinSchaeffer.UnionBound
import Mathlib.Tactic

/-! # Finite first and second moment estimates for shifted survivor sets -/

namespace MathlibExt.NumberTheory.Romanoff

open Finset Brun

/-- **Finite union second moment.** For a family of finite sets indexed by a finite set $T$,
the square of the sum of the set sizes is at most the union size times the sum of all ordered
pairwise intersection sizes, including the diagonal. -/
public theorem card_biUnion_moment {α ι : Type*} [DecidableEq α] (T : Finset ι) (S : ι → Finset α) :
    (∑ i ∈ T, ((S i).card : ℝ)) ^ 2 ≤ ((T.biUnion S).card : ℝ) *
      ∑ i ∈ T, ∑ j ∈ T, (((S i) ∩ (S j)).card : ℝ) := by
  classical
  let ms : MeasurableSpace α := ⊤
  have hm (A : Set α) : MeasurableSet A := trivial
  have hc (A : Finset α) : MeasureTheory.Measure.count (A : Set α) = A.card :=
    MeasureTheory.Measure.count_apply_finset' (hm _)
  have h := DuffinSchaeffer.sq_sum_measure_le MeasureTheory.Measure.count T
    (fun i ↦ (S i : Set α)) (fun i ↦ hm _)
  have hU : (⋃ i ∈ T, (S i : Set α)) = ↑(T.biUnion S) := by ext; simp
  simp only [hU, ← coe_inter, hc] at h
  have hnat : (∑ i ∈ T, (S i).card) ^ 2 ≤ (T.biUnion S).card *
      ∑ i ∈ T, ∑ j ∈ T, (S i ∩ S j).card := by exact_mod_cast h
  exact_mod_cast hnat

private theorem sum_pairwise_le {α : Type*} [DecidableEq α] (S : ℕ → Finset α)
    (D F : ℝ) (hF : 0 ≤ F) (hD : ∀ i, ((S i).card : ℝ) ≤ D)
    (hrow : ∀ j : ℕ, (∑ i ∈ range j, (((S i) ∩ (S j)).card : ℝ)) ≤ j * F) (L : ℕ) :
    ∑ i ∈ range L, ∑ j ∈ range L, (((S i) ∩ (S j)).card : ℝ) ≤ L * D + (L : ℝ) ^ 2 * F := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hr : ∑ j ∈ range L, (((S L) ∩ (S j)).card : ℝ) =
        ∑ i ∈ range L, (((S i) ∩ (S L)).card : ℝ) := sum_congr rfl fun i _ ↦ by rw [inter_comm]
    rw [sum_range_succ]
    simp only [sum_range_succ, sum_add_distrib, inter_self, Nat.cast_add, Nat.cast_one, hr]
    linarith [hrow L, hD L]

private theorem reflected_correction {T : ℝ} {y : ℕ}
    (h : ∀ j : ℕ, (∑ i ∈ range j, correction y (2 ^ (i + 1) - 1)) ≤ j * T) (j : ℕ) :
    (∑ i ∈ range j, correction y (2 ^ (j - i) - 1)) ≤ j * T := by
  apply le_trans _ (h j)
  rw [← sum_range_reflect (fun i ↦ correction y (2 ^ (i + 1) - 1))]
  apply le_of_eq (sum_congr rfl _)
  intro i hi
  have := mem_range.mp hi
  rw [show j - 1 - i + 1 = j - i by omega]

/-- **Shift-sieve second moment.** Suppose $S_i$ is a subset of the survivors of shift $2^i$
for $y\ge2$ and cutoff $Z=2^{2^J}$ on $[0,N)$. Suppose the first $j$ correction factors have
sum at most $jT$ for every $j$, with $T\ge0$. Set $E=Z^{8(b+2)}$, $\delta=e^{288}/2^b\le1$.
Then the ordered intersections for $i,j<L$ sum to at most
$L(Ne^\delta V+E)+L^2(Ne^\delta V^2T+E)$. -/
public theorem sum_sift_inter_le (N J b y L : ℕ) (S : ℕ → Finset ℕ) (T : ℝ) (hT : 0 ≤ T)
    (hy : 2 ≤ y) (hδ : Real.exp 288 / 2 ^ b ≤ 1) (hS : ∀ i, S i ⊆ sift N y J (2 ^ i))
    (hrow : ∀ j : ℕ, (∑ i ∈ range j, correction y (2 ^ (i + 1) - 1)) ≤ j * T) :
    let K := N * Real.exp (Real.exp 288 / 2 ^ b)
    let E := (cutoff J : ℝ) ^ (8 * (b + 2))
    ∑ i ∈ range L, ∑ j ∈ range L, (((S i) ∩ (S j)).card : ℝ) ≤
      L * (K * volume y J + E) + (L : ℝ) ^ 2 * (K * volume y J ^ 2 * T + E) := by
  dsimp only
  apply sum_pairwise_le _ _ _ (by positivity)
  · intro i
    exact (Nat.cast_le.mpr (card_le_card (hS i))).trans (card_sift_bounds N J b y (2 ^ i) hy hδ).2
  · intro j
    let K := N * Real.exp (Real.exp 288 / 2 ^ b)
    let E := (cutoff J : ℝ) ^ (8 * (b + 2))
    calc
      _ ≤ ∑ i ∈ range j, (K * (volume y J ^ 2 * correction y (2 ^ (j - i) - 1)) + E) := by
        apply sum_le_sum
        intro i hi
        exact (Nat.cast_le.mpr (card_le_card (inter_subset_inter (hS i) (hS j)))).trans
          (card_sift_inter_le N J b y hy (mem_range.mp hi) hδ)
      _ = K * volume y J ^ 2 * (∑ i ∈ range j, correction y (2 ^ (j - i) - 1)) + j * E := by
        simp only [← mul_assoc, sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
      _ ≤ K * volume y J ^ 2 * (j * T) + j * E := by
        gcongr; exact reflected_correction hrow j
      _ = _ := by dsimp [K, E]; ring

end MathlibExt.NumberTheory.Romanoff
