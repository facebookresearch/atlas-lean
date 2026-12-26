/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeFriedgut
public import MathlibExt.Analysis.Fourier.BooleanCubeSpectral
public import MathlibExt.Analysis.Fourier.BooleanCubeAffinity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

private lemma count_short {n k} (J : Finset (Fin n)) :
    (J.powerset.filter (fun S => S.card ≤ k)).card ≤ (J.card+1)^k := by
  classical
  let decode (w : Fin k → Option J) := (univ.image w).eraseNone.image Subtype.val
  have cover : J.powerset.filter (fun S => S.card ≤ k) ⊆ univ.image decode := by
    intro S hs; obtain ⟨sub,sz⟩ := mem_filter.mp hs
    let e := S.equivFin
    let w (i : Fin k) : Option J := if h : i.val < S.card then
      some ⟨(e.symm ⟨i.val,h⟩).val,(mem_powerset.mp sub) (e.symm ⟨i.val,h⟩).property⟩ else none
    refine mem_image.mpr ⟨w,mem_univ _,?_⟩; ext a; constructor
    · intro ha; obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
      obtain ⟨i,_,ei⟩ := mem_image.mp (mem_eraseNone.mp hj)
      dsimp only [w] at ei; split at ei
      · rename_i hi; have e' := Option.some.inj ei; rw [← e']; exact (e.symm ⟨i.val,hi⟩).property
      · contradiction
    · intro ha; let j : S := ⟨a,ha⟩; let i : Fin k := ⟨(e j).val,(e j).isLt.trans_le sz⟩
      refine mem_image.mpr ⟨⟨a,(mem_powerset.mp sub) ha⟩,
        mem_eraseNone.mpr (mem_image.mpr ⟨i,mem_univ _,?_⟩),rfl⟩
      simp [w,i,(e j).isLt,j]
  exact (card_le_card cover).trans (card_image_le.trans (by simp))

/-- **A parity predictor for low-influence functions.** Let $f$ take values $\pm1$ on $n$
independent uniform signs, with variance at least $1/2$. Its total influence $I$ is the sum
of the coordinate-flip disagreement probabilities. Set $k=\lceil8I\rceil$. There exists a
nonempty set $S$ of at most $k$ positions for which
$4(1+64I^3 9^k)^k\widehat f(S)^2\ge1$. Here $\widehat f(S)$ is the mean of $f$ times the
product of the signs in $S$. Choosing the better output sign for this parity gives prediction
accuracy $(1+|\widehat f(S)|)/2$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Corollary 9.32, p. 270, gives a nonempty parity of degree $O(I)$ with
squared coefficient at least $\exp(-O(I^2))$ when variance is at least one half. The concrete
cutoff and finite lower bound are proved here. -/
theorem low_influence_parity_predictor {n : ℕ} (f : BoolCube n → ℝ)
    (hf : ∀ x, f x = 1 ∨ f x = -1) (var : 1 / 2 ≤ boolVariance f) :
    let I := boolTotalInfluence f
    let k := ⌈8*I⌉₊
    ∃ S : Finset (Fin n), S.Nonempty ∧ S.card ≤ k ∧
      1 ≤ 4*(1+64*I^3*9^k)^k * boolFourierCoeff n f S ^ 2 ∧
      ∃ b : ℝ, (b=1 ∨ b= -1) ∧ boolDist f (fun x => b*cubeChi n S x) =
        (1-|boolFourierCoeff n f S|)/2 := by
  classical
  intro I k; let a := boolFourierCoeff n f
  have pos : 0 < I := (by norm_num : (0:ℝ) < 1/2).trans_le
    (var.trans (boolVariance_le_boolTotalInfluence f))
  let J := univ.filter (fun i => (1/8:ℝ)^2 / (I^2*9^k) ≤ boolInfluence f i)
  let K := (J.powerset.filter (fun S => S.card ≤ k)).erase ∅
  have miss := sum_sq_not_subset_le_of_influence hf pos (by norm_num : (0:ℝ) < 1/8) k
  have high := sum_sq_card_gt_le f (by exact mul_pos (by norm_num : (0:ℝ)<8) pos)
  change (∑ S with 8*I < (S.card:ℝ), a S^2) ≤ I/(8*I) at high
  rw [show I/(8*I) = 1/8 by field_simp] at high
  have partition : boolVariance f ≤ (∑ S ∈ K, a S^2) +
      (∑ S with S.card ≤ k ∧ ¬S ⊆ J, a S^2) + ∑ S with 8*I < (S.card:ℝ), a S^2 := by
    simp only [boolVariance_eq_sum_sq,sum_filter]
    rw [show K = univ.filter (fun S => S.Nonempty ∧ S.card ≤ k ∧ S ⊆ J) by
      ext S
      simp only [K, Finset.mem_erase, Finset.mem_filter, Finset.mem_powerset,
        Finset.mem_univ, true_and, Finset.ne_empty_iff_nonempty, and_assoc,
        and_left_comm, and_comm], sum_filter]
    simp only [← sum_add_distrib]; apply sum_le_sum; intro S _
    have nneg : 0 ≤ a S ^ 2 := sq_nonneg _
    have imp : ¬ S.card ≤ k → 8*I < (S.card:ℝ) := fun h =>
      (Nat.le_ceil _).trans_lt (by exact_mod_cast lt_of_not_ge h)
    change (if S.Nonempty then a S^2 else 0) ≤ _
    split_ifs <;> first | linarith only [nneg] | grind
  change (∑ S with S.card ≤ k ∧ ¬S ⊆ J, a S^2) ≤ 1/8 at miss
  have mass : 1/4 ≤ ∑ S ∈ K, a S^2 := by linarith
  obtain ⟨S,hS,maxi⟩ := K.exists_max_image (fun S => a S^2) (by
    by_contra e; rw [not_nonempty_iff_eq_empty.mp e,sum_empty] at mass; norm_num at mass)
  have c : (K.card : ℝ) ≤ (1+64*I^3*9^k)^k := by
    have lim := card_influential_le f pos (by norm_num : (0:ℝ)<1/8) k
    change (J.card:ℝ) ≤ I^3*9^k/(1/8)^2 at lim
    have bound : (J.card:ℝ) + 1 ≤ 1+64*I^3*9^k := by norm_num at lim; linarith
    have natural := (card_le_card (erase_subset ∅ _)).trans (count_short (k := k) J)
    exact (by exact_mod_cast natural : (K.card:ℝ) ≤ (J.card+1:ℝ)^k).trans
      (pow_le_pow_left₀ (by positivity) bound k)
  have upper := (sum_le_sum (fun U hU => maxi U hU)).trans_eq (sum_const _)
  simp only [nsmul_eq_mul] at upper
  refine ⟨S,nonempty_iff_ne_empty.mpr (mem_erase.mp hS).1,
    (mem_filter.mp (mem_erase.mp hS).2).2,?_,?_⟩
  · change 1 ≤ _ * a S^2; linarith [mul_le_mul_of_nonneg_right c (sq_nonneg (a S))]
  · have dist := boolDist_cubeChi_eq hf S
    by_cases z : 0 ≤ boolFourierCoeff n f S
    · refine ⟨1,Or.inl rfl,?_⟩; simp only [one_mul,abs_of_nonneg z,dist]; ring
    · have comp : boolDist f (fun x => -cubeChi n S x) = 1-boolDist f (cubeChi n S) := by
        rw [boolDist,boolDist, ← Fintype.expect_const (ι := BoolCube n) (1:ℝ), ← expect_sub_distrib]
        apply expect_congr rfl; intro x _; rcases hf x with q|q <;>
          rcases cubeChi_eq_one_or_neg_one S x with h|h <;> norm_num [q,h]
      refine ⟨-1,Or.inr rfl,?_⟩; simp only [neg_one_mul,comp,dist,abs_of_neg (lt_of_not_ge z)]; ring

end BooleanCube
