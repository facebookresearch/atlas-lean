/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeNoiseStability
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset

/-- **Degree-wise criterion for the change in noise stability between two correlations.**
Fix a dimension $n$ and correlations $0\le a\le b\le1$. The increment of noise stability
is nonnegative. It is at most $C$ times the uniform variance for every real score exactly
when $C\ge b^k-a^k$ for each integer $1\le k\le n$. In particular, for $b<1$ one may take
$C=(b-a)/(1-b)$ independently of the dimension. The degree test is vacuous in dimension zero.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 2.46, p. 64, which asks for a variance-scaled Lipschitz bound
at nonnegative correlations below one. The characterization of every admissible
dimension-dependent constant by the degree-wise criterion, including the endpoint at one, is
derived here. -/
theorem two_correlation_stability_bound (n : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) :
    (∀ f : BoolCube n → ℝ, 0 ≤ boolNoiseStab b f - boolNoiseStab a f) ∧
      (∀ C : ℝ, (∀ f : BoolCube n → ℝ,
        boolNoiseStab b f - boolNoiseStab a f ≤ C * boolVariance f) ↔
        ∀ k : ℕ, 1 ≤ k → k ≤ n → b ^ k - a ^ k ≤ C) ∧
      (b < 1 → ∀ f : BoolCube n → ℝ, |boolNoiseStab b f - boolNoiseStab a f| ≤
        ((b - a) / (1 - b)) * boolVariance f) := by
  have expand (f : BoolCube n → ℝ) : boolNoiseStab b f - boolNoiseStab a f =
      ∑ S, (b^S.card-a^S.card)*boolFourierCoeff n f S^2 := by
    simp only [boolNoiseStab_eq_sum, ← sum_sub_distrib,sub_mul]
  have pos (f : BoolCube n → ℝ) : 0 ≤ boolNoiseStab b f - boolNoiseStab a f := by
    rw [expand]; exact sum_nonneg fun S _ =>
      mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ ha hab _)) (sq_nonneg _)
  have iff (C : ℝ) : (∀ f : BoolCube n → ℝ,
      boolNoiseStab b f - boolNoiseStab a f ≤ C * boolVariance f) ↔
        ∀ k : ℕ, 1 ≤ k → k ≤ n → b ^ k - a ^ k ≤ C := by
    constructor
    · intro h k hk kn
      obtain ⟨S, _, card⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n)))
        (by simpa using kn)
      have ne : S.Nonempty := card_pos.mp (by omega)
      have st (t : ℝ) : boolNoiseStab t (cubeChi n S)=t^k := by
        simp [boolNoiseStab_eq_sum,boolFourierCoeff_cubeChi,ite_pow,card,mul_ite]
      have var : boolVariance (cubeChi n S)=1 := by
        simp [boolVariance_eq_sum_sq,boolFourierCoeff_cubeChi,ite_pow,ne]
      simpa only [st,var,mul_one] using h (cubeChi n S)
    · intro h f
      rw [expand,boolVariance_eq_sum_sq,mul_sum,sum_filter]
      apply sum_le_sum; intro S _
      rcases S.eq_empty_or_nonempty with rfl|hne
      · simp
      · simpa only [hne,ite_true] using mul_le_mul_of_nonneg_right
          (h S.card hne.card_pos (card_le_univ S |>.trans_eq (Fintype.card_fin n)))
          (sq_nonneg (boolFourierCoeff n f S))
  refine ⟨pos,iff,?_⟩; intro interior f
  rw [abs_of_nonneg (pos f)]; apply (iff _).mpr _ f
  intro k _ _
  have bound (k : ℕ) : (b^k-a^k)*(1-b)≤b-a := by
    induction k with
    | zero => simpa using sub_nonneg.mpr hab
    | succ k ih =>
      have next := mul_le_mul_of_nonneg_left ih (ha.trans hab)
      have small := mul_le_mul_of_nonneg_left
        (pow_le_one₀ ha (hab.trans hb) : a ^ k ≤ 1)
        (mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hb))
      rw [pow_succ,pow_succ]; nlinarith only [next,small]
  exact (le_div_iff₀ (sub_pos.mpr interior)).mpr (bound k)

end BooleanCube
