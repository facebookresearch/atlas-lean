/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Distributions.Multinomial
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open ProbabilityTheory Finset Set

/-- **Reverse Pearson risk counts the categories that can actually occur.**
Take $n>0$ independent draws from a probability law $p$ on a finite nonempty alphabet of
size $k$, and let $f$ be its empirical frequency vector. The expected Pearson divergence
of $f$ from $p$, with denominator $p_j$, is $(s-1)/n$ where $s$ counts the positive masses
of $p$. Any outcome of positive sampling probability has zero count at all missing categories,
so only positive reference coordinates contribute. The largest such risk over the whole
simplex is $(k-1)/n$, and is attained.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part VI, Exercise VI.9(a), p. 664. The exercise asks for the empirical risk
formula $(k-1)/n$ on $k$ categories. The exact support-size formula, behavior at missing
categories and attained worst value over the simplex are proved here; no lower bound over all
estimators is claimed. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem empirical_pearson_support {X : Type*} [Fintype X] [Nonempty X] [DecidableEq X]
    (n : ℕ) (hn : 0 < n) :
    let k := (Fintype.card X : ℝ)
    let risk := fun p : X → ℝ => ∑ c ∈ piAntidiag univ n, multinomialReal n p c *
      ∑ j, ((c j : ℝ) / n - p j) ^ 2 / p j
    let valid := fun p : X → ℝ => (∀ j, 0 ≤ p j) ∧ (∑ j, p j) = 1
    (∀ p, valid p → (∀ c ∈ piAntidiag univ n, 0 < multinomialReal n p c →
      ∀ j, p j = 0 → c j = 0) ∧ risk p = (((univ.filter (fun j => 0 < p j)).card : ℝ) - 1) / n) ∧
      IsGreatest (risk '' {p | valid p}) ((k - 1) / n) := by
  classical
  intro k risk valid
  have n0 : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have k0 : 0 < k := Nat.cast_pos.mpr Fintype.card_pos
  have calcRisk p (hp : valid p) : risk p = (((univ.filter (fun j => 0 < p j)).card : ℝ)-1)/n := by
    have moment j : ∑ c ∈ piAntidiag univ n, ((c j : ℝ)-n*p j)^2*multinomialReal n p c =
        n*(p j-(p j)^2) := by
      simpa [sq] using sum_covariance_multinomialReal (N := n) hp.2 hp.1 j j
    have row j : (∑ c ∈ piAntidiag univ n, multinomialReal n p c * (((c j:ℝ)/n-p j)^2/p j))=
        ((if 0 < p j then (1:ℝ) else 0)-p j)/n := by
      by_cases pos : 0 < p j
      · have atom c : multinomialReal n p c * (((c j:ℝ)/n-p j)^2/p j) =
            (((c j:ℝ)-n*p j)^2*multinomialReal n p c)/(n^2*p j) := by field_simp [pos.ne',n0.ne']
        simp_rw [atom,← sum_div,moment,ite_eq_left pos]; field_simp [pos.ne',n0.ne']
      · simp [le_antisymm (le_of_not_gt pos) (hp.1 j)]
    dsimp only [risk]; simp_rw [mul_sum]; rw [sum_comm]
    simp_rw [row,← sum_div,sum_sub_distrib,hp.2]
    simp
  refine ⟨fun p hp => ⟨?_,calcRisk p hp⟩,?_⟩
  · intro c hc hc0 j hz; by_contra ne
    have h := sum_mul_multinomialReal (N := n) hp.2 hp.1 j
    have ub := single_le_sum (fun a _ => mul_nonneg (Nat.cast_nonneg (a j))
      (multinomialReal_nonneg (N := n) hp.1 a)) hc
    rw [hz,mul_zero] at h
    nlinarith [mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero ne) : 0<(c j:ℝ)) hc0]
  · let u := fun _ : X => 1/k
    have uv : valid u := ⟨fun _ => (one_div_pos.mpr k0).le,by simp [u,k,k0.ne']⟩
    refine ⟨⟨u,uv,?_⟩,?_⟩
    · rw [calcRisk u uv]; simp [u,k,Fintype.card_pos]
    · rintro _ ⟨p,hp,rfl⟩; rw [calcRisk p hp]; apply div_le_div_of_nonneg_right _ n0.le
      exact sub_le_sub_right (Nat.cast_le.mpr (card_le_univ _)) _

end InformationTheory
