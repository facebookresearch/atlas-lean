/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeNoiseStability
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

private lemma deficit (r : ℝ) (hr : 0 ≤ r) (h1 : r ≤ 1) (j k : ℕ) (hj : j ≤ k) :
    (j:ℝ)*(1-r^k) ≤ k*(1-r^j) := by
  have geom (a : ℕ) : (∑ i ∈ range a, r^i)*(1-r) = 1-r^a := by
    induction a with | zero => simp | succ a ih => rw [sum_range_succ,add_mul,ih,pow_succ]; ring
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hj
  have lo : (j:ℝ)*r^j ≤ ∑ i ∈ range j, r^i := by
    simpa using sum_le_sum (s := range j) (fun i hi =>
      pow_le_pow_of_le_one hr h1 (mem_range.mp hi).le)
  have hi : (∑ i ∈ range v, r^(j+i)) ≤ v*r^j := by
    simpa using sum_le_sum (s := range v) (fun i _ =>
      pow_le_pow_of_le_one hr h1 (Nat.le_add_right j i))
  rw [← geom, ← geom,sum_range_add]; push_cast
  have cross : 0 ≤ (v:ℝ)*(∑ i ∈ range j,r^i) - j*(∑ i ∈ range v,r^(j+i)) := by
    nlinarith only [mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg v),
      mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg j)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr h1) cross]

/-- **Measuring truncated spectral degree at a single noise level.**
For a sign oracle on $n$ uniform bits and an integer $k>0$, set $r=1-1/k$. Let $D$ be
the mean of $\min(|S|,k)/k$ under the squared Fourier coefficients. Then the noise
deficit $1-\operatorname{Stab}_r(f)$ lies between $(1-r^k)D$ and $D$. The deficit equals
twice the probability that two oracle answers differ when the second input flips each
bit independently with probability $1/(2k)$. The lower multiplier is attained on parities
of size $k$ when those exist; singletons attain the upper multiplier.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Theorem 2.49, p. 56, gives the spectral noise formula. Exercise 2.43(b), p.
64, asks for bounds on average tail weight using flip rate $1/k$ for $k\ge2$; Proposition 3.3,
p. 70, gives a concentration estimate. The comparison at $1/(2k)$ with the stated sharp
multipliers is proved here. -/
theorem truncated_spectral_noise {n : ℕ} (f : BoolCube n → ℝ) (sign : ∀ x, f x = 1 ∨ f x = -1)
    (k : ℕ) (hk : 0 < k) :
    let r := 1-1/(k:ℝ)
    let D := ∑ S, (min S.card k : ℕ)/(k:ℝ) * boolFourierCoeff n f S^2
    (1-r^k)*D ≤ 1-boolNoiseStab r f ∧ 1-boolNoiseStab r f ≤ D := by
  classical
  intro r D
  have kp : 0 < (k:ℝ) := by exact_mod_cast hk
  have k1 : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have r0 : 0 ≤ r := sub_nonneg.mpr (div_le_one_of_le₀ k1 kp.le)
  have r1 : r ≤ 1 := sub_le_self _ (by positivity)
  have norm : (∑ S, boolFourierCoeff n f S^2) = 1 := by
    rw [← expect_sq_eq_sum_boolFourierCoeff_sq]; have sqr x : f x^2=1 := by
      rcases sign x with h|h <;> norm_num [h]
    simp [sqr]
  have form : 1-boolNoiseStab r f = ∑ S, (1-r^S.card)*boolFourierCoeff n f S^2 := by
    simp only [sub_mul,one_mul,sum_sub_distrib,norm,boolNoiseStab_eq_sum]
  have lo j : (1-r^k)*((min j k : ℕ)/(k:ℝ)) ≤ 1-r^j := by
    by_cases le : j ≤ k
    · rw [min_eq_left le,mul_div_assoc',div_le_iff₀ kp]; nlinarith only [deficit r r0 r1 j k le]
    · rw [min_eq_right (by omega),div_self kp.ne',mul_one]
      exact sub_le_sub_left (pow_le_pow_of_le_one r0 r1 (by omega)) 1
  have hi j : 1-r^j ≤ (min j k : ℕ)/(k:ℝ) := by
    by_cases le : j ≤ k
    · rw [min_eq_left le]; have h (l : ℕ) : 1-r^l ≤ l/(k:ℝ) := by
        induction l with
        | zero => simp
        | succ l ih =>
          have b : r^l ≤ 1 := pow_le_one₀ r0 r1
          calc 1-r^(l+1) = (1-r^l)+r^l/k := by rw [pow_succ]; dsimp only [r]; ring
               _ ≤ l/(k:ℝ)+1/k := add_le_add ih (div_le_div_of_nonneg_right b kp.le)
               _ = _ := by push_cast; ring
      exact h j
    · rw [min_eq_right (by omega),div_self kp.ne']; linarith [pow_nonneg r0 j]
  rw [form]; dsimp only [D]; rw [mul_sum]
  exact ⟨sum_le_sum (fun S _ => by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (lo _) (sq_nonneg _)),
    sum_le_sum (fun S _ => mul_le_mul_of_nonneg_right (hi _) (sq_nonneg _))⟩

end BooleanCube
