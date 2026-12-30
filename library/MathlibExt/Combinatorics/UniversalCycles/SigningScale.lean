/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.Signing
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A local size threshold for the signing argument
-/

namespace MathlibExt.Combinatorics.UniversalCycles

private theorem exponential (s : ℕ) (C a : ℝ) (ha : 0 < a) : ∃ M : ℕ, ∀ n ≥ M,
    C * (n : ℝ) ^ s < Real.exp (a * Real.sqrt n) := by
  let x (n : ℕ) := a * Real.sqrt n
  have grow : Filter.Tendsto x Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop ha (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have limit := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (2 * s)).comp grow).const_mul
    (C / a ^ (2 * s))
  have eventual := limit.eventually_lt_const (show (C / a ^ (2 * s)) * 0 < 1 by simp)
  obtain ⟨M, good⟩ := Filter.eventually_atTop.mp eventual
  refine ⟨M, fun n hn ↦ ?_⟩
  have rep : (x n) ^ (2 * s) = a ^ (2 * s) * (n : ℝ) ^ s := by
    dsimp only [x]; rw [mul_pow, pow_mul (Real.sqrt n), Real.sq_sqrt (Nat.cast_nonneg n)]
  have h := good n hn
  change C / a ^ (2 * s) * ((x n) ^ (2 * s) * Real.exp (-(x n))) < 1 at h
  rw [rep, Real.exp_neg] at h
  have factor : C / a ^ (2 * s) * (a ^ (2 * s) * (n : ℝ) ^ s * (Real.exp (x n))⁻¹) =
      (C * (n : ℝ) ^ s) / Real.exp (x n) := by field_simp
  rw [factor] at h; simpa using (div_lt_iff₀ (Real.exp_pos _)).mp h

/-- **Signing polynomially many local tests.** Fix $s,c,h$ and $\epsilon>0$. For all
large enough integers $m$, take at most $cm$ coordinates and at most $hm^s$ tests with
coefficients of absolute value at most one. There are signs such that all signed sums
have absolute value below $\epsilon(\sqrt{\sqrt m})^3$. The size threshold depends only
on $s,c,h,\epsilon$, not on any larger ambient population.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: sampling a vortex; polynomial family estimate)][glockKuhnLoOsthus2023]. -/
public theorem polynomial_signing (s c h : ℕ) (ε : ℝ) (he : 0 < ε) : ∃ M : ℕ, 0 < M ∧
    ∀ m ≥ M, ∀ (A I : Type*) [Fintype A] [Fintype I], Fintype.card A ≤ c * m →
      Fintype.card I ≤ h * m ^ s → ∀ w : I → A → ℝ, (∀ i j, |w i j| ≤ 1) →
      ∃ b : A → Bool, ∀ i, |∑ j, (if b j then w i j else -(w i j))| <
        ε * (Real.sqrt (Real.sqrt m)) ^ 3 := by
  classical
  let C := (c : ℝ) + 1
  let a := ε ^ 2 / (2 * C)
  have posC : 0 < C := by dsimp [C]; positivity
  have posA : 0 < a := by dsimp only [a]; positivity
  obtain ⟨N, tail⟩ := exponential s (2 * h) a posA
  refine ⟨N + 1, Nat.succ_pos _, ?_⟩
  intro m hm A I fa fi dim tests w bounded
  have posM : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  let v := Real.sqrt (Real.sqrt m)
  have posV : 0 < v := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr posM)
  have vs : v ^ 2 = Real.sqrt m := Real.sq_sqrt (Real.sqrt_nonneg _)
  have vm : v ^ 4 = m := by rw [show v ^ 4 = (v ^ 2) ^ 2 by ring, vs, Real.sq_sqrt posM.le]
  let t := ε / (C * v)
  have posT : 0 < t := by dsimp only [t]; positivity
  apply simultaneous_signing w bounded t _ posT
  have small : (Fintype.card A : ℝ) ≤ C * m := by
    have le : (Fintype.card A : ℝ) ≤ (c : ℝ) * m := by exact_mod_cast dim
    dsimp only [C]; nlinarith
  have testBound : (Fintype.card I : ℝ) ≤ (h : ℝ) * (m : ℝ) ^ s := by exact_mod_cast tests
  have mult : t * (ε * v ^ 3) = a * Real.sqrt m + (C * m) * (t ^ 2 / 2) := by
    change ε / (C * v) * (ε * v ^ 3) =
      ε ^ 2 / (2 * C) * Real.sqrt m + C * m * ((ε / (C * v)) ^ 2 / 2)
    rw [← vs, ← vm]; field_simp; ring
  rw [mult, Real.exp_add]
  apply mul_lt_mul_of_lt_of_le_of_nonneg_of_pos _ _ (by positivity) (Real.exp_pos _)
  · exact (mul_le_mul_of_nonneg_left testBound (by norm_num)).trans_lt
      (by simpa only [← mul_assoc] using tail m (by omega))
  · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right small (by positivity))

end MathlibExt.Combinatorics.UniversalCycles
