/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.InverseSquaredGapComplexity
public import CSLibExt.MachineLearning.Bandit.SuccessiveRejects
public import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Comparison of the two gap complexities, for $K \ge 2$ arms with a unique best arm

**Question.** Two numbers measure how hard it is to find the best of $K$ arms from their samples:
the sum $H_1$ of the inverse squared gaps, and the largest rank-weighted inverse squared gap $H_2$.
How far apart can they be?

**Setting.** A stochastic bandit with $K \ge 2$ arms whose means have a unique largest one,
attained by the arm $i^*$. The gap of an arm $i \ne i^*$ is $\Delta_i = \mu^* - \mu_i$, and
$\Delta_{i^*} = \min_{i \ne i^*} \Delta_i$. Order the arms as $(1), (2), \dots, (K)$ by
nonincreasing mean, with $(1) = i^*$, so that
$\Delta_{(1)} = \Delta_{(2)} \le \Delta_{(3)} \le \dots \le \Delta_{(K)}$, and let

$$
H_1 = \sum_{i=1}^K \frac{1}{\Delta_i^2}, \qquad H_2 = \max_{1 \le j \le K} \frac{j}{\Delta_{(j)}^2},
\qquad \overline{\log}(K) = \frac12 + \sum_{i=2}^K \frac1i.
$$

* `normalizer_le_log`: $\overline{\log}(K) \le \log(2K)$ for $K \ge 1$, from the bound
  $1 + 1/2 + \dots + 1/K \le 1 + \log K$ on the harmonic numbers in Mathlib.
* `gapComplexity_comparison`: $H_2 \le H_1 \le \overline{\log}(K)\, H_2 \le \log(2K)\, H_2$.

**Reading.** The two complexities agree up to a factor $\log(2K)$. For two arms
$\overline{\log}(2) = 1$, so $H_1 = H_2$ (tests).

## References

* J.-Y. Audibert, S. Bubeck and R. Munos, *Best arm identification in multi-armed bandits*,
  COLT 2010.
-/

@[expose] public section

open Finset

namespace Cslib.MachineLearning.Bandit.BestArmIdentification

open Cslib.MachineLearning.Bandit.SuccessiveRejects

variable {K : ℕ}

-- The normalizer of `m + 1` arms is `1/2 + ∑_{s < m} 1/(s + 2)`.
private theorem normalizer_succ (m : ℕ) :
    normalizer (m + 1) = 1 / 2 + ∑ s ∈ range m, 1 / ((s : ℝ) + 2) := by
  rw [normalizer, Nat.add_sub_cancel, ← sum_range_reflect (fun s : ℕ => 1 / ((s : ℝ) + 2)) m]
  congr 1
  refine sum_congr rfl fun t ht => ?_
  have h : m + 1 - t = (m - 1 - t) + 2 := by have := mem_range.1 ht; omega
  rw [h]
  push_cast
  rfl

/-- **For $K \ge 1$ arms the harmonic normalizer is at most $\log(2K)$.** For every $K \ge 1$,
$\overline{\log}(K) = 1/2 + \sum_{i=2}^K 1/i \le \log(2K)$.

Source: derived here from the bound $1 + 1/2 + \dots + 1/K \le 1 + \log K$ on the harmonic numbers
in Mathlib, with $\log 2 \ge 1/2$. -/
theorem normalizer_le_log (hK : 1 ≤ K) : normalizer K ≤ Real.log (2 * K) := by
  obtain ⟨m, rfl⟩ : ∃ m, K = m + 1 := ⟨K - 1, by omega⟩
  have hharm : (harmonic (m + 1) : ℝ) = 1 + ∑ s ∈ range m, 1 / ((s : ℝ) + 2) := by
    rw [harmonic, sum_range_succ']
    push_cast
    rw [add_comm]
    congr 1
    · norm_num
    · refine sum_congr rfl fun s _ => ?_
      rw [one_div]
      ring_nf
  have hle := harmonic_le_one_add_log (m + 1)
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at this ⊢
    linarith
  rw [normalizer_succ, Real.log_mul (by norm_num) (by positivity)]
  push_cast at hle ⊢
  linarith

/-- **For $K \ge 2$ arms with a unique best arm,
$H_2 \le H_1 \le \overline{\log}(K)\, H_2 \le \log(2K)\, H_2$.** Let $\nu$ be a stochastic
bandit with $K \ge 2$ arms, and let the arms be enumerated as $(1), \dots, (K)$ with nonincreasing
means and a unique best arm: $\mu_{(2)} < \mu_{(1)}$. Then the inverse-squared-gap complexity
$H_1$, with the best arm $(1)$ as reference, and the rank-weighted gap complexity $H_2$ of this
enumeration satisfy

$$
H_2 \le H_1 \le \overline{\log}(K)\, H_2 \le \log(2K)\, H_2.
$$

The last inequality is $\overline{\log}(K) \le \log(2K)$, derived from the bound on the harmonic
numbers in Mathlib.

Source: in substance, J.-Y. Audibert, S. Bubeck and R. Munos, *Best arm identification in
multi-armed bandits*, COLT 2010. -/
theorem gapComplexity_comparison [NeZero K] (hK : 2 ≤ K) (ν : StochasticBandit K)
    (order : Equiv.Perm (Fin K))
    (hmono : ∀ p q : Fin K, p ≤ q → ν.mean (order q) ≤ ν.mean (order p))
    (hbest : ν.mean (order 1) < ν.mean (order 0)) :
    gapComplexity ν order ≤ invSqGapComplexity ν (order 0) ∧
      invSqGapComplexity ν (order 0) ≤ normalizer K * gapComplexity ν order ∧
      normalizer K * gapComplexity ν order ≤ Real.log (2 * K) * gapComplexity ν order := by
  set b := order 0 with hbdef
  have h1 : (1 : Fin K).val = 1 := by change 1 % K = 1; exact Nat.mod_eq_of_lt (by omega)
  have h10 : (1 : Fin K) ≠ 0 := fun h => by
    have := congrArg Fin.val h
    rw [h1, Fin.val_zero] at this
    exact one_ne_zero this
  -- every arm other than `b` sits at a position `j ≠ 0`, at or after position `1`
  have hpos : ∀ j : Fin K, j ≠ 0 → (1 : Fin K) ≤ j := fun j hj => by
    rw [Fin.le_def, h1]
    exact Nat.one_le_iff_ne_zero.2 fun h => hj (Fin.ext h)
  have hb : ∀ a ≠ b, ν.mean a < ν.mean b := fun a ha => by
    have hj : order.symm a ≠ 0 := fun h => ha (by rw [hbdef, ← h, Equiv.apply_symm_apply])
    have := hmono 1 _ (hpos _ hj)
    rw [Equiv.apply_symm_apply] at this
    exact this.trans_lt hbest
  have hle : ∀ a, ν.mean a ≤ ν.mean b := fun a => by
    by_cases ha : a = b
    · rw [ha]
    · exact (hb a ha).le
  set D : Fin K → ℝ := fun j => gap ν b (order j) with hD
  have hDpos : ∀ j, 0 < D j := fun j => gap_pos ν b hK hb _
  have hDne : ∀ j, j ≠ 0 → D j = ν.mean b - ν.mean (order j) := fun j hj =>
    gap_eq_mean_sub_mean ν b hle (fun h => hj (order.injective h))
  have hD0 : D 0 = D 1 := by
    simp only [hD, ← hbdef, gap_self]
    exact minGap_eq_gap_of_forall_mean_le ν (fun h => h10 (order.injective h)) fun a ha => by
      have hj : order.symm a ≠ 0 := fun h => ha (by rw [hbdef, ← h, Equiv.apply_symm_apply])
      have := hmono 1 _ (hpos _ hj)
      rwa [Equiv.apply_symm_apply] at this
  have hDmono : ∀ j l : Fin K, j ≤ l → D j ≤ D l := fun j l hjl => by
    by_cases hl : l = 0
    · subst hl
      have hj0 : j = 0 := Fin.ext (by
        have := Fin.le_def.1 hjl
        simp only [Fin.val_zero] at this ⊢
        omega)
      rw [hj0]
    by_cases hj : j = 0
    · subst hj
      rw [hD0, hDne 1 h10, hDne l hl]
      linarith [hmono 1 l (hpos l hl)]
    · rw [hDne j hj, hDne l hl]
      linarith [hmono j l hjl]
  -- the two complexities in terms of the ordered gaps
  have hH1 : invSqGapComplexity ν b = ∑ j, 1 / D j ^ 2 := by
    rw [invSqGapComplexity]
    exact (Equiv.sum_comp order (fun a => 1 / gap ν b a ^ 2)).symm
  have hH2 : gapComplexity ν order = univ.sup' univ_nonempty fun j : Fin K =>
      ((j : ℕ) + 1 : ℝ) / D j ^ 2 := by
    rw [gapComplexity_eq_source hK]
    congr 1
    funext j
    congr 2
    by_cases hj : j = 0
    · rw [ite_eq_left hj, hj, hD0, hDne 1 h10]
    · rw [ite_eq_right hj, hDne j hj]
  rw [hH1, hH2]
  set H := univ.sup' univ_nonempty fun j : Fin K => ((j : ℕ) + 1 : ℝ) / D j ^ 2 with hHdef
  have hj : ∀ j : Fin K, ((j : ℕ) + 1 : ℝ) / D j ^ 2 ≤ H := fun j =>
    le_sup' (fun j : Fin K => ((j : ℕ) + 1 : ℝ) / D j ^ 2) (mem_univ j)
  have hH0 : 0 ≤ H := (div_nonneg (by positivity) (sq_nonneg _)).trans (hj 0)
  refine ⟨?_, ?_, mul_le_mul_of_nonneg_right (normalizer_le_log (by omega)) hH0⟩
  · -- `H₂ ≤ H₁`: the first `j + 1` gaps are at most the gap at position `j`
    refine sup'_le _ _ fun j _ => ?_
    have hsub : ∑ l ∈ Iic j, 1 / D l ^ 2 ≤ ∑ l, 1 / D l ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun l _ _ => by
        have := hDpos l
        positivity
    have hlow : ∑ _l ∈ Iic j, 1 / D j ^ 2 ≤ ∑ l ∈ Iic j, 1 / D l ^ 2 :=
      sum_le_sum fun l hl => one_div_le_one_div_of_le (pow_pos (hDpos l) 2)
        (pow_le_pow_left₀ (hDpos l).le (hDmono l j (mem_Iic.1 hl)) 2)
    rw [sum_const, Fin.card_Iic, nsmul_eq_mul] at hlow
    have e : ((j : ℕ) + 1 : ℝ) / D j ^ 2 = ((j + 1 : ℕ) : ℝ) * (1 / D j ^ 2) := by
      push_cast
      ring
    rw [e]
    exact hlow.trans hsub
  · -- `H₁ ≤ normalizer · H₂`: the term at position `j` is at most `H₂ / (j + 1)`
    obtain ⟨m, rfl⟩ : ∃ m, K = m + 2 := ⟨K - 2, by omega⟩
    have hterm : ∀ j : Fin (m + 1), 1 / D j.succ ^ 2 ≤ 1 / ((j : ℝ) + 2) * H := fun j => by
      have := hj j.succ
      have hd := pow_pos (hDpos j.succ) 2
      rw [Fin.val_succ] at this
      push_cast at this
      rw [div_le_iff₀ hd] at this
      rw [div_le_iff₀ hd, one_div_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    have hfirst : 1 / D 0 ^ 2 ≤ 1 / 2 * H := by
      have := hj 1
      have hd := pow_pos (hDpos 1) 2
      rw [h1] at this
      norm_num at this
      rw [hD0, div_le_iff₀ hd]
      rw [div_le_iff₀ hd] at this
      linarith
    rw [Fin.sum_univ_succ, normalizer_succ,
      ← Fin.sum_univ_eq_sum_range (fun s => 1 / ((s : ℝ) + 2)), add_mul, sum_mul]
    exact add_le_add hfirst (sum_le_sum fun j _ => hterm j)

end Cslib.MachineLearning.Bandit.BestArmIdentification
