/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.ChiSquareDivergence
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # Fano's inequality with chi-square divergences

For `M` hypotheses with laws `P i` on a finite set and any law `Q` that dominates them, every
estimator has average error probability at least `1 - 1 / M - √(∑ i, χ²(P i ‖ Q)) / M`
(`fano_chiSquare_finite`), with `main`'s Pearson divergence
`MathlibExt.InformationTheory.ChiSquareDivergence.chiSquareDiv`.

## Implementation notes

Let `A i` be the set of observations where the estimator answers `i`. Writing
`P i (A i) - Q (A i) = ∑ a ∈ A i, q a (p_i a / q a - 1)`, Cauchy–Schwarz bounds it by
`√(χ²(P i ‖ Q) Q (A i))`, the divergence being the `f`-divergence with `f t = (t - 1) ^ 2`
(`chiSquareDiv_eq_fDiv`). The sets `A i` partition the observations, so `∑ i, Q (A i) = 1`, and a
second Cauchy–Schwarz gives `∑ i, P i (A i) ≤ 1 + √(∑ i, χ²(P i ‖ Q))`.

## References

* A. Guntuboyina, *Lower bounds for the minimax risk using f-divergences, and applications*,
  IEEE Transactions on Information Theory 57 (2011) (not read; unverified), as background.
-/

@[expose] public section

open Finset MathlibExt.InformationTheory.ChiSquareDivergence
open MathlibExt.InformationTheory.FDivergence

-- The masses of a probability mass function on a finite type, as real numbers, sum to `1`.
private theorem sum_toReal_pmf {α : Type*} [Fintype α] (p : PMF α) : ∑ a, (p a).toReal = 1 := by
  rw [← tsum_fintype (L := .unconditional _), ← ENNReal.tsum_toReal_eq p.apply_ne_top, p.tsum_coe,
    ENNReal.toReal_one]

-- The chi-square divergence of dominated laws on a finite type, as a real number:
-- `∑ a, q a * (p a / q a - 1) ^ 2`.
private theorem toReal_chiSquareDiv {α : Type*} [Fintype α] (p q : PMF α)
    (hpq : ∀ a, q a = 0 → p a = 0) :
    (chiSquareDiv p q).toReal =
      ∑ a, (q a).toReal * ((p a).toReal / (q a).toReal - 1) ^ 2 := by
  rw [chiSquareDiv_eq_fDiv (fun a => p.apply_ne_top a) (fun a => q.apply_ne_top a) hpq,
    ENNReal.toReal_ofReal]
  · rfl
  · exact Finset.sum_nonneg fun a _ => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)

-- One hypothesis: on a set `s`, the excess mass of `p` over a dominating `q` is at most
-- `√(χ²(p ‖ q) q(s))`, by Cauchy–Schwarz.
private theorem sum_sub_le_sqrt {α : Type*} [Finite α] (p q : PMF α)
    (hpq : ∀ a, q a = 0 → p a = 0) (s : Finset α) :
    ∑ a ∈ s, ((p a).toReal - (q a).toReal) ≤
      √((chiSquareDiv p q).toReal * ∑ a ∈ s, (q a).toReal) := by
  have := Fintype.ofFinite α
  set r : α → ℝ := fun a => (p a).toReal / (q a).toReal - 1
  have hq0 : ∀ a, 0 ≤ (q a).toReal := fun a => ENNReal.toReal_nonneg
  -- each term is `q a * r a`, also where `q a = 0`, since then `p a = 0`
  have hterm : ∀ a, (p a).toReal - (q a).toReal = √((q a).toReal) * (√((q a).toReal) * r a) := by
    intro a
    rw [← mul_assoc, Real.mul_self_sqrt (hq0 a)]
    rcases eq_or_ne (q a) 0 with h | h
    · simp [r, h, hpq a h]
    · have hq : (q a).toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨h, q.apply_ne_top a⟩
      simp only [r]
      field_simp
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun a => √((q a).toReal))
    (fun a => √((q a).toReal) * r a)
  simp only [mul_pow, Real.sq_sqrt (hq0 _)] at hcs
  have hsub : ∑ a ∈ s, (q a).toReal * r a ^ 2 ≤ (chiSquareDiv p q).toReal := by
    rw [toReal_chiSquareDiv p q hpq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
      fun a _ _ => mul_nonneg (hq0 a) (sq_nonneg _)
  have hS : 0 ≤ ∑ a ∈ s, (q a).toReal := Finset.sum_nonneg fun a _ => hq0 a
  rw [Finset.sum_congr rfl fun a _ => hterm a]
  refine Real.le_sqrt_of_sq_le ?_
  calc (∑ a ∈ s, √((q a).toReal) * (√((q a).toReal) * r a)) ^ 2
      ≤ (∑ a ∈ s, (q a).toReal) * ∑ a ∈ s, (q a).toReal * r a ^ 2 := hcs
    _ ≤ (∑ a ∈ s, (q a).toReal) * (chiSquareDiv p q).toReal :=
        mul_le_mul_of_nonneg_left hsub hS
    _ = (chiSquareDiv p q).toReal * ∑ a ∈ s, (q a).toReal := mul_comm _ _

/-- **Fano's inequality with chi-square divergences.** Let $P_1, \dots, P_M$ be probability
distributions on a finite set, and let $Q$ be a probability distribution on the same set such that
every point of zero $Q$-probability has zero $P_i$-probability for every $i$. For an estimator
that maps each observation to one of the $M$ hypotheses, let
$P_i(\text{error})$ be the probability under $P_i$ that the estimate differs from $i$. Then

$$\frac1M \sum_{i=1}^M P_i(\text{error}) \ge
  1 - \frac1M - \frac1M \sqrt{\sum_{i=1}^M \chi^2(P_i \,\|\, Q)},$$

where $\chi^2(P \,\|\, Q) = \sum_a (P(a) - Q(a))^2 / Q(a)$, summed over the points with
$Q(a) > 0$, is the Pearson chi-square divergence. No assumption $M \ge 1$ is needed.

Source: derived here. Background: A. Guntuboyina, *Lower bounds for the minimax risk using
f-divergences, and applications*, IEEE Transactions on Information Theory 57 (2011) (not read;
unverified). -/
theorem fano_chiSquare_finite {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι]
    (P : ι → PMF α) (Q : PMF α) (est : α → ι) (hQ : ∀ i a, Q a = 0 → P i a = 0) :
    1 - 1 / Fintype.card ι - √(∑ i, (chiSquareDiv (P i) Q).toReal) / Fintype.card ι ≤
      (∑ i, ∑ a ∈ univ.filter (fun a => est a ≠ i), (P i a).toReal) / Fintype.card ι := by
  -- the estimator's value at an observation shows that there is a hypothesis
  obtain ⟨a₀, -⟩ := Q.support_nonempty
  have : Nonempty ι := ⟨est a₀⟩
  set M : ℝ := (Fintype.card ι : ℝ)
  have hM : 0 < M := Nat.cast_pos.2 Fintype.card_pos
  set c : ι → ℝ := fun i => (chiSquareDiv (P i) Q).toReal
  have hc : ∀ i, 0 ≤ c i := fun i => ENNReal.toReal_nonneg
  -- the mass of the correct answers, `pc i = P i (A i)`, and `qc i = Q (A i)`
  set pc : ι → ℝ := fun i => ∑ a ∈ univ.filter (fun a => est a = i), (P i a).toReal
  set qc : ι → ℝ := fun i => ∑ a ∈ univ.filter (fun a => est a = i), (Q a).toReal
  have hqc0 : ∀ i, 0 ≤ qc i := fun i => Finset.sum_nonneg fun a _ => ENNReal.toReal_nonneg
  have hqc : ∑ i, qc i = 1 := by
    rw [Finset.sum_fiberwise univ est fun a => (Q a).toReal, sum_toReal_pmf]
  -- the error mass is `1 - pc i`
  have herr : ∀ i, ∑ a ∈ univ.filter (fun a => est a ≠ i), (P i a).toReal = 1 - pc i := by
    intro i
    have h := Finset.sum_filter_add_sum_filter_not univ (fun a => est a = i)
      fun a => (P i a).toReal
    rw [sum_toReal_pmf] at h
    simp only [pc]
    linarith
  -- one hypothesis at a time: `pc i ≤ qc i + √(c i * qc i)`
  have hone : ∀ i, pc i ≤ qc i + √(c i * qc i) := by
    intro i
    have h := sum_sub_le_sqrt (P i) Q (fun a => hQ i a) (univ.filter fun a => est a = i)
    rw [Finset.sum_sub_distrib] at h
    simp only [pc, qc, c]
    linarith
  -- Cauchy–Schwarz over the hypotheses
  have hcs : ∑ i, √(c i * qc i) ≤ √(∑ i, c i) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq univ (fun i => √(c i)) (fun i => √(qc i))
    simp only [Real.sq_sqrt (hc _), Real.sq_sqrt (hqc0 _), hqc, mul_one] at h
    rw [Finset.sum_congr rfl fun i _ => Real.sqrt_mul (hc i) (qc i)]
    exact Real.le_sqrt_of_sq_le h
  have hsum : ∑ i, pc i ≤ 1 + √(∑ i, c i) := by
    calc ∑ i, pc i ≤ ∑ i, (qc i + √(c i * qc i)) := Finset.sum_le_sum fun i _ => hone i
      _ = 1 + ∑ i, √(c i * qc i) := by rw [Finset.sum_add_distrib, hqc]
      _ ≤ 1 + √(∑ i, c i) := by linarith
  rw [Finset.sum_congr rfl fun i _ => herr i, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [show (1 : ℝ) - 1 / M - √(∑ i, c i) / M = (M - (1 + √(∑ i, c i))) / M by
    field_simp
    ring]
  exact div_le_div_of_nonneg_right (by linarith) hM.le
