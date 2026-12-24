/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Analysis.SpecificLimits.Basic
import MathlibExt.Probability.MarkovChain.BirthDeathBalance

/-!
# Balance distribution of the M/M/s queue

For `s` parallel servers, with real arrival rate `λ` and per-server service rate `μ`,
the balance equations have constant birth rate `λ` and death rate `min n s * μ`
in state `n`. This module concerns the balance equations, not process stationarity.
For a single server, with `0 ≤ λ` and `0 < μ`, `mm1_balance_distribution` derives from the case
`s = 1` that a balance distribution exists exactly when `λ < μ`, and that it is then the
geometric distribution `(1 - ρ) * ρ ^ n` with `ρ = λ / μ`.

## References

- J. Figueroa-O'Farrill, [*Mathematics for Informatics 4a*, Lecture 21][lecture],
  University of Edinburgh, 4 April 2012, slides 9–11. The normalizing constant follows by
  summing the geometric tail.

[lecture]: https://webhomes.maths.ed.ac.uk/~jmf/Teaching/mi4a/Lecture21-2012.04.04.pdf
-/

open scoped BigOperators

namespace ProbabilityTheory

/-- The service completion rate in state `n` for `s` servers, each with rate `μ`. -/
@[expose] public def mmsDeathRate (s : ℕ) (μ : ℝ) (n : ℕ) : ℝ := (min n s : ℕ) * μ

/-- Nonnegative weights of total mass one that satisfy the adjacent M/M/s balance equations. -/
@[expose] public def IsMMsBalanceDistribution (s : ℕ) (arrival service : ℝ) (π : ℕ → ℝ) : Prop :=
  (∀ n, 0 ≤ π n) ∧ HasSum π 1 ∧
    ∀ n, arrival * π n = mmsDeathRate s service (n + 1) * π (n + 1)

/-- The M/M/s balance distribution exists exactly when `λ < s * μ` and is then unique,
for `s ≥ 1`, arrival rate `λ ≥ 0`, and per-server service rate `μ > 0`. Writing
`ρ = λ / (s * μ)`, it has masses `π 0 * ((s * ρ)^n / n!)` for `n ≤ s` and
`π 0 * (s^s * ρ^n / s!)` for `s ≤ n`. Its reciprocal mass at zero is the sum of the
prefix weights for `n < s` plus `(s * ρ)^s / (s! * (1 - ρ))`. The formulas include zero
arrivals, with `0^0 = 1`. This result describes only the balance equations, not stationarity
of the queueing process or waiting times. -/
public theorem mms_balance_distribution (s : ℕ) (hs : 1 ≤ s) {arrival service : ℝ}
    (harrival : 0 ≤ arrival) (hservice : 0 < service) :
    let ρ := arrival / ((s : ℝ) * service)
    ((∃ π, IsMMsBalanceDistribution s arrival service π) ↔ arrival < (s : ℝ) * service) ∧
      ∀ π, IsMMsBalanceDistribution s arrival service π →
        (∀ q, IsMMsBalanceDistribution s arrival service q → q = π) ∧
        (∀ n ≤ s, π n = π 0 * (((s : ℝ) * ρ) ^ n / n.factorial)) ∧
        (∀ n ≥ s, π n = π 0 * ((s : ℝ) ^ s * ρ ^ n / s.factorial)) ∧
        1 / π 0 = (∑ n ∈ Finset.range s, ((s : ℝ) * ρ) ^ n / n.factorial) +
          ((s : ℝ) * ρ) ^ s / ((s.factorial : ℝ) * (1 - ρ)) := by
  intro ρ
  have hspos : (0 : ℝ) < s := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hs)
  have hcapacity : 0 < (s : ℝ) * service := mul_pos hspos hservice
  have hρnonneg : 0 ≤ ρ := div_nonneg harrival hcapacity.le
  have hρ_lt : ρ < 1 ↔ arrival < (s : ℝ) * service := by
    simp only [ρ, div_lt_iff₀ hcapacity, one_mul]
  have hsρ : (s : ℝ) * ρ = arrival / service := by
    change (s : ℝ) * (arrival / ((s : ℝ) * service)) = arrival / service
    rw [mul_comm (s : ℝ) service, ← div_div, ← mul_div_assoc, mul_div_cancel_left₀ _ hspos.ne']
  have hdeath (n : ℕ) : 0 < mmsDeathRate s service (n + 1) :=
    mul_pos (Nat.cast_pos.mpr (lt_min (Nat.succ_pos n) (Nat.succ_le_iff.mp hs))) hservice
  let θ (n : ℕ) : ℝ := ∏ i ∈ Finset.range n, arrival / mmsDeathRate s service (i + 1)
  have hnormalize (π : ℕ → ℝ) : IsMMsBalanceDistribution s arrival service π ↔
      Summable θ ∧ ∀ n, π n = θ n / (∑' i, θ i) :=
    (birthDeathBalanceWeights_normalized (fun _ ↦ arrival) (mmsDeathRate s service)
      (fun _ ↦ harrival) hdeath).1 π
  have hθ_prefix (n : ℕ) (hn : n ≤ s) : θ n = ((s : ℝ) * ρ) ^ n / n.factorial := by
    calc
      θ n = ∏ i ∈ Finset.range n, ((s : ℝ) * ρ) / (↑(i + 1 : ℕ) : ℝ) := by
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have his : i + 1 ≤ s := (Nat.succ_le_of_lt (Finset.mem_range.mp hi)).trans hn
        rw [mmsDeathRate, min_eq_left his, hsρ, div_div, mul_comm service]
      _ = _ := by
        rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range,
          Nat.factorial_eq_prod_range_add_one, Nat.cast_prod]
  have hθ_tail (k : ℕ) : θ (k + s) = θ s * ρ ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show k + 1 + s = (k + s) + 1 by omega]
      change (∏ i ∈ Finset.range (k + s + 1), arrival / mmsDeathRate s service (i + 1)) = _
      rw [Finset.prod_range_succ]
      change θ (k + s) * (arrival / mmsDeathRate s service (k + s + 1)) = _
      rw [ih, mmsDeathRate, min_eq_right (show s ≤ k + s + 1 by omega), pow_succ, mul_assoc]
  have hθ_summable : Summable θ ↔ arrival < (s : ℝ) * service := by
    rw [← hρ_lt, ← summable_nat_add_iff s]
    refine ⟨fun h ↦ ?_, fun h ↦ ((summable_geometric_of_lt_one hρnonneg h).mul_left _).congr
      fun k ↦ (hθ_tail k).symm⟩
    by_contra! hρ
    have hθs : 0 < θ s := by
      rw [hθ_prefix s le_rfl]
      exact div_pos (pow_pos (mul_pos hspos (zero_lt_one.trans_le hρ)) _) (Nat.cast_pos.mpr
        (Nat.factorial_pos s))
    have hscaled : Summable (fun k : ℕ ↦ θ s * ρ ^ k) := h.congr hθ_tail
    have hle : θ s ≤ 0 := ge_of_tendsto' hscaled.tendsto_atTop_zero fun k ↦
      le_mul_of_one_le_right hθs.le (one_le_pow₀ hρ)
    exact hθs.not_ge hle
  refine ⟨⟨fun ⟨π, hπ⟩ ↦ hθ_summable.mp ((hnormalize π).mp hπ).1, ?_⟩, ?_⟩
  · intro h
    exact ⟨fun n ↦ θ n / (∑' i, θ i), (hnormalize _).mpr ⟨hθ_summable.mpr h, fun _ ↦ rfl⟩⟩
  · intro π hπ
    obtain ⟨hθ, hπeq⟩ := (hnormalize π).mp hπ
    have hπ0 : π 0 = 1 / (∑' i, θ i) := by simpa [θ] using hπeq 0
    have hπmul (n : ℕ) : π n = π 0 * θ n := by rw [hπeq n, hπ0, one_div, div_eq_inv_mul]
    refine ⟨fun q hq ↦ funext fun n ↦ (((hnormalize q).mp hq).2 n).trans (hπeq n).symm,
      fun n hn ↦ (hπmul n).trans (congrArg (π 0 * ·) (hθ_prefix n hn)), ?_, ?_⟩
    · intro n hn
      have hshift : θ n = θ s * ρ ^ (n - s) := by
        simpa only [Nat.sub_add_cancel hn] using hθ_tail (n - s)
      rw [hπmul n, hshift, hθ_prefix s le_rfl, mul_pow, div_mul_eq_mul_div, mul_assoc, ← pow_add,
        Nat.add_sub_of_le hn]
    · have hρstable := hρ_lt.mpr (hθ_summable.mp hθ)
      rw [hπ0, one_div_div, div_one, ← hθ.sum_add_tsum_nat_add s]
      congr 1
      · exact Finset.sum_congr rfl fun n hn ↦ hθ_prefix n (Finset.mem_range.mp hn).le
      · rw [tsum_congr hθ_tail, tsum_mul_left, tsum_geometric_of_lt_one hρnonneg hρstable,
          hθ_prefix s le_rfl, ← div_eq_mul_inv, div_div]

/-- **Geometric balance distribution of the M/M/1 queue.** Let $\lambda \ge 0$ be the arrival
rate and $\mu > 0$ the service rate of a single server, so that the birth–death rates on
$\{0, 1, 2, \dots\}$ are $\lambda_n = \lambda$ and $\mu_n = \mu$ for $n \ge 1$. A sequence of
nonnegative masses $\pi_n$, $n \ge 0$, of total mass $1$ that satisfies the balance relations
$\lambda \pi_n = \mu \pi_{n+1}$ for every $n \ge 0$ exists if and only if $\lambda < \mu$.
Every such sequence is, with $\rho = \lambda / \mu$, the geometric distribution
$\pi_n = (1 - \rho) \rho^n$ for every $n \ge 0$; the formula includes $\lambda = 0$, with
$0^0 = 1$.

Source: derived here. -/
public theorem mm1_balance_distribution {arrival service : ℝ} (harrival : 0 ≤ arrival)
    (hservice : 0 < service) :
    ((∃ π : ℕ → ℝ, (∀ n, 0 ≤ π n) ∧ HasSum π 1 ∧
        ∀ n, arrival * π n = service * π (n + 1)) ↔ arrival < service) ∧
      ∀ π : ℕ → ℝ, (∀ n, 0 ≤ π n) ∧ HasSum π 1 ∧
        (∀ n, arrival * π n = service * π (n + 1)) →
        ∀ n, π n = (1 - arrival / service) * (arrival / service) ^ n := by
  -- With one server, the M/M/s death rate in every state `n + 1` is `μ`.
  have hbridge (π : ℕ → ℝ) :
      ((∀ n, 0 ≤ π n) ∧ HasSum π 1 ∧ ∀ n, arrival * π n = service * π (n + 1)) ↔
        IsMMsBalanceDistribution 1 arrival service π := by
    have hrate (n : ℕ) : mmsDeathRate 1 service (n + 1) = service := by
      simp [mmsDeathRate]
    simp only [IsMMsBalanceDistribution, hrate]
  have h := mms_balance_distribution 1 le_rfl harrival hservice
  dsimp only at h
  simp only [Nat.cast_one, one_mul, Nat.factorial_one, div_one, pow_one, Finset.sum_range_one,
    pow_zero, Nat.factorial_zero] at h
  have hexists : (∃ π : ℕ → ℝ, (∀ n, 0 ≤ π n) ∧ HasSum π 1 ∧
      ∀ n, arrival * π n = service * π (n + 1)) ↔ arrival < service := by
    simp only [hbridge]
    exact h.1
  refine ⟨hexists, fun π hπ n ↦ ?_⟩
  obtain ⟨-, -, htail, hZ⟩ := h.2 π ((hbridge π).mp hπ)
  set ρ := arrival / service
  have hρ1 : ρ < 1 := (div_lt_one hservice).mpr (hexists.mp ⟨π, hπ⟩)
  -- The normalizing constant of the M/M/s case at `s = 1` is `1 + ρ / (1 - ρ) = 1 / (1 - ρ)`.
  have hρ0 : π 0 = 1 - ρ := by
    have hsum : 1 + ρ / (1 - ρ) = 1 / (1 - ρ) := by
      field_simp [(sub_pos.mpr hρ1).ne']
      ring
    rwa [hsum, one_div, one_div, inv_inj] at hZ
  rcases n with _ | n
  · simp [hρ0]
  · rw [htail (n + 1) (by omega), hρ0]

end ProbabilityTheory
