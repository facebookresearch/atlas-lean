/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Queueing.MMsBalance
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Customers waiting when all servers are busy

For a queue length with balance masses $\pi_n$, the event that all $s$ servers are busy
consists of the states $s+j$ for $j\ge 0$. In just these states the number waiting is $j$,
so normalizing their masses gives its conditional distribution.
-/

namespace ProbabilityTheory

private theorem mms_mass_shift {s : ℕ} {ρ : ℝ} {π : ℕ → ℝ}
    (htail : ∀ n ≥ s, π n = π 0 * ((s : ℝ) ^ s * ρ ^ n / s.factorial)) (j : ℕ) :
    π (s + j) = π s * ρ ^ j := by
  rw [htail (s + j) (Nat.le_add_right s j), htail s le_rfl, pow_add]
  ring

/-- **Geometric excess above the busy-server threshold in the M/M/s queue.** Let $N$ have the
balance distribution with $s\ge 1$ servers, service rate $\mu>0$ per server and arrival rate
$0\le\lambda<s\mu$. Write $\pi_n=\Pr(N=n)$ and $\rho=\lambda/(s\mu)$. For every $m\ge 0$,
$\Pr(N\ge s+m)=\pi_s\rho^m/(1-\rho)$. These tails vanish at zero arrival rate, even for
$m=0$, with $0^0=1$. For $\lambda>0$ the busy event $N\ge s$ has positive probability.
Given this event, the number waiting $L_q=\max(N-s,0)$ has mass $(1-\rho)\rho^j$ at each
$j\ge 0$ and mean $\rho/(1-\rho)$.

Source: derived from the balance tail and mean queue length calculation in
[I. Adan and J. Resing, *Queueing Systems*
(§§5.1–5.2, (5.1)–(5.2), p. 44)][adanresing2015queueing]. -/
public theorem mms_geometric_excess {s : ℕ} (hs : 1 ≤ s) {arrival service : ℝ}
    (harrival : 0 ≤ arrival) (hservice : 0 < service) (hstable : arrival < s * service)
    {π : ℕ → ℝ} (hπ : IsMMsBalanceDistribution s arrival service π) :
    let ρ := arrival / (s * service)
    let busy := ∑' k : ℕ, π (s + k)
    (∀ m : ℕ, HasSum (fun k : ℕ ↦ π (s + m + k)) (π s * ρ ^ m / (1 - ρ))) ∧
      (arrival = 0 → ∀ m : ℕ, (∑' k : ℕ, π (s + m + k)) = 0) ∧
      (0 < arrival → 0 < busy ∧ (∀ j : ℕ, π (s + j) / busy = (1 - ρ) * ρ ^ j) ∧
        HasSum (fun j : ℕ ↦ (j : ℝ) * (π (s + j) / busy)) (ρ / (1 - ρ))) := by
  intro ρ busy
  have hspos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hcap := mul_pos hspos hservice
  have hr : 0 ≤ ρ := div_nonneg harrival hcap.le
  have hr1 : ρ < 1 := (div_lt_one hcap).mpr hstable
  have hgap := sub_pos.mpr hr1
  obtain ⟨-, hprefix, htail, hnorm⟩ :=
    (mms_balance_distribution s hs harrival hservice).2 π hπ
  have hmass := mms_mass_shift (ρ := ρ) htail
  have hsum (m : ℕ) : HasSum (fun k : ℕ ↦ π (s + m + k)) (π s * ρ ^ m / (1 - ρ)) := by
    rw [div_eq_mul_inv]
    refine ((hasSum_geometric_of_lt_one hr hr1).mul_left (π s * ρ ^ m)).congr_fun fun k ↦ ?_
    rw [Nat.add_assoc, hmass, pow_add, mul_assoc]
  have hbusy : busy = π s / (1 - ρ) := by simpa [busy] using (hsum 0).tsum_eq
  refine ⟨hsum, ?_, ?_⟩
  · intro hzero m
    have hsMass : π s = 0 := by
      simpa [hzero, zero_pow (Nat.ne_of_gt hs)] using htail s le_rfl
    rw [(hsum m).tsum_eq, hsMass, zero_mul, zero_div]
  · intro hpos
    have hrpos : 0 < ρ := div_pos hpos hcap
    have hfac : (0 : ℝ) < s.factorial := Nat.cast_pos.mpr (Nat.factorial_pos s)
    have hinv : 0 < 1 / π 0 := by
      rw [hnorm]
      exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun n _ ↦ by positivity)
        (div_pos (pow_pos (mul_pos hspos hrpos) _) (mul_pos hfac hgap))
    have hpzero : 0 < π 0 := (one_div_pos.mp hinv)
    have hps : 0 < π s := by rw [hprefix s le_rfl]; positivity
    have hbpos : 0 < busy := hbusy ▸ div_pos hps hgap
    have hcond (j : ℕ) : π (s + j) / busy = (1 - ρ) * ρ ^ j := by
      rw [hmass, hbusy, div_div_eq_mul_div]
      field_simp
    refine ⟨hbpos, hcond, ?_⟩
    have hrnorm : ‖ρ‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hr]
    have hvalue : ρ / (1 - ρ) = (1 - ρ) * (ρ / (1 - ρ) ^ 2) := by field_simp
    rw [hvalue]
    refine ((hasSum_coe_mul_geometric_of_norm_lt_one hrnorm).mul_left (1 - ρ)).congr_fun
      fun j ↦ ?_
    rw [hcond, mul_left_comm]

end ProbabilityTheory
