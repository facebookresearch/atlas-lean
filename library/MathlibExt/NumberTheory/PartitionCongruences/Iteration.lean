/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PartitionCongruences.Propagation
import Mathlib.Tactic

/-!
# Iterating the twisted averages

Start with one and alternate the twisted and untwisted operators.
The first step supplies one factor of the prime. At seven, only
the even steps require a further factor. At the other two primes
every step supplies one.
-/

open UpperHalfPlane PowerSeries ModularForm
open MetaMathlibExt.phi_sq_mul_phi_sq_ten_eisenstein

namespace MathlibExt.PartitionCongruences

/-- The exponent used for a positive number of steps at level `p`. -/
@[expose] public def exponent (p k : ℕ) := if p = 7 then k / 2 + 1 else k

/-- Successive series starting at one, with twist one at the
odd steps and twist zero at the even steps. -/
@[expose] public noncomputable def iterateSeries (p : ℕ) [NeZero p] : ℕ → ℂ⟦X⟧
  | 0 => 1
  | k + 1 => transform p ((k + 1) % 2) (iterateSeries p k)

variable {p k e m : ℕ} [Fact p.Prime] {F : ℕ → ℍ → ℂ} {A : ℕ → ℂ⟦X⟧} {f : ℍ → ℂ}

private theorem factor (hg : Good p F e m) :
    ∃ g, Weighted p F g ∧
      (p : ℂ) ^ slope p m • average p e (F m) = (p : ℂ) ^ gain p e m • g := by
  refine ⟨_, hg, ?_⟩
  rw [smul_smul, mul_div_cancel₀ _ (pow_ne_zero _ (NeZero.ne _))]

private theorem step (hb : Base p F) (h : Family (integral p) p F A)
    (he : e ≤ 1) (hf : Weighted p F f) :
    ∃ g, Weighted p F g ∧ average p e f = (p : ℂ) ^ gain p e 1 • g := by
  induction hf with
  | zero => exact ⟨0, .zero, by rw [average, mul_zero, heckeU_zero, smul_zero]⟩
  | atom m hm =>
    obtain ⟨g, hg, hh⟩ := factor (hb.propagate h he hm)
    have hm' : 0 < m := lt_of_lt_of_le (by unfold start; split <;> decide) hm
    refine ⟨g, hg, ?_⟩
    rw [show gain p e 1 = gain p e m by simp [gain, hm'], ← hh, average, mul_smul_comm,
      heckeU_smul, average]
  | scale c hc _ ih =>
    obtain ⟨g, hg, hh⟩ := ih
    refine ⟨_, .scale _ hc hg, ?_⟩
    rw [average, mul_smul_comm, heckeU_smul, ← average, hh, smul_comm]
  | add _ _ ih ik =>
    obtain ⟨g, hg, hh⟩ := ih
    obtain ⟨j, hj, hi⟩ := ik
    refine ⟨_, .add hg hj, ?_⟩
    rw [smul_add, ← hh, ← hi]
    simp only [average, mul_add, heckeU_add]

private theorem scaled (hs : Twist p) (hb : Base p F) (h : Family (integral p) p F A)
    (k : ℕ) : ∃ f, Weighted p F f ∧
      HasQSeries (iterateSeries p (k + 1)) ((p : ℂ) ^ exponent p (k + 1) • f) := by
  induction k with
  | zero =>
    have hc : 0 < cutoff p := by unfold cutoff start; split <;> omega
    obtain ⟨f, hf, hh⟩ := factor (hb 1 0 le_rfl (.inl ⟨rfl, rfl⟩) hc)
    rw [show slope p 0 = 0 by unfold slope; split <;> decide, pow_zero, one_smul, h.zero,
      show gain p 1 0 = 1 by simp [gain]] at hh
    refine ⟨f, hf, ?_⟩
    rw [show exponent p (0 + 1) = 1 by simp [exponent], ← hh, iterateSeries, iterateSeries]
    exact hs.series 1 (by simpa using! HasQSeries.constant 1)
  | succ k ih =>
    obtain ⟨f, hf, ha⟩ := ih
    obtain ⟨g, hg, he⟩ := step (e := (k + 2) % 2) hb h (by omega) hf
    have hg' : exponent p (k + 2) = exponent p (k + 1) + gain p ((k + 2) % 2) 1 := by
      unfold exponent gain
      split_ifs <;> omega
    refine ⟨g, hg, ?_⟩
    have hq := hs.series ((k + 2) % 2) ha
    rw [average, mul_smul_comm, heckeU_smul, ← average, he, smul_smul, ← pow_add, ← hg'] at hq
    exact hq

/-- For a prime satisfying the twist conditions, if a family over
the local ring satisfies the finite base, each coefficient after
a positive number of steps is divisible in the local ring by the
level raised to `exponent p k`. -/
public theorem iterate_multiple (hs : Twist p) (hb : Base p F) (h : Family (integral p) p F A)
    (hk : 1 ≤ k) (n : ℕ) : Multiple p (exponent p k) (coeff n (iterateSeries p k)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨f, hf, ha⟩ := scaled hs hb h k
  obtain ⟨a, ia, qa⟩ := hf.series h
  rw [ha.unique (qa.smul _), coeff_C_mul]
  exact ⟨_, mem_seriesOver.mp ia n, rfl⟩

end MathlibExt.PartitionCongruences
