/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.CrootUnitFractions.SevenPrimeBand

/-!
# Concentration of the prime support at one integer

A divisor larger than the diameter of a window selects a unique multiple in it. The
squarefree quotient estimate then gives a lower bound for the reciprocal mass of the
primes dividing that integer, even if the window contains zero.
-/

namespace MathlibExt.NumberTheory.CrootUnitFractions

/-- Suppose a nonempty family of multiples of `m` each divides an integer in `W`.
If all differences of elements of `W` have absolute value less than `m`, one integer
in `W` is a multiple of `m` and of every member of the family. -/
public theorem common_multiple_in_short_window {H : Finset ℕ} {W : Finset ℤ} {m : ℕ}
    (hH : H.Nonempty) (hd : ∀ n ∈ H, m ∣ n)
    (hW : ∀ n ∈ H, ∃ w ∈ W, (n : ℤ) ∣ w)
    (hdiam : ∀ w ∈ W, ∀ x ∈ W, (w - x).natAbs < m) :
    ∃ w ∈ W, (m : ℤ) ∣ w ∧ ∀ n ∈ H, (n : ℤ) ∣ w := by
  obtain ⟨n, hn⟩ := hH
  obtain ⟨w, hw, hnw⟩ := hW n hn
  have hmw : (m : ℤ) ∣ w := (Int.natCast_dvd_natCast.mpr (hd n hn)).trans hnw
  refine ⟨w, hw, hmw, ?_⟩
  intro a ha
  obtain ⟨x, hx, hax⟩ := hW a ha
  have hmx : (m : ℤ) ∣ x := (Int.natCast_dvd_natCast.mpr (hd a ha)).trans hax
  have heq : w = x := Int.eq_of_sub_eq_zero
    (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (dvd_sub hmw hmx) (hdiam w hw x hx))
  exact heq ▸ hax

private theorem exists_concentrated_prime_mass {F Q : Finset ℕ} {W : Finset ℤ} {m k : ℕ} {μ : ℝ}
    (hμ : 0 < μ) (hmass : μ ≤ m * ∑ n ∈ F, (n : ℝ)⁻¹) (hd : ∀ n ∈ F, m ∣ n)
    (hsq : ∀ n ∈ F, Squarefree n) (hQ : ∀ n ∈ F, n.primeFactors ⊆ Q)
    (hk : ∀ n ∈ F, k + m.primeFactors.card ≤ n.primeFactors.card)
    (hW : ∀ n ∈ F, ∃ w ∈ W, (n : ℤ) ∣ w)
    (hdiam : ∀ w ∈ W, ∀ x ∈ W, (w - x).natAbs < m) :
    ∃ w ∈ W, (m : ℤ) ∣ w ∧ (k : ℝ) + Real.log μ ≤
      Real.exp 1 * ∑ p ∈ Q.filter (fun p : ℕ ↦ (p : ℤ) ∣ w), (p : ℝ)⁻¹ := by
  have hne : F.Nonempty := by
    by_contra! he
    exact hμ.not_ge (by simpa only [he, Finset.sum_empty, mul_zero] using hmass)
  obtain ⟨w, hw, hmw, hall⟩ := common_multiple_in_short_window hne hd hW hdiam
  refine ⟨w, hw, hmw, card_add_log_fiber_mass_le hμ hmass hsq hd hk ?_⟩
  intro n hn p hp
  exact Finset.mem_filter.mpr ⟨hQ n hn hp,
    (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_primeFactors hp)).trans (hall n hn)⟩

/-- Suppose `H` consists of squarefree multiples of the prime `q ≤ B^28`, for `B > 1`.
Each has at least seven prime factors in `P ⊆ (B^20,B^21]` and at least `k + 7` prime factors
in total, all in `Q`. If every member divides an integer of a window `W` of diameter at most
`B^105`, and the mass of `H` exceeds `A * exp 9` for `A > 0`, then some multiple of `q` in
`W` has reciprocal mass at least `(k + log (q*A)) / exp 1` on its divisors in `Q`. -/
public theorem exists_window_multiple_with_prime_mass {H P Q : Finset ℕ} {W : Finset ℤ}
    {B q k : ℕ} {A : ℝ} (hB : 1 < B) (hq : q.Prime) (hqB : q ≤ B ^ 28) (hA : 0 < A)
    (hP : P ⊆ Nat.primesLE (B ^ 21) \ Nat.primesLE (B ^ 20))
    (hsq : ∀ n ∈ H, Squarefree n) (hQ : ∀ n ∈ H, n.primeFactors ⊆ Q)
    (hH : ∀ n ∈ H, q ∣ n ∧ 7 ≤ (P ∩ n.primeFactors).card ∧ k + 7 ≤ n.primeFactors.card)
    (hmass : A * Real.exp 9 < ∑ n ∈ H, (n : ℝ)⁻¹)
    (hW : ∀ n ∈ H, ∃ w ∈ W, (n : ℤ) ∣ w)
    (hdiam : ∀ w ∈ W, ∀ x ∈ W, (w - x).natAbs ≤ B ^ 105) :
    ∃ w ∈ W, (q : ℤ) ∣ w ∧ (k : ℝ) + Real.log (q * A) ≤
      Real.exp 1 * ∑ p ∈ Q.filter (fun p : ℕ ↦ (p : ℤ) ∣ w), (p : ℝ)⁻¹ := by
  obtain ⟨d, hd, _, hc, hl, _, hf⟩ := exists_large_divisor_fiber_of_seven_primes hB hq hqB hA.le
    hP (fun n hn ↦ ⟨(hsq n hn).ne_zero, (hH n hn).1, (hH n hn).2.1⟩) hmass
  let F := H.filter (q * d ∣ ·)
  have hdn : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd.ne_zero)
  have hqn : 0 < (q : ℝ) := Nat.cast_pos.mpr hq.pos
  have hmf : (q : ℝ) * A ≤ (↑(q * d) : ℝ) * ∑ n ∈ F, (n : ℝ)⁻¹ := by
    calc
      _ ≤ (q : ℝ) * ((∑ n ∈ F, (n : ℝ)⁻¹) * d) :=
        mul_le_mul_of_nonneg_left ((div_lt_iff₀ hdn).mp hf).le hqn.le
      _ = _ := by push_cast; ring
  have hcd : (q * d).primeFactors.card ≤ 7 := by
    rw [Nat.primeFactors_mul hq.ne_zero hd.ne_zero, hq.primeFactors]
    exact (Finset.card_union_le _ _).trans (by simpa using Nat.add_le_add_left hc 1)
  have hsub : F ⊆ H := Finset.filter_subset _ _
  obtain ⟨w, hw, hdw, hp⟩ := exists_concentrated_prime_mass (mul_pos hqn hA) hmf
    (fun _ hn ↦ (Finset.mem_filter.mp hn).2) (fun n hn ↦ hsq n (hsub hn))
    (fun n hn ↦ hQ n (hsub hn)) (fun n hn ↦ (Nat.add_le_add_left hcd k).trans (hH n (hsub hn)).2.2)
    (fun n hn ↦ hW n (hsub hn)) (fun w hw x hx ↦ (hdiam w hw x hx).trans_lt hl)
  exact ⟨w, hw, (Int.natCast_dvd_natCast.mpr (dvd_mul_right q d)).trans hdw, hp⟩

end MathlibExt.NumberTheory.CrootUnitFractions
