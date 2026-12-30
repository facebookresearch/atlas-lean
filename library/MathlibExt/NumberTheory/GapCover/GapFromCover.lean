/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GapCover.ZeroClasses
public import MathlibExt.NumberTheory.PrimeGap
public import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic

/-!
# From a residue cover to a prime gap

Subtract the simultaneous representative of the covering classes from
twice the primorial. The next interval contains only composites. Counting
the primes up to the start locates the gap in the zero-based enumeration.
-/

open Finset Real

namespace MathlibExt.NumberTheory.GapCover

variable {L y N : ℕ}

private lemma translate_cover (h : IntervalCover L y) :
    ∃ N : ℕ, L ≤ N ∧ N ≤ 2 * 4 ^ L ∧ ∀ j ∈ Icc 1 y, ¬(N + j).Prime := by
  obtain ⟨r, hr⟩ := h
  have hs : ∀ p ∈ L.primesLE, id p ≠ 0 :=
    fun p hp => (Nat.mem_primesLE.mp hp).2.ne_zero
  have hc : Set.Pairwise (L.primesLE : Set ℕ) (Function.onFun Nat.Coprime id) := by
    intro p hp q hq hne
    exact (Nat.coprime_primes (Nat.mem_primesLE.mp hp).2 (Nat.mem_primesLE.mp hq).2).mpr hne
  let t := Nat.chineseRemainderOfFinset r id L.primesLE hs hc
  have ht : (t : ℕ) < primorial L := Nat.chineseRemainderOfFinset_lt_prod r id hs hc
  let N := 2 * primorial L - t
  have hn : primorial L ≤ N := by unfold N; omega
  have hl : L ≤ N := le_primorial_self.trans hn
  refine ⟨N, hl, (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ (primorial_le_four_pow L)), ?_⟩
  intro j hj hjp
  obtain ⟨p, hp, hj'⟩ := hr j hj
  obtain ⟨hpl, hpp⟩ := Nat.mem_primesLE.mp hp
  have hm : N + t ≡ 0 [MOD p] := by
    rw [show N + t = 2 * primorial L from Nat.sub_add_cancel (by omega)]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (hpp.dvd_primorial_iff.mpr hpl) _)
  have hd := Nat.modEq_zero_iff_dvd.mp (((hj'.trans (t.property p hp).symm).add_left N).trans hm)
  have he := (hjp.eq_one_or_self_of_dvd p hd).resolve_left hpp.ne_one
  have hj₁ := (mem_Icc.mp hj).1
  omega

private lemma gap_at_count (hn : 2 ≤ N) (h : ∀ j ∈ Icc 1 y, ¬(N + j).Prime) :
    0 < N.primeCounting ∧ N.primeCounting ≤ N ∧ y < primeGap (N.primeCounting - 1) := by
  let n := N.primeCounting
  have hn' : 0 < n := Nat.pos_of_ne_zero (fun he => by
    have := Nat.primeCounting_eq_zero_iff.mp he
    omega)
  have hp : Nat.nth Nat.Prime (n - 1) < N + 1 :=
    Nat.nth_lt_of_lt_count (show n - 1 < n by omega)
  have hq : N + 1 ≤ Nat.nth Nat.Prime n := Nat.le_nth_count Nat.infinite_setOfPred_prime _
  have hu : N + y < Nat.nth Nat.Prime n := by
    by_contra! he
    apply h (Nat.nth Nat.Prime n - N) (mem_Icc.mpr (by omega))
    rw [Nat.add_sub_of_le (by omega)]
    exact Nat.prime_nth_prime _
  refine ⟨hn', ?_, ?_⟩
  · have := Nat.add_two_le_nth_prime (n - 1)
    change n ≤ N
    omega
  · change y < Nat.nth Nat.Prime (n - 1 + 1) - Nat.nth Nat.Prime (n - 1)
    rw [Nat.sub_add_cancel hn']
    omega

/-- A cover of `[1,y]` with primes through `L ≥ 2` gives a positive
index `n ≥ π(L)` with `log n ≤ 4 L` and `primeGap (n - 1) > y`. -/
public theorem IntervalCover.exists_gap (h : IntervalCover L y) (hl : 2 ≤ L) :
    ∃ n : ℕ, 0 < n ∧ L.primeCounting ≤ n ∧ log n ≤ 4 * L ∧ y < primeGap (n - 1) := by
  obtain ⟨N, hn, hu, hc⟩ := translate_cover h
  obtain ⟨hp, hp', hg⟩ := gap_at_count (hl.trans hn) hc
  refine ⟨N.primeCounting, hp, Nat.monotone_primeCounting hn, ?_, hg⟩
  have h₁ : (N.primeCounting : ℝ) ≤ 2 * (4 : ℝ) ^ L := by exact_mod_cast hp'.trans hu
  refine (log_le_log (by positivity) h₁).trans ?_
  rw [log_mul (by norm_num) (by positivity), log_pow]
  have h₂ : (2 : ℝ) ≤ L := by exact_mod_cast hl
  linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2),
    mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4))
      (Nat.cast_nonneg (α := ℝ) L)]

end MathlibExt.NumberTheory.GapCover
