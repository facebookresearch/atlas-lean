/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Avoiding finitely many prime divisors of quadratic values

Sieve an arithmetic progression one prime at a time. Passing to a
surviving residue class multiplies the step by that prime, so it
remains invertible modulo each of the remaining primes.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.NumberTheory.SquarefullSums

open Finset

private theorem good_residues {q b : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (hb : ¬q ∣ b)
    (a c : ℕ) : q - 2 ≤ #{i ∈ range q | ¬q ∣ (a + b * i) ^ 2 + c} := by
  have := Fact.mk hq
  have he : legendreSym q (-(c : ℤ)) ≤ 1 := by
    by_cases h : ((-(c : ℤ) : ℤ) : ZMod q) = 0
    · rw [(legendreSym.eq_zero_iff _ _).mpr h]
      norm_num
    rcases legendreSym.eq_one_or_neg_one q h with h | h <;> omega
  let f (i : ℕ) : ZMod q := ↑(a + b * i)
  let s := {i ∈ range q | q ∣ (a + b * i) ^ 2 + c}
  let t := {x : ZMod q | x ^ 2 = ↑(-(c : ℤ))}.toFinset
  have hu : #s ≤ #t := by
    apply card_le_card_of_injOn f
    · intro i hi
      have h := (ZMod.natCast_eq_zero_iff _ q).mpr (mem_filter.mp hi).2
      rw [Nat.cast_add, Nat.cast_pow] at h
      simp only [mem_coe, t, Set.mem_toFinset, Set.mem_ofPred_eq, Int.cast_neg, Int.cast_natCast]
      exact eq_neg_of_add_eq_zero_left h
    · intro i hi j hj h
      simp only [f, Nat.cast_add, Nat.cast_mul, add_right_inj] at h
      have h' := congrArg ZMod.val (mul_left_cancel₀
        (mt (ZMod.natCast_eq_zero_iff b q).mp hb) h)
      rwa [ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hi).1),
        ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hj).1)] at h'
  have ht : (#t : ℤ) = _ := legendreSym.card_sqrts q h2 (-(c : ℤ))
  have H := card_filter_add_card_filter_not (s := range q) (fun i => q ∣ (a + b * i) ^ 2 + c)
  rw [card_range] at H
  change #s + _ = q at H
  omega

/-- Indices i < L such that (a + bi)² + c is divisible by no member of s. -/
def survivors (s : Finset ℕ) (L a b c : ℕ) : Finset ℕ :=
  {i ∈ range L | ∀ q ∈ s, ¬q ∣ (a + b * i) ^ 2 + c}

private theorem lift_good {q : ℕ} (hq : q.Prime) (s : Finset ℕ) (L a b c : ℕ) :
    ∑ i ∈ range q with ¬q ∣ (a + b * i) ^ 2 + c,
      #(survivors s L (a + b * i) (b * q) c) ≤
    #(survivors (insert q s) (q * L) a b c) := by
  have := Fact.mk hq
  rw [← card_sigma (σ := fun _ => ℕ)]
  apply card_le_card_of_injOn (fun x => x.1 + q * x.2)
  · rintro ⟨i, j⟩ hx
    obtain ⟨hi, hj⟩ := mem_sigma.mp hx
    obtain ⟨hi, hn⟩ := mem_filter.mp hi
    obtain ⟨hj, ht⟩ := mem_filter.mp hj
    refine mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩
    · have h := Nat.mul_le_mul_left q (mem_range.mp hj)
      rw [Nat.mul_succ] at h
      have := mem_range.mp hi
      dsimp at h this ⊢
      omega
    · intro r hr
      rcases mem_insert.mp hr with rfl | hr
      · rw [← ZMod.natCast_eq_zero_iff] at hn ⊢
        simpa using hn
      · dsimp
        rw [show a + b * (i + q * j) = a + b * i + b * q * j by ring]
        exact ht r hr
  · rintro ⟨i, j⟩ hx ⟨u, v⟩ hy he
    have hi := mem_range.mp (mem_filter.mp (mem_sigma.mp hx).1).1
    have hu := mem_range.mp (mem_filter.mp (mem_sigma.mp hy).1).1
    change i + q * j = u + q * v at he
    have h := congrArg (· % q) he
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hu] at h
    subst u
    have := Nat.mul_left_cancel hq.pos (Nat.add_left_cancel he)
    subst v
    rfl

/-- Let s consist of odd primes, each coprime to b. Take t full periods,
each of length the product of s. The number of indices i for which
(a + bi)² + c is divisible by no member of s is at least t times
the product of q − 2 over q in s. -/
theorem card_survivors (s : Finset ℕ) (t a b c : ℕ)
    (hs : ∀ q ∈ s, q.Prime ∧ q ≠ 2 ∧ ¬q ∣ b) :
    t * (∏ q ∈ s, (q - 2)) ≤ #(survivors s (t * ∏ q ∈ s, q) a b c) := by
  induction s using Finset.induction_on generalizing a b with
  | empty => simp [survivors]
  | @insert q s hq ih =>
    obtain ⟨hq', h2, hb⟩ := hs q (mem_insert_self _ _)
    have hs' : ∀ r ∈ s, r.Prime ∧ r ≠ 2 ∧ ¬r ∣ b * q := by
      intro r hr
      obtain ⟨hp, hn, hd⟩ := hs r (mem_insert_of_mem hr)
      exact ⟨hp, hn, fun h => (hp.dvd_mul.mp h).elim hd fun he =>
        hq ((Nat.prime_dvd_prime_iff_eq hp hq').mp he ▸ hr)⟩
    rw [prod_insert hq, prod_insert hq, mul_left_comm t q, mul_left_comm t (q - 2)]
    refine le_trans ?_ (lift_good hq' s (t * ∏ q ∈ s, q) a b c)
    refine (Nat.mul_le_mul_right _ (good_residues hq' h2 hb a c)).trans ?_
    rw [← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun i _ => ih _ _ hs'

/-- Let s consist of odd primes coprime to the step b, with sum of
reciprocals at most M. Over one full period of length the product of s,
at least an exp(−6M) fraction of indices survive by `card_survivors`
and `Real.add_one_le_exp`. -/
theorem survivors_lower (s : Finset ℕ) (a b c : ℕ)
    (hs : ∀ q ∈ s, q.Prime ∧ q ≠ 2 ∧ ¬q ∣ b)
    {M : ℝ} (hm : ∑ q ∈ s, (q : ℝ)⁻¹ ≤ M) :
    Real.exp (-6 * M) * (↑(∏ q ∈ s, q) : ℝ) ≤
      #(survivors s (∏ q ∈ s, q) a b c) := by
  have h := card_survivors s 1 a b c hs
  simp only [one_mul] at h
  refine le_trans ?_ (Nat.cast_le.mpr h)
  push_cast
  refine le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left hm (by norm_num : (-6 : ℝ) ≤ 0))) (by positivity)) ?_
  rw [mul_sum, Real.exp_sum, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun _ _ => by positivity) ?_
  intro q hq
  have h2 := (hs q hq).1.two_le
  have h3 : 3 ≤ q := lt_of_le_of_ne h2 (hs q hq).2.1.symm
  rw [Nat.cast_sub h2, Nat.cast_ofNat]
  have hq' : 3 ≤ (q : ℝ) := by exact_mod_cast h3
  have h0 : 0 < (q : ℝ) := by linarith
  rw [neg_mul, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  calc
    (q : ℝ) ≤ (6 * (q : ℝ)⁻¹ + 1) * (q - 2 : ℝ) := by field_simp; linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (by linarith)

end MathlibExt.NumberTheory.SquarefullSums
