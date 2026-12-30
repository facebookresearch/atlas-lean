/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DisjointUnitSums.CorrectionFactors
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Algebra.BigOperators.Associated

/-!
# Descending through prime powers

At height `j` take the least common multiple of the positive integers up
to `j`, skipping those above `T` divisible by a reserved prime. It can
change at a height above `T` only when that height is a power of a prime
outside the reserved set.
-/

@[expose] public noncomputable section

namespace MathlibExt.NumberTheory.DisjointUnitSums

open Finset

variable {R B : Finset ℕ} {T j q p n a d : ℕ} {σ : ℝ}

/-- Decide whether a natural number `n` has no divisor in a finite set `R` of natural numbers. -/
instance instDecidableFree (R : Finset ℕ) (n : ℕ) : Decidable (Free R n) := by
  unfold Free
  infer_instance

/-- The least common multiple of the positive integers at most `j` that are at most `T` or have no
divisor in `R`. -/
def denom (R : Finset ℕ) (T j : ℕ) : ℕ := by
  classical
  exact ((Icc 1 j).filter fun n => n ≤ T ∨ Free R n).lcm id

private theorem Free.of_dvd (h : Free R n) (hd : d ∣ n) : Free R d :=
  fun p hp e => h p hp (e.trans hd)

/-- By `Finset.lcm_mono`, the restricted LCM divides the LCM of all integers in `[1, j]`. -/
theorem denom_dvd (R : Finset ℕ) (T j : ℕ) : denom R T j ∣ j.lcmUpto :=
  Finset.lcm_mono (filter_subset _ _)

/-- The restricted LCM is positive by `Nat.pos_of_dvd_of_pos` and `Nat.lcmUpto_pos`. -/
theorem denom_pos (R : Finset ℕ) (T j : ℕ) : 0 < denom R T j :=
  Nat.pos_of_dvd_of_pos (denom_dvd R T j) (Nat.lcmUpto_pos _)

/-- By `Finset.dvd_lcm`, a positive integer at most `j` divides the restricted LCM if it
is at most `T` or has no divisor in `R`. -/
theorem dvd_denom (hn : 0 < n) (hj : n ≤ j) (h : n ≤ T ∨ Free R n) : n ∣ denom R T j :=
  dvd_lcm (f := id) (mem_filter.mpr ⟨mem_Icc.mpr ⟨hn, hj⟩, h⟩)

/-- Every prime power dividing `n` is at most `j`, including the power with exponent zero. -/
def Smooth (j n : ℕ) : Prop := ∀ p a : ℕ, p.Prime → p ^ a ∣ n → p ^ a ≤ j

/-- If every prime power divisor of `n` is at most `j` and no element of `R` divides `n`, then `n`
divides the restricted least common multiple `denom R T j` for every cutoff `T`. -/
theorem Smooth.dvd (h : Smooth j n) (hf : Free R n) : n ∣ denom R T j := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p a hp hd
  exact dvd_denom (pow_pos hp.pos _) (h p a hp hd) (Or.inr (hf.of_dvd hd))

/-- For `j > 0` and prime `p`, any power `p^a` dividing the restricted least common multiple
`denom R T j` is at most `j`. -/
theorem power_le_of_dvd (hj : 0 < j) (hp : p.Prime) (hd : p ^ a ∣ denom R T j) :
    p ^ a ≤ j := by
  have h := (hp.pow_dvd_iff_le_factorization (Nat.lcmUpto_ne_zero j)).mp
    (hd.trans (denom_dvd R T j))
  rw [Nat.factorization_lcmUpto j hp] at h
  exact (Nat.le_log_iff_pow_le hp.one_lt hj.ne').mp h

/-- The number `q` is a prime power with positive exponent and has no divisor in `R`. -/
def Stage (R : Finset ℕ) (q : ℕ) := ∃ p a : ℕ, p.Prime ∧ q = p ^ (a + 1) ∧ Free R q

private theorem next_dvd {D : ℕ} (hj : T ≤ j) (h : denom R T j ∣ D)
    (he : Stage R (j + 1) → j + 1 ∣ D) : denom R T (j + 1) ∣ D := by
  refine lcm_dvd fun n hn => ?_
  obtain ⟨hn, hf⟩ := mem_filter.mp hn
  obtain ⟨hn₀, hn⟩ := mem_Icc.mp hn
  change n ∣ D
  rcases Nat.eq_or_lt_of_le hn with rfl | hn
  · have hf := hf.resolve_left (by omega)
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p a hp hd
    rcases Nat.eq_or_lt_of_le (Nat.le_of_dvd hn₀ hd) with heq | hlt
    · cases a with
      | zero => simp
      | succ a => exact hd.trans (he ⟨p, a, hp, heq.symm, hf⟩)
    · exact (dvd_denom (pow_pos hp.pos _) (Nat.le_of_lt_succ hlt)
        (Or.inr (hf.of_dvd hd))).trans h
  · exact (dvd_denom hn₀ (Nat.le_of_lt_succ hn) hf).trans h

/-- Suppose `T ≤ j`. If `j + 1` has a divisor in `R` or fails to be a prime power with positive
exponent, then `denom R T (j + 1)` divides `denom R T j`. -/
theorem no_stage (hj : T ≤ j) (h : ¬Stage R (j + 1)) :
    denom R T (j + 1) ∣ denom R T j :=
  next_dvd hj dvd_rfl fun e => (h e).elim

/-- If `T ≤ j`, `j + 1` is a positive power of a prime `p`, and no element of `R` divides `j + 1`,
then `denom R T (j + 1)` divides `p * denom R T j`. -/
theorem stage_step (hj : T ≤ j) (hp : p.Prime) (he : j + 1 = p ^ (a + 1))
    (hf : Free R (j + 1)) : denom R T (j + 1) ∣ p * denom R T j := by
  refine next_dvd hj (dvd_mul_left _ _) (fun _ => ?_)
  have hlt : p ^ a < j + 1 := he.symm ▸ pow_lt_pow_right₀ hp.one_lt (Nat.lt_succ_self _)
  have hdiv : p ^ a ∣ j + 1 := he.symm ▸ pow_dvd_pow p (by omega)
  have hd : p ^ a ∣ denom R T j := dvd_denom (pow_pos hp.pos _)
    (Nat.le_of_lt_succ hlt) (Or.inr (hf.of_dvd hdiv))
  rw [he, pow_succ']
  exact mul_dvd_mul_left p hd

/-- The product of the elements of `B`, equal to one for the empty set. -/
def label (B : Finset ℕ) : ℕ := ∏ p ∈ B, p

/-- The finite set `B` is a subset of `R` and every element of `B` is at most `T`. -/
structure Tag (R : Finset ℕ) (T : ℕ) (B : Finset ℕ) : Prop where
  subset : B ⊆ R
  small : ∀ p ∈ B, p ≤ T

/-- If `R` consists of odd primes and `B ⊆ R` has all its members at most `T ≤ j`, the product of
the elements of `B` divides `denom R T j`. -/
theorem Tag.dvd (h : Tag R T B) (hR : OddPrimes R) (hj : T ≤ j) :
    label B ∣ denom R T j := by
  refine prod_primes_dvd _ (fun p hp => (hR p (h.subset hp)).1.prime) ?_
  intro p hp
  exact dvd_denom (hR p (h.subset hp)).1.pos ((h.small p hp).trans hj) (Or.inl (h.small p hp))

/-- If `R` consists of odd primes, `B ⊆ R` has all its members at most `T`, and no member of `R`
divides `n`, then the product of the elements of `B` is coprime to `n`. -/
theorem Tag.coprime (h : Tag R T B) (hR : OddPrimes R) (hf : Free R n) :
    (label B).Coprime n := Nat.coprime_prod_left_iff.mpr fun p hp =>
  (hR p (h.subset hp)).1.coprime_iff_not_dvd.mpr (hf p (h.subset hp))

/-- Every natural number `d` satisfying the correction factor conditions `Factor R σ T p d` is
positive. -/
theorem Factor.pos (h : Factor R σ T p d) : 0 < d := by
  obtain ⟨m, i, rfl, hm, _⟩ := h
  exact Nat.mul_pos hm (pow_pos (by decide) _)

/-- If `R` consists of odd primes, no member of `R` divides a correction factor `d` satisfying
`Factor R σ T p d`. -/
theorem Factor.free (h : Factor R σ T p d) (hR : OddPrimes R) : Free R d := by
  obtain ⟨m, i, rfl, _, _, _, hf, _⟩ := h
  exact hf.mul (Free.two hR i) hR

/-- For prime `p`, every correction factor `d` satisfying `Factor R σ T p d` is coprime to `p`. -/
theorem Factor.coprime (h : Factor R σ T p d) (hp : p.Prime) : p.Coprime d := by
  obtain ⟨m, i, rfl, hm, hl, _, _, _, _, h₂⟩ := h
  refine (hp.coprime_iff_not_dvd.mpr fun e => hl.not_ge (Nat.le_of_dvd hm e)).mul_right ?_
  by_cases e : p = 2
  · rw [h₂ e, pow_zero]
    exact Nat.coprime_one_right _
  exact ((Nat.coprime_primes hp Nat.prime_two).mpr e).pow_right _

private theorem Factor.dvd (h : Factor R σ T p d) (hj : T ≤ j) (hp : p ≤ j) :
    d ∣ denom R T j := by
  obtain ⟨m, i, rfl, hm, hl, _, hf, ho, hi, _⟩ := h
  have hc := (Nat.prime_two.coprime_iff_not_dvd.mpr ho).symm.pow_right i
  exact hc.mul_dvd_of_dvd_of_dvd (dvd_denom hm (hl.le.trans hp) (Or.inr hf))
    (dvd_denom (pow_pos (by decide) _) (hi.trans hj) (Or.inl hi))

/-- Let `R` consist of odd primes and let `B ⊆ R` have all its members at most `T`. If `q ≥ T` is
a positive power of a prime `p` with no divisor of `q` in `R`, and `Factor R σ T p d` holds, then
`q * label B * d` divides `denom R T q`. -/
theorem correction_dvd (hR : OddPrimes R) (hb : Tag R T B) (hj : T ≤ q) (hp : p.Prime)
    (he : q = p ^ (a + 1)) (hf : Free R q) (hd : Factor R σ T p d) :
    q * label B * d ∣ denom R T q := by
  have hpq : p ≤ q := he.symm ▸ le_self_pow₀ hp.one_lt.le (Nat.succ_ne_zero _)
  have hq := dvd_denom (hp.pos.trans_le hpq) le_rfl (Or.inr hf : q ≤ T ∨ Free R q)
  have hc : q.Coprime d := he.symm ▸ (hd.coprime hp).pow_left _
  exact (hc.mul_left (hb.coprime hR (hd.free hR))).mul_dvd_of_dvd_of_dvd
    ((hb.coprime hR hf).symm.mul_dvd_of_dvd_of_dvd hq (hb.dvd hR hj)) (hd.dvd hj hpq)

end MathlibExt.NumberTheory.DisjointUnitSums
