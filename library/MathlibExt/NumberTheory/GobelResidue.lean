/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GobelResidueExponentPeriod
public import MathlibExt.NumberTheory.GobelSequence
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.RingTheory.Multiplicity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Failure of Göbel residues detects non-integrality

For prime `p`, `k, l, n ≥ 1` and `padicValNat p n.factorial ≤ r`, the seed-`l` residue
sequence takes its failure value exactly when the $(k,l)$-Göbel sequence has negative $p$-adic
valuation at `n`. This detects the failure of integrality through index seven for `k, l ≥ 2`
from four finite checks at the primes `2`, `3`, `5` and `7`.

## Main statements

* `MetaMathlibExt.gobelResidueWithSeed_eq_none_iff`: failure detects non-integrality for any
  positive seed in the stated range.
* `MetaMathlibExt.gobelResidue_eq_none_iff`: failure detects non-integrality for seed two.
* `MetaMathlibExt.gobelSequence_seven_padic_claims`: the four certified finite checks.
* `MetaMathlibExt.gobelSequence_seven_iff_padic_claims`: equivalence with the four finite checks.

## References

* Hibiki Gima, Toshiki Matsusaka, Taichi Miyazaki, and Shunta Yara, *On Integrality and Asymptotic
  Behavior of the (k, l)-Göbel Sequences*, Journal of Integer Sequences 27 (2024), Article 24.8.1,
  Lemmas 5–6 (pp. 5–6). https://cs.uwaterloo.ca/journals/JIS/VOL27/Matsusaka/matsusaka4.pdf#page=6

Source: Yuh Kobayashi and Shin-ichiro Seki, *On the Length over Which k-Göbel Sequences Remain
Integers*, INTEGERS 26 (2026), Article A23, Lemma 2.
-/

namespace MetaMathlibExt

@[expose] public section

-- Helper 1: positivity
private theorem gobelSequence_pos (k l n : ℕ) (hl : 1 ≤ l) (hn : 1 ≤ n) :
    0 < gobelSequence k l n := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [gobelSequence_one]
    exact_mod_cast hl
  | succ m hm ih =>
    have hrec := gobelSequence_succ k l m hm
    have hpow : 0 < gobelSequence k l m ^ (k - 1) := pow_pos ih _
    have hm' : (0 : ℚ) ≤ m := Nat.cast_nonneg _
    have hrhs : 0 < gobelSequence k l m * ((m : ℚ) + gobelSequence k l m ^ (k - 1)) :=
      mul_pos ih (add_pos_of_nonneg_of_pos hm' hpow)
    rw [← hrec] at hrhs
    have hpos : (0 : ℚ) < m + 1 := by positivity
    exact pos_of_mul_pos_right hrhs hpos.le

-- Helper 2: factorial succ valuation
private theorem padicValNat_factorial_succ (p n : ℕ) (hp : p.Prime) :
    padicValNat p (n + 1).factorial = padicValNat p n.factorial + padicValNat p (n + 1) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.factorial_succ, Nat.padicValNat_def, Nat.padicValNat_def, Nat.padicValNat_def,
    Nat.multiplicity_mul (Nat.succ_ne_zero n) (Nat.factorial_ne_zero n), add_comm]

private theorem gobelSequence_exponent_one (l n : ℕ) (hn : 1 ≤ n) :
    gobelSequence 1 l n = l := by
  induction n, hn using Nat.le_induction with
  | base => exact gobelSequence_one 1 l
  | succ n hn ih =>
    apply mul_left_cancel₀ (by positivity : (n + 1 : ℚ) ≠ 0)
    rw [gobelSequence_succ 1 l n hn, ih, Nat.sub_self, pow_zero, mul_comm]

-- Helper 3: negativity propagates
private theorem gobelSequence_neg_propagates (p k l n : ℕ) (hp : p.Prime) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hn : 1 ≤ n) (hneg : padicValRat p (gobelSequence k l n) < 0) :
    padicValRat p (gobelSequence k l (n + 1)) < 0 := by
  rcases eq_or_lt_of_le hk with hk | hk
  · subst k
    rw [gobelSequence_exponent_one l n hn] at hneg
    exact ((zero_le_padicValRat_of_nat l).not_gt hneg).elim
  have : Fact p.Prime := ⟨hp⟩
  have hg := gobelSequence_pos k l n hl hn
  have hg' := gobelSequence_pos k l (n + 1) hl (by omega)
  have hn' : (0 : ℚ) < n := Nat.cast_pos.mpr hn
  have hkneg : ((k - 1 : ℕ) : ℤ) * padicValRat p (gobelSequence k l n) < 0 :=
    mul_neg_of_pos_of_neg (by omega) hneg
  -- the power dominates the index, so it determines the valuation of the second factor
  have hsum : padicValRat p ((n : ℚ) + gobelSequence k l n ^ (k - 1))
      = ((k - 1 : ℕ) : ℤ) * padicValRat p (gobelSequence k l n) := by
    rw [add_comm, padicValRat.add_eq_of_lt (by positivity) (by positivity) (by positivity)
      (by rw [padicValRat.pow]; exact hkneg.trans_le (zero_le_padicValRat_of_nat n)),
      padicValRat.pow]
  have hrec := congrArg (padicValRat p) (gobelSequence_succ k l n hn)
  rw [padicValRat.mul (by positivity) hg'.ne', padicValRat.mul hg.ne' (by positivity), hsum,
    ← Nat.cast_succ] at hrec
  have hsucc := zero_le_padicValRat_of_nat (p := p) n.succ
  linarith

-- Helper: denominator not divisible by p when valuation nonnegative
private theorem den_not_dvd_of_nonneg (p : ℕ) (hp : p.Prime) (x : ℚ)
    (hx : 0 ≤ padicValRat p x) : ¬ p ∣ x.den := by
  have hden : multiplicity p x.den = 0 := by
    rcases Rat.num_or_den_zero_padicVal x hp with h | h
    · have hdef : padicValRat p x = padicValInt p x.num - multiplicity p x.den := rfl
      omega
    · exact h
  simpa [Nat.multiplicity_eq_zero_iff, hp.ne_one, x.den_nz] using hden

-- Helper: denominator is a unit mod p^t
private theorem isUnit_den (p D t : ℕ) (hp : p.Prime) (hD : ¬ p ∣ D) :
    IsUnit (D : ZMod (p ^ t)) := by
  rw [ZMod.isUnit_iff_coprime]
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · have hcop_p : D.Coprime p := by
      rw [Nat.coprime_comm]
      exact (hp.coprime_iff_not_dvd).mpr hD
    exact hcop_p.pow_right _

-- Helper: p'-part of n+1 is not divisible by p
private theorem pprime_part_not_dvd (p n : ℕ) (hp : p.Prime) :
    ¬ p ∣ (n + 1) / p ^ padicValNat p (n + 1) := by
  rw [Nat.div_eq_of_eq_mul_left (pow_pos hp.pos _)
    (Nat.divMaxPow_mul_pow_padicValNat p (n + 1)).symm]
  exact Nat.not_dvd_divMaxPow hp.one_lt n.succ_ne_zero

/-- For a prime `p` and a rational `x` with `0 ≤ padicValRat p x`, the denominator of `x` is a
unit modulo `p ^ t`. -/
private theorem isUnit_den_of_nonneg (p t : ℕ) (hp : p.Prime) (x : ℚ)
    (hx : 0 ≤ padicValRat p x) : IsUnit (x.den : ZMod (p ^ t)) :=
  isUnit_den p x.den t hp (den_not_dvd_of_nonneg p hp x hx)

/-- For a prime `p` and a rational `x` with `0 ≤ padicValRat p x`, the residue of `x` modulo
`p ^ t` times the denominator of `x` is the numerator of `x`. -/
private theorem ratResidue_mul_den (p t : ℕ) (hp : p.Prime) (x : ℚ)
    (hx : 0 ≤ padicValRat p x) : ratResidue (p ^ t) x * x.den = x.num := by
  rw [ratResidue, mul_assoc, ZMod.inv_mul_of_unit _ (isUnit_den_of_nonneg p t hp x hx),
    mul_one]

/-- For a prime `p`, the sum of two rationals of nonnegative `p`-adic valuation has nonnegative
`p`-adic valuation. -/
private theorem padicValRat_add_nonneg (p : ℕ) (hp : p.Prime) (x y : ℚ)
    (hx : 0 ≤ padicValRat p x) (hy : 0 ≤ padicValRat p y) : 0 ≤ padicValRat p (x + y) := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases h0 : x + y = 0
  · simp [h0]
  · exact (le_min hx hy).trans (padicValRat.min_le_padicValRat_add h0)

/-- For a prime `p`, the product of two rationals of nonnegative `p`-adic valuation has
nonnegative `p`-adic valuation. -/
private theorem padicValRat_mul_nonneg (p : ℕ) (hp : p.Prime) (x y : ℚ)
    (hx : 0 ≤ padicValRat p x) (hy : 0 ≤ padicValRat p y) : 0 ≤ padicValRat p (x * y) := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hx0 : x = 0
  · simp [hx0]
  by_cases hy0 : y = 0
  · simp [hy0]
  rw [padicValRat.mul hx0 hy0]
  exact add_nonneg hx hy

-- Helper: ratResidue preserves addition on p-integral rationals
private theorem ratResidue_add (p t : ℕ) (hp : p.Prime) (x y : ℚ)
    (hx : 0 ≤ padicValRat p x) (hy : 0 ≤ padicValRat p y) :
    ratResidue (p ^ t) (x + y) = ratResidue (p ^ t) x + ratResidue (p ^ t) y := by
  have hxy := padicValRat_add_nonneg p hp x y hx hy
  have hU := isUnit_den_of_nonneg p t hp
  apply (((hU x hx).mul (hU y hy)).mul (hU _ hxy)).mul_right_cancel
  have h := congrArg (Int.cast : ℤ → ZMod (p ^ t)) (Rat.add_num_den' x y)
  push_cast at h
  linear_combination h + (x.den * y.den : ZMod (p ^ t)) * ratResidue_mul_den p t hp _ hxy
    - (y.den * (x + y).den : ZMod (p ^ t)) * ratResidue_mul_den p t hp x hx
    - (x.den * (x + y).den : ZMod (p ^ t)) * ratResidue_mul_den p t hp y hy

private theorem ratResidue_natCast (m : ℕ) (n : ℕ) :
    ratResidue m (n : ℚ) = (n : ZMod m) := by
  simp [ratResidue]

private theorem ratResidue_one (m : ℕ) : ratResidue m 1 = 1 := by
  simp [ratResidue]

-- Helper: ratResidue preserves multiplication on p-integral rationals
private theorem ratResidue_mul (p t : ℕ) (hp : p.Prime) (x y : ℚ)
    (hx : 0 ≤ padicValRat p x) (hy : 0 ≤ padicValRat p y) :
    ratResidue (p ^ t) (x * y) = ratResidue (p ^ t) x * ratResidue (p ^ t) y := by
  have hxy := padicValRat_mul_nonneg p hp x y hx hy
  have hU := isUnit_den_of_nonneg p t hp
  apply (((hU x hx).mul (hU y hy)).mul (hU _ hxy)).mul_right_cancel
  have h := congrArg (Int.cast : ℤ → ZMod (p ^ t)) (Rat.mul_num_den' x y)
  push_cast at h
  linear_combination h + (x.den * y.den : ZMod (p ^ t)) * ratResidue_mul_den p t hp _ hxy
    - (ratResidue (p ^ t) y * y.den * (x * y).den) * ratResidue_mul_den p t hp x hx
    - (x.num * (x * y).den : ZMod (p ^ t)) * ratResidue_mul_den p t hp y hy

-- Helper: ratResidue preserves powers on p-integral rationals
private theorem ratResidue_pow (p t : ℕ) (hp : p.Prime) (x : ℚ)
    (hx : 0 ≤ padicValRat p x) (k : ℕ) :
    ratResidue (p ^ t) (x ^ k) = (ratResidue (p ^ t) x) ^ k := by
  have : Fact p.Prime := ⟨hp⟩
  induction k with
  | zero =>
    simp [ratResidue_one]
  | succ k ih =>
    have hx_pow : 0 ≤ padicValRat p (x ^ k) := by
      rw [padicValRat.pow]
      exact mul_nonneg (Nat.cast_nonneg k) hx
    rw [pow_succ, ratResidue_mul p t hp (x ^ k) x hx_pow hx, ih, pow_succ]

/-- For a prime `p` and a nonzero rational `S` with `0 ≤ padicValRat p S`, the power `p ^ v`
divides the absolute value of the numerator of `S` if and only if `v ≤ padicValRat p S`. -/
private theorem pow_dvd_num_natAbs_iff (p v : ℕ) (hp : p.Prime) (S : ℚ) (hS : S ≠ 0)
    (hS_nonneg : 0 ≤ padicValRat p S) :
    p ^ v ∣ S.num.natAbs ↔ (v : ℤ) ≤ padicValRat p S := by
  have hA_ne : S.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hS)
  -- den multiplicity is zero
  have hden_mult : multiplicity p S.den = 0 :=
    Nat.multiplicity_eq_zero_iff.mpr (Or.inr (Or.inr (den_not_dvd_of_nonneg p hp S hS_nonneg)))
  -- valuation equals multiplicity of |num|
  have hval_eq : padicValRat p S = (multiplicity p S.num.natAbs : ℤ) := by
    have hdef : padicValRat p S = padicValInt p S.num - multiplicity p S.den := by
      rfl
    rw [hden_mult, Nat.cast_zero, sub_zero] at hdef
    exact hdef
  rw [Nat.pow_dvd_iff_le_multiplicity hp.ne_one hA_ne, hval_eq, Nat.cast_le]

-- Helper: residue val divisibility corresponds to valuation bound
private theorem residue_val_mod_eq_zero_iff (p t v : ℕ) (hp : p.Prime) (hvt : v ≤ t)
    (S : ℚ) (hS_pos : 0 < S) (hS_nonneg : 0 ≤ padicValRat p S) :
    ((ratResidue (p ^ t) S).val % p ^ v = 0 ↔ (v : ℤ) ≤ padicValRat p S) := by
  have : NeZero (p ^ t) := ⟨pow_ne_zero _ hp.ne_zero⟩
  -- reduce `residue * den = num` from modulus `p ^ t` to modulus `p ^ v`
  have h := congrArg (ZMod.castHom (pow_dvd_pow p hvt) (ZMod (p ^ v)))
    (ratResidue_mul_den p t hp S hS_nonneg)
  rw [← ZMod.natCast_zmod_val (ratResidue (p ^ t) S), map_mul, map_natCast, map_natCast,
    map_intCast] at h
  rw [← pow_dvd_num_natAbs_iff p v hp S hS_pos.ne' hS_nonneg, ← Int.natCast_dvd,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd, ← h, ← Nat.dvd_iff_mod_eq_zero,
    ← ZMod.natCast_eq_zero_iff,
    (isUnit_den_of_nonneg p v hp S hS_nonneg).mul_left_eq_zero]

/-- For a prime `p`, `v ≤ t` and a rational `x` with `0 ≤ padicValRat p x`, if the residue of
`p ^ v * x` modulo `p ^ t` is `p ^ v * M`, then the residue of `x` modulo `p ^ (t - v)` is `M`. -/
private theorem ratResidue_eq_of_pow_mul (p t v M : ℕ) (hp : p.Prime) (hvt : v ≤ t) (x : ℚ)
    (hx : 0 ≤ padicValRat p x)
    (h : ratResidue (p ^ t) ((p ^ v : ℕ) * x) = ((p ^ v * M : ℕ) : ZMod (p ^ t))) :
    ratResidue (p ^ (t - v)) x = M := by
  have hnum : ((p ^ v * (M * x.den - x.num) : ℤ) : ZMod (p ^ t)) = 0 := by
    rw [ratResidue_mul p t hp _ x (zero_le_padicValRat_of_nat _) hx, ratResidue_natCast] at h
    push_cast at h ⊢
    linear_combination (p ^ v : ZMod (p ^ t)) * ratResidue_mul_den p t hp x hx
      - (x.den : ZMod (p ^ t)) * h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ← Nat.add_sub_cancel' hvt, pow_add, Nat.cast_mul,
    Nat.cast_pow, Int.mul_dvd_mul_iff_left (pow_ne_zero _ (by exact_mod_cast hp.ne_zero)),
    ← ZMod.intCast_zmod_eq_zero_iff_dvd] at hnum
  apply (isUnit_den_of_nonneg p (t - v) hp x hx).mul_right_cancel
  rw [ratResidue_mul_den p _ hp x hx]
  push_cast at hnum
  exact (sub_eq_zero.mp hnum).symm

private theorem gobelResidue_eq_none_iff_aux (k l p r : ℕ) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hp : p.Prime) (n : ℕ) (hn : 1 ≤ n) :
    padicValNat p n.factorial ≤ r →
    ((gobelResidueWithSeed k l p r n = none ↔ padicValRat p (gobelSequence k l n) < 0)
      ∧ ∀ a : ℕ, gobelResidueWithSeed k l p r n = some a →
        ((a : ℕ) : ZMod (p ^ (r - padicValNat p n.factorial)))
          = ratResidue (p ^ (r - padicValNat p n.factorial)) (gobelSequence k l n)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    intro hnr
    constructor
    · simp only [gobelResidueWithSeed_one, Option.some_ne_none, false_iff]
      rw [gobelSequence_one]
      exact not_lt.mpr (zero_le_padicValRat_of_nat l)
    · intro a ha
      simp only [gobelResidueWithSeed_one, Option.some_inj] at ha
      subst ha
      have hfact1 : (1 : ℕ).factorial = 1 := rfl
      have hval0 : padicValNat p (1 : ℕ).factorial = 0 := by
        rw [hfact1, Nat.padicValNat_def]
        simp
      rw [hval0, Nat.sub_zero, gobelSequence_one, ratResidue_natCast]
      exact ZMod.natCast_mod l (p ^ r)
  | succ m hm ih =>
    intro hnr
    obtain ⟨m, rfl⟩ : ∃ m0, m = m0 + 1 := ⟨m - 1, by omega⟩
    have hfact := padicValNat_factorial_succ p (m + 1) hp
    obtain ⟨ih_iff, ih_corr⟩ := ih (by omega)
    cases hRm : gobelResidueWithSeed k l p r (m + 1) with
    | none =>
      have hR : gobelResidueWithSeed k l p r (m + 1 + 1) = none := by
        simp [gobelResidueWithSeed_succ, hRm]
      simpa [hR] using gobelSequence_neg_propagates p k l (m + 1) hp hk hl hm (ih_iff.mp hRm)
    | some a =>
      have : Fact p.Prime := ⟨hp⟩
      have hg : 0 ≤ padicValRat p (gobelSequence k l (m + 1)) :=
        not_lt.mp (mt ih_iff.mpr (by simp [hRm]))
      have hG_pos := gobelSequence_pos k l (m + 1 + 1) hl (by omega)
      set g := gobelSequence k l (m + 1)
      set G := gobelSequence k l (m + 1 + 1)
      set t := r - padicValNat p (m + 1).factorial with ht
      set v := padicValNat p (m + 1 + 1) with hv
      have hvt : v ≤ t := by omega
      have ht' : r - padicValNat p (m + 1 + 1).factorial = t - v := by omega
      -- the numerator of the recurrence and its residue
      have hS : ((m + 1 + 1 : ℕ) : ℚ) * G = ((m + 1 : ℕ) : ℚ) * g + g ^ k := by
        rw [Nat.cast_succ, gobelSequence_succ k l (m + 1) hm, mul_add, ← pow_succ',
          Nat.sub_add_cancel hk, mul_comm g]
      have hmg := padicValRat_mul_nonneg p hp _ g (zero_le_padicValRat_of_nat (m + 1)) hg
      have hgk : 0 ≤ padicValRat p (g ^ k) := by
        rw [padicValRat.pow]
        exact mul_nonneg (Nat.cast_nonneg k) hg
      have hS_nonneg : 0 ≤ padicValRat p (((m + 1 + 1 : ℕ) : ℚ) * G) :=
        hS ▸ padicValRat_add_nonneg p hp _ _ hmg hgk
      have hN : ((m + 1 : ℕ) : ZMod (p ^ t)) * a + (a : ZMod (p ^ t)) ^ k
          = ratResidue (p ^ t) (((m + 1 + 1 : ℕ) : ℚ) * G) := by
        rw [hS, ratResidue_add p t hp _ _ hmg hgk, ratResidue_pow p t hp g hg,
          ratResidue_mul p t hp _ g (zero_le_padicValRat_of_nat _) hg, ratResidue_natCast,
          ih_corr a hRm]
      -- the divisibility test succeeds exactly when the next term is `p`-integral
      have htest : (ratResidue (p ^ t) (((m + 1 + 1 : ℕ) : ℚ) * G)).val % p ^ v = 0 ↔
          0 ≤ padicValRat p G := by
        rw [residue_val_mod_eq_zero_iff p t v hp hvt _ (by positivity) hS_nonneg,
          padicValRat.mul (by positivity) hG_pos.ne', padicValRat.of_nat, ← Nat.padicValNat_def]
        omega
      rw [gobelResidueWithSeed_succ, hRm]
      dsimp only
      rw [hN, ht', ← hv]
      split_ifs with h
      · exact ⟨iff_of_true rfl (not_le.mp (mt htest.mpr h)), by simp⟩
      · have hG := htest.mp (not_not.mp h)
        refine ⟨iff_of_false (by simp) hG.not_gt, ?_⟩
        rintro _ ⟨⟩
        -- cancel `p ^ v`, then the unit `u`, from `N = p ^ v * u * G`
        set N := (ratResidue (p ^ t) (((m + 1 + 1 : ℕ) : ℚ) * G)).val with hN_def
        have hpv : p ^ v ∣ m + 1 + 1 := by
          rw [hv, Nat.padicValNat_def]
          exact pow_multiplicity_dvd p _
        have hu := isUnit_den p _ (t - v) hp (pprime_part_not_dvd p (m + 1) hp)
        rw [← hv] at hu
        set u := (m + 1 + 1) / p ^ v
        have hu_nonneg := zero_le_padicValRat_of_nat (p := p) u
        have : NeZero (p ^ t) := ⟨pow_ne_zero _ hp.ne_zero⟩
        have : NeZero (p ^ (t - v)) := ⟨pow_ne_zero _ hp.ne_zero⟩
        have hM : ratResidue (p ^ (t - v)) ((u : ℚ) * G) = (N / p ^ v : ℕ) := by
          apply ratResidue_eq_of_pow_mul p t v _ hp hvt _
            (padicValRat_mul_nonneg p hp _ G hu_nonneg hG)
          rw [← mul_assoc, ← Nat.cast_mul, Nat.mul_div_cancel' hpv,
            Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (not_not.mp h)), hN_def,
            ZMod.natCast_zmod_val]
        rw [ratResidue_mul p _ hp _ G hu_nonneg hG, ratResidue_natCast] at hM
        rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val, ← hM, mul_right_comm,
          ZMod.mul_inv_of_unit _ hu, one_mul]

/-- **Failure of the seeded Göbel residue detects non-integrality.** For a prime `p`,
positive `k`, `l` and `n`, and `padicValNat p n.factorial ≤ r`, the seed-`l` residue at `n`
is `none` if and only if the $(k,l)$-Göbel sequence at `n` has negative $p$-adic valuation.

Source: Gima, Matsusaka, Miyazaki, and Yara, *On Integrality and Asymptotic Behavior of the
(k, l)-Göbel Sequences*, Journal of Integer Sequences 27 (2024), Article 24.8.1, Appendix A,
stated there for $r = \nu_p(n!)$; the seed-two case is Lemma 10 of Matsuhira, Matsusaka, and
Tsuchida (Kobayashi and Seki, Lemma 2). -/
public theorem gobelResidueWithSeed_eq_none_iff (k l p r : ℕ) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hp : p.Prime) (n : ℕ) (hn : 1 ≤ n) (hnr : padicValNat p n.factorial ≤ r) :
    gobelResidueWithSeed k l p r n = none ↔ padicValRat p (gobelSequence k l n) < 0 :=
  (gobelResidue_eq_none_iff_aux k l p r hk hl hp n hn hnr).1

/-- **Failure of the residue sequence detects non-integrality.** Let $k \ge 2$ and $r \ge 1$ be
integers, let $p$ be a prime, write $\nu_p$ for the $p$-adic valuation, and let $n \ge 1$ be an
integer with $\nu_p(n!) \le r$. Then the residue sequence $g_{k,p,r}$ takes the failure value $F$
at $n$, that is $g_{k,p,r}(n) = F$, if and only if the value $g_{k,2}(n)$ of the $(k, 2)$-Göbel
sequence has negative $p$-adic valuation, that is $g_{k,2}(n) \notin \mathbb{Z}_{(p)}$.

This is Lemma 10 of Matsuhira, Matsusaka, and Tsuchida.

Source: Yuh Kobayashi and Shin-ichiro Seki, *On the Length over Which k-Göbel Sequences Remain
Integers*, INTEGERS 26 (2026), Article A23, Lemma 2 (`integers-2026-A23-lem-2`). -/
public theorem gobelResidue_eq_none_iff (k p r n : ℕ) (hk : 2 ≤ k) (hr : 1 ≤ r)
    (hp : p.Prime) (hn : 1 ≤ n) (hnr : padicValNat p n.factorial ≤ r) :
    gobelResidue k p r n = none ↔ padicValRat p (gobelSequence k 2 n) < 0
    := by
  rcases r with _ | r
  · omega
  rw [gobelResidue_eq_seed_two]
  exact gobelResidueWithSeed_eq_none_iff k 2 p (r + 1) (by omega) (by decide) hp n hn hnr

private theorem gobelResidueWithSeed_zero_precision (k l p n : ℕ) (hn : 1 ≤ n) :
    gobelResidueWithSeed k l p 0 n = some 0 := by
  induction n, hn using Nat.le_induction with
  | base => simp [gobelResidueWithSeed_one, Nat.mod_one]
  | succ n hn ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    let q := p ^ (0 - padicValNat p (m + 1).factorial)
    have hq : q = 1 := by simp [q]
    let : NeZero q := ⟨by omega⟩
    have hv := ZMod.val_lt ((0 : ZMod q) ^ k)
    have hz : ((0 : ZMod q) ^ k).val = 0 := by omega
    have hmod : ((0 : ZMod q) ^ k).val % p ^ padicValNat p (m + 2) = 0 := by
      rw [hz, Nat.zero_mod]
    simpa [gobelResidueWithSeed_succ, ih, Nat.mod_one] using hmod

private theorem gobelSequence_padic_nonneg_of_lt_prime {p k l n : ℕ} (hp : p.Prime)
    (hk : 1 ≤ k) (hl : 1 ≤ l) (hn : 1 ≤ n) (hnp : n < p) :
    0 ≤ padicValRat p (gobelSequence k l n) := by
  have hprec : padicValNat p n.factorial ≤ 0 := by
    rw [Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd (hp.dvd_factorial.not.mpr hnp.not_ge)]
  have hiff := (gobelResidue_eq_none_iff_aux k l p 0 hk hl hp n hn hprec).1
  exact le_of_not_gt fun h => Option.some_ne_none 0
    ((gobelResidueWithSeed_zero_precision k l p n hn).symm.trans (hiff.mpr h))

private theorem gobelSequence_padic_nonneg_of_le {p k l n m : ℕ} (hp : p.Prime)
    (hk : 1 ≤ k) (hl : 1 ≤ l) (hn : 1 ≤ n) (hnm : n ≤ m)
    (hm : 0 ≤ padicValRat p (gobelSequence k l m)) :
    0 ≤ padicValRat p (gobelSequence k l n) := by
  apply le_of_not_gt
  intro h
  apply hm.not_gt
  clear hm
  induction m, hnm using Nat.le_induction with
  | base => exact h
  | succ m hnm ih => exact gobelSequence_neg_propagates p k l m hp hk hl (hn.trans hnm) ih

private theorem exists_int_of_padic_nonneg (x : ℚ)
    (h : ∀ p, p.Prime → 0 ≤ padicValRat p x) : ∃ z : ℤ, x = z := by
  refine ⟨x.num, (Rat.intCast_num_of_den_eq_one ?_).symm⟩
  by_contra hden
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hden
  exact den_not_dvd_of_nonneg p hp x (h p hp) hpd

private theorem modEq_add_sub_mod {a m t : ℕ} (ha : a ≤ t) :
    t ≡ a + (t - a) % m [MOD m] := by
  have h := (Nat.ModEq.refl a).add (Nat.mod_modEq (t - a) m).symm
  rwa [Nat.add_sub_of_le ha] at h

private theorem gobelSequence_seven_reduce {p r a t k l : ℕ} (hp : p.Prime)
    (hr : padicValNat p (7 : ℕ).factorial ≤ r) (ht : 0 < t) (htot : (p ^ r).totient = t)
    (ha : 1 ≤ a) (hk : a ≤ k) (hl : 1 ≤ l) :
    ∃ k' ∈ Finset.Icc a (max a r + t - 1), ∃ l' ∈ Finset.Icc 1 (p ^ r),
      k ≡ k' [MOD t] ∧ l ≡ l' [MOD p ^ r] ∧
        (padicValRat p (gobelSequence k l 7) < 0 ↔ padicValRat p (gobelSequence k' l' 7) < 0) := by
  let s := max a r
  let l' := 1 + (l - 1) % p ^ r
  have hl' : l' ∈ Finset.Icc 1 (p ^ r) := by
    have hd := Nat.mod_lt (l - 1) (pow_pos hp.pos r)
    refine Finset.mem_Icc.mpr ⟨Nat.le_add_right _ _, ?_⟩
    simpa only [l', Nat.add_comm 1] using Nat.succ_le_of_lt hd
  have hlmod : l ≡ l' [MOD p ^ r] := modEq_add_sub_mod hl
  have hreduce (k' : ℕ) (hmem : k' ∈ Finset.Icc a (s + t - 1)) (hmod : k ≡ k' [MOD t])
      (hper : k = k' ∨ r ≤ k ∧ r ≤ k' ∧ k ≡ k' [MOD (p ^ r).totient]) :
      ∃ k' ∈ Finset.Icc a (s + t - 1), ∃ l' ∈ Finset.Icc 1 (p ^ r),
        k ≡ k' [MOD t] ∧ l ≡ l' [MOD p ^ r] ∧
          (padicValRat p (gobelSequence k l 7) < 0 ↔
            padicValRat p (gobelSequence k' l' 7) < 0) := by
    refine ⟨k', hmem, l', hl', hmod, hlmod, ?_⟩
    have h₁ := (gobelResidue_eq_none_iff_aux k l p r (ha.trans hk) hl hp 7 (by decide) hr).1
    have h₂ := (gobelResidue_eq_none_iff_aux k' l' p r (ha.trans (Finset.mem_Icc.mp hmem).1)
      (Finset.mem_Icc.mp hl').1 hp 7 (by decide) hr).1
    rw [← h₁, ← h₂, gobelResidueWithSeed_eq_of_modEq hp hper hlmod (by decide : 1 ≤ 7)]
  by_cases hs : s ≤ k
  · let k' := s + (k - s) % t
    have hmod : k ≡ k' [MOD t] := modEq_add_sub_mod hs
    have h₁ : a ≤ s := le_max_left _ _
    have h₂ : r ≤ s := le_max_right _ _
    have hmodlt := Nat.mod_lt (k - s) ht
    exact hreduce k' (Finset.mem_Icc.mpr ⟨by dsimp [k']; omega, by dsimp [k']; omega⟩) hmod
      (Or.inr ⟨h₂.trans hs, h₂.trans (Nat.le_add_right _ _), htot ▸ hmod⟩)
  · exact hreduce k (Finset.mem_Icc.mpr ⟨hk, by omega⟩) (Nat.ModEq.refl _) (Or.inl rfl)

private theorem gobelSequence_seven_padic_nonneg_of_table {p r a t k l : ℕ} (hp : p.Prime)
    (hr : padicValNat p (7 : ℕ).factorial ≤ r) (ht : 0 < t) (htot : (p ^ r).totient = t)
    (ha : 1 ≤ a) (hk : a ≤ k) (hl : 1 ≤ l)
    (h : ∀ k ∈ Finset.Icc a (max a r + t - 1), ∀ l ∈ Finset.Icc 1 (p ^ r),
      0 ≤ padicValRat p (gobelSequence k l 7)) : 0 ≤ padicValRat p (gobelSequence k l 7) := by
  obtain ⟨k', hk', l', hl', _, _, hr⟩ := gobelSequence_seven_reduce hp hr ht htot ha hk hl
  exact le_of_not_gt fun hn => (h k' hk' l' hl').not_gt (hr.mp hn)

-- A single transfer lemma is used for each of the three wholly successful tables.
private theorem nonneg_of_residue_table {p r a b d : ℕ} (hp : p.Prime)
    (hr : padicValNat p (7 : ℕ).factorial ≤ r) (ha : 1 ≤ a)
    (h : ∀ k ∈ Finset.Icc a b, ∀ l ∈ Finset.Icc 1 d, gobelResidueWithSeed k l p r 7 ≠ none) :
    ∀ k ∈ Finset.Icc a b, ∀ l ∈ Finset.Icc 1 d, 0 ≤ padicValRat p (gobelSequence k l 7) := by
  intro k hk l hl
  have hiff := (gobelResidue_eq_none_iff_aux k l p r (ha.trans (Finset.mem_Icc.mp hk).1)
    (Finset.mem_Icc.mp hl).1 hp 7 (by decide) hr).1
  exact le_of_not_gt (mt hiff.mpr (h k hk l hl))

/-- The valuations of `7!` at the primes `2`, `3`, `5` and `7` are at most `4`, `2`, `1` and `1`,
the precisions used in the four finite checks. -/
private theorem padicValNat_factorial_seven_le :
    padicValNat 2 (7 : ℕ).factorial ≤ 4 ∧ padicValNat 3 (7 : ℕ).factorial ≤ 2 ∧
      padicValNat 5 (7 : ℕ).factorial ≤ 1 ∧ padicValNat 7 (7 : ℕ).factorial ≤ 1 := by
  decide +kernel

/-- **Finite $p$-adic checks at index seven of the Göbel sequence.** At index seven,
$g_{k,l}(7)$ has nonnegative $2$-adic valuation for $2 ≤ k ≤ 11$ and $1 ≤ l ≤ 16$, nonnegative
$3$-adic valuation for $2 ≤ k ≤ 7$ and $1 ≤ l ≤ 9$, and nonnegative $5$-adic valuation for
$1 ≤ k ≤ 4$ and $1 ≤ l ≤ 5$. For $1 ≤ k ≤ 6$ and $1 ≤ l ≤ 7$, its $7$-adic valuation is
negative exactly at $(k,l) = (2,3)$.

Source: Gima, Matsusaka, Miyazaki, and Yara, *On Integrality and Asymptotic Behavior of the
(k, l)-Göbel Sequences*, Journal of Integer Sequences 27 (2024), Article 24.8.1, Lemma 6,
claims 1–4, checked in the proof of Theorem 2. -/
public theorem gobelSequence_seven_padic_claims :
    (∀ k ∈ Finset.Icc 2 11, ∀ l ∈ Finset.Icc 1 16,
      0 ≤ padicValRat 2 (gobelSequence k l 7)) ∧
    (∀ k ∈ Finset.Icc 2 7, ∀ l ∈ Finset.Icc 1 9,
      0 ≤ padicValRat 3 (gobelSequence k l 7)) ∧
    (∀ k ∈ Finset.Icc 1 4, ∀ l ∈ Finset.Icc 1 5,
      0 ≤ padicValRat 5 (gobelSequence k l 7)) ∧
    (∀ k ∈ Finset.Icc 1 6, ∀ l ∈ Finset.Icc 1 7,
      (padicValRat 7 (gobelSequence k l 7) < 0 ↔ k = 2 ∧ l = 3)) := by
  obtain ⟨hr₂, hr₃, hr₅, hr₇⟩ := padicValNat_factorial_seven_le
  have htable : ∀ k ∈ Finset.Icc 1 6, ∀ l ∈ Finset.Icc 1 7,
      gobelResidueWithSeed k l 7 1 7 = none ↔ k = 2 ∧ l = 3 := by
    simp only [gobelResidueWithSeed_succ, gobelResidueWithSeed_one, Nat.reduceAdd]
    decide +kernel
  refine ⟨nonneg_of_residue_table Nat.prime_two hr₂ (by decide) ?_,
    nonneg_of_residue_table Nat.prime_three hr₃ (by decide) ?_,
    nonneg_of_residue_table Nat.prime_five hr₅ (by decide) ?_, fun k hk l hl => ?_⟩
  rotate_left 3
  · have hiff := gobelResidueWithSeed_eq_none_iff k l 7 1 (Finset.mem_Icc.mp hk).1
      (Finset.mem_Icc.mp hl).1 Nat.prime_seven 7 (by decide) hr₇
    exact hiff.symm.trans (htable k hk l hl)
  all_goals
    simp only [gobelResidueWithSeed_succ, gobelResidueWithSeed_one, Nat.reduceAdd]
    decide +kernel

/-- **Integrality of Göbel sequences up to index 7 via finite $p$-adic checks.** Let $g_{k,l}$ be
the $(k, l)$-Göbel sequence. For a prime $p$, call a rational number $x$ $p$-integral if
$x \in \mathbb{Z}_{(p)}$, that is, if $x = 0$ or its $p$-adic valuation $\nu_p(x)$ is
nonnegative. The following two statements are equivalent.

(i) For all natural numbers $k, l \ge 2$, the value $g_{k,l}(n)$ is an integer for every
$1 \le n \le 6$, and $g_{k,l}(7)$ is not an integer if and only if $k \equiv 2 \pmod 6$ and
$l \equiv 3 \pmod 7$.

(ii) $g_{k,l}(7)$ is $2$-integral for all $2 \le k \le 11$ and $1 \le l \le 16$; it is
$3$-integral for all $2 \le k \le 7$ and $1 \le l \le 9$; it is $5$-integral for all
$1 \le k \le 4$ and $1 \le l \le 5$; and for all $1 \le k \le 6$ and $1 \le l \le 7$, it is not
$7$-integral if and only if $(k, l) = (2, 3)$.

Statement (i) is Theorem 2 of the source.

Source: Gima, Matsusaka, Miyazaki, and Yara, *On Integrality and Asymptotic
Behavior of the (k, l)-Göbel Sequences*, Journal of Integer Sequences 27 (2024),
Article 24.8.1, Lemma 6 (`jis-2024-24.8.1-lem-6`). -/
public theorem gobelSequence_seven_iff_padic_claims :
    ((∀ k l : ℕ, 2 ≤ k → 2 ≤ l → ∀ n : ℕ, 1 ≤ n → n ≤ 6 →
        ∃ z : ℤ, gobelSequence k l n = z) ∧
      ∀ k l : ℕ, 2 ≤ k → 2 ≤ l →
        ((¬ ∃ z : ℤ, gobelSequence k l 7 = z) ↔ k % 6 = 2 ∧ l % 7 = 3)) ↔
    ((∀ k ∈ Finset.Icc 2 11, ∀ l ∈ Finset.Icc 1 16,
        0 ≤ padicValRat 2 (gobelSequence k l 7)) ∧
      (∀ k ∈ Finset.Icc 2 7, ∀ l ∈ Finset.Icc 1 9,
        0 ≤ padicValRat 3 (gobelSequence k l 7)) ∧
      (∀ k ∈ Finset.Icc 1 4, ∀ l ∈ Finset.Icc 1 5,
        0 ≤ padicValRat 5 (gobelSequence k l 7)) ∧
      (∀ k ∈ Finset.Icc 1 6, ∀ l ∈ Finset.Icc 1 7,
        (padicValRat 7 (gobelSequence k l 7) < 0 ↔ k = 2 ∧ l = 3))) := by
  obtain ⟨hr₂, hr₃, hr₅, hr₇⟩ := padicValNat_factorial_seven_le
  constructor
  · exact fun _ => gobelSequence_seven_padic_claims
  · rintro ⟨h₂, h₃, h₅, h₇⟩
    have hsmall : ∀ p ∈ Finset.Icc 2 7, p.Prime → p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
      decide +kernel
    have hgood (k l : ℕ) (hk : 2 ≤ k) (hl : 2 ≤ l) (p : ℕ) (hp : p.Prime) (hne : p ≠ 7) :
        0 ≤ padicValRat p (gobelSequence k l 7) := by
      by_cases hp' : 7 < p
      · exact gobelSequence_padic_nonneg_of_lt_prime hp (by omega) (by omega) (by decide) hp'
      rcases hsmall p (Finset.mem_Icc.mpr ⟨hp.two_le, by omega⟩) hp with rfl | rfl | rfl | rfl
      · exact gobelSequence_seven_padic_nonneg_of_table (t := 8) Nat.prime_two hr₂ (by decide)
          (by decide +kernel) (by decide) hk (by omega) h₂
      · exact gobelSequence_seven_padic_nonneg_of_table (t := 6) Nat.prime_three hr₃ (by decide)
          (by decide +kernel) (by decide) hk (by omega) h₃
      · exact gobelSequence_seven_padic_nonneg_of_table (a := 1) (t := 4) Nat.prime_five hr₅
          (by decide) (by decide +kernel) (by decide) (by omega) (by omega) h₅
      · exact (hne rfl).elim
    constructor
    · intro k l hk hl n hn hn6
      apply exists_int_of_padic_nonneg
      intro p hp
      by_cases h : p = 7
      · subst p
        exact gobelSequence_padic_nonneg_of_lt_prime hp (by omega) (by omega) hn (by omega)
      · exact gobelSequence_padic_nonneg_of_le hp (by omega) (by omega) hn (by omega)
          (hgood k l hk hl p hp h)
    · intro k l hk hl
      obtain ⟨k', hkm, l', hlm, hkc, hlc, hloc⟩ :=
        gobelSequence_seven_reduce (a := 1) (t := 6) Nat.prime_seven hr₇
          (by decide) (by decide +kernel) (by decide) (by omega : 1 ≤ k) (by omega : 1 ≤ l)
      have hk' := Finset.mem_Icc.mp hkm
      have hl' := Finset.mem_Icc.mp hlm
      have hmodk : k % 6 = k' % 6 := hkc
      have hmodl : l % 7 = l' % 7 := hlc
      have hbad : padicValRat 7 (gobelSequence k l 7) < 0 ↔ k % 6 = 2 ∧ l % 7 = 3 := by
        rw [hloc, h₇ k' hkm l' hlm]
        change 1 ≤ k' ∧ k' ≤ 6 at hk'
        change 1 ≤ l' ∧ l' ≤ 7 at hl'
        omega
      constructor
      · intro hnz
        apply hbad.mp
        by_contra! h
        apply hnz
        apply exists_int_of_padic_nonneg
        intro p hp
        by_cases hp' : p = 7
        · simpa only [hp'] using h
        · exact hgood k l hk hl p hp hp'
      · intro h ⟨z, hz⟩
        have hneg := hbad.mpr h
        rw [hz] at hneg
        have hnonneg : 0 ≤ padicValRat 7 (z : ℚ) := by
          rw [padicValRat.of_int]
          exact Int.natCast_nonneg _
        exact hnonneg.not_gt hneg

end

end MetaMathlibExt
