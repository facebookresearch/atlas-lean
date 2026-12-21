/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityStrongOddRank
import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityLucasRankOfAppearanceProperties
import Mathlib.Data.Nat.Periodic
import MathlibExt.NumberTheory.Recurrences.LucasAdditionCompanion
import MathlibExt.NumberTheory.Recurrences.LucasSequenceAddition

/-! # Ranks and equal terms of Lucas sequences modulo powers of two

Doubling the index gains one power of two in the congruences for $V_n$ and $Q^n$.
Starting modulo two gives the rank formula; starting modulo four controls shifts of $U$.
-/

namespace MetaMathlibExt.LucasUniform

private theorem companion_two_pow (L : LucasSequenceParams) {s : ℕ} (hs : 1 ≤ s)
    (hP : L.p ≡ 2 [ZMOD 2 ^ s]) (hQ : L.q ≡ 1 [ZMOD 2 ^ s]) (j : ℕ) :
    lucasV L (2 ^ j) ≡ 2 [ZMOD 2 ^ (s + j)] ∧ L.q ^ (2 ^ j) ≡ 1 [ZMOD 2 ^ (s + j)] := by
  induction j with
  | zero => simpa only [pow_zero, pow_one, lucasV_one, add_zero] using And.intro hP hQ
  | succ j ih =>
    have lift {a b : ℤ} (h : a ≡ b [ZMOD 2 ^ (s + j)]) :
        a ^ 2 ≡ b ^ 2 [ZMOD 2 * 2 ^ (s + j)] := by
      rw [Int.modEq_iff_dvd, sq_sub_sq]
      have h₂ : 2 ∣ b - a := (h.of_dvd (dvd_pow_self 2 (by omega))).dvd
      exact mul_dvd_mul (by omega) h.dvd
    rw [pow_succ' (2 : ℕ), lucasV_two_mul, Nat.mul_comm 2 (2 ^ j), pow_mul,
      Nat.add_succ, pow_succ' (2 : ℤ) (s + j)]
    exact ⟨(lift ih.1).sub ih.2.mul_left', lift ih.2⟩

private theorem val_two_of_mod_four {z : ℤ} (h : z ≡ 2 [ZMOD 4]) :
    z ≠ 0 ∧ padicValInt 2 z = 1 := by
  rw [Int.ModEq] at h
  refine ⟨by omega, ?_⟩
  rw [padicValInt.of_ne_one_ne_zero]
  apply multiplicity_eq_of_dvd_of_not_dvd <;> norm_num <;> omega

/-- For the Lucas sequence $U(P,Q)$ with even integer $P$, odd integer $Q$ and
$v_2(P)=c \ge 1$ (taking $v_2(0)=0$), the least positive index $n$ with $2^i \mid U_n(P,Q)$
is $2^{\max(i+1-c,1)}$ for every $i \ge 1$.

Source: derived here. -/
public theorem rank_two (L : LucasSequenceParams) (hq : ¬ (2 : ℤ) ∣ L.q) (hP : (2 : ℤ) ∣ L.p)
    (c : ℕ) (hc : 1 ≤ c) (hv : padicValInt 2 L.p = c) (i : ℕ) (hi : 1 ≤ i) :
    lucasRankOfAppearance L (2 ^ i) = 2 ^ max (i + 1 - c) 1 := by
  have hval (j : ℕ) : lucasU L (2 ^ (j + 1)) ≠ 0 ∧
      padicValInt 2 (lucasU L (2 ^ (j + 1))) = c + j := by
    induction j with
    | zero =>
      have hp : L.p ≠ 0 := by intro h; rw [h, padicValInt.zero] at hv; omega
      simpa [lucasU] using And.intro hp hv
    | succ j ih =>
      have hV := (companion_two_pow L (s := 1) le_rfl (by rw [pow_one, Int.ModEq]; omega)
        (by rw [pow_one, Int.ModEq]; omega) (j + 1)).1
      obtain ⟨hne, he⟩ := val_two_of_mod_four
        (hV.of_dvd (pow_dvd_pow 2 (show 2 ≤ 1 + (j + 1) by omega)))
      rw [pow_succ' (2 : ℕ) (j + 1), lucasU_two_mul_eq_lucasU_mul_lucasV,
        padicValInt.mul ih.1 hne, ih.2, he, Nat.add_assoc]
      exact ⟨mul_ne_zero ih.1 hne, rfl⟩
  have hcop : Int.gcd ((2 ^ i : ℕ) : ℤ) L.q = 1 := by
    rw [Nat.cast_pow, Int.isCoprime_iff_gcd_eq_one.symm]
    exact ((Nat.prime_iff_prime_int.mp Nat.prime_two).coprime_iff_not_dvd.mpr hq).pow_left
  have hd (j : ℕ) : lucasRankOfAppearance L (2 ^ i) ∣ 2 ^ j ↔ i - c + 1 ≤ j := by
    rw [← (lucasRankOfAppearance_properties L).1 _ _ (by positivity) (by positivity) hcop,
      Nat.cast_pow, padicValInt_dvd_iff]
    cases j with
    | zero => simp [lucasU_one, Nat.not_le.mpr hi]
    | succ j => rw [or_iff_right (hval j).1, (hval j).2]; omega
  rw [show max (i + 1 - c) 1 = i - c + 1 by omega]
  apply Nat.eq_prime_pow_of_dvd_least_prime_pow Nat.prime_two
  · rw [hd]; omega
  · exact (hd _).mpr le_rfl

/-- For the Lucas sequence $U(P,Q)$ with odd integer $Q$ and integer $P \equiv 2 \pmod 4$,
the least positive index $n$ with $2^i \mid U_n(P,Q)$ is $2^i$ for every $i \ge 1$.

Source: derived here. -/
public theorem rank_two_good (L : LucasSequenceParams) (hq : ¬ (2 : ℤ) ∣ L.q)
    (hP : L.p ≡ 2 [ZMOD 4]) (i : ℕ) (hi : 1 ≤ i) :
    lucasRankOfAppearance L (2 ^ i) = 2 ^ i := by
  rw [rank_two L hq (by rw [Int.ModEq] at hP; omega) 1 le_rfl (val_two_of_mod_four hP).2 i hi,
    Nat.add_sub_cancel, max_eq_left hi]

private theorem shift_two_pow (L : LucasSequenceParams) (hP : L.p ≡ 2 [ZMOD 4])
    (hQ : L.q ≡ 1 [ZMOD 4]) (j m : ℕ) :
    lucasU L (m + 2 ^ j) ≡ lucasU L m + 2 ^ j [ZMOD 2 ^ (j + 1)] := by
  induction j with
  | zero =>
    simp only [pow_zero, zero_add, pow_one]
    induction m with
    | zero => simp [lucasU_zero, lucasU_one]
    | succ m ih =>
      change lucasU L (m + 2) ≡ lucasU L (m + 1) + 1 [ZMOD 2]
      rw [lucasU_add_two]
      apply (((hP.mul_right _).sub (hQ.mul_right _)).of_dvd (by decide : (2 : ℤ) ∣ 4)).trans
      rw [Int.ModEq] at ih ⊢
      omega
  | succ j ih =>
    obtain ⟨hv, hq⟩ := companion_two_pow L (s := 2) (by decide) hP hQ j
    rw [Nat.add_comm 2 j] at hv hq
    rw [pow_succ (2 : ℕ) j, Nat.mul_two, ← Nat.add_assoc,
      lucasU_add_eq_mul_lucasV_sub L (Nat.le_add_left ..), Nat.add_sub_cancel]
    apply ((hv.mul_left _).sub (hq.mul_right _)).trans
    rw [one_mul, pow_succ (2 : ℤ) (j + 1)]
    convert (ih.mul_right' (c := 2)).sub_right (lucasU L m) using 1
    ring

/-- For the Lucas sequence $U(P,Q)$ with integer parameters $P \equiv 2$ and $Q \equiv 1$
modulo $4$, let $m \le n$ be natural indices and $i \ge 1$. If $U_m(P,Q)$ and $U_n(P,Q)$ agree
modulo $2^i$, then $2^i \mid n-m$.

Source: derived here. -/
public theorem injective_two (L : LucasSequenceParams) (hP : L.p ≡ 2 [ZMOD 4])
    (hQ : -L.q ≡ -1 [ZMOD 4]) (i : ℕ) (hi : 1 ≤ i) {m n : ℕ} (hmn : m ≤ n)
    (h : (lucasU L m : ZMod (2 ^ i)) = (lucasU L n : ZMod (2 ^ i))) : 2 ^ i ∣ n - m := by
  rw [← Nat.modEq_iff_dvd' hmn]
  rw [ZMod.intCast_eq_intCast_iff, Nat.cast_pow, Nat.cast_ofNat] at h
  -- The error n - U_n has period 2^j modulo 2^(j+1).
  have lift (j : ℕ) (hm : m ≡ n [MOD 2 ^ j])
      (hu : lucasU L m ≡ lucasU L n [ZMOD 2 ^ (j + 1)]) : m ≡ n [MOD 2 ^ (j + 1)] := by
    let f (t : ℕ) := ((t : ℤ) - lucasU L t) % 2 ^ (j + 1)
    have hp : Function.Periodic f (2 ^ j) := by
      intro t
      change ((t + 2 ^ j : ℕ) : ℤ) - lucasU L (t + 2 ^ j) ≡ t - lucasU L t [ZMOD 2 ^ (j + 1)]
      push_cast
      simpa only [add_sub_add_right_eq_sub] using
        (shift_two_pow L hP (Int.neg_modEq_neg.mp hQ) j t).sub_left (t + (2 : ℤ) ^ j)
    have he : (m : ℤ) - lucasU L m ≡ n - lucasU L n [ZMOD 2 ^ (j + 1)] := by
      change f m = f n
      rw [← hp.map_mod_nat m, ← hp.map_mod_nat n, hm]
    have := he.add hu
    rw [sub_add_cancel, sub_add_cancel] at this
    exact_mod_cast this
  induction i, hi using Nat.le_induction with
  | base => exact lift 0 Nat.modEq_one h
  | succ i _ ih => exact lift i (ih (h.of_dvd (pow_dvd_pow _ (Nat.le_succ i)))) h

end MetaMathlibExt.LucasUniform
