/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.GcdLucasTheoremGcdRadicalExpansionCoeffsEqOneOfCoprime
import MathlibExt.NumberTheory.PrimeDvdPowAddOfDvdRadicalCoeffsGcd
import MathlibExt.NumberTheory.RadicalCoefficientCommonPrime

/-!
# Gcds of prime radical-expansion coefficients

Compute the coefficient gcd of `(u + v^{1/p})^n` for an odd prime `p` in the three
cases distinguished by divisibility of `u ^ p + v` by `p` and `p ^ 2`.

Source: John Ferdinands and Timothy Ferdinands, *Greatest Common Divisors and Lucas's
Theorem*, Journal of Integer Sequences 28 (2025), Article 25.2.2, Theorem 18
(`jis-2025-25.2.2-thm-18`).
-/

namespace MetaMathlibExt

open Polynomial

private theorem root_irreducible {p v : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hirr : Irrational ((v : ℝ) ^ (1 / (p : ℝ)))) :
    Irreducible (X ^ p - C (v : ℚ)) := by
  apply irreducible_X_pow_sub_C_of_prime hp
  intro q hq
  have hroot : ((v : ℝ) ^ (1 / (p : ℝ))) ^ p = v := by
    simpa only [one_div] using Real.rpow_inv_natCast_pow (Nat.cast_nonneg v) hp.ne_zero
  have heq : (q : ℝ) = (v : ℝ) ^ (1 / (p : ℝ)) := by
    apply (hp.odd_of_ne_two hp2).pow_inj.mp
    exact (show (q : ℝ) ^ p = (v : ℝ) by exact_mod_cast hq).trans hroot.symm
  exact hirr ⟨q, heq⟩

private theorem power_factor {p u v : ℕ} (hp : p.Prime) (h : p ∣ u ^ p + v) :
    ∃ B : ℤ[X], (X + C (u : ℤ)) ^ p =
      (X ^ p - C (v : ℤ)) + C (p : ℤ) * B := by
  let : Fact p.Prime := ⟨hp⟩
  have hnorm : (u : ZMod p) ^ p + v = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff (u ^ p + v) p).mpr h
  have hzero : Polynomial.map (Int.castRingHom (ZMod p))
      ((X + C (u : ℤ)) ^ p - (X ^ p - C (v : ℤ))) = 0 := by
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_add, map_X, map_C,
      Int.coe_castRingHom, Int.cast_natCast]
    rw [add_pow_char]
    calc
      _ = C ((u : ZMod p) ^ p + (v : ZMod p)) := by
        simp only [map_add, map_pow]
        ring
      _ = 0 := by rw [hnorm, map_zero]
  have hdvd : C (p : ℤ) ∣ (X + C (u : ℤ)) ^ p - (X ^ p - C (v : ℤ)) := by
    apply (Polynomial.C_dvd_iff_dvd_coeff _ _).mpr
    intro j
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simpa only [coeff_map, coeff_zero, Int.coe_castRingHom] using
      congrArg (fun Q : (ZMod p)[X] ↦ Q.coeff j) hzero
  obtain ⟨B, hB⟩ := hdvd
  exact ⟨B, (sub_eq_iff_eq_add.mp hB).trans (add_comm _ _)⟩

private theorem coordinates_eq {p u v k : ℕ} (hp : p.Prime)
    (hirr : Irreducible (X ^ p - C (v : ℚ))) (a : ℕ → Fin p → ℤ)
    (ha : ∀ n, 1 ≤ n → ((u : ℝ) + (v : ℝ) ^ (1 / (p : ℝ))) ^ n =
      ∑ i : Fin p, (a n i : ℝ) * ((v : ℝ) ^ (1 / (p : ℝ))) ^ (i : ℕ))
    (hk : 1 ≤ k) (d : ℤ) (Q : ℤ[X]) (hdeg : Q.natDegree < p)
    (hexp : ((u : ℝ) + (v : ℝ) ^ (1 / (p : ℝ))) ^ k =
      (d : ℝ) * aeval ((v : ℝ) ^ (1 / (p : ℝ))) Q) :
    ∀ i : Fin p, a k i = d * Q.coeff i := by
  let θ := (v : ℝ) ^ (1 / (p : ℝ))
  have hθ : θ ^ p = v := by
    simpa only [θ, one_div] using Real.rpow_inv_natCast_pow (Nat.cast_nonneg v) hp.ne_zero
  have hmin : X ^ p - C (v : ℚ) = minpoly ℚ θ :=
    minpoly.eq_of_irreducible_of_monic hirr (by simp [hθ]) (monic_X_pow_sub_C _ hp.ne_zero)
  have hli : LinearIndependent ℚ fun i : Fin p ↦ θ ^ (i : ℕ) := by
    have h := linearIndependent_pow (K := ℚ) θ
    rwa [← hmin, natDegree_X_pow_sub_C] at h
  have hQ : ((u : ℝ) + θ) ^ k = ∑ i : Fin p, ((d * Q.coeff i : ℤ) : ℝ) * θ ^ (i : ℕ) := by
    rw [hexp, aeval_eq_sum_range' hdeg, ← Fin.sum_univ_eq_sum_range]
    simp [θ, zsmul_eq_mul, Finset.mul_sum, mul_assoc]
  intro i
  have hz := Fintype.linearIndependent_iff.1 hli
    (fun j ↦ (a k j : ℚ) - ((d * Q.coeff j : ℤ) : ℚ)) (by
      simp only [Rat.smul_def, Rat.cast_sub, Rat.cast_intCast, sub_mul, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr ((ha k hk).symm.trans hQ)) i
  exact_mod_cast sub_eq_zero.mp hz

private theorem scaled_gcd {p u v k n : ℕ} (hp : p.Prime)
    (huv : u.Coprime v) (hirr : Irreducible (X ^ p - C (v : ℚ)))
    (a : ℕ → Fin p → ℤ)
    (ha : ∀ n, 1 ≤ n → ((u : ℝ) + (v : ℝ) ^ (1 / (p : ℝ))) ^ n =
      ∑ i : Fin p, (a n i : ℝ) * ((v : ℝ) ^ (1 / (p : ℝ))) ^ (i : ℕ))
    (hk : 1 ≤ k) (b : Fin p → ℤ) (hb : ∀ i, a k i = (p : ℤ) ^ n * b i)
    (hbp : ¬(p : ℤ) ∣ Finset.univ.gcd b) : Finset.univ.gcd (a k) = (p : ℤ) ^ n := by
  have hone : (Finset.univ.gcd b).natAbs = 1 := by
    apply Nat.eq_one_iff_not_exists_prime_dvd.mpr
    intro q hq hqd
    have hd : (q : ℤ) ∣ Finset.univ.gcd b := Int.natCast_dvd.mpr hqd
    have hda : (q : ℤ) ∣ Finset.univ.gcd (a k) := by
      apply Finset.dvd_gcd_iff.mpr
      intro i hi
      rw [hb]
      exact dvd_mul_of_dvd_right (Finset.dvd_gcd_iff.mp hd i hi) _
    have hnorm := MetaMathlibExt.prime_dvd_pow_add_of_dvd_radical_coeffs_gcd
      hirr a ha k hk q hq hda
    have hqp := MetaMathlibExt.prime_dvd_gcd_pow_add_radical_coeffs hp.two_le huv
      hirr a ha k hk q hq (dvd_gcd hnorm hda)
    have hqp' : q = p := (Nat.dvd_prime hp).mp hqp |>.resolve_left hq.ne_one
    exact hbp (hqp' ▸ hd)
  have hbone : Finset.univ.gcd b = 1 := by
    have hnonneg : 0 ≤ Finset.univ.gcd b :=
      (Int.nonneg_iff_normalize_eq_self _).mp Finset.normalize_gcd
    calc
      _ = ((Finset.univ.gcd b).natAbs : ℤ) := (Int.natAbs_of_nonneg hnonneg).symm
      _ = 1 := by exact_mod_cast hone
  have hfun : a k = fun i ↦ (p : ℤ) ^ n * b i := funext hb
  rw [hfun, Finset.gcd_mul_left, hbone, mul_one]
  exact Int.normalize_of_nonneg (pow_nonneg (Nat.cast_nonneg p) n)

private theorem remainder_degree {p v : ℕ} (hp : p.Prime) (P : ℤ[X]) :
    (P %ₘ (X ^ p - C (v : ℤ))).natDegree < p := by
  have hne : X ^ p - C (v : ℤ) ≠ 1 := fun h ↦ hp.ne_zero <| by
    simpa only [natDegree_X_pow_sub_C, natDegree_one] using congrArg natDegree h
  simpa only [natDegree_X_pow_sub_C] using
    natDegree_modByMonic_lt P (monic_X_pow_sub_C _ hp.ne_zero) hne

private theorem gcd_once_ramified {p u v m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (huv : u.Coprime v) (hirr : Irrational ((v : ℝ) ^ (1 / (p : ℝ))))
    (a : ℕ → Fin p → ℤ)
    (ha : ∀ n, 1 ≤ n → ((u : ℝ) + (v : ℝ) ^ (1 / (p : ℝ))) ^ n =
      ∑ i : Fin p, (a n i : ℝ) * ((v : ℝ) ^ (1 / (p : ℝ))) ^ (i : ℕ))
    (hm : u ^ p + v = m * p) (hpm : ¬p ∣ m) (n i : ℕ) (hi : i ≤ p - 1)
    (hk : 1 ≤ n * p + i) : Finset.univ.gcd (a (n * p + i)) = (p : ℤ) ^ n := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨B, hB⟩ := power_factor hp (hm ▸ dvd_mul_left p m)
  let F : ℤ[X] := X ^ p - C (v : ℤ)
  let Q : ℤ[X] := (B ^ n * (X + C (u : ℤ)) ^ i) %ₘ F
  have hdeg : Q.natDegree < p := remainder_degree hp _
  let θ := (v : ℝ) ^ (1 / (p : ℝ))
  have hθ : θ ^ p = v := by
    simpa only [θ, one_div] using Real.rpow_inv_natCast_pow (Nat.cast_nonneg v) hp.ne_zero
  have hroot : aeval θ F = 0 := by simp [F, hθ]
  have hBθ : ((u : ℝ) + θ) ^ p = (p : ℝ) * aeval θ B := by
    simpa [hθ, add_comm (u : ℝ)] using congrArg (aeval θ) hB
  have hexp : ((u : ℝ) + θ) ^ (n * p + i) = (p : ℝ) ^ n * aeval θ Q := by
    have heval : aeval θ Q = aeval θ B ^ n * ((u : ℝ) + θ) ^ i := by
      simp [Q, aeval_modByMonic_eq_self_of_root hroot, add_comm (u : ℝ)]
    rw [heval, pow_add, mul_comm n p, pow_mul, hBθ, mul_pow]
    ring
  have hb : ∀ j : Fin p, a (n * p + i) j = (p : ℤ) ^ n * Q.coeff j :=
    coordinates_eq hp (root_irreducible hp hp2 hirr) a ha hk _ Q hdeg (by
      simpa only [Int.cast_pow, Int.cast_natCast] using hexp)
  apply scaled_gcd hp huv (root_irreducible hp hp2 hirr) a ha hk
    (fun j ↦ Q.coeff j) hb
  intro hqd
  have hQ0 : Polynomial.map (Int.castRingHom (ZMod p)) Q = 0 := by
    ext j
    simp only [coeff_map, coeff_zero, Int.coe_castRingHom]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    by_cases hj : j < p
    · exact Finset.dvd_gcd_iff.mp hqd ⟨j, hj⟩ (Finset.mem_univ _)
    · rw [coeff_eq_zero_of_natDegree_lt (hdeg.trans_le (Nat.le_of_not_gt hj))]
      exact dvd_zero _
  have hF : Polynomial.map (Int.castRingHom (ZMod p)) F = (X + C (u : ZMod p)) ^ p := by
    simpa [F] using (congrArg (Polynomial.map (Int.castRingHom (ZMod p))) hB).symm
  have hdiv : (X + C (u : ZMod p)) ^ p ∣
      Polynomial.map (Int.castRingHom (ZMod p)) B ^ n * (X + C (u : ZMod p)) ^ i := by
    change Polynomial.map (Int.castRingHom (ZMod p))
      ((B ^ n * (X + C (u : ℤ)) ^ i) %ₘ F) = 0 at hQ0
    rw [map_modByMonic _ (monic_X_pow_sub_C _ hp.ne_zero), hF] at hQ0
    apply (modByMonic_eq_zero_iff_dvd ((monic_X_add_C _).pow p)).mp
    simpa only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, map_X, map_C,
      Int.coe_castRingHom, Int.cast_natCast] using hQ0
  have hBm : B.eval (-(u : ℤ)) = m := by
    apply mul_left_cancel₀ (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0)
    have he := congrArg (fun P : ℤ[X] ↦ P.eval (-(u : ℤ))) hB
    simp only [eval_pow, eval_add, eval_sub, eval_mul, eval_X, eval_C, neg_add_cancel,
      zero_pow hp.ne_zero, (hp.odd_of_ne_two hp2).neg_pow] at he
    have hmz : (u : ℤ) ^ p + v = m * p := by exact_mod_cast hm
    linear_combination -he + hmz
  have hcop : IsCoprime (X + C (u : ZMod p)) (Polynomial.map (Int.castRingHom (ZMod p)) B) := by
    obtain h | h := (irreducible_X_sub_C (-(u : ZMod p))).isCoprime_or_dvd
      (Polynomial.map (Int.castRingHom (ZMod p)) B)
    · simpa only [map_neg, sub_neg_eq_add] using h
    · have he := dvd_iff_isRoot.mp h
      have he' : (m : ZMod p) = 0 := by
        have heval := eval₂_at_apply (p := B) (Int.castRingHom (ZMod p)) (-(u : ℤ))
        simp only [Int.coe_castRingHom, Int.cast_neg, Int.cast_natCast] at heval
        rw [hBm] at heval
        simp only [Int.cast_natCast] at heval
        rw [IsRoot.def, eval_map] at he
        exact heval.symm.trans he
      exact (hpm ((ZMod.natCast_eq_zero_iff m p).mp he')).elim
  have hpow : (X + C (u : ZMod p)) ^ p ∣ (X + C (u : ZMod p)) ^ i :=
    (hcop.pow_left.pow_right).dvd_of_dvd_mul_left hdiv
  have hprime : Prime (X + C (u : ZMod p)) := by
    simpa only [map_neg, sub_neg_eq_add] using (irreducible_X_sub_C (-(u : ZMod p))).prime
  have hpi := (pow_dvd_pow_iff hprime.ne_zero hprime.not_isUnit).mp hpow
  omega

private noncomputable def ramifiedPoly (p u : ℕ) (m : ℤ) (H : ℤ[X]) : ℕ → ℕ → ℤ[X]
  | 0, i => (X + C (u : ℤ)) ^ i
  | n + 1, i =>
    if i = 1 then H * ramifiedPoly p u m H n 1 +
      if n = 0 then C ((p : ℤ) * m) else C m * ramifiedPoly p u m H (n - 1) (p - 1)
    else H * ramifiedPoly p u m H n i + C ((p : ℤ) * m) * ramifiedPoly p u m H n (i - 1)
termination_by n _ => n

private theorem ramifiedPoly_mod {p u : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (m : ℤ) (H : ℤ[X]) (n i : ℕ) (hi1 : 1 ≤ i) (hi : i ≤ p - 1) :
    (X + C (u : ZMod p)) ^ (i + 1) ∣
      Polynomial.map (Int.castRingHom (ZMod p)) (ramifiedPoly p u m H n i) -
        Polynomial.map (Int.castRingHom (ZMod p)) H ^ n * (X + C (u : ZMod p)) ^ i := by
  let : Fact p.Prime := ⟨hp⟩
  let T : (ZMod p)[X] := X + C (u : ZMod p)
  let H' := Polynomial.map (Int.castRingHom (ZMod p)) H
  induction n using Nat.strong_induction_on generalizing i with
  | ind n ih =>
    cases n with
    | zero => simp [ramifiedPoly]
    | succ n =>
      by_cases hi' : i = 1
      · subst i
        cases n with
        | zero => simp [ramifiedPoly]
        | succ n =>
          have hprev := ih (n + 1) (by omega) 1 (by omega) (by omega)
          have htop := ih n (by omega) (p - 1) (by omega) (by omega)
          have htopp : T ^ 2 ∣
              Polynomial.map (Int.castRingHom (ZMod p)) (ramifiedPoly p u m H n (p - 1)) := by
            have hdiff : T ^ 2 ∣
                Polynomial.map (Int.castRingHom (ZMod p)) (ramifiedPoly p u m H n (p - 1)) -
                  H' ^ n * T ^ (p - 1) :=
              (pow_dvd_pow T (by omega : 2 ≤ p - 1 + 1)).trans htop
            have hterm : T ^ 2 ∣ H' ^ n * T ^ (p - 1) :=
              dvd_mul_of_dvd_right (pow_dvd_pow T (by omega : 2 ≤ p - 1)) _
            simpa only [sub_add_cancel] using dvd_add hdiff hterm
          have heq : Polynomial.map (Int.castRingHom (ZMod p))
              (ramifiedPoly p u m H (n + 1 + 1) 1) - H' ^ (n + 1 + 1) * T =
              H' * (Polynomial.map (Int.castRingHom (ZMod p))
                (ramifiedPoly p u m H (n + 1) 1) - H' ^ (n + 1) * T) +
                C (m : ZMod p) * Polynomial.map (Int.castRingHom (ZMod p))
                  (ramifiedPoly p u m H n (p - 1)) := by
            rw [ramifiedPoly]
            simp only [ite_true, Nat.succ_ne_zero, ite_false,
              Nat.add_sub_cancel, Polynomial.map_add, Polynomial.map_mul, map_C,
              Int.coe_castRingHom, H', pow_succ]
            ring
          simp only [pow_one] at hprev ⊢
          change T ^ 2 ∣ Polynomial.map (Int.castRingHom (ZMod p))
            (ramifiedPoly p u m H (n + 1 + 1) 1) - H' ^ (n + 1 + 1) * T
          rw [heq]
          exact dvd_add (dvd_mul_of_dvd_right hprev _) (dvd_mul_of_dvd_right htopp _)
      · have hprev := ih n (by omega) i hi1 hi
        have heq : Polynomial.map (Int.castRingHom (ZMod p))
            (ramifiedPoly p u m H (n + 1) i) - H' ^ (n + 1) * T ^ i =
            H' * (Polynomial.map (Int.castRingHom (ZMod p)) (ramifiedPoly p u m H n i) -
              H' ^ n * T ^ i) := by
          simp only [ramifiedPoly, ite_eq_right hi', Polynomial.map_add, Polynomial.map_mul, map_C,
            Int.coe_castRingHom, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
            map_zero, zero_mul, add_zero, H', pow_succ]
          ring
        change T ^ (i + 1) ∣ _
        rw [heq]
        exact dvd_mul_of_dvd_right hprev _

private theorem ramifiedPoly_eval {p u : ℕ} (hp3 : 3 ≤ p) (m : ℤ) (H : ℤ[X])
    (θ : ℝ) (hrel : ((u : ℝ) + θ) ^ p =
      (p : ℝ) * ((u : ℝ) + θ) * aeval θ H + (p : ℝ) ^ 2 * m)
    (n i : ℕ) (hi1 : 1 ≤ i) (hi : i ≤ p - 1) :
    ((u : ℝ) + θ) ^ (n * (p - 1) + i) =
      (p : ℝ) ^ n * aeval θ (ramifiedPoly p u m H n i) := by
  let α := (u : ℝ) + θ
  have hrec (k : ℕ) : α ^ (k + p) =
      (p : ℝ) * aeval θ H * α ^ (k + 1) + (p : ℝ) ^ 2 * m * α ^ k := by
    rw [pow_add, hrel, pow_succ]
    ring
  induction n using Nat.twoStepInduction generalizing i with
  | zero => simp [ramifiedPoly, add_comm (u : ℝ)]
  | one =>
    by_cases hi' : i = 1
    · subst i
      simpa [ramifiedPoly, α, Nat.sub_add_cancel (by omega : 1 ≤ p),
        add_comm (u : ℝ), pow_two, mul_add, add_mul, mul_assoc, mul_left_comm, mul_comm] using hrel
    · have hidx : 1 * (p - 1) + i = (i - 1) + p := by omega
      rw [hidx, ramifiedPoly, ite_eq_right hi']
      have hiadd : i - 1 + 1 = i := by omega
      simpa [ramifiedPoly, α, hiadd, add_comm (u : ℝ), pow_two, mul_add, mul_assoc,
        mul_left_comm, mul_comm] using hrec (i - 1)
  | more n ih0 ih1 =>
    by_cases hi' : i = 1
    · subst i
      have hidx : (n + 2) * (p - 1) + 1 = (n + 1) * (p - 1) + p := by
        simp only [Nat.add_mul, Nat.one_mul]
        omega
      have hidx0 : (n + 1) * (p - 1) = n * (p - 1) + (p - 1) := by
        simp only [Nat.add_mul, Nat.one_mul]
      rw [hidx]
      change α ^ ((n + 1) * (p - 1) + p) = _
      rw [hrec, ih1 1 (by omega) (by omega)]
      rw [hidx0, ih0 (p - 1) (by omega) (by omega)]
      conv_rhs => rw [ramifiedPoly, ite_eq_left rfl, ite_eq_right (by omega : n + 1 ≠ 0)]
      simp [pow_succ, mul_add]
      ring
    · have hidx : (n + 2) * (p - 1) + i = ((n + 1) * (p - 1) + (i - 1)) + p := by
        simp only [Nat.add_mul, Nat.one_mul]
        omega
      have hidx1 : (n + 1) * (p - 1) + (i - 1) + 1 = (n + 1) * (p - 1) + i := by omega
      rw [hidx]
      change α ^ (((n + 1) * (p - 1) + (i - 1)) + p) = _
      rw [hrec, hidx1, ih1 i hi1 hi, ih1 (i - 1) (by omega) (by omega)]
      conv_rhs => rw [ramifiedPoly, ite_eq_right hi']
      simp [pow_succ, mul_add]
      ring

private theorem twice_factor {p u v : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (h : p ^ 2 ∣ u ^ p + v) :
    ∃ m : ℤ, ∃ H : ℤ[X],
      (X + C (u : ℤ)) ^ p = (X ^ p - C (v : ℤ)) +
        C (p : ℤ) * (X + C (u : ℤ)) * H + C ((p : ℤ) ^ 2 * m) ∧
      H.eval (-(u : ℤ)) = -(u : ℤ) ^ (p - 1) := by
  have hpdiv : p ∣ u ^ p + v :=
    dvd_trans (dvd_pow_self p (by omega : 2 ≠ 0)) h
  obtain ⟨m, hm⟩ := h
  obtain ⟨B, hB⟩ := power_factor hp hpdiv
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hBm : B.eval (-(u : ℤ)) = (p : ℤ) * m := by
    apply mul_left_cancel₀ hp0
    have he := congrArg (fun P : ℤ[X] ↦ P.eval (-(u : ℤ))) hB
    simp only [eval_pow, eval_add, eval_sub, eval_mul, eval_X, eval_C, neg_add_cancel,
      zero_pow hp.ne_zero, (hp.odd_of_ne_two hp2).neg_pow] at he
    have hmz : (u : ℤ) ^ p + v = (p : ℤ) ^ 2 * m := by exact_mod_cast hm
    linear_combination -he + hmz
  have hdiv : X + C (u : ℤ) ∣ B - C ((p : ℤ) * m) := by
    rw [← sub_neg_eq_add, ← map_neg]
    apply dvd_iff_isRoot.mpr
    simp [IsRoot.def, hBm]
  obtain ⟨H, hH⟩ := hdiv
  have hBH : B = (X + C (u : ℤ)) * H + C ((p : ℤ) * m) := sub_eq_iff_eq_add.mp hH
  have hpow : (X + C (u : ℤ)) ^ p = (X ^ p - C (v : ℤ)) +
      C (p : ℤ) * (X + C (u : ℤ)) * H + C ((p : ℤ) ^ 2 * m) := by
    rw [hB, hBH]
    simp only [map_mul, map_pow]
    ring
  refine ⟨m, H, hpow, ?_⟩
  have he := congrArg (fun P : ℤ[X] ↦ P.derivative.eval (-(u : ℤ))) hpow
  have hp1 : p - 1 ≠ 0 := by have := hp.two_le; omega
  simp only [derivative_pow, derivative_add, derivative_sub, derivative_mul, derivative_X,
    derivative_C, mul_one, add_zero, zero_mul, zero_add, eval_pow, eval_add,
    eval_mul, eval_X, eval_C, neg_add_cancel, zero_pow hp1, mul_zero, sub_zero] at he
  have heven : Even (p - 1) := by
    obtain ⟨r, hr⟩ := hp.odd_of_ne_two hp2
    exact ⟨r, by omega⟩
  rw [heven.neg_pow] at he
  apply mul_left_cancel₀ hp0
  linear_combination -he

private theorem gcd_twice_ramified {p u v : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (huv : u.Coprime v) (hirr : Irrational ((v : ℝ) ^ (1 / (p : ℝ))))
    (a : ℕ → Fin p → ℤ)
    (ha : ∀ n, 1 ≤ n → ((u : ℝ) + (v : ℝ) ^ (1 / (p : ℝ))) ^ n =
      ∑ i : Fin p, (a n i : ℝ) * ((v : ℝ) ^ (1 / (p : ℝ))) ^ (i : ℕ))
    (h : p ^ 2 ∣ u ^ p + v) (n i : ℕ) (hi1 : 1 ≤ i) (hi : i ≤ p - 1) :
    Finset.univ.gcd (a (n * (p - 1) + i)) = (p : ℤ) ^ n := by
  let : Fact p.Prime := ⟨hp⟩
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  obtain ⟨m, H, hH, hHe⟩ := twice_factor hp hp2 h
  let F : ℤ[X] := X ^ p - C (v : ℤ)
  let P := ramifiedPoly p u m H n i
  let Q : ℤ[X] := P %ₘ F
  have hdeg : Q.natDegree < p := remainder_degree hp _
  let θ := (v : ℝ) ^ (1 / (p : ℝ))
  have hθ : θ ^ p = v := by
    simpa only [θ, one_div] using Real.rpow_inv_natCast_pow (Nat.cast_nonneg v) hp.ne_zero
  have hroot : aeval θ F = 0 := by simp [F, hθ]
  have hrel : ((u : ℝ) + θ) ^ p =
      (p : ℝ) * ((u : ℝ) + θ) * aeval θ H + (p : ℝ) ^ 2 * m := by
    simpa [hθ, add_comm (u : ℝ)] using congrArg (aeval θ) hH
  have hexp : ((u : ℝ) + θ) ^ (n * (p - 1) + i) = (p : ℝ) ^ n * aeval θ Q := by
    simpa only [Q, aeval_modByMonic_eq_self_of_root hroot] using
      ramifiedPoly_eval hp3 m H θ hrel n i hi1 hi
  have hk : 1 ≤ n * (p - 1) + i := by omega
  have hb : ∀ j : Fin p, a (n * (p - 1) + i) j = (p : ℤ) ^ n * Q.coeff j :=
    coordinates_eq hp (root_irreducible hp hp2 hirr) a ha hk _ Q hdeg (by
      simpa only [Int.cast_pow, Int.cast_natCast] using hexp)
  apply scaled_gcd hp huv (root_irreducible hp hp2 hirr) a ha hk
    (fun j ↦ Q.coeff j) hb
  intro hqd
  have hQ0 : Polynomial.map (Int.castRingHom (ZMod p)) Q = 0 := by
    ext j
    simp only [coeff_map, coeff_zero, Int.coe_castRingHom]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    by_cases hj : j < p
    · exact Finset.dvd_gcd_iff.mp hqd ⟨j, hj⟩ (Finset.mem_univ _)
    · rw [coeff_eq_zero_of_natDegree_lt (hdeg.trans_le (Nat.le_of_not_gt hj))]
      exact dvd_zero _
  have hF : Polynomial.map (Int.castRingHom (ZMod p)) F = (X + C (u : ZMod p)) ^ p := by
    simpa [F] using (congrArg (Polynomial.map (Int.castRingHom (ZMod p))) hH).symm
  have hdiv : (X + C (u : ZMod p)) ^ p ∣ Polynomial.map (Int.castRingHom (ZMod p)) P := by
    change Polynomial.map (Int.castRingHom (ZMod p)) (P %ₘ F) = 0 at hQ0
    rw [map_modByMonic _ (monic_X_pow_sub_C _ hp.ne_zero), hF] at hQ0
    exact (modByMonic_eq_zero_iff_dvd ((monic_X_add_C _).pow p)).mp hQ0
  have hpu : (u : ZMod p) ≠ 0 := by
    intro hu0
    have hpu := (ZMod.natCast_eq_zero_iff u p).mp hu0
    have hpn : p ∣ u ^ p + v := dvd_trans (dvd_pow_self p (by omega : 2 ≠ 0)) h
    have hn0 : (u : ZMod p) ^ p + v = 0 := by
      exact_mod_cast (ZMod.natCast_eq_zero_iff (u ^ p + v) p).mpr hpn
    have hv0 : (v : ZMod p) = 0 := by simpa [hu0, hp.ne_zero] using hn0
    have hpv := (ZMod.natCast_eq_zero_iff v p).mp hv0
    exact hp.not_dvd_one (huv.gcd_eq_one ▸ Nat.dvd_gcd hpu hpv)
  have hcop : IsCoprime (X + C (u : ZMod p)) (Polynomial.map (Int.castRingHom (ZMod p)) H) := by
    obtain hc | hc := (irreducible_X_sub_C (-(u : ZMod p))).isCoprime_or_dvd
      (Polynomial.map (Int.castRingHom (ZMod p)) H)
    · simpa only [map_neg, sub_neg_eq_add] using hc
    · have he := dvd_iff_isRoot.mp hc
      have heval := eval₂_at_apply (p := H) (Int.castRingHom (ZMod p)) (-(u : ℤ))
      simp only [Int.coe_castRingHom, Int.cast_neg, Int.cast_natCast] at heval
      rw [hHe] at heval
      simp only [Int.cast_neg, Int.cast_pow, Int.cast_natCast] at heval
      rw [IsRoot.def, eval_map] at he
      have hz : -(u : ZMod p) ^ (p - 1) = 0 := heval.symm.trans he
      exact (neg_ne_zero.mpr (pow_ne_zero _ hpu) hz).elim
  have hcong := ramifiedPoly_mod (u := u) hp hp3 m H n i hi1 hi
  have hsmall : (X + C (u : ZMod p)) ^ (i + 1) ∣
      Polynomial.map (Int.castRingHom (ZMod p)) P :=
    (pow_dvd_pow _ (by omega : i + 1 ≤ p)).trans hdiv
  have hterm : (X + C (u : ZMod p)) ^ (i + 1) ∣
      Polynomial.map (Int.castRingHom (ZMod p)) H ^ n * (X + C (u : ZMod p)) ^ i := by
    simpa only [P, sub_sub_cancel] using dvd_sub hsmall hcong
  have hpow : (X + C (u : ZMod p)) ^ (i + 1) ∣ (X + C (u : ZMod p)) ^ i :=
    (hcop.pow_left.pow_right).dvd_of_dvd_mul_left hterm
  have hprime : Prime (X + C (u : ZMod p)) := by
    simpa only [map_neg, sub_neg_eq_add] using (irreducible_X_sub_C (-(u : ZMod p))).prime
  have hii := (pow_dvd_pow_iff hprime.ne_zero hprime.not_isUnit).mp hpow
  omega

@[expose] public section

/-- **Gcd of the coefficients of $(u + v^{1/p})^n$ for an odd prime $p$.** Let $p$ be an odd
prime, let $u, v$ be coprime positive integers such that $\theta = v^{1/p}$, the positive real
$p$-th root of $v$, is irrational, and let $a_{n,i}$ (for natural $n$ and $0 \le i \le p - 1$) be
integers with $(u + \theta)^n = \sum_{i=0}^{p-1} a_{n,i} \theta^i$ for every $n \ge 1$. Write
$D_n$ for the nonnegative greatest common divisor of $a_{n,0}, \dots, a_{n,p-1}$. Then:
(a) if $p \nmid u^p + v$, then $D_n = 1$ for every $n \ge 1$;
(b) if $u^p + v = mp$ for a natural number $m$ with $p \nmid m$, then $D_{np+i} = p^n$ for all
natural numbers $n, i$ with $i \le p - 1$ and $np + i \ge 1$;
(c) if $p^2 \mid u^p + v$, then $D_{n(p-1)+i} = p^n$ for all natural numbers $n, i$ with
$1 \le i \le p - 1$.

Source: John Ferdinands and Timothy Ferdinands, *Greatest Common Divisors and Lucas's
Theorem*, Journal of Integer Sequences 28 (2025), Article 25.2.2, Theorem 18
(`jis-2025-25.2.2-thm-18`). -/
public theorem gcd_prime_root_expansion_coeffs {p u v : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hu : 0 < u) (hv : 0 < v) (huv : u.Coprime v)
    (hirr : Irrational ((v : ℝ) ^ (1 / (p : ℝ)))) (a : ℕ → Fin p → ℤ)
    (ha : ∀ n, 1 ≤ n → ((u : ℝ) + (v : ℝ) ^ (1 / (p : ℝ))) ^ n =
      ∑ i : Fin p, (a n i : ℝ) * ((v : ℝ) ^ (1 / (p : ℝ))) ^ (i : ℕ)) :
    (¬p ∣ u ^ p + v → ∀ n, 1 ≤ n → Finset.univ.gcd (a n) = 1) ∧
    (∀ m : ℕ, u ^ p + v = m * p → ¬p ∣ m → ∀ n i : ℕ, i ≤ p - 1 → 1 ≤ n * p + i →
      Finset.univ.gcd (a (n * p + i)) = (p : ℤ) ^ n) ∧
    (p ^ 2 ∣ u ^ p + v → ∀ n i : ℕ, 1 ≤ i → i ≤ p - 1 →
      Finset.univ.gcd (a (n * (p - 1) + i)) = (p : ℤ) ^ n)
    := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hu)
  obtain ⟨v, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hv)
  refine ⟨?_, ?_, ?_⟩
  · intro hpn n hn
    refine gcd_radical_expansion_coeffs_eq_one_of_coprime hp.two_le huv
      (root_irreducible hp hp2 hirr) a ha ?_ n hn
    have hc : IsCoprime (((u + 1) ^ p + (v + 1) : ℕ) : ℤ) (p : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr (Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr hpn))
    rw [(hp.odd_of_ne_two hp2).add_one.neg_one_pow, one_mul]
    exact_mod_cast hc
  · intro m hm hpm n i hi hk
    exact gcd_once_ramified hp hp2 huv hirr a ha hm hpm n i hi hk
  · intro h n i hi1 hi
    exact gcd_twice_ramified hp hp2 huv hirr a ha h n i hi1 hi

end

end MetaMathlibExt
