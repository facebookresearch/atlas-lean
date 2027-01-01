/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SmoothNumberGaps.RadicalDescent
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Simultaneous power obstructions in a cyclotomic field

Choose the prime exponents one at a time, each congruent to two modulo
the product already chosen. Then each exponent is prime to the degree
of the field containing the required roots of unity.
-/

open Finset

namespace MathlibExt.NumberTheory.SmoothNumberGaps

variable {ι : Type}

private theorem separated_primes (S : Finset ι) (B : ℕ) :
    ∃ (M : ℕ) (n : ι → ℕ), 0 < M ∧ Nat.Coprime 2 M ∧ Set.InjOn n S ∧
      ∀ i ∈ S, (n i).Prime ∧ B < n i ∧ n i ∣ M ∧ (n i).Coprime M.totient := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, fun _ => 0, by simp⟩
  | @insert i S hi ih =>
    obtain ⟨M, n, hM, ho, hinj, h⟩ := ih
    obtain ⟨p, hlarge, hp, hc⟩ := Nat.forall_exists_prime_gt_and_modEq
      (max 2 (max B M)) hM.ne' ho
    have hMp : M < p := by omega
    have hp2 : 2 < p := by omega
    have hnd : ¬p ∣ M := Nat.not_dvd_of_pos_of_lt hM hMp
    have hsub : p - 1 ≡ 1 [MOD M] := Nat.ModEq.sub_right (by omega) (by decide) hc
    let f := Function.update n i p
    have he (j) (hj : j ∈ S) : f j = n j :=
      Function.update_of_ne (by rintro rfl; contradiction) p n
    have hs : Set.InjOn f (insert i S : Finset ι) := by
      rw [coe_insert, Set.injOn_insert hi]
      refine ⟨fun j hj k hk hjk => hinj hj hk ((he j hj).symm.trans (hjk.trans (he k hk))), ?_⟩
      rintro ⟨j, hj, hjp⟩
      rw [he j hj, show f i = p from Function.update_self ..] at hjp
      exact hnd (hjp ▸ (h j hj).2.2.1)
    refine ⟨p * M, f, Nat.mul_pos hp.pos hM,
      (Nat.coprime_two_left.mpr (hp.odd_of_ne_two hp2.ne')).mul_right ho, hs, ?_⟩
    intro j hj
    rw [Nat.totient_mul_of_prime_of_not_dvd hp hnd]
    rcases mem_insert.mp hj with rfl | hj
    · rw [show f j = p from Function.update_self ..]
      refine ⟨hp, by omega, dvd_mul_right _ _, Nat.Coprime.mul_right
        (hp.coprime_iff_not_dvd.mpr ?_) (hp.coprime_iff_not_dvd.mpr ?_)⟩
      · exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
      · exact Nat.not_dvd_of_pos_of_lt (Nat.totient_pos.mpr hM)
          ((Nat.totient_le _).trans_lt hMp)
    · rw [he j hj]
      obtain ⟨hj', hb, hjM, ht⟩ := h j hj
      refine ⟨hj', hb, hjM.trans (dvd_mul_left _ _), Nat.Coprime.mul_right
        (hj'.coprime_iff_not_dvd.mpr ?_) ht⟩
      exact fun hd => hj'.ne_one (Nat.dvd_one.mp ((hsub.dvd_iff hjM).mp hd))

private theorem rational_obstruction {d n : ℕ} (hd : 1 < d) (hn : d < n) :
    NoPowerMultiple ℚ d n := by
  intro b hb y hy
  have he : y.num.natAbs ^ n = d * b := by
    simpa only [Rat.num_pow, Int.natAbs_pow, Rat.num_natCast, Int.natAbs_natCast]
      using congrArg (fun r : ℚ => r.num.natAbs) hy
  let r := d.minFac
  have hr : r.Prime := Nat.minFac_prime hd.ne'
  have hrD : r ∣ d := Nat.minFac_dvd d
  have hpos := hr.factorization_pos_of_dvd (by omega : d ≠ 0) hrD
  have hlt : d.factorization r < n := by
    have hle := Nat.mul_factorization_le (p := r) (n := d)
    exact (Nat.le_mul_of_pos_left _ hr.pos).trans_lt (hle.trans_lt hn)
  have hrb := hr.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left hrD hb)
  have hf := congrArg (fun a : ℕ => a.factorization r) he
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    Nat.factorization_mul_apply_of_coprime hb, Nat.factorization_eq_zero_of_not_dvd hrb,
    add_zero] at hf
  exact hlt.not_ge (Nat.le_of_dvd hpos ⟨_, hf.symm⟩)

/-- For a finite family of natural numbers greater than one and a natural
bound `B`, there are distinct prime exponents greater than `B` and a common
number field containing primitive roots of all these orders, in which no
`d i` times a natural number coprime to `d i` is an `n i`th power. -/
public theorem cyclotomic_obstructions [Finite ι] (d : ι → ℕ) (hd : ∀ i, 1 < d i) (B : ℕ) :
    ∃ (n : ι → ℕ) (K : Type) (_ : Field K) (_ : NumberField K), Function.Injective n ∧
      ∀ i, (n i).Prime ∧ B < n i ∧ (∃ z : K, IsPrimitiveRoot z (n i)) ∧
        NoPowerMultiple K (d i) (n i) := by
  let := Fintype.ofFinite ι
  obtain ⟨M, n, hM, _, hinj, h⟩ := separated_primes (univ : Finset ι) (max B (univ.sup d))
  have : NeZero M := ⟨hM.ne'⟩
  let K := CyclotomicField M ℚ
  let : Algebra ℚ K := CyclotomicField.algebra M ℚ
  have : IsCyclotomicExtension {M} ℚ K := CyclotomicField.isCyclotomicExtension M ℚ
  have hf : Module.finrank ℚ K = M.totient :=
    IsCyclotomicExtension.finrank K (Polynomial.cyclotomic.irreducible_rat hM)
  refine ⟨n, K, inferInstance, inferInstance, fun i j hij =>
    hinj (mem_univ i) (mem_univ j) hij, fun i => ?_⟩
  obtain ⟨hp, hb, hi, hc⟩ := h i (mem_univ _)
  have hlt := (le_sup (f := d) (mem_univ i)).trans_lt ((max_lt_iff.mp hb).2)
  refine ⟨hp, (max_lt_iff.mp hb).1, ?_,
    (rational_obstruction (hd i) hlt).of_coprime_finrank (hf.symm ▸ hc.symm)⟩
  obtain ⟨r, hr⟩ := hi
  exact ⟨_, (IsCyclotomicExtension.zeta_spec M ℚ K).pow hM (hr.trans (Nat.mul_comm _ _))⟩

end MathlibExt.NumberTheory.SmoothNumberGaps
