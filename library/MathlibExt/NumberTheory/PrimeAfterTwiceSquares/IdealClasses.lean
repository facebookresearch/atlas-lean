/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.ClassNumber
public import MathlibExt.NumberTheory.NumberField.QuadraticFieldPrimeDecomposition
public import MathlibExt.NumberTheory.PrimeAfterTwiceSquares.PrimeShifts
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ideal classes of small norm for the twice-square shifts

Let `K` be a real quadratic field of discriminant `8n` with an integral element `θ` satisfying
`θ^2 = 2n` and `N(a + θ) = a^2 - 2n` for every integer `a`. If `n - 2*x^2` is prime for every
`x : ℕ` with `2*x^2 < n`, then `K` has class number at most two. Odd primes `p` with
`p^2 + 1 < 2*n` are inert: their prime ideals `(p)` are principal and contribute no new class.
-/

namespace MathlibExt.NumberTheory.TwiceSquareShifts

section

open NumberField Ideal UniqueFactorizationMonoid
open scoped NumberField nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private theorem classNumber_le_of_small_classes (B : ℝ) (c : ClassGroup (𝓞 K)) (hc : c * c = 1)
    (hrep : ∀ C : ClassGroup (𝓞 K), ∃ I : (Ideal (𝓞 K))⁰, ClassGroup.mk0 I = C ∧
      ((I : Ideal (𝓞 K)).absNorm : ℝ) ≤ B)
    (hpr : ∀ P : (Ideal (𝓞 K))⁰, Prime P.val → (P.val.absNorm : ℝ) ≤ B →
      ClassGroup.mk0 P = 1 ∨ ClassGroup.mk0 P = c) : classNumber K ≤ 2 := by
  classical
  have aux (J : Ideal (𝓞 K)) (hJ : J ≠ 0) (hn : (J.absNorm : ℝ) ≤ B) :
      let I : (Ideal (𝓞 K))⁰ := ⟨J, mem_nonZeroDivisors_of_ne_zero hJ⟩
      ClassGroup.mk0 I = 1 ∨ ClassGroup.mk0 I = c := by
    induction J using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => exact False.elim (hJ rfl)
    | h₂ J hu =>
      left
      exact (ClassGroup.mk0_eq_one_iff _).2 ((Ideal.isUnit_iff.mp hu) ▸ top_isPrincipal)
    | h₃ J P hj hp ih =>
      let I : (Ideal (𝓞 K))⁰ := ⟨J, mem_nonZeroDivisors_of_ne_zero hj⟩
      let Q : (Ideal (𝓞 K))⁰ := ⟨P, mem_nonZeroDivisors_of_ne_zero hp.ne_zero⟩
      have hb {n : ℕ} (hd : n ∣ P.absNorm * J.absNorm) : (n : ℝ) ≤ B := by
        apply le_trans _ hn
        have hnn : n ≤ (P * J).absNorm := by
          rw [map_mul]
          exact Nat.le_of_dvd (Nat.mul_pos (absNorm_pos_of_nonZeroDivisors Q)
            (absNorm_pos_of_nonZeroDivisors I)) hd
        exact_mod_cast hnn
      change ClassGroup.mk0 (Q * I) = 1 ∨ ClassGroup.mk0 (Q * I) = c
      rw [map_mul]
      have hI : ClassGroup.mk0 I = 1 ∨ ClassGroup.mk0 I = c := ih hj (hb (dvd_mul_left _ _))
      rcases hpr Q hp (hb (dvd_mul_right _ _)) with h | h <;>
        rcases hI with j | j <;> simp [h, j, hc]
  let f : Bool → ClassGroup (𝓞 K) := fun b => if b then c else 1
  have hs : Function.Surjective f := by
    intro C
    obtain ⟨I, hi, hI⟩ := hrep C
    rcases aux _ (nonZeroDivisors.coe_ne_zero I) hI with H | H
    · exact ⟨false, H.symm.trans hi⟩
    · exact ⟨true, H.symm.trans hi⟩
  simpa [classNumber] using Fintype.card_le_of_surjective f hs

end

section

open NumberField Ideal Module
open scoped NumberField nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private theorem class_one_of_product {I J : (Ideal (𝓞 K))⁰} {x : 𝓞 K}
    (he : Ideal.span {x} = I.val * J.val) : ClassGroup.mk0 I * ClassGroup.mk0 J = 1 := by
  rw [← map_mul, ClassGroup.mk0_eq_one_iff]
  exact ⟨x, he.symm⟩

private theorem endpoint_class {p : ℕ} (hp : p.Prime) (hk : finrank ℚ K = 2)
    {T P : (Ideal (𝓞 K))⁰} (hT : T.val.absNorm = 2) (hP : Prime P.val) (hpP : (p : 𝓞 K) ∈ P.val)
    (hT2 : Ideal.span {(2 : 𝓞 K)} = T.val ^ 2) {α : 𝓞 K} (hα : α ∈ T.val)
    (hN : (Ideal.span {α}).absNorm = 2 * p) : ClassGroup.mk0 P = ClassGroup.mk0 T := by
  let c := ClassGroup.mk0 T
  have hc : c * c = 1 := class_one_of_product (I := T) (J := T) (by simpa only [pow_two] using hT2)
  obtain ⟨U, hU⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem T.val).mpr hα)
  have hUn : U.absNorm = p := by rw [hU, map_mul, hT] at hN; omega
  have hu0 : U ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mp (hUn ▸ hp.ne_zero)
  let U' : (Ideal (𝓞 K))⁰ := ⟨U, mem_nonZeroDivisors_of_ne_zero hu0⟩
  have hup : Prime U := Ideal.prime_of_isPrime hu0 (Ideal.isPrime_of_irreducible_absNorm (hUn ▸ hp))
  have hu : ClassGroup.mk0 U' = c := by
    apply mul_left_cancel (a := c)
    exact (class_one_of_product (I := T) (J := U') hU).trans hc.symm
  have hpU : (p : 𝓞 K) ∈ U := hUn ▸ U.absNorm_mem
  obtain ⟨V, hV⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem U).mpr hpU)
  have hVn : V.absNorm = p := by
    have he := congrArg Ideal.absNorm hV
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, hk, map_mul, hUn, pow_two] at he
    exact (Nat.eq_of_mul_eq_mul_left hp.pos he).symm
  have hv0 : V ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mp (hVn ▸ hp.ne_zero)
  let V' : (Ideal (𝓞 K))⁰ := ⟨V, mem_nonZeroDivisors_of_ne_zero hv0⟩
  have hvp : Prime V := Ideal.prime_of_isPrime hv0 (Ideal.isPrime_of_irreducible_absNorm (hVn ▸ hp))
  have hv : ClassGroup.mk0 V' = c := by
    apply mul_left_cancel (a := c)
    calc c * ClassGroup.mk0 V' = ClassGroup.mk0 U' * ClassGroup.mk0 V' := by rw [hu]
         _ = 1 := class_one_of_product (I := U') (J := V') hV
         _ = c * c := hc.symm
  have hdiv := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem P.val).mpr hpP)
  rw [hV] at hdiv
  rcases hP.dvd_mul.mp hdiv with h | h
  · have he : P = U' := Subtype.ext (associated_iff_eq.mp (hP.associated_of_dvd hup h))
    exact (congrArg ClassGroup.mk0 he).trans hu
  · have he : P = V' := Subtype.ext (associated_iff_eq.mp (hP.associated_of_dvd hvp h))
    exact (congrArg ClassGroup.mk0 he).trans hv

end

section

open NumberField NumberField.InfinitePlace Ideal MetaMathlibExt Module
open scoped NumberField nonZeroDivisors Real

/-- Under the prime-shift condition, the Kronecker symbol of `8*n` at an odd prime `p`
is `-1` whenever `p^2 + 1 < 2*n`. -/
public theorem kroneckerSym_eq_neg_one_of_small_prime {p n : ℕ} (hp : p.Prime)
    (ho : p ≠ 2) (hb : p ^ 2 + 1 < 2 * n)
    (hs : ∀ x : ℕ, 2 * x ^ 2 < n → (n - 2 * x ^ 2).Prime) : kroneckerSym (8 * n) p = -1 := by
  let fact : Fact p.Prime := ⟨hp⟩
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    exact ho ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 ((ZMod.natCast_eq_zero_iff 2 p).1 h))
  have hsq : legendreSym p ((2 : ℤ) ^ 2) = 1 :=
    legendreSym.sq_one' (p := p) (a := (2 : ℤ)) (by simpa using htwo)
  simp only [kroneckerSym_prime _ _ hp, kroneckerAtPrime, ho, hp, ↓reduceIte,
    show 8 * (n : ℤ) = (2 : ℤ) ^ 2 * (2 * n) by ring, legendreSym.mul, hsq,
    legendreSym_eq_neg_one_of_small_prime ho hb hs, one_mul]
  simp

/-- A real quadratic field of discriminant `8*n` has class number at most two under the
prime-shift condition if it contains an integral square root `θ` of `2*n` with
`N(a + θ) = a^2 - 2*n` for integer `a`. -/
public theorem classNumber_le_two_of_prime_shifts {K : Type*} [Field K] [NumberField K]
    {n : ℕ} (hk : finrank ℚ K = 2) (hd : discr K = 8 * n) (hcpl : nrComplexPlaces K = 0)
    (θ : 𝓞 K) (hθ : θ ^ 2 = 2 * n) (hnorm : ∀ a : ℤ, Algebra.norm ℤ ((a : 𝓞 K) + θ) = a ^ 2 - 2 * n)
    (hs : ∀ x : ℕ, 2 * x ^ 2 < n → (n - 2 * x ^ 2).Prime) : classNumber K ≤ 2 := by
  classical
  have hkr : kroneckerSym (discr K) 2 = 0 := by
    rw [hd, kroneckerSym_two, kroneckerAtTwo]; simp [show (8 * (n : ℤ)) % 2 = 0 by omega]
  obtain ⟨T, ht, ht2, htn⟩ := (primeDecomposition_kroneckerSym_discr hk Nat.prime_two).1 hkr
  have ht0 : T ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mp (htn ▸ (by decide : (2 : ℕ) ≠ 0))
  have htπ := Ideal.prime_of_isPrime ht0 ht
  let T' : (Ideal (𝓞 K))⁰ := ⟨T, mem_nonZeroDivisors_of_ne_zero ht0⟩
  let c := ClassGroup.mk0 T'
  have hcc : c * c = 1 := class_one_of_product (I := T') (J := T') (by simpa only [sq] using ht2)
  apply classNumber_le_of_small_classes (√(2 * (n : ℝ))) c hcc
  · intro C
    obtain ⟨I, hi, hb⟩ := exists_ideal_in_class_of_norm_le C
    refine ⟨I, hi, hb.trans_eq ?_⟩
    rw [hk, hd, hcpl]
    push_cast
    rw [abs_of_nonneg (by positivity : 0 ≤ 8 * (n : ℝ)),
      show 8 * (n : ℝ) = 4 * (2 * n) by ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    rw [show √(4 : ℝ) = 2 from (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)]
    norm_num [Nat.factorial]; ring
  · intro P hP hle
    let hmax := (Ideal.isPrime_of_prime hP).isMaximal hP.ne_zero
    obtain ⟨p, f, hf, hpP, hp, hpn⟩ := Ideal.exists_prime_and_absNorm_eq_pow P.val
    have hdvd : P.val ∣ Ideal.span {(p : 𝓞 K)} :=
      Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem P.val).mpr hpP)
    by_cases he : p = 2
    · subst p
      right
      rw [ht2] at hdvd
      have heq : P = T' := Subtype.ext
        (associated_iff_eq.mp (hP.associated_of_dvd htπ (hP.dvd_of_dvd_pow hdvd)))
      exact congrArg ClassGroup.mk0 heq
    have hple : p ≤ P.val.absNorm := hpn ▸ Nat.le_pow hf
    have hpB : (p : ℝ) ≤ √(2 * n) := (Nat.cast_le.mpr hple).trans hle
    have hps : p ^ 2 ≤ 2 * n := by
      have h := (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).2 hpB
      rw [Real.sq_sqrt (by positivity)] at h; exact_mod_cast h
    by_cases hlt : p ^ 2 + 1 < 2 * n
    · left
      have hsig : kroneckerSym (discr K) p = -1 :=
        hd ▸ kroneckerSym_eq_neg_one_of_small_prime hp he hlt hs
      have hi := ((primeDecomposition_kroneckerSym_discr hk hp).2.2 hsig).1
      have hp0 : Ideal.span {(p : 𝓞 K)} ≠ 0 := by
        simpa using (Nat.cast_ne_zero.mpr hp.ne_zero : (p : 𝓞 K) ≠ 0)
      have e := associated_iff_eq.mp (hP.associated_of_dvd (Ideal.prime_of_isPrime hp0 hi) hdvd)
      change ClassGroup.mk0 _ = 1
      rw [ClassGroup.mk0_eq_one_iff]
      exact ⟨p, e⟩
    · right
      obtain ⟨k, hk'⟩ := hp.odd_of_ne_two he
      have hodd : Odd (p ^ 2) := (hp.odd_of_ne_two he).pow
      obtain ⟨j, hj⟩ := hodd
      have hep : p ^ 2 + 1 = 2 * n := by omega
      have htwo : (2 : 𝓞 K) ∈ T := by simpa [htn] using T.absNorm_mem
      have hmem : θ ∈ T := ht.mem_of_pow_mem 2 (hθ ▸ T.mul_mem_right (n : 𝓞 K) htwo)
      have hpm : (p : 𝓞 K) - 1 ∈ T := by
        have hpk : (p : 𝓞 K) - 1 = k * 2 := by rw [hk']; push_cast; ring
        rw [hpk]; exact T.mul_mem_left _ htwo
      apply endpoint_class (T := T') (P := P) hp hk htn hP hpP ht2 (T.add_mem hpm hmem)
      have hcast : (p : ℤ) ^ 2 + 1 = 2 * n := by exact_mod_cast hep
      have hN := hnorm ((p : ℤ) - 1)
      push_cast at hN
      rw [Ideal.absNorm_span_singleton, hN, show ((p : ℤ) - 1) ^ 2 - 2 * n = -(2 * p) by nlinarith]
      simp [Int.natAbs_mul]

end

end MathlibExt.NumberTheory.TwiceSquareShifts
