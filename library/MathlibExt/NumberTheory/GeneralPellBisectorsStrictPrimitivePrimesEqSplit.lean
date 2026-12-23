/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.Pell
public import MathlibExt.NumberTheory.Diophantine.BisectorEquationIntZero
public import MathlibExt.NumberTheory.Diophantine.BisectorEquationPythagorean
public import MathlibExt.NumberTheory.Diophantine.NegativePellGcd
public import MathlibExt.NumberTheory.Diophantine.NegativePellRational
public import MathlibExt.NumberTheory.Diophantine.GeneralPellClasses
public import MathlibExt.NumberTheory.GeneralPellBisectors
public import MathlibExt.NumberTheory.GeneralPellBisectorsRatSolution
public import MathlibExt.NumberTheory.NegativePellDivisibility
public import MathlibExt.NumberTheory.GeneralPellBisectorsBisectorEquationFormTen
public import MathlibExt.NumberTheory.GeneralPellBisectorsBisectorEquationFormNine
public import MathlibExt.NumberTheory.GeneralPellBisectorsNegPellFDvdIff
public import MathlibExt.NumberTheory.NegativePellSequences
public import MathlibExt.NumberTheory.NegativePellEvenQuotientGcd
public import MathlibExt.NumberTheory.RationalBisectorParametrization
public import MathlibExt.NumberTheory.NegativePellAdditionFormulas
public import MathlibExt.NumberTheory.GeneralPellBisectorsExistsStrictlyPrimitiveDvdIffSplit
public import MathlibExt.NumberTheory.GeneralPellBisectorsStrictPrimitiveExponentLeClassNumber
public import MathlibExt.NumberTheory.GeneralPellBisectorsStrictlyPrimitivePow
public import MathlibExt.NumberTheory.GeneralPellBisectorsStrictPrimitivePrimesEqSplitInsertTwo
public import MathlibExt.NumberTheory.GeneralPellBisectorsBisectorEquationIntSolution
import Mathlib.Algebra.QuadraticAlgebra.Int
import Mathlib.RingTheory.QuadraticAlgebra
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import MathlibExt.NumberTheory.NumberField.QuadraticUnitsModConductor

/-!
# Strictly primitive primes are the split primes

This module proves `MetaMathlibExt.strictPrimitivePrimes_eq_split`: for a squarefree integer
$d > 1$ with $d \equiv 1 \pmod 8$, or $d \equiv 5 \pmod 8$ and every unit of the ring of
integers in $\mathbb{Z}[\sqrt{d}]$, or $d \equiv 2 \pmod 4$, the primes $p$ for which
$|x^2 - d y^2| = p^l$ has a strictly primitive solution are exactly the primes that split in
$\mathbb{Q}(\sqrt{d})$.

A prime with a strictly primitive representation divides a strictly primitive value of
$x^2 - d y^2$, so it splits, except for $p = 2$ when $d \equiv 5 \pmod 8$. There a
representation forces $|x^2 - d y^2| = 4$ with $x, y$ odd, and $(x + y\sqrt{d})/2$ would be
a unit outside $\mathbb{Z}[\sqrt{d}]$. Conversely, if $p$ splits as
$\mathfrak{p}\mathfrak{q}$, a principal power $\mathfrak{p}^n = (\beta)$ gives an element of
norm $\pm p^n$ that $p$ does not divide. Its coordinates, after cubing when $p$ is odd and
$d \equiv 1 \pmod 4$, or doubling when $p = 2$, give a strictly primitive representation.

It also retains the five basic lemmas on `strictPrimitiveExponent` and `strictPrimitivePrimes`
(Notation 2) from the retired `WantedExt` module.

Source: Takashi Hirotsu, *General Pell's Equations and Angle Bisectors between Planar Lines with
Rational Slopes*, INTEGERS 24 (2024), Article A111, Notation 2 and Theorem 8(a).
-/

namespace MetaMathlibExt

@[expose] public section

section Helpers

private theorem not_isSquare_rat (d : ℤ) (hd : 1 < d) (hsq : Squarefree d) :
    ¬ IsSquare (d : ℚ) := by
  intro h
  obtain ⟨z, hz⟩ := Rat.isSquare_intCast_iff.mp h
  have hu : IsUnit z := hsq z ⟨1, by simp [hz]⟩
  rcases Int.isUnit_iff.mp hu with h | h <;> simp [h] at hz <;> omega

private theorem sq_ne_mul_sq (d : ℤ) (hd : 1 < d) (hsq : Squarefree d) (m c : ℤ)
    (hm : m ≠ 0) (h : c ^ 2 = m ^ 2 * d) : False := by
  apply not_isSquare_rat d hd hsq
  refine ⟨(c : ℚ) / m, ?_⟩
  have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm
  have hQ : (c : ℚ) ^ 2 = (m : ℚ) ^ 2 * d := by exact_mod_cast h
  rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hm' hm')]
  linear_combination -hQ

private theorem exists_model (a b : ℤ) (hfund : Int.IsFundamentalDiscr (QuadraticAlgebra.discr a b))
    (hdisc : ¬ IsSquare (QuadraticAlgebra.discr (a : ℚ) (b : ℚ)))
    (K : Type*) [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2) (t : K)
    (ht : t * t = (a : ℚ) • (1 : K) + (b : ℚ) • t) :
    ∃ e : QuadraticAlgebra ℤ a b ≃ₐ[ℤ] NumberField.RingOfIntegers K,
      ∀ z, ((e z : NumberField.RingOfIntegers K) : K) = (z.re : K) + (z.im : K) * t := by
  have : Fact (¬ IsSquare (QuadraticAlgebra.discr (a : ℚ) (b : ℚ))) := ⟨hdisc⟩
  let f : QuadraticAlgebra ℚ (a : ℚ) (b : ℚ) →ₐ[ℚ] K := QuadraticAlgebra.lift ⟨t, ht⟩
  have hbij : Function.Bijective f := by
    refine ⟨f.injective, ?_⟩
    change Function.Surjective f.toLinearMap
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj f.injective, QuadraticAlgebra.finrank_eq_two, hK]
  refine ⟨(QuadraticAlgebra.Int.algEquivIntegralClosure hfund).trans
    ((AlgEquiv.ofBijective f hbij).restrictScalars ℤ).mapIntegralClosure, fun z => ?_⟩
  change f (QuadraticAlgebra.Int.algEquivIntegralClosure hfund z) = _
  rw [QuadraticAlgebra.Int.coe_algEquivIntegralClosure_apply]
  dsimp [f, QuadraticAlgebra.lift]
  simp [Algebra.smul_def]

private theorem model_two (d : ℤ) (hd : 1 < d) (hsq : Squarefree d) (hd4 : d % 4 = 2)
    (K : Type*) [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2) (s : K)
    (hs : s ^ 2 = d) :
    Nonempty (QuadraticAlgebra ℤ d 0 ≃ₐ[ℤ] NumberField.RingOfIntegers K) := by
  have hfund : Int.IsFundamentalDiscr (QuadraticAlgebra.discr d 0) := by
    simpa [QuadraticAlgebra.discr_def] using
      Int.isFundamentalDiscr_four_mul.mpr ⟨hsq, Or.inl hd4⟩
  have hdisc : ¬ IsSquare (QuadraticAlgebra.discr ((d : ℤ) : ℚ) ((0 : ℤ) : ℚ)) := by
    rintro ⟨r, hr⟩
    apply not_isSquare_rat d hd hsq
    refine ⟨r / 2, ?_⟩
    rw [QuadraticAlgebra.discr_def] at hr
    push_cast at hr
    linear_combination hr / 4
  obtain ⟨e, -⟩ := exists_model d 0 hfund hdisc K hK s
    (by simpa [pow_two, Algebra.smul_def] using hs)
  exact ⟨e⟩

private theorem model_one (d k : ℤ) (hd : 1 < d) (hsq : Squarefree d) (hk : d = 1 + 4 * k)
    (K : Type*) [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2) (s : K)
    (hs : s ^ 2 = d) :
    ∃ e : QuadraticAlgebra ℤ k 1 ≃ₐ[ℤ] NumberField.RingOfIntegers K,
      ∀ z, ((e z : NumberField.RingOfIntegers K) : K) =
        (z.re : K) + (z.im : K) * ((1 + s) / 2) := by
  have hfund : Int.IsFundamentalDiscr (QuadraticAlgebra.discr k 1) := by
    have h : QuadraticAlgebra.discr k 1 = 4 * k + 1 := by
      rw [QuadraticAlgebra.discr_def]
      ring
    rw [h]
    apply Int.isFundamentalDiscr_four_mul_add_one.mpr
    rwa [show 4 * k + 1 = d by omega]
  have hdisc : ¬ IsSquare (QuadraticAlgebra.discr ((k : ℤ) : ℚ) ((1 : ℤ) : ℚ)) := by
    have h : QuadraticAlgebra.discr ((k : ℤ) : ℚ) ((1 : ℤ) : ℚ) = (d : ℚ) := by
      rw [QuadraticAlgebra.discr_def, hk]
      push_cast
      ring
    rw [h]
    exact not_isSquare_rat d hd hsq
  have ht : ((1 + s) / 2) * ((1 + s) / 2) =
      ((k : ℤ) : ℚ) • (1 : K) + ((1 : ℤ) : ℚ) • ((1 + s) / 2) := by
    have hs' : s ^ 2 = 1 + 4 * (k : K) := by
      rw [hs, hk]
      push_cast
      ring
    simp only [Algebra.smul_def, map_intCast, Int.cast_one, map_one, mul_one, one_mul]
    linear_combination hs' / 4
  exact exists_model k 1 hfund hdisc K hK ((1 + s) / 2) ht

open UniqueFactorizationMonoid in
private theorem split_primes (K : Type*) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (p : ℕ) (hp : p.Prime)
    (hsplit : ((Ideal.span {(p : ℤ)}).primesOver (integralClosure ℤ K)).ncard = 2) :
    ∃ P Q : Ideal (integralClosure ℤ K), P ≠ Q ∧ P.IsMaximal ∧ Q.IsPrime ∧
      (p : integralClosure ℤ K) ∈ Q ∧ Ideal.absNorm P = p := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  have hne : Ideal.span {(p : ℤ)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hp.ne_zero
  have hmem : ∀ P : Ideal (integralClosure ℤ K),
      P ∈ (Ideal.span {(p : ℤ)}).primesOver (integralClosure ℤ K) ↔
        P ∈ normalizedFactors (Ideal.span {(p : integralClosure ℤ K)}) := by
    intro P
    rw [Ideal.mem_primesOver_iff_mem_normalizedFactors _ hne, Ideal.map_span,
      Set.image_singleton, map_natCast]
  rcases NumberField.normalizedFactors_span_natCast_of_finrank_eq_two hK hp with
    ⟨P, Q, hPQ, hF, hP, -⟩ | ⟨P, hF, -⟩ | ⟨P, hF, -⟩
  · have hPo := (hmem P).mpr (by simp [hF])
    have hQo := (hmem Q).mpr (by simp [hF])
    have : Q.IsPrime := hQo.1
    have : Q.LiesOver (Ideal.span {(p : ℤ)}) := hQo.2
    refine ⟨P, Q, hPQ, Ideal.isMaximal_of_mem_primesOver hPo, hQo.1, ?_, hP⟩
    simpa using (Ideal.mem_of_liesOver Q (Ideal.span {(p : ℤ)}) (p : ℤ)).mp
      (Ideal.subset_span (by simp))
  all_goals
    have hset : (Ideal.span {(p : ℤ)}).primesOver (integralClosure ℤ K) = {P} := by
      ext Q
      simp [hmem, hF]
    simp [hset] at hsplit

open scoped nonZeroDivisors in
private theorem exists_split_generator (K : Type*) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (p : ℕ) (hp : p.Prime)
    (hsplit : ((Ideal.span {(p : ℤ)}).primesOver (NumberField.RingOfIntegers K)).ncard = 2) :
    ∃ β : NumberField.RingOfIntegers K, ∃ n : ℕ, 0 < n ∧
      (Algebra.norm ℤ β).natAbs = p ^ n ∧
      ∀ m : ℕ, ¬ (p : NumberField.RingOfIntegers K) ∣ β ^ m := by
  classical
  obtain ⟨P, Q, hPQ, hPmax, hQ, hpQ, hNP⟩ : ∃ P Q : Ideal (NumberField.RingOfIntegers K),
      P ≠ Q ∧ P.IsMaximal ∧ Q.IsPrime ∧ (p : NumberField.RingOfIntegers K) ∈ Q ∧
        Ideal.absNorm P = p :=
    split_primes K hK p hp hsplit
  have hP0 : P ≠ 0 := by
    rintro rfl
    rw [map_zero] at hNP
    exact hp.ne_zero hNP.symm
  let J : (Ideal (NumberField.RingOfIntegers K))⁰ := ⟨P, mem_nonZeroDivisors_of_ne_zero hP0⟩
  let n := orderOf (ClassGroup.mk0 J)
  have hprincipal : (P ^ n).IsPrincipal := by
    apply (ClassGroup.mk0_eq_one_iff (pow_mem J.2 n)).mp
    change ClassGroup.mk0 (J ^ n) = 1
    rw [map_pow]
    exact pow_orderOf_eq_one _
  obtain ⟨β, hβ⟩ := hprincipal.principal
  have hβ' : P ^ n = Ideal.span {β} := hβ
  refine ⟨β, n, orderOf_pos _, ?_, ?_⟩
  · rw [← Ideal.absNorm_span_singleton, ← hβ', map_pow, hNP]
  · intro m hm
    have hβQ : β ∈ Q := hQ.mem_of_pow_mem m (by
      obtain ⟨v, hv⟩ := hm
      rw [hv]
      exact Q.mul_mem_right v hpQ)
    have hle : P ^ n ≤ Q := by
      rw [hβ']
      exact Ideal.span_le.mpr (by simpa using hβQ)
    exact hPQ (hPmax.eq_of_le hQ.ne_top (hQ.le_of_pow_le hle))

private theorem not_dvd_of_split (d : ℤ) (hd : 1 < d) (hsq : Squarefree d)
    (K : Type*) [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2) (s : K)
    (hs : s ^ 2 = d) (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2 ∨ d % 8 = 1 ∨ d % 4 = 2)
    (hsplit : ((Ideal.span {(p : ℤ)}).primesOver (NumberField.RingOfIntegers K)).ncard = 2) :
    ¬ (p : ℤ) ∣ d := by
  obtain ⟨x, y, hxy, hdiv⟩ :=
    (exists_strictlyPrimitive_dvd_iff_split d hd hsq K hK s hs p hp h2).mpr hsplit
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  intro h
  have hx : (p : ℤ) ∣ x := hpZ.dvd_of_dvd_pow (n := 2) (by
    have hsum := hdiv.add (h.mul_right (y ^ 2))
    simpa using hsum)
  exact hpZ.not_isUnit (hxy.isUnit_of_dvd' hx (h.mul_right y))

private theorem isCoprime_of_norm (d x y : ℤ) (p l : ℕ) (hp : p.Prime)
    (hnorm : |x ^ 2 - d * y ^ 2| = (p : ℤ) ^ l) (hpd : ¬ (p : ℤ) ∣ d)
    (hxy : ¬ ((p : ℤ) ∣ x ∧ (p : ℤ) ∣ y)) : IsCoprime x (d * y) := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  apply isCoprime_of_prime_dvd
  · rintro ⟨rfl, h⟩
    rcases mul_eq_zero.mp h with h | h
    · exact hpd (h ▸ dvd_zero _)
    · exact hxy ⟨dvd_zero _, h ▸ dvd_zero _⟩
  · intro q hq hqx hqdy
    have hqp : q ∣ (p : ℤ) := hq.dvd_of_dvd_pow (n := l) (by
      rw [← hnorm, dvd_abs]
      refine (dvd_pow hqx two_ne_zero).sub ?_
      rw [pow_two, ← mul_assoc]
      exact hqdy.mul_right y)
    have hpq : (p : ℤ) ∣ q := (hq.associated_of_dvd hpZ hqp).symm.dvd
    have hpdy := hpq.trans hqdy
    rcases hpZ.dvd_or_dvd hpdy with h | h
    · exact hpd h
    · exact hxy ⟨hpq.trans hqx, h⟩

private theorem cube_im_two_dvd (k : ℤ) (z : QuadraticAlgebra ℤ k 1)
    (hodd : ¬ (2 : ℤ) ∣ QuadraticAlgebra.norm z) : (2 : ℤ) ∣ (z ^ 3).im := by
  have hi : (z ^ 3).im = z.im * (3 * z.re ^ 2 + 3 * z.re * z.im + (k + 1) * z.im ^ 2) := by
    simp [pow_succ, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_mul]
    ring
  have key : ∀ a b c : ZMod 2, a ^ 2 + a * b - c * b ^ 2 ≠ 0 →
      b * (3 * a ^ 2 + 3 * a * b + (c + 1) * b ^ 2) = 0 := by decide
  have hN : (z.re : ZMod 2) ^ 2 + z.re * z.im - k * z.im ^ 2 ≠ 0 := by
    intro h
    apply hodd
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
    rw [QuadraticAlgebra.norm_def]
    push_cast
    linear_combination h
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
  rw [hi]
  push_cast
  exact key _ _ _ hN

private theorem mem_of_split_two (d : ℤ) (hd : 1 < d) (hsq : Squarefree d) (hd4 : d % 4 = 2)
    (K : Type*) [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2) (s : K)
    (hs : s ^ 2 = d) (p : ℕ) (hp : p.Prime)
    (hsplit : ((Ideal.span {(p : ℤ)}).primesOver (NumberField.RingOfIntegers K)).ncard = 2) :
    p ∈ strictPrimitivePrimes d := by
  obtain ⟨e⟩ := model_two d hd hsq hd4 K hK s hs
  obtain ⟨β, n, hn, hnormβ, hndvd⟩ := exists_split_generator K hK p hp hsplit
  have hpd := not_dvd_of_split d hd hsq K hK s hs p hp (Or.inr (Or.inr hd4)) hsplit
  obtain ⟨z, rfl⟩ : ∃ z, e z = β := ⟨e.symm β, e.apply_symm_apply β⟩
  have hnz : |QuadraticAlgebra.norm z| = (p : ℤ) ^ n := by
    have h := congrArg (fun m : ℕ => (m : ℤ)) hnormβ
    rw [Int.natCast_natAbs, Nat.cast_pow] at h
    rw [← Algebra.norm_quadraticAlgebra_apply, ← Algebra.norm_eq_of_algEquiv e]
    exact h
  have hnorm : |z.re ^ 2 - d * z.im ^ 2| = (p : ℤ) ^ n := by
    simpa [QuadraticAlgebra.norm_def, pow_two, mul_assoc] using hnz
  refine ⟨hp, n, hn, z.re, z.im, isCoprime_of_norm d _ _ p n hp hnorm hpd ?_, hnorm⟩
  rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  apply hndvd 1
  refine ⟨e ⟨a, b⟩, ?_⟩
  have hz : z = (p : QuadraticAlgebra ℤ d 0) * ⟨a, b⟩ := by
    ext <;> simp [ha, hb]
  rw [pow_one, hz, map_mul, map_natCast]

private theorem mem_of_split_one (d k : ℤ) (hd : 1 < d) (hsq : Squarefree d)
    (hk : d = 1 + 4 * k) (K : Type*) [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (s : K) (hs : s ^ 2 = d) (p : ℕ) (hp : p.Prime)
    (hsplit : ((Ideal.span {(p : ℤ)}).primesOver (NumberField.RingOfIntegers K)).ncard = 2) :
    p ∈ strictPrimitivePrimes d := by
  obtain ⟨e, -⟩ := model_one d k hd hsq hk K hK s hs
  obtain ⟨β, n, hn, hnormβ, hndvd⟩ := exists_split_generator K hK p hp hsplit
  obtain ⟨z, rfl⟩ : ∃ z, e z = β := ⟨e.symm β, e.apply_symm_apply β⟩
  have hnz : |QuadraticAlgebra.norm z| = (p : ℤ) ^ n := by
    have h := congrArg (fun m : ℕ => (m : ℤ)) hnormβ
    rw [Int.natCast_natAbs, Nat.cast_pow] at h
    rw [← Algebra.norm_quadraticAlgebra_apply, ← Algebra.norm_eq_of_algEquiv e]
    exact h
  have hdivz : ∀ (m : ℕ) (w : QuadraticAlgebra ℤ k 1),
      z ^ m ≠ (p : QuadraticAlgebra ℤ k 1) * w := by
    intro m w hw
    apply hndvd m
    refine ⟨e w, ?_⟩
    rw [← map_pow, hw, map_mul, map_natCast]
  have h4 : ∀ w : QuadraticAlgebra ℤ k 1,
      4 * QuadraticAlgebra.norm w = (2 * w.re + w.im) ^ 2 - d * w.im ^ 2 := by
    intro w
    rw [QuadraticAlgebra.norm_def, hk]
    ring
  rcases hp.eq_two_or_odd' with rfl | hodd
  · have hnz2 : |QuadraticAlgebra.norm z| = (2 : ℤ) ^ n := by exact_mod_cast hnz
    have hnorm : |(2 * z.re + z.im) ^ 2 - d * z.im ^ 2| = ((2 : ℕ) : ℤ) ^ (n + 2) := by
      rw [← h4, abs_mul, hnz2, abs_of_pos (by norm_num : (0 : ℤ) < 4)]
      push_cast
      ring
    have hd2 : ¬ ((2 : ℕ) : ℤ) ∣ d := by
      push_cast
      omega
    refine ⟨Nat.prime_two, n + 2, by omega, _, _,
      isCoprime_of_norm d _ _ 2 (n + 2) Nat.prime_two hnorm hd2 ?_, hnorm⟩
    rintro ⟨-, ⟨b, hb⟩⟩
    have hb' : z.im = 2 * b := by exact_mod_cast hb
    have hN : (2 : ℤ) ∣ QuadraticAlgebra.norm z := by
      rw [← dvd_abs, hnz2]
      exact dvd_pow_self _ hn.ne'
    have hre : (2 : ℤ) ∣ z.re := by
      apply Int.prime_two.dvd_of_dvd_pow (n := 2)
      have hsq' : z.re ^ 2 = QuadraticAlgebra.norm z - 2 * (z.re * b - 2 * k * b * b) := by
        rw [QuadraticAlgebra.norm_def, hb']
        ring
      rw [hsq']
      exact hN.sub (dvd_mul_right _ _)
    obtain ⟨a, ha⟩ := hre
    apply hdivz 1 ⟨a, b⟩
    rw [pow_one]
    ext <;> simp [ha, hb', QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]
  · have hp2 : p ≠ 2 := by
      rintro rfl
      have h := Nat.odd_iff.mp hodd
      omega
    have hpd := not_dvd_of_split d hd hsq K hK s hs p hp (Or.inl hp2) hsplit
    have hNodd : ¬ (2 : ℤ) ∣ QuadraticAlgebra.norm z := by
      intro h
      rw [← dvd_abs, hnz] at h
      have h2p : (2 : ℤ) ∣ (p : ℤ) := Int.prime_two.dvd_of_dvd_pow h
      have h2p' : 2 ∣ p := by exact_mod_cast h2p
      exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p').symm
    obtain ⟨y, hy⟩ := cube_im_two_dvd k z hNodd
    have hnw : |QuadraticAlgebra.norm (z ^ 3)| = (p : ℤ) ^ (n * 3) := by
      rw [map_pow, abs_pow, hnz, ← pow_mul]
    have h4' : 4 * ((z ^ 3).re + y) ^ 2 - 4 * (d * y ^ 2) =
        4 * QuadraticAlgebra.norm (z ^ 3) := by
      rw [h4 (z ^ 3), hy]
      ring
    have hEq : ((z ^ 3).re + y) ^ 2 - d * y ^ 2 = QuadraticAlgebra.norm (z ^ 3) := by
      apply mul_left_cancel₀ (four_ne_zero : (4 : ℤ) ≠ 0)
      rw [← h4']
      ring
    have hnorm : |((z ^ 3).re + y) ^ 2 - d * y ^ 2| = (p : ℤ) ^ (n * 3) := by
      rw [hEq, hnw]
    refine ⟨hp, n * 3, by omega, _, _,
      isCoprime_of_norm d _ _ p (n * 3) hp hnorm hpd ?_, hnorm⟩
    rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    apply hdivz 3 ⟨a - b, 2 * b⟩
    ext
    · simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_natCast,
        QuadraticAlgebra.im_natCast]
      linear_combination ha - hb
    · simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_natCast,
        QuadraticAlgebra.im_natCast]
      linear_combination hy + 2 * hb

private theorem adjoin_coords (d : ℤ) (K : Type*) [Field K] (s : K) (hs : s ^ 2 = d) (u : K)
    (hu : u ∈ Algebra.adjoin ℤ {s}) : ∃ a b : ℤ, u = a + b * s := by
  induction hu using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff.mp hx]
    exact ⟨0, 1, by simp⟩
  | algebraMap r => exact ⟨r, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, b, rfl⟩ := hx
    obtain ⟨c, c', rfl⟩ := hy
    exact ⟨a + c, b + c', by push_cast; ring⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, b, rfl⟩ := hx
    obtain ⟨c, c', rfl⟩ := hy
    exact ⟨a * c + b * c' * d, a * c' + b * c, by
      push_cast
      linear_combination ((b : K) * c') * hs⟩

private theorem two_not_mem (d : ℤ) (hd : 1 < d) (hsq : Squarefree d)
    (K : Type*) [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2) (s : K)
    (hs : s ^ 2 = d) (h5 : d % 8 = 5)
    (hunit : ∀ u : (NumberField.RingOfIntegers K)ˣ,
      ((u : NumberField.RingOfIntegers K) : K) ∈ Algebra.adjoin ℤ {s}) :
    2 ∉ strictPrimitivePrimes d := by
  rintro ⟨-, l, hl, x, y, hxy, hnorm⟩
  have hnorm2 : |x ^ 2 - d * y ^ 2| = (2 : ℤ) ^ l := by exact_mod_cast hnorm
  have hN2 : (2 : ℤ) ∣ x ^ 2 - d * y ^ 2 := by
    rw [← dvd_abs, hnorm2]
    exact dvd_pow_self _ hl.ne'
  have hcast : ∀ t r : ℤ, (t : ZMod 8) = (r : ZMod 8) ↔ t % 8 = r % 8 := by
    intro t r
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
    push_cast
    omega
  have hd8 : (d : ZMod 8) = 5 := by
    have h := (hcast d 5).mpr (by omega)
    simpa using h
  have key : ∀ X Y : ZMod 8, 4 * (X ^ 2 - 5 * Y ^ 2) = 0 → ¬ (4 * X = 0 ∧ 4 * Y = 0) →
      X ^ 2 - 5 * Y ^ 2 = 4 ∧ 4 * X ≠ 0 ∧ 4 * Y ≠ 0 := by decide
  have hzero : ∀ t : ℤ, 4 * (t : ZMod 8) = 0 ↔ (2 : ℤ) ∣ t := by
    intro t
    have h := hcast (4 * t) 0
    push_cast at h
    rw [h]
    omega
  have h1 : 4 * ((x : ZMod 8) ^ 2 - 5 * (y : ZMod 8) ^ 2) = 0 := by
    rw [← hd8]
    have h := (hzero (x ^ 2 - d * y ^ 2)).mpr hN2
    push_cast at h
    exact h
  have h2 : ¬ (4 * (x : ZMod 8) = 0 ∧ 4 * (y : ZMod 8) = 0) := by
    rintro ⟨hx, hy⟩
    have hx' := (hzero x).mp hx
    have hy' := (hzero y).mp hy
    have hu := hxy.isUnit_of_dvd' hx' (dvd_mul_of_dvd_right hy' d)
    norm_num [Int.isUnit_iff] at hu
  obtain ⟨hN8, hx2, hy2⟩ := key _ _ h1 h2
  have hx2' : ¬ (2 : ℤ) ∣ x := fun h => hx2 ((hzero x).mpr h)
  have hy2' : ¬ (2 : ℤ) ∣ y := fun h => hy2 ((hzero y).mpr h)
  have hNmod : (x ^ 2 - d * y ^ 2) % 8 = 4 := by
    have h := (hcast (x ^ 2 - d * y ^ 2) 4).mp (by push_cast; rw [hd8]; exact hN8)
    omega
  obtain ⟨N, hNdef⟩ : ∃ N, N = x ^ 2 - d * y ^ 2 := ⟨_, rfl⟩
  rw [← hNdef] at hnorm2 hNmod
  have hN4 : N = 4 ∨ N = -4 := by
    rcases Nat.lt_or_ge l 3 with h | h
    · interval_cases l
      · norm_num at hnorm2
        rcases abs_cases N with ⟨h', -⟩ | ⟨h', -⟩ <;> omega
      · norm_num at hnorm2
        rcases abs_cases N with ⟨h', -⟩ | ⟨h', -⟩ <;> omega
    · exfalso
      have h8 : (8 : ℤ) ∣ |N| := by
        rw [hnorm2]
        exact (by norm_num : (8 : ℤ) ∣ 2 ^ 3).trans (pow_dvd_pow 2 h)
      rw [dvd_abs] at h8
      omega
  obtain ⟨k, hk⟩ : ∃ k, d = 1 + 4 * k := ⟨(d - 1) / 4, by omega⟩
  obtain ⟨e, he⟩ := model_one d k hd hsq hk K hK s hs
  obtain ⟨a, ha⟩ : ∃ a, x = 2 * a + y := ⟨(x - y) / 2, by omega⟩
  let z : QuadraticAlgebra ℤ k 1 := ⟨a, y⟩
  have hz4 : 4 * QuadraticAlgebra.norm z = N := by
    rw [QuadraticAlgebra.norm_def, hNdef, ha, hk]
    ring
  have hzu : IsUnit z :=
    QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr (Int.isUnit_iff.mpr (by omega))
  have hmem := hunit (hzu.map e).unit
  rw [IsUnit.unit_spec, he] at hmem
  obtain ⟨c, c', hc⟩ := adjoin_coords d K s hs _ hmem
  have hlin : ((2 * a + y - 2 * c : ℤ) : K) = ((2 * c' - y : ℤ) : K) * s := by
    push_cast
    linear_combination 2 * hc
  have hZ : (2 * a + y - 2 * c) ^ 2 = (2 * c' - y) ^ 2 * d := by
    have hK' : ((2 * a + y - 2 * c : ℤ) : K) ^ 2 = ((2 * c' - y : ℤ) : K) ^ 2 * (d : K) := by
      linear_combination (((2 * a + y - 2 * c : ℤ) : K) + ((2 * c' - y : ℤ) : K) * s) * hlin +
        ((2 * c' - y : ℤ) : K) ^ 2 * hs
    exact_mod_cast hK'
  exact sq_ne_mul_sq d hd hsq _ _ (by omega) hZ

end Helpers

open Classical in
/-- **Vanishing of the strictly primitive exponent.** Let $d$ be an integer and let $S(d)$ be the
set of primes $p$ for which $|x^2 - d y^2| = p^l$ has a strictly primitive integral solution
($x$ and $d y$ coprime) for some integer $l > 0$. Let $l_p$ be the least such $l$ when
$p \in S(d)$, and $l_p = 0$ otherwise. Then $l_p = 0$ for every natural number $p \notin S(d)$,
in particular for every $p$ that is not prime.

Source: Takashi Hirotsu, *General Pell's Equations and Angle Bisectors between Planar Lines with
Rational Slopes*, INTEGERS 24 (2024), Article A111, Notation 2
(`integers-2024-A111-cor-1`). -/
theorem strictPrimitiveExponent_of_not_mem {d : ℤ} {p : ℕ} (hp : p ∉ strictPrimitivePrimes d) :
    strictPrimitiveExponent d p = 0 := by
  simp [strictPrimitiveExponent, hp]

open Classical in
/-- **The strictly primitive exponent is attained.** Let $d$ be an integer and let $S(d)$ be the
set of primes $p$ for which $|x^2 - d y^2| = p^l$ has a strictly primitive integral solution
($x$ and $d y$ coprime) for some integer $l > 0$; for $p \in S(d)$ let $l_p$ be the least such
$l$. Then for every $p \in S(d)$, $l_p > 0$ and $|x^2 - d y^2| = p^{l_p}$ has a strictly
primitive integral solution.

Source: Takashi Hirotsu, *General Pell's Equations and Angle Bisectors between Planar Lines with
Rational Slopes*, INTEGERS 24 (2024), Article A111, Notation 2
(`integers-2024-A111-cor-1`). -/
theorem strictPrimitiveExponent_spec {d : ℤ} {p : ℕ} (hp : p ∈ strictPrimitivePrimes d) :
    0 < strictPrimitiveExponent d p ∧ ∃ x y : ℤ, IsCoprime x (d * y) ∧
      |x ^ 2 - d * y ^ 2| = (p : ℤ) ^ strictPrimitiveExponent d p := by
  have hl : strictPrimitiveExponent d p = Nat.find hp.2 := by simp [strictPrimitiveExponent, hp]
  rw [hl]
  exact Nat.find_spec hp.2

open Classical in
/-- **Minimality of the strictly primitive exponent.** Let $d$ be an integer and let $S(d)$ be the
set of primes $p$ for which $|x^2 - d y^2| = p^l$ has a strictly primitive integral solution
($x$ and $d y$ coprime) for some integer $l > 0$; for $p \in S(d)$ let $l_p$ be the least such
$l$. If $p \in S(d)$ and $l > 0$ is an integer for which $|x^2 - d y^2| = p^l$ has a strictly
primitive integral solution, then $l_p \le l$.

Source: Takashi Hirotsu, *General Pell's Equations and Angle Bisectors between Planar Lines with
Rational Slopes*, INTEGERS 24 (2024), Article A111, Notation 2
(`integers-2024-A111-cor-1`). -/
theorem strictPrimitiveExponent_le {d : ℤ} {p l : ℕ} (hp : p ∈ strictPrimitivePrimes d)
    (hl : 0 < l) (h : ∃ x y : ℤ, IsCoprime x (d * y) ∧ |x ^ 2 - d * y ^ 2| = (p : ℤ) ^ l) :
    strictPrimitiveExponent d p ≤ l := by
  have he : strictPrimitiveExponent d p = Nat.find hp.2 := by simp [strictPrimitiveExponent, hp]
  rw [he]
  exact Nat.find_min' hp.2 ⟨hl, h⟩

/-- **$7$ is a strictly primitive prime for $d = 2$.** The prime $7$ belongs to $S(2)$, the set of
primes $p$ for which $|x^2 - 2 y^2| = p^l$ has a strictly primitive integral solution ($x$ and
$2 y$ coprime) for some integer $l > 0$. A witness is $3^2 - 2 \cdot 1^2 = 7$.

Source: Takashi Hirotsu, *General Pell's Equations and Angle Bisectors between Planar Lines with
Rational Slopes*, INTEGERS 24 (2024), Article A111, Notation 2
(`integers-2024-A111-thm-8`). -/
theorem seven_mem_strictPrimitivePrimes_two : 7 ∈ strictPrimitivePrimes 2 :=
  ⟨by decide, 1, by norm_num, 3, 1, ⟨1, -1, by norm_num⟩, by norm_num⟩

open Classical in
/-- **The strictly primitive exponent of 7 for d = 2.** For $d = 2$ and $p = 7$, the strictly
primitive exponent $l_7$ equals $1$: the least integer $l > 0$ such that $|x^2 - 2 y^2| = 7^l$ has
an integral solution with $x$ and $2 y$ coprime exists and equals $1$.

Source: Takashi Hirotsu, *General Pell's Equations and Angle Bisectors between Planar Lines with
Rational Slopes*, INTEGERS 24 (2024), Article A111, Notation 2
(`integers-2024-A111-cor-1`). -/
theorem strictPrimitiveExponent_two_seven : strictPrimitiveExponent 2 7 = 1 := by
  have hp := seven_mem_strictPrimitivePrimes_two
  have hl : strictPrimitiveExponent 2 7 = Nat.find hp.2 := by
    simp only [strictPrimitiveExponent, hp, dite_true]
  rw [hl]
  have h1 := (Nat.find_spec hp.2).1
  have h2 : Nat.find hp.2 ≤ 1 :=
    Nat.find_min' hp.2 ⟨Nat.one_pos, 3, 1, ⟨1, -1, by norm_num⟩, by norm_num⟩
  exact Nat.le_antisymm h2 (Nat.succ_le_of_lt h1)

/-- **Strictly primitive primes are the split primes.** Let $d > 1$ be a square-free integer, let
$K$ be any number field of degree $2$ over $\mathbb{Q}$ containing an element $s$ with $s^2 = d$,
and let $\mathcal{O}_K$ be its ring of integers. Suppose that $d \equiv 1 \pmod 8$, or that
$d \equiv 5 \pmod 8$ and every unit of $\mathcal{O}_K$ lies in $\mathbb{Z}[s]$, or that
$d \equiv 2 \pmod 4$. Then $S(d)$, the set of primes $p$ for which $|x^2 - d y^2| = p^l$ has an
integral solution with $x$ and $d y$ coprime for some integer $l > 0$, is the set of primes $p$
that split in $K$, that is, for which exactly two prime ideals of $\mathcal{O}_K$ lie over
$p\mathbb{Z}$.

Every unit of $\mathcal{O}_K$ lies in $\mathbb{Z}[s]$ exactly when the fundamental unit $\eta$ of
$K$ does, since the units are $\pm \eta^n$. The source also lists $d \equiv 3 \pmod 4$, where the
statement fails: $2 \in S(3)$ because $|1^2 - 3 \cdot 1^2| = 2$, but $2$ ramifies in
$\mathbb{Q}(\sqrt{3})$.

Source: Takashi Hirotsu, *General Pell's Equations and Angle Bisectors between Planar Lines with
Rational Slopes*, INTEGERS 24 (2024), Article A111, Theorem 8(a)
(`integers-2024-A111-thm-8`). -/
public theorem strictPrimitivePrimes_eq_split (d : ℤ) (hd : 1 < d) (hsq : Squarefree d)
    (K : Type*) [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2) (s : K) (hs : s ^ 2 = d)
    (hcase : d % 8 = 1 ∨ (d % 8 = 5 ∧ ∀ u : (NumberField.RingOfIntegers K)ˣ,
      ((u : NumberField.RingOfIntegers K) : K) ∈ Algebra.adjoin ℤ {s}) ∨ d % 4 = 2) :
    strictPrimitivePrimes d =
      {p : ℕ | p.Prime ∧
        ((Ideal.span {(p : ℤ)}).primesOver (NumberField.RingOfIntegers K)).ncard = 2}
    := by
  ext p
  constructor
  · intro hp
    refine ⟨hp.1, ?_⟩
    have hfwd : p ≠ 2 ∨ d % 8 = 1 ∨ d % 4 = 2 →
        ((Ideal.span {(p : ℤ)}).primesOver (NumberField.RingOfIntegers K)).ncard = 2 := by
      intro h2
      obtain ⟨l, hl, x, y, hxy, hnorm⟩ := hp.2
      apply (exists_strictlyPrimitive_dvd_iff_split d hd hsq K hK s hs p hp.1 h2).mp
      refine ⟨x, y, hxy, (dvd_abs _ _).mp ?_⟩
      rw [hnorm]
      exact dvd_pow_self _ hl.ne'
    rcases hcase with h | ⟨h5, hunit⟩ | h
    · exact hfwd (Or.inr (Or.inl h))
    · by_cases hp2 : p = 2
      · subst hp2
        exact absurd hp (two_not_mem d hd hsq K hK s hs h5 hunit)
      · exact hfwd (Or.inl hp2)
    · exact hfwd (Or.inr (Or.inr h))
  · rintro ⟨hp, hsplit⟩
    rcases hcase with h | ⟨h5, -⟩ | h
    · obtain ⟨k, hk⟩ : ∃ k, d = 1 + 4 * k := ⟨(d - 1) / 4, by omega⟩
      exact mem_of_split_one d k hd hsq hk K hK s hs p hp hsplit
    · obtain ⟨k, hk⟩ : ∃ k, d = 1 + 4 * k := ⟨(d - 1) / 4, by omega⟩
      exact mem_of_split_one d k hd hsq hk K hK s hs p hp hsplit
    · exact mem_of_split_two d hd hsq h K hK s hs p hp hsplit

end

end MetaMathlibExt
