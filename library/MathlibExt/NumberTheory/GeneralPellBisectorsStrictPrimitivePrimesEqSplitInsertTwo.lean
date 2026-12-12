/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GeneralPellBisectorsStrictPrimitiveExponentLeClassNumber
import Mathlib.Algebra.QuadraticAlgebra.Int
import Mathlib.RingTheory.QuadraticAlgebra
import Mathlib.RingTheory.Ideal.Int
import MathlibExt.NumberTheory.NumberField.QuadraticUnitsModConductor
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.GeneralPellBisectorsExistsStrictlyPrimitiveDvdIffSplit


/-!
# Strictly primitive primes are 2 and the split primes

For a squarefree integer `d > 1` with `d % 8 = 5`, a quadratic number field containing a
square root `s` of `d`, and a unit of its ring of integers outside `ℤ[s]`, the strictly
primitive primes are `2` together with the split primes. The outside unit gives the
representation of a power of `2`. For odd split primes, a principal ideal power gives a
generator whose cube has integral coordinates in `ℤ[s]`.

Source: Takashi Hirotsu, *General Pell's Equations and Angle Bisectors between Planar Lines with
Rational Slopes*, INTEGERS 24 (2024), Article A111, Theorem 8(b).
-/

namespace MetaMathlibExt

@[expose] public section

private theorem integral_equivalence (a b : ℤ)
    (hfund : Int.IsFundamentalDiscr (QuadraticAlgebra.discr a b))
    (hdisc : ¬ IsSquare (QuadraticAlgebra.discr (a : ℚ) (b : ℚ)))
    (K : Type*) [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (t : K) (ht : t * t = (a : ℚ) • (1 : K) + (b : ℚ) • t) :
    ∃ e : QuadraticAlgebra ℤ a b ≃ₐ[ℤ] NumberField.RingOfIntegers K,
      ∀ z, ((e z : NumberField.RingOfIntegers K) : K) = (z.re : K) + (z.im : K) * t := by
  let : Fact (¬ IsSquare (QuadraticAlgebra.discr (a : ℚ) (b : ℚ))) := ⟨hdisc⟩
  let f : QuadraticAlgebra ℚ (a : ℚ) (b : ℚ) →ₐ[ℚ] K := QuadraticAlgebra.lift ⟨t, ht⟩
  have hf : Function.Surjective f := by
    change Function.Surjective f.toLinearMap
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj f.injective, QuadraticAlgebra.finrank_eq_two, hK]
  let e := AlgEquiv.ofBijective f ⟨f.injective, hf⟩
  let E : QuadraticAlgebra ℤ a b ≃ₐ[ℤ] NumberField.RingOfIntegers K :=
    (QuadraticAlgebra.Int.algEquivIntegralClosure hfund).trans
      (e.restrictScalars ℤ).mapIntegralClosure
  refine ⟨E, ?_⟩
  intro z
  change f (QuadraticAlgebra.Int.algEquivIntegralClosure hfund z) = _
  rw [QuadraticAlgebra.Int.coe_algEquivIntegralClosure_apply]
  dsimp [f, QuadraticAlgebra.lift]
  simp [Algebra.smul_def]

private theorem half_integral_coordinates (d k : ℤ) (hd : 1 < d) (hsq : Squarefree d)
    (hk : d = 1 + 4 * k) (K : Type*) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (s : K) (hs : s ^ 2 = d) :
    ∃ e : QuadraticAlgebra ℤ k 1 ≃ₐ[ℤ] NumberField.RingOfIntegers K,
      ∀ z, ((e z : NumberField.RingOfIntegers K) : K) =
        (z.re : K) + (z.im : K) * ((1 + s) / 2) := by
  have hdisc : ¬ IsSquare (QuadraticAlgebra.discr (k : ℚ) (1 : ℚ)) := by
    intro h
    have hdsq : IsSquare (d : ℚ) := by
      simpa [QuadraticAlgebra.discr_def, hk] using h
    obtain ⟨z, hz⟩ := Rat.isSquare_intCast_iff.mp hdsq
    have hu : IsUnit z := hsq z ⟨1, by simp [hz]⟩
    rcases Int.isUnit_iff.mp hu with h | h <;> simp [h] at hz <;> omega
  have hroot : ((1 + s) / 2) * ((1 + s) / 2) =
      (k : ℚ) • (1 : K) + (1 : ℚ) • ((1 + s) / 2) := by
    simp only [Algebra.smul_def, map_one, one_mul, map_intCast]
    have hsk : s ^ 2 = 1 + 4 * (k : K) := by rw [hs, hk]; push_cast; rfl
    linear_combination hsk / 4
  have hfund : Int.IsFundamentalDiscr (QuadraticAlgebra.discr k 1) := by
    simp only [QuadraticAlgebra.discr_def, one_pow]
    rw [add_comm]
    apply Int.isFundamentalDiscr_four_mul_add_one.mpr
    simpa [hk, add_comm] using hsq
  exact integral_equivalence k 1 hfund (by simpa using hdisc) K hK ((1 + s) / 2)
    (by simpa using hroot)

private theorem primitive_of_prime_power (d x y : ℤ) (p l : ℕ) (hp : p.Prime)
    (hnorm : |x ^ 2 - d * y ^ 2| = (p : ℤ) ^ l) (hpd : ¬ (p : ℤ) ∣ d)
    (hxy : ¬ (p : ℤ) ∣ x ∨ ¬ (p : ℤ) ∣ y) : IsCoprime x (d * y) := by
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  apply Nat.coprime_of_dvd
  intro q hq hqx hqdy
  rw [← Int.natCast_dvd] at hqx hqdy
  have hqZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have hn : (q : ℤ) ∣ x ^ 2 - d * y ^ 2 :=
    (dvd_pow hqx two_ne_zero).sub (by simpa [pow_two, mul_assoc] using hqdy.mul_right y)
  have hqp : (q : ℤ) ∣ (p : ℤ) := hqZ.dvd_of_dvd_pow (by rwa [← hnorm, dvd_abs])
  have hqp' : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp
    (Int.natCast_dvd_natCast.mp hqp)
  subst q
  have hpy : (p : ℤ) ∣ y := (Nat.prime_iff_prime_int.mp hp).dvd_mul.mp hqdy |>.resolve_left hpd
  rcases hxy with hx | hy
  · exact hx hqx
  · exact hy hpy

private theorem cube_im_even (k : ℤ) (hk : k % 2 = 1) (z : QuadraticAlgebra ℤ k 1) :
    Even (z ^ 3).im := by
  have hi : (z ^ 3).im = z.im * (3 * z.re ^ 2 + 3 * z.re * z.im + (k + 1) * z.im ^ 2) := by
    simp [pow_succ, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_mul]
    ring
  apply even_iff_two_dvd.mpr
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
  rw [hi]
  have hk2 : (k : ZMod 2) = 1 := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (k - 1) 2).mpr (by omega)
    exact sub_eq_zero.mp (by simpa using h)
  have hm : ∀ a b : ZMod 2, b * (3 * a ^ 2 + 3 * a * b + (1 + 1) * b ^ 2) = 0 := by decide
  push_cast
  rw [hk2]
  exact hm _ _

private theorem two_mem (d : ℤ) (hd : 1 < d) (hsq : Squarefree d)
    (K : Type*) [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (s : K) (hs : s ^ 2 = d) (h5 : d % 8 = 5)
    (hη : ∃ u : (NumberField.RingOfIntegers K)ˣ,
      ((u : NumberField.RingOfIntegers K) : K) ∉ Algebra.adjoin ℤ {s}) :
    2 ∈ strictPrimitivePrimes d := by
  let k := (d - 1) / 4
  have hk : d = 1 + 4 * k := by dsimp [k]; omega
  obtain ⟨e, he⟩ := half_integral_coordinates d k hd hsq hk K hK s hs
  obtain ⟨u, hu⟩ := hη
  let z := e.symm (u : NumberField.RingOfIntegers K)
  have hz : ((u : NumberField.RingOfIntegers K) : K) =
      (z.re : K) + (z.im : K) * ((1 + s) / 2) := by
    simpa [z] using he z
  have hb : ¬ Even z.im := by
    rintro ⟨b, hb⟩
    apply hu
    have hform : ((u : NumberField.RingOfIntegers K) : K) =
        ((z.re + b : ℤ) : K) + (b : K) * s := by
      rw [hz, hb]
      push_cast
      ring
    rw [hform]
    exact (Algebra.adjoin ℤ {s}).add_mem
      ((Algebra.adjoin ℤ {s}).algebraMap_mem (z.re + b))
      ((Algebra.adjoin ℤ {s}).mul_mem
        ((Algebra.adjoin ℤ {s}).algebraMap_mem b) (Algebra.subset_adjoin (by simp)))
  have hn : |QuadraticAlgebra.norm z| = 1 := by
    have hunit : IsUnit z := u.isUnit.map e.symm.toRingHom
    rcases Int.isUnit_iff.mp (QuadraticAlgebra.isUnit_iff_norm_isUnit.mp hunit) with h | h
    · simp [h]
    · simp [h]
  have hnorm : |(2 * z.re + z.im) ^ 2 - d * z.im ^ 2| = (2 : ℤ) ^ 2 := by
    have hf : 4 * QuadraticAlgebra.norm z = (2 * z.re + z.im) ^ 2 - d * z.im ^ 2 := by
      simpa [QuadraticAlgebra.trace_def, QuadraticAlgebra.discr_def, hk] using
        QuadraticAlgebra.four_mul_norm_eq z
    rw [← hf, abs_mul, hn]
    norm_num
  have hpd : ¬ (2 : ℤ) ∣ d := by
    intro h
    have := Int.emod_eq_zero_of_dvd h
    omega
  have hx : ¬ (2 : ℤ) ∣ 2 * z.re + z.im := by
    intro h
    apply hb
    apply even_iff_two_dvd.mpr
    have hsub := h.sub (dvd_mul_right 2 z.re)
    simpa using hsub
  exact ⟨Nat.prime_two, 2, by norm_num, 2 * z.re + z.im, z.im,
    primitive_of_prime_power d _ _ 2 2 Nat.prime_two hnorm hpd (Or.inl hx), hnorm⟩

open UniqueFactorizationMonoid in
private theorem split_ideals (K : Type*) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (p : ℕ) (hp : p.Prime)
    (hsplit : ((Ideal.span {(p : ℤ)}).primesOver (integralClosure ℤ K)).ncard = 2) :
    ∃ P Q : Ideal (integralClosure ℤ K), P ≠ Q ∧
      P ∈ (Ideal.span {(p : ℤ)}).primesOver (integralClosure ℤ K) ∧
      Q ∈ (Ideal.span {(p : ℤ)}).primesOver (integralClosure ℤ K) ∧
      Ideal.absNorm P = p := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  have hne : Ideal.span {(p : ℤ)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hp.ne_zero
  have hmap : (Ideal.span {(p : ℤ)}).map (algebraMap ℤ (integralClosure ℤ K)) =
      Ideal.span {(p : integralClosure ℤ K)} := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have hmem : ∀ P : Ideal (integralClosure ℤ K),
      P ∈ (Ideal.span {(p : ℤ)}).primesOver (integralClosure ℤ K) ↔
        P ∈ normalizedFactors (Ideal.span {(p : integralClosure ℤ K)}) := by
    intro P
    rw [Ideal.mem_primesOver_iff_mem_normalizedFactors _ hne, hmap]
  rcases NumberField.normalizedFactors_span_natCast_of_finrank_eq_two hK hp with
    ⟨P, Q, hPQ, hF, hP, _⟩ | ⟨P, hF, _⟩ | ⟨P, hF, _⟩
  · exact ⟨P, Q, hPQ, (hmem P).mpr (by simp [hF]), (hmem Q).mpr (by simp [hF]), hP⟩
  · have hset : (Ideal.span {(p : ℤ)}).primesOver (integralClosure ℤ K) = {P} := by
      ext Q
      simp [hmem, hF]
    simp [hset] at hsplit
  · have hset : (Ideal.span {(p : ℤ)}).primesOver (integralClosure ℤ K) = {P} := by
      ext Q
      simp [hmem, hF]
    simp [hset] at hsplit

open scoped nonZeroDivisors in
private theorem odd_split_mem (d : ℤ) (hd : 1 < d) (hsq : Squarefree d)
    (K : Type*) [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (s : K) (hs : s ^ 2 = d) (h5 : d % 8 = 5) (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hsplit : ((Ideal.span {(p : ℤ)}).primesOver (NumberField.RingOfIntegers K)).ncard = 2) :
    p ∈ strictPrimitivePrimes d := by
  classical
  obtain ⟨x₀, y₀, hcop₀, hdiv₀⟩ :=
    (exists_strictlyPrimitive_dvd_iff_split d hd hsq K hK s hs p hp (Or.inl hp2)).mpr hsplit
  have hpd : ¬ (p : ℤ) ∣ d := by
    intro h
    have hx : (p : ℤ) ∣ x₀ ^ 2 := by
      have hsum := hdiv₀.add (h.mul_right (y₀ ^ 2))
      simpa using hsum
    exact (Nat.prime_iff_prime_int.mp hp).not_isUnit
      (hcop₀.isUnit_of_dvd' ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hx) (h.mul_right y₀))
  let k := (d - 1) / 4
  have hk : d = 1 + 4 * k := by dsimp [k]; omega
  have hk2 : k % 2 = 1 := by dsimp [k]; omega
  obtain ⟨e, he⟩ := half_integral_coordinates d k hd hsq hk K hK s hs
  have hI : ∃ P Q : Ideal (NumberField.RingOfIntegers K), P ≠ Q ∧
      P ∈ (Ideal.span {(p : ℤ)}).primesOver (NumberField.RingOfIntegers K) ∧
      Q ∈ (Ideal.span {(p : ℤ)}).primesOver (NumberField.RingOfIntegers K) ∧
      Ideal.absNorm P = p := split_ideals K hK p hp hsplit
  obtain ⟨P, Q, hPQ, hP, hQ, hNP⟩ := hI
  let : Fact p.Prime := ⟨hp⟩
  let : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  let : Q.IsPrime := hQ.1
  let : Q.LiesOver (Ideal.span {(p : ℤ)}) := hQ.2
  have hPmax : P.IsMaximal := Ideal.isMaximal_of_mem_primesOver hP
  have hP0 : P ≠ 0 := by
    intro h
    have hnorm := hNP
    simp only [h, map_zero] at hnorm
    exact hp.ne_zero hnorm.symm
  let J : (Ideal (NumberField.RingOfIntegers K))⁰ := ⟨P, mem_nonZeroDivisors_of_ne_zero hP0⟩
  let n := orderOf (ClassGroup.mk0 J)
  have hn : 0 < n := orderOf_pos _
  have hprincipal : (P ^ n).IsPrincipal := by
    apply (ClassGroup.mk0_eq_one_iff (pow_mem J.2 n)).mp
    change ClassGroup.mk0 (J ^ n) = 1
    rw [map_pow]
    exact pow_orderOf_eq_one _
  let := hprincipal
  obtain ⟨β, hβ⟩ := Submodule.IsPrincipal.principal (P ^ n)
  have hβ' : P ^ n = Ideal.span {β} := hβ
  have hnormβ : (Algebra.norm ℤ β).natAbs = p ^ n := by
    rw [← Ideal.absNorm_span_singleton, ← hβ', map_pow, hNP]
  let z := e.symm β
  let w := z ^ 3
  obtain ⟨y, hy⟩ := cube_im_even k hk2 z
  have hy' : w.im = y + y := hy
  have hnz : |QuadraticAlgebra.norm z| = (p : ℤ) ^ n := by
    have h := congrArg (fun m : ℕ => (m : ℤ)) hnormβ
    rw [Int.natCast_natAbs, Nat.cast_pow] at h
    rw [← Algebra.norm_quadraticAlgebra_apply, ← Algebra.norm_eq_of_algEquiv e]
    simpa [z] using h
  have hnw : |QuadraticAlgebra.norm w| = (p : ℤ) ^ (n * 3) := by
    dsimp [w]
    rw [map_pow, abs_pow, hnz, ← pow_mul]
  have hnorm : |(w.re + y) ^ 2 - d * y ^ 2| = (p : ℤ) ^ (n * 3) := by
    have hf := QuadraticAlgebra.four_mul_norm_eq w
    simp only [QuadraticAlgebra.trace_def, QuadraticAlgebra.discr_def, one_pow, one_mul] at hf
    rw [hy'] at hf
    have hEq : (w.re + y) ^ 2 - d * y ^ 2 = QuadraticAlgebra.norm w := by
      rw [hk]
      nlinarith only [hf]
    rw [hEq, hnw]
  have hxy : ¬ (p : ℤ) ∣ w.re + y ∨ ¬ (p : ℤ) ∣ y := by
    by_contra h
    push Not at h
    obtain ⟨a, ha⟩ := h.1
    obtain ⟨b, hb⟩ := h.2
    have hwdiv : (p : QuadraticAlgebra ℤ k 1) ∣ w := by
      refine ⟨⟨a - b, 2 * b⟩, ?_⟩
      ext <;> simp
      · linear_combination ha - hb
      · linear_combination hy' + 2 * hb
    have hβdiv : (p : NumberField.RingOfIntegers K) ∣ β ^ 3 := by
      obtain ⟨v, hv⟩ := hwdiv
      refine ⟨e v, ?_⟩
      have h := congrArg e hv
      simpa [w, z] using h
    have hpQ : (p : NumberField.RingOfIntegers K) ∈ Q := by
      simpa using (Ideal.mem_of_liesOver Q (Ideal.span {(p : ℤ)}) (p : ℤ)).mp
        (Ideal.subset_span (by simp))
    have hβQ : β ∈ Q := hQ.1.mem_of_pow_mem 3
      (by obtain ⟨v, hv⟩ := hβdiv; rw [hv]; exact Q.mul_mem_right v hpQ)
    have hle : P ^ n ≤ Q := by
      rw [hβ']
      exact Ideal.span_le.mpr (by simpa using hβQ)
    exact hPQ (hPmax.eq_of_le hQ.1.ne_top (Ideal.IsPrime.le_of_pow_le hle))
  exact ⟨hp, n * 3, by omega, w.re + y, y,
    primitive_of_prime_power d _ _ p (n * 3) hp hnorm hpd hxy, hnorm⟩

/-- **Strictly primitive primes are 2 and the split primes.** Let $d > 1$ be a square-free
integer, let $K$ be any number field of degree $2$ over $\mathbb{Q}$ containing an element $s$
with $s^2 = d$, and let $\mathcal{O}_K$ be its ring of integers. Suppose that $d \equiv 5 \pmod 8$
and that some unit of $\mathcal{O}_K$ does not lie in $\mathbb{Z}[s]$ (equivalently, the
fundamental unit of $K$ does not lie in $\mathbb{Z}[s]$). Then $S(d)$, the set of primes $p$ for
which $|x^2 - d y^2| = p^l$ has an integral solution with $x$ and $d y$ coprime for some integer
$l > 0$, consists of $2$ together with the primes $p$ that split in $K$, that is, for which
exactly two prime ideals of $\mathcal{O}_K$ lie over $p\mathbb{Z}$.

Source: Takashi Hirotsu, *General Pell's Equations and Angle Bisectors between Planar Lines with
Rational Slopes*, INTEGERS 24 (2024), Article A111, Theorem 8(b)
(`integers-2024-A111-thm-8`). -/
public theorem strictPrimitivePrimes_eq_split_insert_two (d : ℤ) (hd : 1 < d)
    (hsq : Squarefree d) (K : Type*) [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (s : K) (hs : s ^ 2 = d) (h5 : d % 8 = 5)
    (hη : ∃ u : (NumberField.RingOfIntegers K)ˣ,
      ((u : NumberField.RingOfIntegers K) : K) ∉ Algebra.adjoin ℤ {s}) :
    strictPrimitivePrimes d = insert 2
      {p : ℕ | p.Prime ∧
        ((Ideal.span {(p : ℤ)}).primesOver (NumberField.RingOfIntegers K)).ncard = 2}
    := by
  classical
  ext p
  constructor
  · intro hp
    by_cases hp2 : p = 2
    · exact Set.mem_insert_iff.mpr (Or.inl hp2)
    · refine Set.mem_insert_iff.mpr (Or.inr ⟨hp.1, ?_⟩)
      obtain ⟨l, hl, x, y, hxy, hnorm⟩ := hp.2
      apply (exists_strictlyPrimitive_dvd_iff_split d hd hsq K hK s hs p hp.1 (Or.inl hp2)).mp
      refine ⟨x, y, hxy, (dvd_abs _ _).mp ?_⟩
      rw [hnorm]
      exact dvd_pow_self _ hl.ne'
  · intro hp
    rcases Set.mem_insert_iff.mp hp with hp | hp
    · subst p
      exact two_mem d hd hsq K hK s hs h5 hη
    · by_cases hp2 : p = 2
      · subst p
        exact two_mem d hd hsq K hK s hs h5 hη
      · exact odd_split_mem d hd hsq K hK s hs h5 p hp.1 hp2 hp.2

end

end MetaMathlibExt
