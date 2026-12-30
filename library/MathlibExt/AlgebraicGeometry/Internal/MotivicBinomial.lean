/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.EraseLead
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.FieldTheory.KummerPolynomial
public import Mathlib.RingTheory.Localization.NumDen
import Mathlib.Tactic.Ring

/-!
# A binomial relation over a domain

A relation `s * X^n = h` need not be monic and the coefficient ring need not have unique
factorisation. Regularity of `h` modulo `s` lets one cancel the factor introduced by each
step of polynomial division.
-/

@[expose] public section

namespace MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal

open Polynomial

variable {A B : Type} [CommRing A] [IsDomain A] [CommRing B] {s h : A} {n : ℕ}

private theorem cancel_binomial (hs : s ≠ 0) (hr : ∀ x : A, s ∣ h * x → s ∣ x)
    {p : A[X]} (hd : C s * X ^ n - C h ∣ C s * p) : C s * X ^ n - C h ∣ p := by
  obtain ⟨q, hq⟩ := hd
  have hdiv : C s ∣ C h * q := by
    use X ^ n * q - p
    rw [mul_sub, hq]
    ring
  have hq' : C s ∣ q := by
    rw [C_dvd_iff_dvd_coeff] at hdiv ⊢
    intro i
    apply hr
    simpa only [coeff_C_mul] using hdiv i
  obtain ⟨r, rfl⟩ := hq'
  refine ⟨r, mul_left_cancel₀ (C_ne_zero.mpr hs) ?_⟩
  rw [hq]
  ring

/-- The binomial generates the kernel when there is no lower-degree relation and the
constant coefficient acts injectively modulo the leading coefficient. -/
theorem binomial_dvd_of_eval (hs : s ≠ 0) (hr : ∀ x : A, s ∣ h * x → s ∣ x)
    (hn : 0 < n) (f : A[X] →+* B) (hf : f (C s * X ^ n - C h) = 0)
    (hl : ∀ q : A[X], q.natDegree < n → f q = 0 → q = 0)
    (p : A[X]) (hp : f p = 0) : C s * X ^ n - C h ∣ p := by
  induction p using WellFounded.induction (measure (fun q : A[X] => q.natDegree)).wf with
  | h p ih =>
    by_cases hdeg : p.natDegree < n
    · rw [hl p hdeg hp]; exact dvd_zero _
    let m := p.natDegree - n
    let q := C p.leadingCoeff * X ^ m
    let r := C s * p.eraseLead + C h * q
    have he : C s * p = r + (C s * X ^ n - C h) * q := by
      have ht : X ^ n * q = C p.leadingCoeff * X ^ p.natDegree := by
        dsimp only [q]
        rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le (not_lt.mp hdeg)]
      calc
        C s * p = C s * (p.eraseLead + C p.leadingCoeff * X ^ p.natDegree) :=
          congrArg (C s * ·) p.eraseLead_add_C_mul_X_pow.symm
        _ = _ := by rw [← ht]; dsimp only [r]; ring
    have hfr : f r = 0 := by
      have h := congrArg f he
      simpa only [map_add, map_mul, hf, hp, zero_mul, mul_zero, add_zero] using h.symm
    have hlt : r.natDegree < p.natDegree := by
      apply lt_of_le_of_lt (natDegree_add_le ..)
      rw [max_lt_iff]
      constructor
      · apply lt_of_le_of_lt (natDegree_C_mul_le ..)
        exact lt_of_le_of_lt (eraseLead_natDegree_le p) (by omega)
      · apply lt_of_le_of_lt (natDegree_C_mul_le ..)
        apply lt_of_le_of_lt (natDegree_C_mul_le ..)
        rw [natDegree_X_pow]
        dsimp only [m]
        omega
    apply cancel_binomial hs hr
    rw [he]
    exact dvd_add (ih r hlt hfr) (dvd_mul_right _ _)

/-- For prime `n`, suppose `s ≠ 0`, `h` is regular modulo `s` and `i : A →+* K` is injective. If
`i h / i s` is not an `n`-th power in `K`, then `s Xⁿ - h` generates a prime ideal. -/
private theorem binomial_prime {K : Type} [Field K] (i : A →+* K) (hi : Function.Injective i)
    (hs : s ≠ 0) (hr : ∀ x : A, s ∣ h * x → s ∣ x) (hn : n.Prime)
    (hp : ∀ z : K, z ^ n ≠ i h / i s) : (Ideal.span {C s * X ^ n - C h}).IsPrime := by
  let g := X ^ n - C (i h / i s)
  let I := Ideal.span ({g} : Set K[X])
  have hI : I.IsPrime := Ideal.span_singleton_prime
    (X_pow_sub_C_ne_zero hn.pos _) |>.mpr (irreducible_X_pow_sub_C_of_prime hn hp).prime
  let f := (Ideal.Quotient.mk I).comp (mapRingHom i)
  have hker (p : A[X]) : f p = 0 ↔ g ∣ p.map i := by
    change Ideal.Quotient.mk I (p.map i) = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  have hf : f (C s * X ^ n - C h) = 0 := by
    rw [hker, Polynomial.map_sub, Polynomial.map_mul, map_C, Polynomial.map_pow, map_X, map_C]
    refine ⟨C (i s), ?_⟩
    unfold g
    rw [sub_mul, ← map_mul, div_mul_cancel₀ _ ((map_ne_zero_iff _ hi).mpr hs), mul_comm]
  have hl : ∀ p : A[X], p.natDegree < n → f p = 0 → p = 0 := by
    intro p hd he
    by_contra hne
    have hab := natDegree_le_of_dvd ((hker p).mp he) (mt (Polynomial.map_eq_zero_iff hi).mp hne)
    rw [show g = _ from rfl, natDegree_X_pow_sub_C, natDegree_map_eq_of_injective hi] at hab
    exact hd.not_ge hab
  have he : Ideal.span {C s * X ^ n - C h} = RingHom.ker f := by
    refine le_antisymm (by rw [Ideal.span_singleton_le_iff_mem]; exact hf) ?_
    intro p hmem
    exact Ideal.mem_span_singleton.mpr (binomial_dvd_of_eval hs hr hn.pos f hf hl p hmem)
  rw [he]
  exact RingHom.ker_isPrime f

/-- In a unique factorisation domain, if a prime divides `s` exactly once and does not divide `h`,
then `h/s` is not an `n`-th power in the fraction field for `n ≥ 2`. -/
theorem ne_power_of_simple_pole [UniqueFactorizationMonoid A] {K : Type} [Field K]
    [Algebra A K] [IsFractionRing A K] {t : A} (ht : Prime t) (hh : ¬ t ∣ h)
    (hs : t ∣ s) (hs' : ¬ t ^ 2 ∣ s) (hn : 2 ≤ n) (z : K) :
    z ^ n ≠ algebraMap A K h / algebraMap A K s := by
  intro hz
  let i := algebraMap A K
  let p := IsFractionRing.num A z
  let q := (IsFractionRing.den A z : A)
  have hne : i s ≠ 0 := (map_ne_zero_iff i (IsFractionRing.injective _ _)).mpr
    (fun e => hs' (e.symm ▸ dvd_zero _))
  have he : z * i q = i p := (IsFractionRing.num_mul_den_eq_num_iff_eq (A := A)).mpr rfl
  have heq : s * p ^ n = h * q ^ n := by
    apply IsFractionRing.injective A K
    change i (s * p ^ n) = i (h * q ^ n)
    rw [map_mul, map_mul, map_pow, map_pow, ← he, mul_pow, ← mul_assoc, mul_comm (i s),
      (eq_div_iff hne).mp hz]
  have htq : t ∣ q := by
    have hd : t ∣ h * q ^ n := heq ▸ dvd_mul_of_dvd_left hs _
    exact ht.dvd_of_dvd_pow ((ht.dvd_or_dvd hd).resolve_left hh)
  have htp : ¬ t ∣ p := fun hp => ht.not_isUnit (IsFractionRing.num_den_reduced A z hp htq)
  have hd : t ^ 2 ∣ s * p ^ n := by
    rw [heq]
    exact dvd_mul_of_dvd_right ((pow_dvd_pow_of_dvd htq 2).trans (pow_dvd_pow q hn)) _
  obtain ⟨r, rfl⟩ := hs
  rw [pow_two, mul_assoc, mul_dvd_mul_iff_left ht.ne_zero] at hd
  have hr := (ht.dvd_or_dvd hd).resolve_right (mt ht.dvd_of_dvd_pow htp)
  exact hs' (by rw [pow_two]; exact mul_dvd_mul_left t hr)

/-- For monic `s` with a simple zero at the origin, nonzero `h` and prime `n`, the ideal
of `s(t) Xⁿ - h` is prime over a domain, even in characteristic `n`. -/
theorem twisted_binomial_prime (s : A[X]) (hs : s.Monic) (h₀ : s.coeff 0 = 0)
    (h₁ : s.coeff 1 ≠ 0) (hh : h ≠ 0) (hn : n.Prime) :
    (Ideal.span {C s * X ^ n - C (C h)}).IsPrime := by
  let K := FractionRing A
  let j := algebraMap A K
  let i := (algebraMap (Polynomial K) (FractionRing (Polynomial K))).comp (mapRingHom j)
  have hj : Function.Injective j := IsFractionRing.injective _ _
  have hi : Function.Injective i :=
    (IsFractionRing.injective (Polynomial K) _).comp (Polynomial.map_injective j hj)
  apply binomial_prime i hi hs.ne_zero _ hn
  · intro z
    apply ne_power_of_simple_pole (t := (X : Polynomial K)) prime_X _ _ _ hn.two_le z
    · change ¬ X ∣ (C h).map j
      rw [map_C, X_dvd_iff, coeff_C_zero]
      exact (map_ne_zero_iff j hj).mpr hh
    · change X ∣ s.map j
      rw [X_dvd_iff, coeff_map, h₀, map_zero]
    · change ¬ X ^ 2 ∣ s.map j
      intro hd
      have he := X_pow_dvd_iff.mp hd 1 (by decide)
      rw [coeff_map, map_eq_zero_iff j hj] at he
      exact h₁ he
  · intro p hp
    rw [← modByMonic_eq_zero_iff_dvd hs, ← smul_eq_C_mul, smul_modByMonic,
      smul_eq_C_mul] at hp
    exact (modByMonic_eq_zero_iff_dvd hs).mp ((mul_eq_zero.mp hp).resolve_left (C_ne_zero.mpr hh))

end MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal
