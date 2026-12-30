/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.PointCount
import MathlibExt.AlgebraicGeometry.EllipticCurve.HasseBound
import MathlibExt.AlgebraicGeometry.EllipticCurve.HasseInvariant
import MathlibExt.AlgebraicGeometry.EllipticCurve.LegendreIntegralModel
import MathlibExt.AlgebraicGeometry.EllipticCurve.OrdinaryTraces
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.AlgebraicGeometry.EllipticCurve.ModelsWithJ
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Point counts divisible by four and Ramanujan graphs on two vertices

The forward implication uses the Hasse bound. For the converse, the congruence modulo four
reduces trace realisation to three cases. Trace zero over a field of cardinality three modulo
four follows from an odd character sum. For the other cases we use the Legendre family.

The middle coefficient of `((X - 1) * (X - t)) ^ ((q - 1) / 2)` gives the trace in the field.
Together with rational two-torsion this determines the integer trace up to a quadratic twist.
For ordinary traces we construct a complex multiplier fixing the marked two-torsion points.
The derivative of its integral model controls which coefficients survive reduction modulo p.
For the extremal traces over a quadratic field we instead descend a zero of the middle
coefficient using the multiplication-by-p division polynomials. The constructions and proofs
are derived here.

For ordinary curves over all odd finite fields, Deuring's theorem realizes the trace
$2l-m$ once the congruence excludes multiples of the characteristic.
-/

namespace MetaMathlibExt

open WeierstrassCurve.Affine

@[expose] public section

open Polynomial WeierstrassCurve

private noncomputable def middle {R : Type*} [CommRing R] (n : ℕ) (t : R) : R :=
  (((X - C (1 : R)) * (X - C t)) ^ n).coeff n

private lemma middleDegree {F : Type*} [Field F] (n : ℕ) (t : F) :
    (((X - C (1 : F)) * (X - C t)) ^ n).natDegree ≤ 2 * n := by
  rw [natDegree_pow, mul_comm 2]
  exact Nat.mul_le_mul_left n (natDegree_mul_le.trans
    (Nat.add_le_add (natDegree_X_sub_C_le _) (natDegree_X_sub_C_le _)))

private lemma sum_middle {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (hq : Fintype.card F = 2 * n + 1) (f : F[X]) (hf : f.natDegree ≤ 2 * n) :
    (∑ x : F, x ^ n * f.eval x) = -f.coeff n := by
  classical
  have hn : 0 < n := by have := Fintype.one_lt_card (α := F); omega
  have hunit (i : ℕ) : (∑ x : F, x ^ (n + i)) = if 2 * n ∣ n + i then -1 else 0 := by
    have he := Fintype.sum_of_injective (fun x : Fˣ ↦ (x : F)) Units.val_injective
      (fun x ↦ (x : F) ^ (n + i)) (fun x ↦ x ^ (n + i)) (by
        intro y hy
        by_cases h : y = 0
        · rw [h, zero_pow (by omega : n + i ≠ 0)]
        · exact (hy ⟨Units.mk0 y h, rfl⟩).elim) (fun _ ↦ rfl)
    rw [← he, FiniteField.sum_pow_units, hq, Nat.add_sub_cancel]
  simp_rw [eval_eq_sum_range' (Nat.lt_succ_of_le hf), Finset.mul_sum,
    ← mul_assoc, mul_comm (_ ^ n) (f.coeff _), mul_assoc, ← pow_add]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hunit]
  rw [Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr (by omega))]
  · rw [← two_mul, ite_eq_left (dvd_refl _), mul_neg_one]
  · intro i hi hne
    have hi' := Finset.mem_range.mp hi
    have hnd : ¬ 2 * n ∣ n + i := by
      rintro ⟨k, hk⟩
      have hk1 : k < 2 := by
        apply lt_of_mul_lt_mul_left (a := 2 * n) <;> omega
      interval_cases k <;> simp at hk <;> omega
    rw [ite_eq_right hnd, mul_zero]

private lemma legendre_elliptic {F : Type*} [Field F] (hF : ringChar F ≠ 2)
    {t : F} (ht : t ≠ 0) (hu : t ≠ 1) : (legendreCurve t).IsElliptic := by
  have hΔ : (legendreCurve t).Δ = (2 : F) ^ 4 * t ^ 2 * (t - 1) ^ 2 := by
    simp only [legendreCurve, Δ, b₂, b₄, b₆, b₈]
    ring
  rw [isElliptic_iff, hΔ, isUnit_iff_ne_zero]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (Ring.two_ne_zero hF)) (pow_ne_zero _ ht))
    (pow_ne_zero _ (sub_ne_zero.mpr hu))

private lemma four_dvd_of_two_points {G : Type*} [AddCommGroup G] {x y : G}
    (hx : x + x = 0) (hy : y + y = 0) (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hxy : x ≠ y) :
    4 ∣ Nat.card G := by
  classical
  let s : Finset G := {0, x, y, x + y}
  have hsum : x + y ≠ 0 := by
    intro h
    exact hxy (add_right_cancel (h.trans hy.symm))
  have hcard : s.card = 4 := by
    simp [s, hx0.symm, hy0.symm, hsum.symm, hxy, hx0, hy0]
  have ha : ∀ a b : G, a ∈ s → b ∈ s → a + b ∈ s := by
    simp only [s, Finset.mem_insert, Finset.mem_singleton]
    rintro _ _ (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;>
      simp [hx, hy, add_left_comm, add_comm]
  let U : AddSubgroup G := {
    carrier := ↑s
    zero_mem' := by simp [s]
    add_mem' := ha _ _
    neg_mem' := by
      have hx' := neg_eq_of_add_eq_zero_left hx
      have hy' := neg_eq_of_add_eq_zero_left hy
      simp only [s, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
      rintro _ (rfl | rfl | rfl | rfl) <;> simp [hx', hy', add_comm]
  }
  have hc : Nat.card U = 4 := by
    change Nat.card ↥s = 4
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, hcard]
  exact hc ▸ U.card_addSubgroup_dvd_card

private lemma four_dvd_legendre {F : Type*} [Field F] (t : F) [(legendreCurve t).IsElliptic] :
    4 ∣ Nat.card (legendreCurve t).toAffine.Point := by
  classical
  have h₀ : (legendreCurve t).toAffine.Nonsingular 0 0 := by
    rw [← equation_iff_nonsingular, equation_iff]; simp [legendreCurve]
  have h₁ : (legendreCurve t).toAffine.Nonsingular 1 0 := by
    rw [← equation_iff_nonsingular, equation_iff]; simp [legendreCurve]
  exact four_dvd_of_two_points (x := Point.some _ _ h₀) (y := Point.some _ _ h₁)
    (Point.add_self_of_Y_eq (by simp [negY, legendreCurve]))
    (Point.add_self_of_Y_eq (by simp [negY, legendreCurve]))
    (Point.some_ne_zero _) (Point.some_ne_zero _) (by simp)

private lemma middle_step {F : Type*} [Field F] {p : ℕ} [Fact p.Prime] [CharP F p]
    {d : ℕ} (hd : p = 2 * d + 1) (m : ℕ) (t : F) :
    middle (d + m * p) t = middle d t * middle m t ^ p := by
  have hp := (Fact.out : p.Prime).pos
  unfold middle
  rw [pow_add, pow_mul, ← map_frobenius_expand p, coeff_mul,
    Finset.sum_eq_single_of_mem (d, m * p) (by simp)]
  · rw [coeff_map, coeff_expand_mul hp, frobenius_def]
  · rintro ⟨i, j⟩ hij hne
    simp only [Finset.mem_antidiagonal] at hij
    simp only [coeff_map, coeff_expand hp]
    by_cases hi : 2 * d < i
    · rw [coeff_eq_zero_of_natDegree_lt ((middleDegree d t).trans_lt hi), zero_mul]
    have hnj : ¬ p ∣ j := by
      rintro ⟨k, hk⟩
      have hk' : k = m := by
        rcases lt_trichotomy k m with h | h | h
        · have hw : p * (k + 1) ≤ p * m := Nat.mul_le_mul_left _ h
          rw [mul_add, mul_one, mul_comm p m] at hw
          omega
        · exact h
        · have hw : p * (m + 1) ≤ p * k := Nat.mul_le_mul_left _ h
          rw [mul_add, mul_one, mul_comm p m] at hw
          omega
      rw [hk', mul_comm] at hk
      exact hne (Prod.ext (show i = d by omega) hk)
    rw [ite_eq_right hnj, map_zero, mul_zero]

private lemma trace_crt {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {u v : ℤ}
    (hu : u ^ 2 ≤ 4 * (p : ℤ) ^ 2) (hv : v ^ 2 ≤ 4 * (p : ℤ) ^ 2)
    (h4 : (4 : ℤ) ∣ u - v) (h : (p : ℤ) ∣ u - v) : u = v ∨ u = -v := by
  have hcop : Nat.Coprime p 4 := by
    rw [hp.coprime_iff_not_dvd, show 4 = 2 ^ 2 by rfl]
    exact fun hd ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hd))
  have hd : (p : ℤ) * 4 ∣ u - v := by
    have : IsCoprime (p : ℤ) 4 := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      exact hcop
    exact this.mul_dvd h h4
  have hu' : -2 * (p : ℤ) ≤ u ∧ u ≤ 2 * (p : ℤ) := by constructor <;> nlinarith
  have hv' : -2 * (p : ℤ) ≤ v ∧ v ≤ 2 * (p : ℤ) := by constructor <;> nlinarith
  obtain ⟨k, hk⟩ := hd
  rcases lt_trichotomy k 0 with h | h | h
  · right
    have := mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) (show 0 ≤ (p : ℤ) * 4 by positivity)
    omega
  · left; rw [h, mul_zero] at hk; omega
  · right
    have := mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) (show 0 ≤ (p : ℤ) * 4 by positivity)
    omega

/- Integral data for the rational function N/D on the Legendre line. The equation for H
encodes the action on the differential without dividing by a nonunit in the valuation ring. -/
private structure LegendreLift (R : Type*) [CommRing R] (q : ℕ) where
  t : R
  γ : R
  N : R[X]
  D : R[X]
  H : R[X]
  monic : N.Monic
  degree : N.natDegree = q
  smaller : D.natDegree < q
  zero : ∃ A : R[X], N = X * A ^ 2
  one : ∃ B : R[X], N - D = (X - 1) * B ^ 2
  fixes : X * (X - 1) * (X - C t) ∣ N - X * D
  deriv : C γ * (derivative N * D - N * derivative D) = C (q : R) * H
  square : H ^ 2 * (X * (X - 1) * (X - C t)) = N * (N - D) * (N - C t * D) * D

namespace LegendreLift

variable {R k : Type*} [CommRing R] [IsDomain R] [CharZero R] [Field k]
    {p a q : ℕ} (ρ : R →+* k)

private lemma coeff_dvd [CharP k p] (hp : p.Prime) (ha : a = 1 ∨ a = 2) (hq : q = p ^ a)
    {u v : R} {n : ℕ} (h : u * (n : R) = q * v) (hu : ρ u ≠ 0) : q ∣ n := by
  have hq0 : (q : k) = 0 := by
    rw [hq, Nat.cast_pow, CharP.cast_eq_zero k p, zero_pow (by omega : a ≠ 0)]
  have he := congrArg ρ h
  simp only [map_mul, map_natCast, hq0, zero_mul] at he
  have hd := (CharP.cast_eq_zero_iff k p n).mp ((mul_eq_zero.mp he).resolve_left hu)
  rcases ha with rfl | rfl
  · simpa [hq] using hd
  obtain ⟨m, rfl⟩ := hd
  rw [hq, pow_two, Nat.cast_mul, Nat.cast_mul] at h
  have hp : p ≠ 0 := hp.ne_zero
  have h' : u * (m : R) = p * v := by
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp : (p : R) ≠ 0)
    linear_combination h
  have he' := congrArg ρ h'
  simp only [map_mul, map_natCast, CharP.cast_eq_zero k p, zero_mul] at he'
  rw [hq, pow_two]
  exact mul_dvd_mul_left p
    ((CharP.cast_eq_zero_iff k p m).mp ((mul_eq_zero.mp he').resolve_left hu))

omit [IsDomain R] [CharZero R] in
private lemma denom_ne (L : LegendreLift R q) : L.D.map ρ ≠ 0 := by
  classical
  obtain ⟨A, hA⟩ := L.zero
  obtain ⟨B, hB⟩ := L.one
  intro h
  have h₀ := congrArg (Polynomial.map ρ) hA
  have h₁ := congrArg (Polynomial.map ρ) hB
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, map_X,
    Polynomial.map_one, h, sub_zero] at h₀ h₁
  have hN := (L.monic.map ρ).ne_zero
  have hNA := h₀ ▸ hN
  have hNB := h₁ ▸ hN
  have ha := right_ne_zero_of_mul hNA
  have hb := right_ne_zero_of_mul hNB
  have hz : rootMultiplicity (0 : k) X = 1 := by
    simpa using (rootMultiplicity_X_sub_C (x := (0 : k)) (y := 0))
  have hu : rootMultiplicity (0 : k) (X - 1) = 0 := rootMultiplicity_eq_zero (by simp)
  have e := congrArg (rootMultiplicity (0 : k)) (h₀.symm.trans h₁)
  rw [rootMultiplicity_mul hNA, rootMultiplicity_mul hNB, hz, hu, pow_two, pow_two,
    rootMultiplicity_mul (by rwa [← pow_two]), rootMultiplicity_mul (by rwa [← pow_two])] at e
  omega

omit [IsDomain R] [CharZero R] in
private lemma derivative_aux (L : LegendreLift R q) (hq : 2 ≤ q) :
    C L.γ * derivative (L.N * L.D ^ (q - 1)) =
      C (q : R) * ((L.H + C L.γ * L.N * derivative L.D) * L.D ^ (q - 2)) := by
  have he : ((q - 1 : ℕ) : R) = (q : R) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [derivative_mul, derivative_pow, he, C_sub, C_1, show q - 1 - 1 = q - 2 by omega,
    show L.D ^ (q - 1) = L.D ^ (q - 2) * L.D by rw [← pow_succ, show q - 2 + 1 = q - 1 by omega]]
  linear_combination L.D ^ (q - 2) * L.deriv

omit [IsDomain R] [CharZero R] in
private lemma coeff_aux (L : LegendreLift R q) (hq : 2 ≤ q) {n : ℕ} (hn : 0 < n) :
    (L.γ * (L.N * L.D ^ (q - 1)).coeff n) * (n : R) =
    (q : R) * ((L.H + C L.γ * L.N * derivative L.D) * L.D ^ (q - 2)).coeff (n - 1) := by
  have e := congrArg (fun f : R[X] ↦ f.coeff (n - 1)) (L.derivative_aux hq)
  simp only [coeff_C_mul, coeff_derivative, Nat.sub_add_cancel hn, ← Nat.cast_succ,
    mul_assoc] at e ⊢
  rw [show (n - 1).succ = n by omega] at e
  exact e

/- The derivative identity forces the reduction of N D^(q−1) to have exponents divisible
by q. Its degree forces D to be constant after reduction; the marked values fix the scalar. -/
private lemma reduce_map [CharP k p] (hp : p.Prime) (ha : a = 1 ∨ a = 2) (he : q = p ^ a)
    (L : LegendreLift R q) (hγ : ρ L.γ ≠ 0) : L.N.map ρ = X ^ q ∧ L.D.map ρ = 1 := by
  have hq : 2 ≤ q := by rcases ha with rfl | rfl <;> rw [he] <;> nlinarith [hp.two_le]
  have hs (i : ℕ) (hi : ((L.N.map ρ) * (L.D.map ρ) ^ (q - 1)).coeff i ≠ 0) : q ∣ i := by
    by_cases h : i = 0
    · simp [h]
    rw [← Polynomial.map_pow, ← Polynomial.map_mul, coeff_map] at hi
    apply coeff_dvd ρ hp ha he (L.coeff_aux hq (Nat.pos_of_ne_zero h))
    rw [map_mul]; exact mul_ne_zero hγ hi
  have hN := (L.monic.map ρ).ne_zero
  have hD := L.denom_ne ρ
  have hg : (L.N.map ρ).natDegree = q := (L.monic.natDegree_map ρ).trans L.degree
  have hd : (L.D.map ρ).natDegree = 0 := by
    have h := hs _ (leadingCoeff_ne_zero.mpr (mul_ne_zero hN (pow_ne_zero (q - 1) hD)))
    rw [natDegree_mul hN (pow_ne_zero _ hD), hg, natDegree_pow, Nat.dvd_add_right (dvd_refl _)] at h
    have hcop : q.Coprime (q - 1) := (Nat.coprime_self_sub_right (by omega)).mpr (by simp)
    have hh := hcop.dvd_of_dvd_mul_left h
    by_contra hc
    exact (not_le_of_gt (natDegree_map_le.trans_lt L.smaller))
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hc) hh)
  let c := (L.D.map ρ).coeff 0
  have hc : L.D.map ρ = C c := eq_C_of_natDegree_eq_zero hd
  have hc0 : c ≠ 0 := by intro h; rw [hc, h, C_0] at hD; exact hD rfl
  have hm : L.N.map ρ = X ^ q := by
    ext i
    rw [coeff_X_pow]
    split_ifs with hi
    · simpa only [hi, hg] using (L.monic.map ρ).coeff_natDegree
    rcases lt_or_gt_of_ne hi with h | h
    · by_cases h0 : i = 0
      · obtain ⟨A, hA⟩ := L.zero
        simp [h0, hA, coeff_zero_eq_eval_zero]
      by_contra hx
      have hi' := hs i (by
        rw [hc, ← C_pow, mul_comm, coeff_C_mul]
        exact mul_ne_zero (pow_ne_zero _ hc0) hx)
      exact h.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hi')
    · exact coeff_eq_zero_of_natDegree_lt (hg.trans_lt h)
  obtain ⟨B, hB⟩ := L.one
  have h₁ := congrArg (fun g : R[X] ↦ (g.map ρ).eval 1) hB
  have he : 1 - c = 0 := by simpa [hm, hc] using h₁
  exact ⟨hm, by rw [hc, ← sub_eq_zero.mp he, C_1]⟩

private lemma reduce_good [CharP k p] (hp : p.Prime) (ha : a = 1 ∨ a = 2) (he : q = p ^ a)
    (L : LegendreLift R q) (hγ : ρ L.γ ≠ 0) :
    ρ L.t ≠ 0 ∧ ρ L.t ≠ 1 ∧ (ρ L.t) ^ q = ρ L.t := by
  obtain ⟨hN, hD⟩ := L.reduce_map ρ hp ha he hγ
  have hf := Polynomial.map_dvd ρ L.fixes
  simp only [Polynomial.map_mul, map_X, Polynomial.map_sub, Polynomial.map_one, map_C,
    hN, hD, mul_one] at hf
  obtain ⟨U, hU⟩ := hf
  have ht := congrArg (eval (ρ L.t)) hU
  simp only [eval_sub, eval_mul, eval_X, eval_pow, eval_C, sub_self, mul_zero,
    zero_mul, sub_eq_zero] at ht
  have hd := congrArg (fun g : k[X] ↦ (derivative g).eval (ρ L.t)) hU
  have hq0 : (q : k) = 0 := by
    rw [he, Nat.cast_pow, CharP.cast_eq_zero k p, zero_pow (by omega : a ≠ 0)]
  refine ⟨?_, ?_, ht⟩ <;> intro h <;>
    simp [derivative_mul, derivative_sub, derivative_X_pow, hq0, h] at hd

private lemma reduce_value [CharP k p] (hp : p.Prime) (hp2 : p ≠ 2)
    (ha : a = 1 ∨ a = 2) (he : q = p ^ a) (L : LegendreLift R q) (hγ : ρ L.γ ≠ 0) :
    (middle ((q - 1) / 2) (ρ L.t)) ^ 2 = ρ L.γ ^ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have hq : 2 ≤ q := by rcases ha with rfl | rfl <;> rw [he] <;> nlinarith [hp.two_le]
  obtain ⟨hN, hD⟩ := L.reduce_map ρ hp ha he hγ
  have ht := (L.reduce_good ρ hp ha he hγ).2.2
  have hcoef : (L.H.map ρ).coeff (q - 1) = ρ L.γ := by
    have e := L.coeff_aux hq (by omega : 0 < q)
    rw [mul_comm _ (q : R)] at e
    have e' := congrArg ρ (mul_left_cancel₀ (Nat.cast_ne_zero.mpr (by omega : q ≠ 0)) e)
    rw [map_mul, ← coeff_map, ← coeff_map, Polynomial.map_mul, Polynomial.map_pow, hN, hD,
      one_pow, mul_one, coeff_X_pow, ite_eq_left rfl, mul_one, Polynomial.map_mul,
      Polynomial.map_add, Polynomial.map_mul, ← derivative_map, Polynomial.map_pow, hD,
      derivative_one, mul_zero, add_zero, one_pow, mul_one] at e'
    exact e'.symm
  let f := (X : k[X]) * (X - 1) * (X - C (ρ L.t))
  have h1 : ((X : k[X]) - 1) ^ q = X ^ q - 1 := by
    rw [he, sub_pow_expChar_pow, one_pow]
  have ht' : ((X : k[X]) - C (ρ L.t)) ^ q = X ^ q - C (ρ L.t) := by
    have e := sub_pow_expChar_pow (p := p) (X : k[X]) (C (ρ L.t)) a
    rwa [← he, ← C_pow, ht] at e
  have hsq : L.H.map ρ ^ 2 * f = f ^ q := by
    have h := congrArg (Polynomial.map ρ) L.square
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one,
      map_X, map_C, hN, hD, mul_one] at h
    dsimp only [f]
    rwa [mul_pow _ _ q, mul_pow _ _ q, ht', h1]
  obtain ⟨m, hm⟩ := (hp.odd_of_ne_two hp2).pow (n := a)
  have hd : q = 2 * m + 1 := he.trans hm
  have hsq' : L.H.map ρ ^ 2 = (f ^ m) ^ 2 := by
    have hn : f ≠ 0 := mul_ne_zero (mul_ne_zero X_ne_zero (by simpa using X_sub_C_ne_zero (1 : k)))
      (X_sub_C_ne_zero _)
    apply mul_right_cancel₀ hn
    rw [hsq, ← pow_mul, mul_comm m 2, ← pow_succ, ← hd]
  have hm' : (f ^ m).coeff (q - 1) = middle ((q - 1) / 2) (ρ L.t) := by
    dsimp only [f, middle]
    rw [mul_assoc, mul_pow, show (q - 1) / 2 = m by omega, show q - 1 = m + m by omega,
      coeff_X_pow_mul, C_1]
  rw [← hm', ← hcoef]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq' with h | h <;> simp [h]

end LegendreLift

open IsLocalRing

private lemma valuation_above {p : ℕ} (hp : p.Prime) :
    ∃ O : ValuationSubring ℂ, CharP (ResidueField O) p := by
  let A : Subring ℂ := ⊥
  have h : Ideal.span {(p : A)} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top, isUnit_iff_exists_inv]
    rintro ⟨x, hx⟩
    obtain ⟨n, hn⟩ := Subring.mem_bot.mp x.2
    have e := congrArg A.subtype hx
    rw [map_mul, map_natCast, map_one] at e
    change (p : ℂ) * (x : ℂ) = 1 at e
    rw [← hn] at e
    have h' : (p : ℤ) * n = 1 := by exact_mod_cast e
    have hd : (p : ℤ) ∣ 1 := ⟨n, h'.symm⟩
    exact hp.not_dvd_one (by exact_mod_cast hd)
  obtain ⟨O, _, hO⟩ := Ideal.image_subset_nonunits_valuationSubring _ h
  have hpO : (p : ℂ) ∈ O.nonunits := hO ⟨(p : A), Ideal.subset_span rfl, map_natCast A.subtype p⟩
  change (p : ℂ) ∈ (↑O.nonunits : Set ℂ) at hpO
  rw [← ValuationSubring.image_maximalIdeal] at hpO
  obtain ⟨x, hx, he⟩ := hpO
  have hxp : x = (p : O) := Subtype.ext (by simpa using he)
  refine ⟨O, (CharP.charP_iff_prime_eq_zero hp).mpr ?_⟩
  rw [← map_natCast (residue O) p, ← hxp, residue_eq_zero_iff]
  exact hx

private lemma multiplier_root {O : ValuationSubring ℂ} {k : Type*} [Field k]
    (ρ : O →+* k) {β : ℤ} {q : ℕ} (hq : (q : k) = 0) (hβ : β ^ 2 < 4 * (q : ℤ)) :
    ∃ b : O, (b : ℂ).im ≠ 0 ∧ b * (β - b) = q ∧ ρ b = 0 := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((β : ℂ) ^ 2 - 4 * q) (n := 2) two_pos
  let w : ℂ := (β + z) / 2
  have hw : w * (β - w) = q := by unfold w; linear_combination -hz / 4
  have hi : IsIntegral O w := by
    let P : O[X] := X ^ 2 - (C (β : O) * X - C (q : O))
    have hm : P.Monic := by
      apply monic_X_pow_sub
      apply lt_of_le_of_lt (degree_sub_le _ _)
      refine max_lt ?_ (degree_C_le.trans_lt (by norm_num))
      apply lt_of_le_of_lt (degree_mul_le _ _)
      rw [degree_X]
      exact (add_le_add_left degree_C_le _).trans_lt (by norm_num)
    refine ⟨P, hm, ?_⟩
    rw [eval₂_eq_eval_map]
    simp [P]
    linear_combination -hw
  obtain ⟨x, hx⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  have he : x * ((β : O) - x) = q := by
    apply O.subtype_injective
    rw [map_mul, map_sub, map_intCast, map_natCast]
    change O.subtype x = w at hx
    rwa [hx]
  have hzero : ρ x = 0 ∨ ρ ((β : O) - x) = 0 := by
    rw [← mul_eq_zero, ← map_mul, he, map_natCast, hq]
  have he' : ∃ b : O, b * ((β : O) - b) = q ∧ ρ b = 0 := by
    rcases hzero with h | h
    · exact ⟨x, he, h⟩
    · exact ⟨β - x, by rw [sub_sub_cancel, mul_comm, he], h⟩
  obtain ⟨b, hb, hr⟩ := he'
  refine ⟨b, ?_, hb, hr⟩
  intro h
  have e := congrArg O.subtype hb
  rw [map_mul, map_sub, map_intCast, map_natCast] at e
  have hreal := congrArg Complex.re e
  change (O.subtype b).im = 0 at h
  simp only [Complex.mul_re, Complex.sub_re, Complex.intCast_re, Complex.natCast_re,
    h, zero_mul, sub_zero] at hreal
  have hlt : (β : ℝ) ^ 2 < 4 * q := by exact_mod_cast hβ
  nlinarith [sq_nonneg (2 * (O.subtype b).re - (β : ℝ))]

private lemma lift_of_model {O : ValuationSubring ℂ} {q d : ℕ} {m : ℤ}
    (hq : q = 2 * d + 1) {b γ : O} (hb : (b : ℂ).im ≠ 0) (hg : b * γ = q)
    (he : (b : ℂ) ^ 2 - ((q : ℂ) + 1 - 4 * m) * b + q = 0) :
    ∃ L : LegendreLift O q, L.γ = γ := by
  obtain ⟨t, N, D, hm, hd, hsmall, hzero, hone, hfix, heq⟩ :=
    LegendrePeriods.integral_model O b hq hb he
  have h₁ : X ∣ N := by obtain ⟨A, hA⟩ := hzero; exact ⟨_, hA⟩
  have h₂ : X - 1 ∣ N - D := by obtain ⟨B, hB⟩ := hone; exact ⟨_, hB⟩
  have h₃ : X - C t ∣ N - C t * D := by
    have hx : X - C t ∣ N - X * D := (dvd_mul_left _ _).trans hfix
    rw [dvd_iff_isRoot, IsRoot, eval_sub, eval_mul, eval_X] at hx
    rwa [dvd_iff_isRoot, IsRoot, eval_sub, eval_mul, eval_C]
  let f := X * (X - 1) * (X - C t)
  have hfn : f ≠ 0 := mul_ne_zero (mul_ne_zero X_ne_zero
    (by simpa using X_sub_C_ne_zero (1 : O))) (X_sub_C_ne_zero _)
  have hdiv : f ∣ N * (N - D) * (N - C t * D) * D :=
    dvd_mul_of_dvd_left (mul_dvd_mul (mul_dvd_mul h₁ h₂) h₃) _
  obtain ⟨V, hV⟩ := hdiv
  let W := derivative N * D - N * derivative D
  have hW : W ^ 2 = C b ^ 2 * V := by
    apply mul_right_cancel₀ hfn
    change W ^ 2 * f = _ at heq
    rw [heq, hV, C_pow]; ring
  obtain ⟨H, hH⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff two_ne_zero).mp
    (show C b ^ 2 ∣ W ^ 2 from ⟨V, hW⟩)
  have hb0 : b ≠ 0 := by intro h; exact hb (by rw [h]; simp)
  have hsq : H ^ 2 = V := by
    rw [hH, mul_pow] at hW
    exact mul_left_cancel₀ (pow_ne_zero _ (C_ne_zero.mpr hb0)) hW
  refine ⟨⟨t, γ, N, D, H, hm, hd, hsmall, hzero, hone, hfix, ?_, ?_⟩, rfl⟩
  · change C γ * W = _
    rw [hH, ← mul_assoc, ← C_mul, mul_comm γ b, hg]
  · rw [hsq, hV]; exact mul_comm _ _

private lemma exists_legendre_lift {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ha : a = 1 ∨ a = 2) (β : ℤ) (hβ : β ^ 2 ≤ 4 * (p : ℤ) ^ a)
    (h4 : β ≡ (p : ℤ) ^ a + 1 [ZMOD 4]) (hcop : Int.gcd β p = 1) :
    ∃ (R k : Type) (_ : CommRing R) (_ : IsDomain R) (_ : CharZero R) (_ : Field k)
      (_ : CharP k p) (_ : IsAlgClosed k) (ρ : R →+* k) (L : LegendreLift R (p ^ a)),
        ρ L.γ = (β : k) ∧ ρ L.γ ≠ 0 := by
  obtain ⟨O, ho⟩ := valuation_above hp
  let k := AlgebraicClosure (ResidueField O)
  have hk : CharP k p := charP_of_injective_algebraMap' (ResidueField O) p
  let ρ : O →+* k := (algebraMap (ResidueField O) k).comp (residue O)
  have hq : ((p ^ a : ℕ) : k) = 0 := by
    rw [Nat.cast_pow, CharP.cast_eq_zero k p, zero_pow (by omega : a ≠ 0)]
  have hβ0 : (β : k) ≠ 0 := by
    have hcp := Int.isCoprime_iff_gcd_eq_one.mpr hcop
    obtain ⟨u, v, huv⟩ := hcp
    have h := congrArg (fun x : ℤ ↦ (x : k)) huv
    intro he
    simp [he] at h
  have hlt : β ^ 2 < 4 * ((p ^ a : ℕ) : ℤ) := by
    refine lt_of_le_of_ne (by push_cast; exact hβ) ?_
    intro e
    have h := congrArg (fun x : ℤ ↦ (x : k)) e
    simp only [Int.cast_pow, Int.cast_mul, Int.cast_natCast, hq, mul_zero] at h
    exact pow_ne_zero _ hβ0 h
  obtain ⟨b, hb, hmul, hρ⟩ := multiplier_root ρ hq hlt
  obtain ⟨d, hd⟩ := (hp.odd_of_ne_two hp2).pow (n := a)
  obtain ⟨m, hm⟩ := h4.dvd
  have h₄ : (β : ℂ) = ((p ^ a : ℕ) : ℂ) + 1 - 4 * m := by
    have he : β = (p : ℤ) ^ a + 1 - 4 * m := by omega
    push_cast; exact_mod_cast he
  have he : (b : ℂ) ^ 2 - (((p ^ a : ℕ) : ℂ) + 1 - 4 * m) * b + (p ^ a : ℕ) = 0 := by
    have h := congrArg O.subtype hmul
    rw [map_mul, map_sub, map_intCast, map_natCast] at h
    rw [← h₄]
    change (O.subtype b) ^ 2 - _ * O.subtype b + _ = 0
    linear_combination -h
  obtain ⟨L, hL⟩ := lift_of_model hd hb hmul he
  have heq : ρ L.γ = β := by rw [hL, map_sub, hρ, sub_zero, map_intCast]
  exact ⟨O, k, inferInstance, inferInstance, inferInstance, inferInstance, hk,
    inferInstance, ρ, L, heq, heq ▸ hβ0⟩

private lemma middle_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (n : ℕ) (t : R) : f (middle n t) = middle n (f t) := by
  unfold middle
  rw [← coeff_map, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_sub,
    Polynomial.map_sub, map_X, map_C, map_C, map_one]

private lemma middle_top {F : Type*} [Field F] (n : ℕ) :
    (middle n (X : F[X])).coeff n = (-1 : F) ^ n := by
  unfold middle
  rw [mul_pow, coeff_mul, finsetSum_coeff, Finset.sum_eq_single_of_mem (n, 0) (by simp)]
  · simp only [sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
    simp only [Nat.sub_self, Nat.sub_zero, pow_zero, Nat.choose_self, Nat.choose_zero_right,
      Nat.cast_one, one_mul, mul_one]
    rw [show -(X : F[X]) = C (-1) * X by simp, mul_pow, ← C_pow, coeff_C_mul_X_pow]
    simp
  · rintro ⟨i, j⟩ hij hne
    simp only [Finset.mem_antidiagonal] at hij
    have hj : j ≠ 0 := fun h ↦ hne (Prod.ext (by dsimp; omega) h)
    have hu : n - j < n := by omega
    apply coeff_eq_zero_of_natDegree_lt
    simp only [sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
    have hd : ∀ k : ℕ, ((n.choose k : ℕ) : F[X]).natDegree = 0 := by
      intro k; rw [← map_natCast (C : F →+* F[X]), natDegree_C]
    refine lt_of_le_of_lt natDegree_mul_le ?_
    apply lt_of_le_of_lt (Nat.add_le_add natDegree_mul_le natDegree_mul_le)
    simp only [natDegree_pow, natDegree_neg, natDegree_X, natDegree_one, hd]
    omega

private lemma middle_root {K : Type*} [Field K] [IsAlgClosed K] {p : ℕ} [CharP K p]
    (hp : p.Prime) {d : ℕ} (hd : p = 2 * d + 1) :
    ∃ t : K, t ≠ 0 ∧ t ≠ 1 ∧ middle d t = 0 := by
  have hd' : d ≠ 0 := by have := hp.two_le; omega
  have hdeg : (middle d (X : K[X])).degree ≠ 0 := by
    intro h
    have hcoeff := coeff_eq_zero_of_degree_lt (h ▸ (show (0 : WithBot ℕ) < d from
      WithBot.coe_lt_coe.mpr (Nat.pos_of_ne_zero hd')) : (middle d (X : K[X])).degree < d)
    exact (pow_ne_zero d (neg_ne_zero.mpr one_ne_zero)) ((middle_top d).symm.trans hcoeff)
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root _ hdeg
  have hz : middle d t = 0 := by
    have e := middle_map (evalRingHom t) d (X : K[X])
    change eval t (middle d (X : K[X])) = middle d (eval t X) at e
    rw [eval_X] at e
    exact e.symm.trans ht
  refine ⟨t, ?_, ?_, hz⟩
  · rintro rfl
    rw [middle, map_zero, sub_zero, mul_pow, coeff_mul_X_pow',
      ite_eq_left (le_refl _), Nat.sub_self, coeff_zero_eq_eval_zero] at hz
    simp at hz
  · rintro rfl
    rw [middle, ← pow_two, ← pow_mul, sub_eq_add_neg, ← C_neg,
      coeff_X_add_C_pow] at hz
    have hc := (hp.coprime_iff_not_dvd.mp (hp.coprime_choose_of_lt
      (show 2 * d < p by omega) (show d ≤ 2 * d by omega)))
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (mt (CharP.cast_eq_zero_iff K p _).mp hc) hz

/-- Point count of `y² = x³ + a₂ x² + a₄ x + a₆` as a quadratic character sum. -/
private lemma natCard_point_eq_card_add_one_add_sum_quadraticChar {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hF : ringChar F ≠ 2) (W : WeierstrassCurve F) [W.IsElliptic]
    (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0) :
    (Nat.card W.toAffine.Point : ℤ) =
      Fintype.card F + 1 + ∑ x : F, quadraticChar F (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) := by
  classical
  rw [W.toAffine.natCard_point_eq_natCard_affineSolutions_add_one,
    Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype W.toAffine.Equation), Nat.card_sigma]
  have hfib (x : F) : (Nat.card {y // W.toAffine.Equation x y} : ℤ) =
      quadraticChar F (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) + 1 := by
    have hxy (y : F) :
        W.toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ := by
      rw [WeierstrassCurve.Affine.equation_iff]
      simp [h₁, h₃]
    rw [Nat.card_congr (Equiv.subtypeEquivRight hxy), ← quadraticChar_card_sqrts hF,
      Nat.card_eq_fintype_card, Set.toFinset_card]
    rfl
  push_cast
  simp_rw [hfib]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  ring

private lemma legendre_trace_cast {F : Type*} [Field F] [Finite F]
    (hF : ringChar F ≠ 2) (t : F) [(legendreCurve t).IsElliptic] :
    ((legendreCurve t).toAffine.frobeniusTrace : F) = middle ((Nat.card F - 1) / 2) t := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  let n := (Fintype.card F - 1) / 2
  have hq : Fintype.card F = 2 * n + 1 := by
    have := FiniteField.odd_card_of_char_ne_two hF
    dsimp [n]; omega
  rw [frobeniusTrace_eq, natCard_point_eq_card_add_one_add_sum_quadraticChar hF _ rfl rfl,
    Nat.card_eq_fintype_card, ← sub_sub, sub_self, zero_sub, Int.cast_neg, Int.cast_sum]
  have he (x : F) :
      (quadraticChar F (x ^ 3 + (legendreCurve t).a₂ * x ^ 2 +
        (legendreCurve t).a₄ * x + (legendreCurve t).a₆) : F) =
      x ^ n * (((X - C (1 : F)) * (X - C t)) ^ n).eval x := by
    rw [quadraticChar_eq_pow_of_char_ne_two' hF, eval_pow, eval_mul, eval_sub, eval_sub,
      eval_X, eval_C, eval_C, ← mul_pow]
    rw [show Fintype.card F / 2 = n by omega]
    congr 1
    simp only [legendreCurve]; ring
  simp_rw [he]
  rw [sum_middle hq _ (middleDegree n t), neg_neg]
  rfl

private lemma charP_of_card {F : Type*} [Field F] [Finite F] {p a : ℕ}
    (hp : p.Prime) (hq : Nat.card F = p ^ a) : CharP F p := by
  let _ : Fintype F := Fintype.ofFinite F
  rw [CharP.charP_iff_prime_eq_zero hp]
  have h : (p : F) ^ a = 0 := by
    rw [← Nat.cast_pow, ← hq, Nat.card_eq_fintype_card, FiniteField.cast_card_eq_zero]
  exact (eq_zero_of_pow_eq_zero h)

private lemma ordinary_middle {F : Type*} [Field F] [Finite F]
    {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (ha : a = 1 ∨ a = 2)
    (hq : Nat.card F = p ^ a) (β : ℤ) (hβ : β ^ 2 ≤ 4 * (p : ℤ) ^ a)
    (h4 : β ≡ (p : ℤ) ^ a + 1 [ZMOD 4]) (hcop : Int.gcd β p = 1) :
    ∃ t : F, t ≠ 0 ∧ t ≠ 1 ∧ (middle ((p ^ a - 1) / 2) t) ^ 2 = (β : F) ^ 2 := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have : Fact p.Prime := ⟨hp⟩
  have := charP_of_card hp hq
  obtain ⟨R, k, _, _, _, _, _, _, ρ, L, he, hγ⟩ := exists_legendre_lift hp hp2 ha β hβ h4 hcop
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  let _ : Algebra (ZMod p) k := ZMod.algebra k p
  let i : F →+* k := (IsAlgClosed.lift (R := ZMod p) (S := F) (M := k)).toRingHom
  obtain ⟨ht, hu, hfix⟩ := L.reduce_good ρ hp ha rfl hγ
  have hs : (X ^ Fintype.card F - X : F[X]).Splits := by
    simpa using (FiniteField.splits_X_pow_card_sub_X (K := F) p)
  have hr : ((X ^ Fintype.card F - X : F[X]).map i).IsRoot (ρ L.t) := by
    simp [IsRoot, ← Nat.card_eq_fintype_card, hq, hfix]
  obtain ⟨t, hti⟩ := hs.mem_range_of_isRoot (X_pow_sub_X_ne_zero Fintype.one_lt_card) hr
  refine ⟨t, fun h ↦ ht (by rw [← hti, h, map_zero]), fun h ↦ hu (by rw [← hti, h, map_one]), ?_⟩
  apply i.injective
  rw [map_pow, middle_map, hti, map_pow, map_intCast, L.reduce_value ρ hp hp2 ha rfl hγ, he]

private lemma finite_legendre_denominator {K : Type*} [Field K] [Finite K] {p d : ℕ}
    [Fact p.Prime] [CharP K p] (hd : p = 2 * d + 1) (hp2 : p ≠ 2)
    {t x y : K} (ht : t ≠ 0) (hu : t ≠ 1) (hz : middle d t = 0)
    (hy : y ^ 2 = x * (x - 1) * (x - t)) :
    ((legendreCurve t).ΨSq (p : ℤ)).eval x ≠ 0 := by
  classical
  let _ : Fintype K := Fintype.ofFinite K
  have hp := (Fact.out : p.Prime)
  have hK : ringChar K ≠ 2 := by rwa [ringChar.eq K p]
  have he := legendre_elliptic hK ht hu
  have hcard : (Nat.card (legendreCurve t).toAffine.Point : K) = 1 := by
    have hc := legendre_trace_cast hK t
    obtain ⟨e, _, he'⟩ := FiniteField.card K p
    obtain ⟨m, hm⟩ := (hp.odd_of_ne_two hp2).pow (n := (e : ℕ) - 1)
    have hq : Nat.card K = 2 * (d + m * p) + 1 := by
      rw [Nat.card_eq_fintype_card, he', ← pow_sub_one_mul e.pos.ne', hm]
      rw [hd]; ring
    rw [hq, show (2 * (d + m * p) + 1 - 1) / 2 = d + m * p by omega,
      middle_step hd, hz, zero_mul] at hc
    rw [frobeniusTrace_eq, Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_natCast,
      Int.cast_one, Nat.card_eq_fintype_card (α := K), FiniteField.cast_card_eq_zero,
      zero_add, sub_eq_zero] at hc
    exact hc.symm
  have hxy : (legendreCurve t).toAffine.Nonsingular x y := by
    rw [← equation_iff_nonsingular, equation_iff]
    simp only [legendreCurve]
    linear_combination hy
  intro h
  have hk : p • Point.some x y hxy = 0 := by
    rw [← natCast_zsmul, Point.smul_some_eq_zero_iff]
    exact sq_eq_zero_iff.mp (((legendreCurve t).evalEval_ψ_sq hxy.left p).trans h)
  rcases (Nat.dvd_prime hp).mp (addOrderOf_dvd_of_nsmul_eq_zero hk) with h1 | h1
  · have ha := addOrderOf_nsmul_eq_zero (Point.some x y hxy)
    rw [h1, one_smul] at ha
    exact Point.some_ne_zero hxy ha
  · have hdiv := addOrderOf_dvd_natCard (Point.some x y hxy)
    rw [h1, ← CharP.cast_eq_zero_iff K p, hcard] at hdiv
    exact one_ne_zero hdiv

private lemma legendre_denominator {F : Type*} [Field F] [Finite F] {p d : ℕ}
    [Fact p.Prime] [CharP F p] (hd : p = 2 * d + 1) (hp2 : p ≠ 2)
    {t : AlgebraicClosure F} (ht : t ≠ 0) (hu : t ≠ 1) (hz : middle d t = 0)
    (x : AlgebraicClosure F) : ((legendreCurve t).ΨSq (p : ℤ)).eval x ≠ 0 := by
  classical
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x * (x - 1) * (x - t)) (n := 2) two_pos
  let S : Set (AlgebraicClosure F) := {t, x, y}
  let L := IntermediateField.adjoin F S
  have : Finite S := by dsimp [S]; infer_instance
  have : FiniteDimensional F L := IntermediateField.finiteDimensional_adjoin
    (fun z _ ↦ Algebra.IsIntegral.isIntegral z)
  have : Finite L := Module.finite_of_finite F
  have : CharP L p := charP_of_injective_algebraMap' F p
  let f := L.val.toRingHom
  let T : L := ⟨t, IntermediateField.subset_adjoin F S (by simp [S])⟩
  let X₀ : L := ⟨x, IntermediateField.subset_adjoin F S (by simp [S])⟩
  let Y₀ : L := ⟨y, IntermediateField.subset_adjoin F S (by simp [S])⟩
  have hT : f T = t := rfl
  have hX : f X₀ = x := rfl
  have hY : f Y₀ = y := rfl
  have h₀ : T ≠ 0 := by intro h; exact ht (by rw [← hT, h, map_zero])
  have h₁ : T ≠ 1 := by intro h; exact hu (by rw [← hT, h, map_one])
  have h₂ : middle d T = 0 := f.injective (by rw [middle_map, hT, hz, map_zero])
  have h₃ : Y₀ ^ 2 = X₀ * (X₀ - 1) * (X₀ - T) := by
    apply f.injective
    rw [map_pow, map_mul, map_mul, map_sub, map_one, map_sub, hT, hX, hY, hy]
  have hmap : (legendreCurve T).map f = legendreCurve t := by
    simp [WeierstrassCurve.map, legendreCurve, hT]
  rw [← hmap, map_ΨSq, ← hX, eval_map_apply]
  exact (map_ne_zero_iff f f.injective).mpr (finite_legendre_denominator hd hp2 h₀ h₁ h₂ h₃)

open LegendrePeriods

/- With no geometric p-torsion, multiplication by p is injective. Its numerator therefore
has only the root zero, since (0,0) is fixed. Evaluating at the other two fixed points gives
the descent of the marked parameter itself, rather than just its j-invariant. -/
private lemma fixed_middle_root {K : Type*} [Field K] [IsAlgClosed K] {p : ℕ}
    (ho : Odd p) {t : K} [(legendreCurve t).IsElliptic]
    (hΨ : ∀ x : K, ((legendreCurve t).ΨSq (p : ℤ)).eval x ≠ 0) : t ^ p ^ 2 = t := by
  classical
  let E := legendreCurve t
  have hinj : Function.Injective (fun P : E.toAffine.Point ↦ (p : ℤ) • P) := by
    intro P Q he
    have hz : (p : ℤ) • (P - Q) = 0 := by rw [smul_sub, sub_eq_zero]; exact he
    apply sub_eq_zero.mp
    generalize P - Q = R at hz ⊢
    cases R with
    | zero => rfl
    | some x y h =>
      rw [Point.smul_some_eq_zero_iff] at hz
      exact (hΨ x (by rw [← E.evalEval_ψ_sq h.left, hz]; simp)).elim
  have hodd (x : K) (hx : E.toAffine.Nonsingular x 0) :
      (p : ℤ) • Point.some x 0 hx = Point.some x 0 hx := by
    have h2 : 2 • Point.some x 0 hx = 0 := by
      rw [two_nsmul]; exact Point.add_self_of_Y_eq (by simp [negY, E, legendreCurve])
    obtain ⟨k, hk⟩ := ho
    rw [natCast_zsmul, hk, add_nsmul, one_nsmul, mul_nsmul, h2, nsmul_zero, zero_add]
  have h₀ : E.toAffine.Nonsingular 0 0 := by
    rw [← equation_iff_nonsingular, equation_iff]; simp [E, legendreCurve]
  have h₁ : E.toAffine.Nonsingular 1 0 := by
    rw [← equation_iff_nonsingular, equation_iff]; simp [E, legendreCurve]
  have ht : E.toAffine.Nonsingular t 0 := by
    rw [← equation_iff_nonsingular, equation_iff]; simp only [E, legendreCurve]; ring
  have hroot (x : K) (hx : x ∈ (E.Φ (p : ℤ)).roots) : x = 0 := by
    have hx0 := (mem_roots (E.Φ_ne_zero _)).mp hx
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x * (x - 1) * (x - t)) (n := 2) two_pos
    have hxy : E.toAffine.Nonsingular x y := by
      rw [← equation_iff_nonsingular, equation_iff]; simp only [E, legendreCurve]
      linear_combination hy
    have hmul : (p : ℤ) • Point.some x y hxy = Point.some 0 0 h₀ := by
      generalize he : (p : ℤ) • Point.some x y hxy = R
      cases R with
      | zero => exact (Point.some_ne_zero hxy (hinj (he.trans (smul_zero _).symm))).elim
      | some z w g =>
        have hm := mul_coordinate E _ he
        rw [IsRoot] at hx0
        rw [hx0] at hm
        obtain rfl : z = 0 := (mul_eq_zero.mp hm.symm).resolve_right (hΨ x)
        have hw := g.left
        rw [equation_iff] at hw
        simp [E, legendreCurve] at hw
        subst w
        rfl
    have hh := hinj (hmul.trans (hodd 0 h₀).symm)
    exact (Point.some.inj hh).1
  have hΦ : E.Φ (p : ℤ) = X ^ p ^ 2 := by
    have hs := IsAlgClosed.splits (E.Φ (p : ℤ))
    rw [hs.eq_prod_roots_of_monic (E.leadingCoeff_Φ _), Multiset.eq_replicate_of_mem hroot,
      ← hs.natDegree_eq_card_roots, E.natDegree_Φ]
    simp
  have hc : E.ΨSq (p : ℤ) = C ((E.ΨSq (p : ℤ)).eval 1) := by
    have hd : (E.ΨSq (p : ℤ)).degree = 0 := by
      by_contra hn
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _ hn
      exact hΨ z hz
    have hn : (E.ΨSq (p : ℤ)).natDegree = 0 := by rw [natDegree, hd]; rfl
    have hu := eq_C_of_natDegree_eq_zero hn
    exact hu.trans (congrArg C (by conv_rhs => rw [hu, eval_C]))
  have ha := mul_coordinate E _ (hodd 1 h₁)
  have hb := mul_coordinate E _ (hodd t ht)
  rw [hΦ, eval_pow, eval_X, one_pow, one_mul] at ha
  rwa [hΦ, eval_pow, eval_X, hc, eval_C, ← ha, mul_one] at hb

private lemma zero_middle {F : Type*} [Field F] [Finite F] {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hq : Nat.card F = p ^ 2) :
    ∃ t : F, t ≠ 0 ∧ t ≠ 1 ∧ middle ((p - 1) / 2) t = 0 := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have : Fact p.Prime := ⟨hp⟩
  have := charP_of_card hp hq
  have : CharP (AlgebraicClosure F) p := charP_of_injective_algebraMap' F p
  obtain ⟨d, hd⟩ := hp.odd_of_ne_two hp2
  obtain ⟨t, ht, hu, hz⟩ := middle_root (K := AlgebraicClosure F) hp hd
  have hF : ringChar (AlgebraicClosure F) ≠ 2 := by rwa [ringChar.eq _ p]
  have := legendre_elliptic hF ht hu
  have hfix := fixed_middle_root (hp.odd_of_ne_two hp2) (legendre_denominator hd hp2 ht hu hz)
  let i := algebraMap F (AlgebraicClosure F)
  have hs : (X ^ Fintype.card F - X : F[X]).Splits := by
    rw [splits_iff_card_roots, FiniteField.roots_X_pow_card_sub_X,
      natDegree_sub_eq_left_of_natDegree_lt (by
        rw [natDegree_X, natDegree_X_pow]
        exact Fintype.one_lt_card), natDegree_X_pow]; simp
  have hr : ((X ^ Fintype.card F - X : F[X]).map i).IsRoot t := by
    simp [IsRoot, ← Nat.card_eq_fintype_card, hq, hfix]
  obtain ⟨u, rfl⟩ := hs.mem_range_of_isRoot (X_pow_sub_X_ne_zero Fintype.one_lt_card) hr
  refine ⟨u, fun h ↦ ht (by rw [h, map_zero]), fun h ↦ hu (by rw [h, map_one]), ?_⟩
  apply i.injective
  rw [middle_map, show (p - 1) / 2 = d by omega, hz, map_zero]

private lemma exists_trace_of_middle {F : Type*} [Field F] [Finite F]
    {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (ha : a = 1 ∨ a = 2)
    (hq : Nat.card F = p ^ a) (β : ℤ) (hβ : β ^ 2 ≤ 4 * (p : ℤ) ^ a)
    (h4 : β ≡ (p : ℤ) ^ a + 1 [ZMOD 4])
    (hm : ∃ t : F, t ≠ 0 ∧ t ≠ 1 ∧ (middle ((p ^ a - 1) / 2) t) ^ 2 = (β : F) ^ 2) :
    ∃ W : WeierstrassCurve F, W.IsElliptic ∧ W.toAffine.frobeniusTrace = β := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have := charP_of_card hp hq
  have hF : ringChar F ≠ 2 := by rwa [ringChar.eq F p]
  obtain ⟨t, ht, ht', hval⟩ := hm
  let E := legendreCurve t
  have he : E.IsElliptic := legendre_elliptic hF ht ht'
  let u := E.toAffine.frobeniusTrace
  have hu : u ^ 2 ≤ 4 * (p : ℤ) ^ a := by
    have h := MathlibExt.AlgebraicGeometry.EllipticCurve.HasseBoundWanted.hasse_bound E
    rw [show (p : ℤ) ^ a = Nat.card F by rw [hq]; push_cast; rfl]
    exact h
  have hle : (p : ℤ) ^ a ≤ (p : ℤ) ^ 2 := by
    rcases ha with rfl | rfl
    · rw [pow_one]; nlinarith [hp.two_le]
    · exact le_rfl
  have hu4 : u ≡ (p : ℤ) ^ a + 1 [ZMOD 4] := by
    obtain ⟨k, hk⟩ := four_dvd_legendre t
    dsimp only [u, E]
    rw [frobeniusTrace_eq, hk, hq, Int.ModEq]
    push_cast; omega
  have ht4 : -β ≡ (p : ℤ) ^ a + 1 [ZMOD 4] := by
    obtain ⟨k, hk⟩ := (hp.odd_of_ne_two hp2).pow (n := a)
    have hq' : (p : ℤ) ^ a = 2 * k + 1 := by exact_mod_cast hk
    rw [Int.ModEq] at h4 ⊢
    omega
  have hcast : (u : F) ^ 2 = (β : F) ^ 2 := by
    dsimp only [u, E]
    rw [legendre_trace_cast hF, hq, hval]
  have hor : u = β ∨ u = -β := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hcast with heq | heq
    · apply trace_crt hp hp2 (by linarith : u ^ 2 ≤ 4 * (p : ℤ) ^ 2) (by linarith)
        ((h4.trans hu4.symm).dvd)
      rw [← CharP.intCast_eq_zero_iff F, Int.cast_sub, heq, sub_self]
    · have h := trace_crt hp hp2 (by linarith : u ^ 2 ≤ 4 * (p : ℤ) ^ 2)
        (by rw [neg_sq]; linarith : (-β) ^ 2 ≤ 4 * (p : ℤ) ^ 2) ((ht4.trans hu4.symm).dvd)
        (by rw [← CharP.intCast_eq_zero_iff F, Int.cast_sub, Int.cast_neg, heq, sub_self])
      rw [neg_neg] at h; exact h.symm
  rcases hor with h | h
  · exact ⟨E, he, h⟩
  · simpa only [neg_neg] using
      exists_isElliptic_frobeniusTrace_eq_neg (F := F) (β := -β) ⟨E, he, h⟩

private lemma exists_isElliptic_frobeniusTrace_eq_neg_two_mul {F : Type*} [Field F] [Finite F]
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hq : Nat.card F = p ^ 2) :
    ∃ W : WeierstrassCurve F, W.IsElliptic ∧ W.toAffine.frobeniusTrace = -(2 * p) := by
  obtain ⟨d, hd⟩ := hp.odd_of_ne_two hp2
  have h4 : -(2 * (p : ℤ)) ≡ (p : ℤ) ^ 2 + 1 [ZMOD 4] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨((d : ℤ) + 1) ^ 2, by rw [hd]; push_cast; ring⟩
  refine exists_trace_of_middle hp hp2 (.inr rfl) hq _ (by nlinarith) h4 ?_
  have : Fact p.Prime := ⟨hp⟩
  have := charP_of_card hp hq
  obtain ⟨t, ht, ht', hz⟩ := zero_middle hp hp2 hq
  rw [show (p - 1) / 2 = d by omega] at hz
  have hn : (p ^ 2 - 1) / 2 = d + d * p := by
    rw [show p ^ 2 = 2 * (d + d * p) + 1 by rw [hd]; ring]; omega
  refine ⟨t, ht, ht', ?_⟩
  rw [hn, middle_step hd, hz]
  simp

/-- Supersingular traces `± 2p` over a field with `p ^ 2` elements. -/
private lemma exists_isElliptic_frobeniusTrace_eq_two_mul {F : Type*} [Field F] [Finite F]
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hq : Nat.card F = p ^ 2) (β : ℤ)
    (hβ : β = 2 * p ∨ β = -(2 * p)) :
    ∃ W : WeierstrassCurve F, W.IsElliptic ∧ W.toAffine.frobeniusTrace = β := by
  have h := exists_isElliptic_frobeniusTrace_eq_neg_two_mul hp hp2 hq
  rcases hβ with rfl | rfl
  · simpa only [neg_neg] using exists_isElliptic_frobeniusTrace_eq_neg h
  · exact h

/-- Trace zero when `#F ≡ 3 (mod 4)`: the curve `y² = x³ + x`. -/
private lemma exists_isElliptic_frobeniusTrace_eq_zero {F : Type*} [Field F] [Finite F]
    (hF : Nat.card F % 4 = 3) :
    ∃ W : WeierstrassCurve F, W.IsElliptic ∧ W.toAffine.frobeniusTrace = 0 := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F % 4 = 3 := by rwa [← Nat.card_eq_fintype_card]
  have hchar : ringChar F ≠ 2 := by
    rw [Ne, FiniteField.even_card_iff_char_two]
    omega
  let _ : Fact (IsUnit (2 : F)) := ⟨(Ring.two_ne_zero hchar).isUnit⟩
  refine ⟨WeierstrassCurve.ofJ1728 F, inferInstance, ?_⟩
  have hsq : ¬IsSquare (-1 : F) := by
    rw [FiniteField.isSquare_neg_one_iff]
    omega
  have hsum : ∑ x : F, quadraticChar F (x ^ 3 + (WeierstrassCurve.ofJ1728 F).a₂ * x ^ 2 +
      (WeierstrassCurve.ofJ1728 F).a₄ * x + (WeierstrassCurve.ofJ1728 F).a₆) = 0 := by
    simpa [WeierstrassCurve.ofJ1728] using
      quadraticChar_sum_comp_eq_zero_of_odd hsq (f := fun x : F ↦ x ^ 3 + x) fun x ↦ by ring
  rw [frobeniusTrace_eq, natCard_point_eq_card_add_one_add_sum_quadraticChar hchar _ rfl rfl, hsum,
    Nat.card_eq_fintype_card]
  ring

/-- The traces that the converse needs. -/
private lemma trace_cases {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (ha : a = 1 ∨ a = 2) (β : ℤ)
    (hβ : β ^ 2 ≤ 4 * (p : ℤ) ^ a) (h4 : β ≡ (p : ℤ) ^ a + 1 [ZMOD 4]) :
    Int.gcd β p = 1 ∨ (a = 1 ∧ β = 0 ∧ p % 4 = 3) ∨
      (a = 2 ∧ (β = 2 * p ∨ β = -(2 * p))) := by
  obtain ⟨s, hs⟩ := hp.odd_of_ne_two hp2
  by_cases hdvd : (p : ℤ) ∣ β
  · right
    obtain ⟨c, rfl⟩ := hdvd
    have hP : (3 : ℤ) ≤ p := by have := hp.two_le; omega
    rw [Int.ModEq] at h4
    rcases ha with rfl | rfl
    · left
      refine ⟨rfl, ?_⟩
      have hc : (p : ℤ) * (c ^ 2 * p) ≤ (p : ℤ) * 4 := by nlinarith
      have hc' : c ^ 2 * p ≤ 4 := le_of_mul_le_mul_left hc (by linarith)
      have hc1 : -1 ≤ c ∧ c ≤ 1 := by constructor <;> nlinarith
      have hcs : c = -1 ∨ c = 0 ∨ c = 1 := by omega
      rw [pow_one] at h4
      rcases hcs with rfl | rfl | rfl
      · exfalso; omega
      · refine ⟨by ring, ?_⟩; omega
      · exfalso; omega
    · right
      refine ⟨rfl, ?_⟩
      have hc : (p : ℤ) ^ 2 * c ^ 2 ≤ (p : ℤ) ^ 2 * 4 := by nlinarith
      have hc' : c ^ 2 ≤ 4 := le_of_mul_le_mul_left hc (by positivity)
      have hc1 : -2 ≤ c ∧ c ≤ 2 := by constructor <;> nlinarith
      have hsq : (p : ℤ) ^ 2 = 4 * ((s : ℤ) ^ 2 + s) + 1 := by rw [hs]; push_cast; ring
      rw [hsq] at h4
      have hps : (p : ℤ) = 2 * s + 1 := by rw [hs]; push_cast; ring
      generalize (s : ℤ) ^ 2 + s = t at h4
      have hcs : c = -2 ∨ c = -1 ∨ c = 0 ∨ c = 1 ∨ c = 2 := by omega
      rcases hcs with rfl | rfl | rfl | rfl | rfl
      · right; ring
      · exfalso; omega
      · exfalso; omega
      · exfalso; omega
      · left; ring
  · left
    have hg : Int.gcd β p ∣ p := by
      have := Int.gcd_dvd_right β (p : ℤ)
      exact_mod_cast Int.natAbs_dvd_natAbs.mpr this
    rcases (Nat.dvd_prime hp).mp hg with h | h
    · exact h
    · exfalso
      apply hdvd
      have := Int.gcd_dvd_left β (p : ℤ)
      rwa [h] at this

/-- Existence of the traces needed by the converse. -/
private lemma exists_isElliptic_frobeniusTrace_eq_of_modEq {F : Type*} [Field F] [Finite F]
    {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (ha : a = 1 ∨ a = 2) (hq : Nat.card F = p ^ a)
    (β : ℤ) (hβ : β ^ 2 ≤ 4 * (p : ℤ) ^ a) (h4 : β ≡ (p : ℤ) ^ a + 1 [ZMOD 4]) :
    ∃ W : WeierstrassCurve F, W.IsElliptic ∧ W.toAffine.frobeniusTrace = β := by
  rcases trace_cases hp hp2 ha β hβ h4 with hcop | ⟨rfl, rfl, hp4⟩ | ⟨rfl, hβ'⟩
  · exact exists_trace_of_middle hp hp2 ha hq β hβ h4 (ordinary_middle hp hp2 ha hq β hβ h4 hcop)
  · exact exists_isElliptic_frobeniusTrace_eq_zero (by rw [hq, pow_one]; exact hp4)
  · exact exists_isElliptic_frobeniusTrace_eq_two_mul hp hp2 hq β hβ'

/-- Forward direction. -/
private lemma exists_two_vertices_of_isElliptic {F : Type*} [Field F] [Finite F] {p a : ℕ}
    (hodd : Odd (p ^ a)) (hq : Nat.card F = p ^ a) (W : WeierstrassCurve F) [W.IsElliptic]
    (h4 : 4 ∣ Nat.card W.toAffine.Point) :
    ∃ l m : ℕ, Nat.card W.toAffine.Point = 2 * m ∧ 2 * l + m = p ^ a + 1 ∧ 0 < m ∧
      ((2 * l : ℤ) - m) ^ 2 ≤ 4 * (p : ℤ) ^ a := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have hH := MathlibExt.AlgebraicGeometry.EllipticCurve.HasseBoundWanted.hasse_bound W
  have hle := W.toAffine.natCard_point_le_two_mul_natCard_add_one
  have hpos : 0 < Nat.card W.toAffine.Point := Nat.card_pos
  obtain ⟨k, hk⟩ := h4
  obtain ⟨r, hr⟩ := hodd
  rw [hq] at hH hle
  have hkr : k ≤ r := by omega
  refine ⟨r + 1 - k, 2 * k, by omega, by omega, by omega, ?_⟩
  have hQ : (p : ℤ) ^ a = 2 * r + 1 := by exact_mod_cast hr
  have hH' : ((p : ℤ) ^ a + 1 - 4 * k) ^ 2 ≤ 4 * (p : ℤ) ^ a := by
    rw [hk] at hH
    push_cast at hH
    exact hH
  have hl : (2 * ((r + 1 - k : ℕ) : ℤ) - ((2 * k : ℕ) : ℤ)) = (p : ℤ) ^ a + 1 - 4 * k := by
    rw [hQ, Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hl]
  exact hH'

/-- **Elliptic curves with point count divisible by 4 and Ramanujan graphs on two vertices.** Let
$p$ be an odd prime, let $a \in \{1, 2\}$, and let $F$ be a finite field with $q = p^a$ elements. A
natural number $N$ is the number $\#E(F)$ of $F$-points (counting the point at infinity) of some
elliptic curve $E$ over $F$ with $4 \mid N$ if and only if there are natural numbers $l$ and $m$
with $N = 2m$, $2l + m = q + 1$, $m > 0$ and $(2l - m)^2 \le 4q$.

In graph terms, $X(l, m)$ is the two-vertex graph with $l$ loops at each vertex and $m$ edges
between the two vertices. For such $l$ and $m$ it is $(q + 1)$-regular, it is connected exactly
when $m > 0$, and its non-trivial eigenvalue is $2l - m$, so the last condition says that $X(l, m)$
is Ramanujan. The paper states a bijection from $F$-isogeny classes of such curves to these
graphs; the statement above is its point-count form, and injectivity on isogeny classes is Tate's
theorem.

Source: Daniel Vallières, *Elliptic Curves over Finite Fields and Ramanujan Graphs on Two
Vertices*, INTEGERS 24 (2024), Article A8, Theorem 8 (`integers-2024-A8-thm-8`). -/
public theorem exists_isElliptic_card_eq_iff_ramanujan_two_vertices {F : Type*} [Field F]
    [Finite F] {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (ha : a = 1 ∨ a = 2)
    (hq : Nat.card F = p ^ a) (N : ℕ) :
    (∃ W : WeierstrassCurve F, W.IsElliptic ∧ Nat.card W.toAffine.Point = N ∧ 4 ∣ N) ↔
      ∃ l m : ℕ, N = 2 * m ∧ 2 * l + m = p ^ a + 1 ∧ 0 < m ∧
        ((2 * l : ℤ) - m) ^ 2 ≤ 4 * (p : ℤ) ^ a := by
  have hodd : Odd (p ^ a) := (hp.odd_of_ne_two hp2).pow
  constructor
  · rintro ⟨W, hW, rfl, h4⟩
    exact exists_two_vertices_of_isElliptic hodd hq W h4
  · rintro ⟨l, m, rfl, hlm, hm, hb⟩
    obtain ⟨r, hr⟩ := hodd
    have hlm' : 2 * (l : ℤ) + m = (p : ℤ) ^ a + 1 := by exact_mod_cast hlm
    have hr' : (p : ℤ) ^ a = 2 * r + 1 := by exact_mod_cast hr
    have h4 : (2 * l : ℤ) - m ≡ (p : ℤ) ^ a + 1 [ZMOD 4] := by
      rw [Int.ModEq]
      omega
    obtain ⟨W, hW, htr⟩ :=
      exists_isElliptic_frobeniusTrace_eq_of_modEq hp hp2 ha hq ((2 * l : ℤ) - m) hb h4
    refine ⟨W, hW, ?_, ⟨r + 1 - l, by omega⟩⟩
    have h := W.toAffine.natCard_point_add_frobeniusTrace_eq
    rw [htr, hq] at h
    push_cast at h
    have : (Nat.card W.toAffine.Point : ℤ) = 2 * m := by linarith
    exact_mod_cast this

/-- **Ordinary elliptic curves with point count divisible by 4 and Ramanujan graphs on two
vertices.** Let $p$ be an odd prime, let $a \ge 1$, and let $F$ be a finite field with $q = p^a$
elements. A natural number $N$ is the number $\#E(F)$ of $F$-points (counting the point at
infinity) of some elliptic curve $E$ over $F$ with $4 \mid N$ whose Frobenius trace
$q + 1 - \#E(F)$ is coprime to $p$ if and only if there are natural numbers $l$ and $m$ with
$N = 2m$, $2l + m = q + 1$, $m > 0$, $(2l - m)^2 \le 4q$ and $2m \not\equiv 1 \pmod p$.

A Frobenius trace coprime to $p$ is the paper's criterion for $E$ to be ordinary; since $p \mid q$,
the trace $q + 1 - 2m$ is coprime to $p$ exactly when $2m \not\equiv 1 \pmod p$. In graph terms,
$X(l, m)$ is the two-vertex graph with $l$ loops at each vertex and $m$ edges between the two
vertices; it is $(q + 1)$-regular, connected exactly when $m > 0$, and Ramanujan exactly when
$(2l - m)^2 \le 4q$. The paper states a bijection from $F$-isogeny classes of such curves to these
graphs; the statement above is its point-count form, and injectivity on isogeny classes is Tate's
theorem.

Source: Daniel Vallières, *Elliptic Curves over Finite Fields and Ramanujan Graphs on Two
Vertices*, INTEGERS 24 (2024), Article A8, Theorem 9 (`integers-2024-A8-thm-9`). -/
public theorem exists_ordinary_card_eq_iff_ramanujan_two_vertices {F : Type*} [Field F]
    [Finite F] {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (ha : 0 < a)
    (hq : Nat.card F = p ^ a) (N : ℕ) :
    (∃ W : WeierstrassCurve F, W.IsElliptic ∧ Int.gcd W.toAffine.frobeniusTrace p = 1 ∧
        Nat.card W.toAffine.Point = N ∧ 4 ∣ N) ↔
      ∃ l m : ℕ, N = 2 * m ∧ 2 * l + m = p ^ a + 1 ∧ 0 < m ∧
        ((2 * l : ℤ) - m) ^ 2 ≤ 4 * (p : ℤ) ^ a ∧ ¬ 2 * m ≡ 1 [MOD p] := by
  have hodd : Odd (p ^ a) := (hp.odd_of_ne_two hp2).pow
  have hmod (m : ℕ) : ¬ (p : ℤ) ∣ (↑(p ^ a : ℕ) : ℤ) + 1 - 2 * m ↔ ¬ 2 * m ≡ 1 [MOD p] := by
    have hdvd : (p : ℤ) ∣ (p ^ a : ℕ) := by exact_mod_cast dvd_pow_self p ha.ne'
    rw [Nat.modEq_iff_dvd, add_sub_assoc, dvd_add_right hdvd]
    simp
  have hcop (β : ℤ) : Int.gcd β p = 1 ↔ ¬ (p : ℤ) ∣ β := by
    rw [← Int.isCoprime_iff_gcd_eq_one, isCoprime_comm,
      (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd]
  constructor
  · rintro ⟨W, hW, ht, rfl, h4⟩
    obtain ⟨l, m, hn, hlm, hm, hb⟩ := exists_two_vertices_of_isElliptic hodd hq W h4
    refine ⟨l, m, hn, hlm, hm, hb, (hmod m).mp ?_⟩
    rw [hcop, frobeniusTrace_eq, hq, hn, Nat.cast_mul, Nat.cast_ofNat] at ht
    exact ht
  · rintro ⟨l, m, rfl, hlm, _, hb, hn⟩
    have he : (2 * l : ℤ) - m = (↑(p ^ a : ℕ) : ℤ) + 1 - 2 * m := by omega
    have ht : ¬ (p : ℤ) ∣ (2 * l : ℤ) - m := by rwa [he, hmod]
    obtain ⟨W, hW, htr⟩ := exists_isElliptic_frobeniusTrace_eq_of_not_dvd hp hq hb ht
    obtain ⟨d, hd⟩ := hodd
    refine ⟨W, hW, by rwa [hcop, htr], ?_, ⟨d + 1 - l, by omega⟩⟩
    rw [frobeniusTrace_eq, hq] at htr
    omega

end

end MetaMathlibExt
