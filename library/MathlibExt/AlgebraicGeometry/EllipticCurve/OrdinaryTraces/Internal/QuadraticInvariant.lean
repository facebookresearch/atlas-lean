/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.PointCount
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Tactic
import MathlibExt.AlgebraicGeometry.EllipticCurve.OrdinaryTraces.Internal.FrobeniusReduction
import MathlibExt.NumberTheory.ModularForms.HeckeOperator
import MathlibExt.NumberTheory.ModularForms.JInvariantSurjective
import MathlibExt.NumberTheory.ModularForms.ModularPolynomial.CosetProductFormula
import MathlibExt.NumberTheory.ModularForms.ModularPolynomial.DiagonalLeadingTerm
import MathlibExt.NumberTheory.ModularForms.ModularPolynomial.Symmetry

/-!
# Traces from quadratic lattices

Internal helpers for `MathlibExt.AlgebraicGeometry.EllipticCurve.OrdinaryTraces`. Over a finite
field of cardinality `p ^ a`, with `p` prime and `a` positive, each integer `t` with
`t ^ 2 < 4 * p ^ a` and `p ∤ t` occurs up to sign as a Frobenius trace. For `a = 1`, the trace `0`
also occurs.
-/

noncomputable section

namespace MetaMathlibExt.OrdinaryTraces.Internal

/-! ### Good models at a prescribed prime -/

section Good

open Polynomial WeierstrassCurve WeierstrassCurve.Affine IsLocalRing

variable {K F : Type*} [Field K] [Field F] {O : ValuationSubring ℂ} {r : O →+* K}
  {L : PeriodPair} {p a q : ℕ} {α : ℂ}

private lemma place_at (hp : p.Prime) :
    ∃ A : ValuationSubring ℂ, CharP (ResidueField A) p := by
  let I := Ideal.span {(p : ℤ)}
  have hI : I.IsPrime := (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0)).2
    (Nat.prime_iff_prime_int.1 hp)
  let R := Localization.AtPrime I
  have h (z : I.primeCompl) : IsUnit (Int.castRingHom ℂ z.val) := by
    have hz : z.val ≠ 0 := fun e => z.property (by rw [e]; exact I.zero_mem)
    exact isUnit_iff_ne_zero.2 (Int.cast_ne_zero.2 hz)
  let f : R →+* ℂ := IsLocalization.lift h
  obtain ⟨A, hh, hu⟩ := IsLocalRing.exists_factor_valuationRing f
  refine ⟨A, (CharP.charP_iff_prime_eq_zero hp).2 ?_⟩
  rw [← map_natCast (residue A), residue_eq_zero_iff]
  change ¬IsUnit (p : A)
  intro hunit
  have he : IsUnit (algebraMap ℤ R (p : ℤ)) := hu.map_nonunit _ (by
    rw [map_natCast, map_natCast]
    exact hunit)
  exact (IsLocalization.AtPrime.isUnit_to_map_iff R I _ |>.1 he)
    (Ideal.mem_span_singleton.2 (dvd_refl _))

private lemma exists_root_ring {P : O[X]} (hu : IsUnit P.leadingCoeff) (hd : 0 < P.natDegree) :
    ∃ z : O, P.eval z = 0 := by
  have hh : (P.map O.subtype).degree ≠ 0 := by
    intro hz
    rw [← natDegree_map_eq_of_injective O.subtype_injective P, natDegree, hz] at hd
    exact lt_irrefl _ hd
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ hh
  obtain ⟨z, rfl⟩ := root_lift hu hx
  exact ⟨z, O.subtype_injective (by rw [← eval_map_apply, map_zero]; exact hx)⟩

private lemma model_of_c₄ (W : WeierstrassCurve O) [W.IsElliptic] {z : O}
    (he : W.c₄ ^ 3 = z * W.Δ) : (W.map O.subtype).j = O.subtype z := by
  rw [map_j, j, he, ← coe_Δ', mul_comm z, ← mul_assoc, Units.inv_mul, one_mul]

private lemma model_odd (r : O →+* K) [IsLocalHom r] (h2 : (2 : K) ≠ 0) (z : O) :
    ∃ W : WeierstrassCurve O, ∃ _ : W.IsElliptic, (W.map O.subtype).j = O.subtype z := by
  let P : O[X] := C 256 * (X ^ 2 - C 3) ^ 3 - C z * (X ^ 2 - C 4)
  have hu : IsUnit (256 : O) := by
    rw [← isUnit_map_iff r, isUnit_iff_ne_zero, map_ofNat, show (256 : K) = 2 ^ 8 by norm_num]
    exact pow_ne_zero _ h2
  have hl : (C z * (X ^ 2 - C 4)).natDegree < (C 256 * (X ^ 2 - C 3) ^ 3 : O[X]).natDegree := by
    apply lt_of_le_of_lt (natDegree_C_mul_le ..)
    rw [natDegree_C_mul_of_isUnit hu, natDegree_pow, natDegree_sub_C, natDegree_sub_C,
      natDegree_X_pow]; decide
  have hp : IsUnit P.leadingCoeff := by
    unfold P
    rw [leadingCoeff_sub_of_degree_lt (degree_lt_degree hl), leadingCoeff_mul, leadingCoeff_C,
      ((monic_X_pow_sub_C (3 : O) two_ne_zero).pow 3).leadingCoeff, mul_one]
    exact hu
  obtain ⟨s, hs⟩ := exists_root_ring hp (by
    unfold P
    rw [natDegree_sub_eq_left_of_natDegree_lt hl, natDegree_C_mul_of_isUnit hu, natDegree_pow,
      natDegree_sub_C, natDegree_X_pow]; decide)
  simp only [P, eval_sub, eval_mul, eval_C, eval_pow, eval_X, sub_eq_zero] at hs
  let E : WeierstrassCurve O := ⟨0, s, 0, 1, 0⟩
  have hd : E.Δ = 16 * (s ^ 2 - 4) := by simp only [E, Δ, b₂, b₄, b₆, b₈]; ring
  have he : E.IsElliptic := by
    rw [isElliptic_iff, hd, ← isUnit_map_iff r, isUnit_iff_ne_zero, map_mul, map_ofNat,
      show (16 : K) = 2 ^ 4 by norm_num]
    refine mul_ne_zero (pow_ne_zero _ h2) ?_
    intro h
    have he := congrArg r hs
    rw [map_mul, map_mul, h, mul_zero, map_pow, show s ^ 2 - 3 = s ^ 2 - 4 + 1 by ring,
      map_add, h, map_one, zero_add, one_pow, mul_one] at he
    exact (hu.map r).ne_zero he
  refine ⟨E, he, model_of_c₄ E ?_⟩
  rw [hd]
  simp only [E, c₄, b₂, b₄]
  linear_combination 16 * hs

private lemma model_two (r : O →+* K) [IsLocalHom r] (h2 : (2 : K) = 0) (z : O) :
    ∃ W : WeierstrassCurve O, ∃ _ : W.IsElliptic, (W.map O.subtype).j = O.subtype z := by
  let P : O[X] := X ^ 3 * (X ^ 3 - C 24) ^ 3 - C z * (X ^ 3 - C 27)
  have hu : (X ^ 3 * (X ^ 3 - C 24) ^ 3 : O[X]).Monic :=
    (monic_X_pow 3).mul ((monic_X_pow_sub_C 24 (by decide)).pow 3)
  have hn : (X ^ 3 * (X ^ 3 - C 24) ^ 3 : O[X]).natDegree = 12 := by
    rw [(monic_X_pow 3).natDegree_mul ((monic_X_pow_sub_C 24 (by decide : 3 ≠ 0)).pow 3),
      natDegree_X_pow, natDegree_pow, natDegree_sub_C, natDegree_X_pow]
  have hl : (C z * (X ^ 3 - C 27)).natDegree < (X ^ 3 * (X ^ 3 - C 24) ^ 3 : O[X]).natDegree := by
    apply lt_of_le_of_lt (natDegree_C_mul_le ..)
    rw [hn, natDegree_sub_C, natDegree_X_pow]; decide
  have hp : P.Monic := hu.sub_of_left (degree_lt_degree hl)
  obtain ⟨s, hs⟩ := exists_root_ring (P := P) (by rw [hp.leadingCoeff]; exact isUnit_one) (by
    unfold P; rw [natDegree_sub_eq_left_of_natDegree_lt hl, hn]; decide)
  simp only [P, eval_sub, eval_mul, eval_C, eval_pow, eval_X, sub_eq_zero] at hs
  let E : WeierstrassCurve O := ⟨s, 0, 1, 0, 0⟩
  have hd : E.Δ = s ^ 3 - 27 := by simp only [E, Δ, b₂, b₄, b₆, b₈]; ring
  have he : E.IsElliptic := by
    rw [isElliptic_iff, hd, ← isUnit_map_iff r, isUnit_iff_ne_zero]
    intro h
    have he := congrArg r hs
    rw [map_mul, map_mul, h, mul_zero, map_pow r (_ - _),
      show s ^ 3 - 24 = s ^ 3 - 27 + 3 by ring, map_add, h, map_ofNat, zero_add,
      show (3 : K) = 2 + 1 by norm_num, h2, zero_add, one_pow, mul_one,
      show s ^ 3 = s ^ 3 - 27 + 27 by ring, map_add, h, map_ofNat, zero_add,
      show (27 : K) = 2 * 13 + 1 by norm_num, h2, zero_mul, zero_add] at he
    exact one_ne_zero he
  refine ⟨E, he, model_of_c₄ E ?_⟩
  rw [hd]
  simp only [E, c₄, b₂, b₄]
  linear_combination hs

private theorem trace_of_integral_j [hp : Fact p.Prime] [Finite F] [CharP F p]
    (ha : 0 < a) (hq : Nat.card F = p ^ a) (h : QuadraticBasis L α) {t : ℤ}
    (he : α ^ 2 - (t : ℂ) * α + (p : ℂ) ^ a = 0)
    (hb : t ^ 2 ≤ 4 * (p : ℤ) ^ a) (hc : ¬(p : ℤ) ∣ t ∨ (t = 0 ∧ a = 1))
    (hj : ∀ O : ValuationSubring ℂ, L.jInvariant ∈ O) :
    ∃ V : WeierstrassCurve F, V.IsElliptic ∧
      (V.toAffine.frobeniusTrace = t ∨ V.toAffine.frobeniusTrace = -t) := by
  obtain ⟨A, hA⟩ := place_at hp.out
  let K := AlgebraicClosure (ResidueField A)
  let r := (algebraMap (ResidueField A) K).comp (residue A)
  have : IsLocalHom r := RingHom.isLocalHom_comp _ _
  let _ := ZMod.algebra K p
  let _ := ZMod.algebra F p
  let i := (IsAlgClosed.lift (R := ZMod p) (S := F) (M := K)).toRingHom
  let z : A := ⟨L.jInvariant, hj A⟩
  have hv : ∃ W : WeierstrassCurve A, ∃ _ : W.IsElliptic, (W.map A.subtype).j = A.subtype z := by
    rcases eq_or_ne (2 : K) 0 with h | h
    · exact model_two r h z
    · exact model_odd r h z
  obtain ⟨W, hW, hw⟩ := hv
  exact trace_of_integral_model (W := W) r ha i hq h he hb hc hw

end Good

/-! ### Coefficients of the prime modular polynomial near infinity -/

section Modular

open Polynomial ModularCurve IsLocalRing
open scoped Polynomial.Bivariate UpperHalfPlane

variable {O : ValuationSubring ℂ} {p : ℕ} [hp : Fact p.Prime]

namespace ModularCoefficients

private lemma swap_eval (P : ℤ[X][Y]) (x y : LaurentSeries ℚ) :
    (Bivariate.swap P).eval₂ (aeval (R := ℤ) x).toRingHom y =
      P.eval₂ (aeval (R := ℤ) y).toRingHom x := by
  induction P using Polynomial.induction_on' with
  | add P Q a b => rw [map_add, eval₂_add, eval₂_add, a, b]
  | monomial i Q =>
    induction Q using Polynomial.induction_on' with
    | add Q R a b => rw [map_add, map_add, eval₂_add, eval₂_add, a, b]
    | monomial j c =>
      rw [Bivariate.swap_monomial_monomial, eval₂_monomial, eval₂_monomial]
      simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_def, eval₂_monomial]
      ring

private lemma swap_coeff (P : ℤ[X][Y]) (i j : ℕ) :
    ((Bivariate.swap P).coeff j).coeff i = (P.coeff i).coeff j := by
  induction P using Polynomial.induction_on' with
  | add P Q a b => simp only [map_add, coeff_add, a, b]
  | monomial m Q =>
    induction Q using Polynomial.induction_on' with
    | add Q R a b => simp only [map_add, coeff_add, a, b]
    | monomial n c =>
      rw [Bivariate.swap_monomial_monomial]
      by_cases hi : m = i <;> by_cases hj : n = j <;> simp [hi, hj]

private lemma coeff_symm (P : ℤ[X][Y]) (h : EvalSymm P) (i j : ℕ) :
    (P.coeff i).coeff j = (P.coeff j).coeff i := by
  have : Infinite (LaurentSeries ℚ) :=
    Infinite.of_injective (algebraMap ℚ _) (algebraMap ℚ _).injective
  have he (x : LaurentSeries ℚ) :
      (Bivariate.swap P).map (aeval (R := ℤ) x).toRingHom =
        P.map (aeval (R := ℤ) x).toRingHom := by
    apply Polynomial.funext
    intro y
    rw [eval_map, eval_map, swap_eval, h]
  have hh : (Bivariate.swap P).coeff j = P.coeff j := by
    apply Polynomial.map_injective (algebraMap ℤ (LaurentSeries ℚ)) (by
      rw [RingHom.ext_int (algebraMap ℤ (LaurentSeries ℚ))
        ((algebraMap ℚ _).comp (Int.castRingHom ℚ))]
      exact (algebraMap ℚ _).injective.comp Int.cast_injective)
    apply Polynomial.funext
    intro x
    have hi := congrArg (fun f : (LaurentSeries ℚ)[X] => f.coeff j) (he x)
    simp only [coeff_map, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_def] at hi
    rwa [eval_map, eval_map]
  rw [← swap_coeff, hh]

variable (d : ModularPolynomialData p)

private lemma degree_main : d.Φ.natDegree = p + 1 :=
  d.natDegree_eq.trans (ArithmeticFunction.dedekindPsi_prime hp.out)

private lemma degree_upper (i : ℕ) : (d.Φ.coeff i).natDegree ≤ p + 1 := by
  apply natDegree_le_iff_coeff_eq_zero.2
  intro j hj
  rw [coeff_symm _ (d.evalSymm_of_prime p), coeff_eq_zero_of_natDegree_lt
    (show d.Φ.natDegree < j by rw [degree_main]; exact hj), coeff_zero]

private lemma support_top {i j : ℕ} (h : (d.Φ.coeff i).coeff j ≠ 0) :
    i + j < 2 * p ∨ (i = p ∧ j = p) := by
  have htop : d.Φ.coeff (p + 1) = 1 := by rw [← degree_main d, d.monic.coeff_natDegree]
  have hp2 := hp.out.two_le
  have hi : i ≤ p + 1 := by
    rw [← degree_main d]
    apply le_natDegree_of_ne_zero
    rintro e
    exact h (by rw [e, coeff_zero])
  have hj := (le_natDegree_of_ne_zero h).trans (degree_upper d i)
  by_cases hi' : i = p + 1
  · rw [hi', htop, coeff_one] at h
    split at h
    · omega
    · contradiction
  by_cases hj' : j = p + 1
  · rw [coeff_symm _ (d.evalSymm_of_prime p), hj', htop, coeff_one] at h
    split at h
    · omega
    · contradiction
  omega

private lemma main_coeff : (d.Φ.coeff p).coeff p = -1 := by
  have h := d.natDegree_eval_X_and_leadingCoeff p
  have hc : (d.Φ.eval X).coeff (2 * p) = -1 := by rw [← h.1, coeff_natDegree, h.2]
  rw [eval_eq_sum_range, degree_main, finsetSum_coeff, Finset.sum_eq_single_of_mem p
    (Finset.mem_range.2 (by omega))] at hc
  · rwa [coeff_mul_X_pow', ite_eq_left (by omega : p ≤ 2 * p), show 2 * p - p = p by omega] at hc
  · intro i hi hne
    rw [coeff_mul_X_pow']
    split
    · by_contra h0
      have := support_top d h0
      omega
    · rfl

end ModularCoefficients

namespace ModularCoefficients

variable (d : ModularPolynomialData p)

private def scaledCoeff (u : O) (i : ℕ) : O :=
  ∑ j ∈ Finset.range (p + 2), ((d.Φ.coeff i).coeff j : O) * u ^ (2 * p - (i + j))

private def scaled (u : O) : O[X] :=
  ∑ i ∈ Finset.range (p + 2), C (scaledCoeff d u i) * X ^ (p + 1 - i)

private lemma scaledCoeff_zero {u : O} (hu : residue O u = 0) {i : ℕ} (hi : i ≠ p) :
    residue O (scaledCoeff d u i) = 0 := by
  rw [scaledCoeff, map_sum]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hz : (d.Φ.coeff i).coeff j = 0
  · simp [hz]
  have hs := (support_top d hz).resolve_right (fun h => hi h.1)
  rw [map_mul, map_pow, hu, zero_pow (Nat.sub_pos_of_lt hs).ne', mul_zero]

private lemma scaledCoeff_main {u : O} (hu : residue O u = 0) :
    residue O (scaledCoeff d u p) = -1 := by
  rw [scaledCoeff, map_sum, Finset.sum_eq_single_of_mem p (Finset.mem_range.2 (by omega))]
  · rw [main_coeff, show 2 * p - (p + p) = 0 by omega, pow_zero, mul_one]
    simp
  intro j _ hj
  by_cases hz : (d.Φ.coeff p).coeff j = 0
  · simp [hz]
  have hs := (support_top d hz).resolve_right (fun h => hj h.2)
  rw [map_mul, map_pow, hu, zero_pow (Nat.sub_pos_of_lt hs).ne', mul_zero]

private lemma scaled_mod {u : O} (hu : residue O u = 0) :
    (scaled d u).map (residue O) = -X := by
  rw [scaled, Polynomial.map_sum, Finset.sum_eq_single_of_mem p (Finset.mem_range.2 (by omega))]
  · rw [Polynomial.map_mul, map_C, scaledCoeff_main d hu, Polynomial.map_pow, map_X,
      show p + 1 - p = 1 by omega]; simp
  intro i _ hi
  rw [Polynomial.map_mul, map_C, scaledCoeff_zero d hu hi, C_0, zero_mul]

private lemma scaledCoeff_coe {x : ℂ} (hx : x ≠ 0) {u : O} (hu : O.subtype u = x⁻¹) (i : ℕ) :
    O.subtype (scaledCoeff d u i) = x⁻¹ ^ (2 * p) *
      (eval₂RingHom (Int.castRingHom ℂ) x (d.Φ.coeff i) * x ^ i) := by
  rw [scaledCoeff, map_sum, coe_eval₂RingHom, eval₂_eq_sum_range' _
    (show (d.Φ.coeff i).natDegree < p + 2 from Nat.lt_succ_of_le (degree_upper d i)),
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_intCast, map_pow, hu, Int.coe_castRingHom]
  by_cases hz : (d.Φ.coeff i).coeff j = 0
  · simp [hz]
  have hle : i + j ≤ 2 * p := by have := support_top d hz; omega
  rw [show x⁻¹ ^ (2 * p) = x⁻¹ ^ (2 * p - (i + j)) * x⁻¹ ^ (i + j) by
    rw [← pow_add, Nat.sub_add_cancel hle], pow_add]
  simp only [inv_pow]
  field_simp

private lemma scaled_eval {x s : ℂ} (hx : x ≠ 0) (hs : s ≠ 0) {u : O} (hu : O.subtype u = x⁻¹) :
    ((scaled d u).map O.subtype).eval s = x⁻¹ ^ (2 * p) * s ^ (p + 1) *
      (d.Φ.map (eval₂RingHom (Int.castRingHom ℂ) x)).eval (x / s) := by
  rw [scaled, Polynomial.map_sum, eval_finsetSum, eval_eq_sum_range' (show
    (d.Φ.map (eval₂RingHom (Int.castRingHom ℂ) x)).natDegree < p + 2 from
      Nat.lt_succ_of_le (natDegree_map_le.trans (degree_main d).le)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ p + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Polynomial.map_mul, map_C, scaledCoeff_coe d hx hu, Polynomial.map_pow, map_X,
    eval_mul, eval_C, eval_pow, eval_X, coeff_map, div_pow,
    show s ^ (p + 1) = s ^ (p + 1 - i) * s ^ i by rw [← pow_add, Nat.sub_add_cancel hi']]
  field_simp

end ModularCoefficients

namespace ModularCoefficients

variable (d : ModularPolynomialData p)

private lemma scaled_factor {x : ℂ} (hx : x ≠ 0) {u : O} (hu : O.subtype u = x⁻¹)
    {J : Type} [Fintype J] (hc : Fintype.card J = p + 1) (y : J → ℂ)
    (h : d.Φ.map (eval₂RingHom (Int.castRingHom ℂ) x) = ∏ j, (X - C (y j))) :
    (scaled d u).map O.subtype = C (x⁻¹ ^ (2 * p)) * ∏ j, (C x - C (y j) * X) := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.finite_singleton (0 : ℂ)).infinite_compl.mono
  intro s hs
  have hs' : s ≠ 0 := hs
  change eval s _ = eval s _
  rw [scaled_eval d hx hs' hu, h, eval_mul, eval_C, eval_prod, eval_prod, mul_assoc,
    ← hc, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [eval_sub, eval_X, eval_C, eval_sub, eval_C, eval_mul, eval_C, eval_X]
  field_simp

private lemma factor_div {x y : ℂ} (hy : y ≠ 0) :
    (X - C (x / y)) ∣ (C x - C y * X) := by
  rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_C, eval_mul, eval_C, eval_X,
    mul_div_cancel₀ _ hy, sub_self]

private lemma two_factors {x : ℂ} (hx : x ≠ 0) {u : O} (hu : O.subtype u = x⁻¹)
    {J : Type} [Fintype J] (hc : Fintype.card J = p + 1) (y : J → ℂ)
    (h : d.Φ.map (eval₂RingHom (Int.castRingHom ℂ) x) = ∏ j, (X - C (y j)))
    {i j : J} (hij : i ≠ j) (hi : y i ≠ 0) (hj : y j ≠ 0) (hx' : x / y i ∈ O) (hy' : x / y j ∈ O) :
    ∃ a b : O, (X - C a) * (X - C b) ∣ scaled d u := by
  classical
  refine ⟨⟨x / y i, hx'⟩, ⟨x / y j, hy'⟩, ?_⟩
  rw [← Polynomial.map_dvd_map _ O.subtype_injective ((monic_X_sub_C _).mul (monic_X_sub_C _)),
    scaled_factor d hx hu hc y h, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_sub,
    map_X, map_C, map_C]
  apply dvd_mul_of_dvd_right
  let f := fun k => C x - C (y k) * X
  rw [← Finset.mul_prod_erase _ f (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ f (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩), ← mul_assoc]
  exact dvd_mul_of_dvd_left (mul_dvd_mul (factor_div hi) (factor_div hj)) _

private lemma scaled_bound {u : O} (hu : residue O u = 0) {a b : O}
    (hd : (X - C a) * (X - C b) ∣ scaled d u) : False := by
  have h := Polynomial.map_dvd (residue O) hd
  rw [scaled_mod d hu, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_sub, map_X,
    map_C, map_C] at h
  have hh := natDegree_le_of_dvd h (neg_ne_zero.2 X_ne_zero)
  rw [(monic_X_sub_C _).natDegree_mul (monic_X_sub_C _), natDegree_X_sub_C, natDegree_X_sub_C,
    natDegree_neg, natDegree_X] at hh
  omega

private theorem not_two_large (O : ValuationSubring ℂ) {x : ℂ} (hx : 1 < O.valuation x)
    {J : Type} [Fintype J] (hc : Fintype.card J = p + 1) (y : J → ℂ)
    (h : d.Φ.map (eval₂RingHom (Int.castRingHom ℂ) x) = ∏ j, (X - C (y j)))
    {i j : J} (hij : i ≠ j) (hi : O.valuation x ≤ O.valuation (y i))
    (hj : O.valuation x ≤ O.valuation (y j)) : False := by
  have hx' : x ≠ 0 := by intro he; simp [he] at hx
  have hik : y i ≠ 0 := by intro e; rw [e, map_zero] at hi; exact (hx.trans_le hi).not_ge zero_le
  have hjk : y j ≠ 0 := by intro e; rw [e, map_zero] at hj; exact (hx.trans_le hj).not_ge zero_le
  have hxu : O.valuation x⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hx
  let u : O := ⟨x⁻¹, O.mem_of_valuation_le_one _ hxu.le⟩
  have hu : residue O u = 0 := (residue_eq_zero_iff _).2 (by
    change ¬IsUnit u
    exact fun he => hxu.ne ((O.valuation_eq_one_iff u).1 he))
  have e (k : J) (hk : O.valuation x ≤ O.valuation (y k)) : x / y k ∈ O := by
    rw [← O.valuation_le_one_iff, Valuation.map_div]
    exact div_le_one_of_le₀ hk zero_le
  obtain ⟨a, b, hd⟩ := two_factors d hx' (u := u) rfl hc y h hij hik hjk (e i hi) (e j hj)
  exact scaled_bound d hu hd

end ModularCoefficients

end Modular

/-! ### Modular invariants of quadratic lattices -/

section Quadratic

open Polynomial ModularCurve ModularForm
open scoped UpperHalfPlane MatrixGroups

variable {O : ValuationSubring ℂ} {p a : ℕ} [hp : Fact p.Prime] {t : ℤ}

namespace QuadraticInvariant

private def descend (p : ℕ) [Fact p.Prime] (τ : ℍ) (k : ℕ) : ℍ :=
  ⟨(τ : ℂ) / ↑(p ^ k : ℕ), by
    rw [Complex.div_natCast_im]
    exact div_pos τ.im_pos (by exact_mod_cast pow_pos (Fact.out : p.Prime).pos k)⟩

private lemma coe_descend (τ : ℍ) (k : ℕ) : (descend p τ k : ℂ) = (τ : ℂ) / p ^ k := by
  simp [descend]

private lemma descend_zero (τ : ℍ) : descend p τ 0 = τ := by
  apply UpperHalfPlane.ext; simp [coe_descend]

private lemma inversion (τ σ : ℍ) (m : ℤ) (he : (σ : ℂ) = (m : ℂ) - 1 / (τ : ℂ)) :
    WLight.jFunction τ = WLight.jFunction σ := by
  let g : SL(2, ℤ) := ⟨!![m, -1; 1, 0], by simp [Matrix.det_fin_two]⟩
  refine (WLight.jFunction_eq_iff τ σ).2 ⟨g, UpperHalfPlane.ext ?_⟩
  rw [he, UpperHalfPlane.coe_specialLinearGroup_apply]
  simp [g, algebraMap_int_eq]
  have := τ.ne_zero
  field_simp
  ring

private def neighbour (p : ℕ) (τ : ℍ) : Option (Fin p) → ℂ
  | none => WLight.jFunction (heckeDiagMatrix p • τ)
  | some j => WLight.jFunction (heckeUpperMatrix p j • τ)

private lemma neighbours (d : ModularPolynomialData p) (τ : ℍ) :
    d.Φ.map (eval₂RingHom (Int.castRingHom ℂ) (WLight.jFunction τ)) =
      ∏ j, (X - C (neighbour p τ j)) := by
  rw [Fintype.prod_option]
  exact d.map_eval₂_jFunction_eq_prod p τ

private lemma previous (τ : ℍ) (k : ℕ) :
    neighbour p (descend p τ (k + 1)) none = WLight.jFunction (descend p τ k) := by
  change WLight.jFunction (heckeDiagMatrix p • descend p τ (k + 1)) = _
  congr 1
  apply UpperHalfPlane.ext
  rw [coe_heckeDiagMatrix_smul hp.out.ne_zero, coe_descend, coe_descend, pow_succ]
  have h : (p : ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  field_simp

private lemma next (τ : ℍ) (k : ℕ) :
    neighbour p (descend p τ k) (some 0) = WLight.jFunction (descend p τ (k + 1)) := by
  change WLight.jFunction (heckeUpperMatrix p 0 • descend p τ k) = _
  congr 1
  apply UpperHalfPlane.ext
  rw [coe_heckeUpperMatrix_smul hp.out.ne_zero, coe_descend, coe_descend, pow_succ]
  simp [div_eq_mul_inv, mul_comm, mul_left_comm]

private lemma end_eq (τ : ℍ) (he : (τ : ℂ) ^ 2 - t * (τ : ℂ) + p ^ a = 0) :
    WLight.jFunction (descend p τ a) = WLight.jFunction τ := by
  apply inversion _ _ t
  rw [coe_descend, div_div_eq_mul_div, one_mul, eq_sub_iff_add_eq]
  have h := τ.ne_zero
  field_simp
  linear_combination he

private lemma wrap (τ : ℍ) (he : (τ : ℂ) ^ 2 - t * (τ : ℂ) + p ^ a = 0)
    (ht : ¬(p : ℤ) ∣ t) (ha : 0 < a) :
    ∃ j : Fin p, j ≠ 0 ∧ neighbour p τ (some j) = WLight.jFunction (descend p τ (a - 1)) := by
  let b := (-t) % (p : ℤ)
  have hp0 := hp.out.pos
  have hb0 : 0 ≤ b := Int.emod_nonneg _ (by omega)
  have hb : b < p := Int.emod_lt_of_pos _ (by omega)
  have hne : b ≠ 0 := fun hz => ht (dvd_neg.1 (Int.dvd_of_emod_eq_zero hz))
  let j : Fin p := ⟨b.toNat, by omega⟩
  have hj : j ≠ 0 := by
    intro h
    have : b.toNat = 0 := congrArg Fin.val h
    omega
  refine ⟨j, hj, ?_⟩
  have hc : (j.val : ℂ) = b := by
    change ((b.toNat : ℕ) : ℂ) = _
    exact_mod_cast Int.toNat_of_nonneg hb0
  let m := -((-t) / (p : ℤ))
  have hm : (b : ℂ) = (p : ℂ) * m - t := by
    have hh : b = (p : ℤ) * m - t := by
      unfold b m
      have h := Int.emod_add_mul_ediv (-t) p
      rw [mul_neg]; omega
    exact_mod_cast hh
  symm
  change WLight.jFunction _ = WLight.jFunction (heckeUpperMatrix p j.val • τ)
  apply inversion _ _ m
  rw [coe_heckeUpperMatrix_smul hp.out.ne_zero, hc, hm, coe_descend, div_div_eq_mul_div,
    one_mul]
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have h := τ.ne_zero
  rw [show (p : ℂ) ^ a = p ^ (a - 1) * p by rw [← pow_succ, Nat.sub_add_cancel ha]] at he
  field_simp
  linear_combination he

end QuadraticInvariant

namespace QuadraticInvariant

private lemma root_neighbour (d : ModularPolynomialData p) (τ : ℍ) (j : Option (Fin p)) :
    (d.Φ.map (eval₂RingHom (Int.castRingHom ℂ) (WLight.jFunction τ))).eval
      (neighbour p τ j) = 0 := by
  rw [neighbours, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)

private lemma neighbour_mem (d : ModularPolynomialData p) (τ : ℍ)
    (h : WLight.jFunction τ ∈ O) (j : Option (Fin p)) : neighbour p τ j ∈ O := by
  let u : O := ⟨WLight.jFunction τ, h⟩
  let g := eval₂RingHom (Int.castRingHom O) u
  have hg : O.subtype.comp g = eval₂RingHom (Int.castRingHom ℂ) (WLight.jFunction τ) := by
    apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
    simp [g, u]
  have hm := d.monic.map g
  obtain ⟨x, hx⟩ := root_lift (P := d.Φ.map g) (x := neighbour p τ j) (O := O)
    (by rw [hm.leadingCoeff]; exact isUnit_one) (by rw [map_map, hg]; exact root_neighbour d τ j)
  rw [← hx]
  exact x.property

private lemma integral_prime (d : ModularPolynomialData p) (τ : ℍ)
    (he : (τ : ℂ) ^ 2 - t * (τ : ℂ) + p ^ (1 : ℕ) = 0) (O : ValuationSubring ℂ) :
    WLight.jFunction τ ∈ O := by
  have hj := next (p := p) τ 0
  rw [descend_zero, zero_add, end_eq τ he] at hj
  have hr := root_neighbour d τ (some 0)
  rw [hj, eval_map] at hr
  let x := WLight.jFunction τ
  let g := eval₂RingHom (Int.castRingHom ℂ) x
  have hd : g (d.Φ.eval X) = 0 := by
    rw [eval, hom_eval₂, RingHom.comp_id, show g X = x by simp [g]]
    exact hr
  have hm : (-(d.Φ.eval X)).Monic := by
    rw [Monic, leadingCoeff_neg, (d.natDegree_eval_X_and_leadingCoeff p).2, neg_neg]
  have hu := hm.map (Int.castRingHom O)
  obtain ⟨w, hw⟩ := root_lift (P := (-d.Φ.eval X).map (Int.castRingHom O)) (x := x) (O := O)
    (by rw [hu.leadingCoeff]; exact isUnit_one) (by
      rw [map_map, RingHom.ext_int (O.subtype.comp (Int.castRingHom O)) (Int.castRingHom ℂ),
        Polynomial.map_neg, eval_neg, eval_map, neg_eq_zero]
      exact hd)
  change x ∈ O
  rw [← hw]
  exact w.property

private lemma prev_index (τ : ℍ) (he : (τ : ℂ) ^ 2 - t * (τ : ℂ) + p ^ a = 0)
    (ht : ¬(p : ℤ) ∣ t) (ha : 0 < a) {k : ℕ} (hk : k < a) :
    ∃ j : Option (Fin p), some 0 ≠ j ∧ ∃ l < a,
      neighbour p (descend p τ k) j = WLight.jFunction (descend p τ l) := by
  cases k with
  | zero =>
    obtain ⟨j, hj, hj'⟩ := wrap τ he ht ha
    exact ⟨some j, fun e => hj (Option.some.inj e).symm, a - 1, by omega,
      by rwa [descend_zero]⟩
  | succ k => exact ⟨none, by simp, k, by omega, previous τ k⟩

private lemma integral_cycle (d : ModularPolynomialData p) (τ : ℍ)
    (he : (τ : ℂ) ^ 2 - t * (τ : ℂ) + p ^ a = 0) (ha : 0 < a)
    (ht : ¬(p : ℤ) ∣ t) (O : ValuationSubring ℂ) : WLight.jFunction τ ∈ O := by
  by_contra h
  have hout (i : ℕ) : WLight.jFunction (descend p τ i) ∉ O := by
    induction i with
    | zero => rwa [descend_zero]
    | succ i ih =>
      intro hm
      exact ih (by rw [← previous τ i]; exact neighbour_mem d _ hm none)
  let v (k : ℕ) := O.valuation (WLight.jFunction (descend p τ k))
  obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image (Finset.range a) v
    (Finset.nonempty_range_iff.2 ha.ne')
  have hlarge : 1 < v k := lt_of_not_ge (fun hx => hout k (O.mem_of_valuation_le_one _ hx))
  have hk' := Finset.mem_range.1 hk
  have h₁ : v k ≤ O.valuation (neighbour p (descend p τ k) (some 0)) := by
    rw [next]
    by_cases e : k + 1 = a
    · rw [e, end_eq τ he]
      have hh := hmin 0 (Finset.mem_range.2 ha)
      simpa only [v, descend_zero] using hh
    · exact hmin _ (Finset.mem_range.2 (by omega))
  have hc : Fintype.card (Option (Fin p)) = p + 1 := by simp
  obtain ⟨j, hj, l, hl, he'⟩ := prev_index τ he ht ha hk'
  exact ModularCoefficients.not_two_large d O (x := WLight.jFunction (descend p τ k)) hlarge hc
    (neighbour p (descend p τ k)) (neighbours d _) hj h₁ (by
      rw [he']; exact hmin l (Finset.mem_range.2 hl))

private lemma integral (τ : ℍ) (he : (τ : ℂ) ^ 2 - t * (τ : ℂ) + p ^ a = 0) (ha : 0 < a)
    (hc : ¬(p : ℤ) ∣ t ∨ (t = 0 ∧ a = 1)) (O : ValuationSubring ℂ) : WLight.jFunction τ ∈ O := by
  obtain ⟨d, -⟩ := exists_modularPolynomialData_evalSymm p
  rcases hc with ht | ⟨-, rfl⟩
  · exact integral_cycle d τ he ha ht O
  · exact integral_prime d τ he O

end QuadraticInvariant

omit hp in
private lemma quadratic_root (h : t ^ 2 < 4 * (p : ℤ) ^ a) :
    ∃ τ : ℍ, (τ : ℂ) ^ 2 - t * (τ : ℂ) + p ^ a = 0 := by
  let D := 4 * (p : ℝ) ^ a - (t : ℝ) ^ 2
  have hd : 0 < D := sub_pos.mpr (by exact_mod_cast h)
  let w : ℂ := Real.sqrt D
  have hw : w ^ 2 = 4 * (p : ℂ) ^ a - (t : ℂ) ^ 2 := by
    rw [show w = ↑(Real.sqrt D) from rfl, ← Complex.ofReal_pow, Real.sq_sqrt hd.le]
    unfold D
    push_cast
    rfl
  have hi : 0 < (((t : ℂ) + w * Complex.I) / 2).im := by
    rw [Complex.div_ofNat_im]
    simpa [w] using half_pos (Real.sqrt_pos.2 hd)
  refine ⟨⟨_, hi⟩, ?_⟩
  change (((t : ℂ) + w * Complex.I) / 2) ^ 2 - t * (((t : ℂ) + w * Complex.I) / 2) + p ^ a = 0
  rw [div_pow, add_sq, mul_pow, Complex.I_sq, hw]
  ring

/-- Over a finite field with `p ^ a` elements, `t` or `-t` is a Frobenius trace if
`t ^ 2 < 4 p ^ a` and `p ∤ t`, or if `t = 0` and `a = 1`. -/
public theorem trace_of_quadratic {F : Type*} [Field F] [Finite F] [CharP F p]
    (ha : 0 < a) (hq : Nat.card F = p ^ a)
    (hb : t ^ 2 < 4 * (p : ℤ) ^ a) (hc : ¬(p : ℤ) ∣ t ∨ (t = 0 ∧ a = 1)) :
    ∃ V : WeierstrassCurve F, V.IsElliptic ∧
      (V.toAffine.frobeniusTrace = t ∨ V.toAffine.frobeniusTrace = -t) := by
  obtain ⟨τ, he⟩ := quadratic_root hb
  let L := PeriodPair.ofTau (τ : ℂ) τ.im_pos.ne'
  have h : QuadraticBasis L τ := by
    refine ⟨τ.im_pos.ne', fun z => ?_⟩
    rw [PeriodPair.mem_lattice]
    simp only [L, PeriodPair.ofTau, mul_one]
  apply trace_of_integral_j ha hq h he hb.le hc
  unfold L
  rw [PeriodPair.jInvariant_ofTau_eq_jFunction]
  exact QuadraticInvariant.integral τ he ha hc

end Quadratic

end MetaMathlibExt.OrdinaryTraces.Internal
