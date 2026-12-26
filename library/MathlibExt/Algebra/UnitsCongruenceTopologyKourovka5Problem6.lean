/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Units of finitely generated domains of positive characteristic (Kourovka Notebook Problem 5.6)

Kourovka Notebook, Archive of Solved Problems, Problem 5.6 (B. A. F. Wehrfritz): if R is a finitely
generated integral domain of characteristic p > 0, does the profinite (ideal) topology of R induce
the profinite topology on the group of units of R? It does for p = 0.
-/

module

public import Mathlib.GroupTheory.Index
public import Mathlib.RingTheory.FiniteType

import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Finiteness.Finsupp
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Localization.AsSubring
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Norm.Defs
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Valuation.Algebraic
import Mathlib.RingTheory.Valuation.ExtendToLocalization
import Mathlib.RingTheory.Valuation.Extension
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Congruence subgroups in unit groups

Noether normalization and the valuations of conjugates at infinity give a finite tuple
of integer coordinates on the units, with algebraic kernel. These coordinates bound the
rank but need not themselves come from finite quotients. Instead, specialize at a
transcendental unit and use the degree of a determinant over a rational function field.
A resultant over a finite group ring detects this degree modulo any positive integer.
The kernel of the resulting character has smaller rank, so induction applies.
-/

namespace UnitsCongruence

/-! ## Extending the total degree valuation -/

section DegreeValuation

open MvPolynomial
open scoped WithZero nonZeroDivisors

variable {k K Ω : Type} [Field k] [Field K] [Field Ω]

open Classical in
private theorem exists_totalDegreeValuation (s : ℕ) :
    ∃ v : Valuation (MvPolynomial (Fin s) k) ℤᵐ⁰,
      ∀ p, v p = if p = 0 then 0 else WithZero.exp (p.totalDegree : ℤ) := by
  refine ⟨{ toFun := fun p ↦ if p = 0 then 0 else WithZero.exp (p.totalDegree : ℤ)
            map_zero' := by simp
            map_one' := by simp
            map_mul' := ?_
            map_add_le_max' := ?_ }, fun _ ↦ rfl⟩
  · intro p q
    by_cases hp : p = 0
    · simp [hp]
    by_cases hq : q = 0
    · simp [hq]
    simp [hp, hq, totalDegree_mul_of_isDomain hp hq, WithZero.exp_add]
  · intro p q
    by_cases hp : p = 0
    · simp [hp]
    by_cases hq : q = 0
    · simp [hq]
    by_cases h : p + q = 0
    · simp [h]
    simp only [ite_eq_right hp, ite_eq_right hq, ite_eq_right h, le_max_iff,
      WithZero.exp_le_exp, Int.ofNat_le]
    exact le_max_iff.mp (totalDegree_add p q)

/-- The elements of the polynomial ring bounded by one at infinity are constants. -/
private theorem exists_degreeValuation (s : ℕ) [Algebra (MvPolynomial (Fin s) k) K]
    [IsFractionRing (MvPolynomial (Fin s) k) K] :
    ∃ v : Valuation K ℤᵐ⁰, ∀ p : MvPolynomial (Fin s) k,
      v (algebraMap _ K p) ≤ 1 → p = C (p.coeff 0) := by
  classical
  obtain ⟨v, hv⟩ := exists_totalDegreeValuation (k := k) s
  have hs : (MvPolynomial (Fin s) k)⁰ ≤ v.supp.primeCompl := by
    intro p hp
    change v p ≠ 0
    rw [hv, ite_eq_right (nonZeroDivisors.ne_zero hp)]
    exact WithZero.exp_ne_zero
  refine ⟨v.extendToLocalization hs K, fun p h ↦ totalDegree_eq_zero_iff_eq_C.mp ?_⟩
  by_cases hp : p = 0
  · simp [hp]
  rw [Valuation.extendToLocalization_apply_map_apply, hv, ite_eq_right hp, ← WithZero.exp_zero,
    WithZero.exp_le_exp] at h
  omega

/-- A dominating valuation ring in a field extension gives the original comparisons on the base. -/
private theorem exists_extension [Algebra K Ω] (v : Valuation K ℤᵐ⁰) :
    ∃ W : ValuationSubring Ω, v.HasExtension W.valuation := by
  let f := (algebraMap K Ω).comp v.valuationSubring.subtype
  obtain ⟨W, hW, hlocal⟩ := IsLocalRing.exists_factor_valuationRing f
  refine ⟨W, ⟨Valuation.isEquiv_of_val_le_one fun x ↦ ?_⟩⟩
  rw [Valuation.comap_apply, W.valuation_le_one_iff, ← v.mem_valuationSubring_iff]
  refine ⟨fun hx ↦ hW ⟨x, hx⟩, fun hx ↦ ?_⟩
  by_contra hn
  have hx0 : x ≠ 0 := fun h ↦ hn (h ▸ v.valuationSubring.zero_mem)
  have hi : x⁻¹ ∈ v.valuationSubring := (v.valuationSubring.mem_or_inv_mem x).resolve_left hn
  let y : v.valuationSubring := ⟨x⁻¹, hi⟩
  have hy : IsUnit (f.codRestrict W.toSubring hW y) := by
    refine isUnit_of_dvd_unit ⟨(⟨_, hx⟩ : W.toSubring), ?_⟩ isUnit_one
    symm
    apply Subtype.ext
    change algebraMap K Ω x⁻¹ * algebraMap K Ω x = 1
    rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
  have e := (v.valuationSubring.valuation_eq_one_iff y).mp (hlocal.map_nonunit y hy)
  have e' : v x⁻¹ = 1 := v.isEquiv_valuation_valuationSubring.eq_one_iff_eq_one.mpr e
  rw [map_inv₀, inv_eq_one] at e'
  exact hn ((v.mem_valuationSubring_iff x).mpr e'.le)

end DegreeValuation

/-! ## Finitely many integral coordinates on units modulo constants -/

section UnitRank

open Polynomial
open scoped WithZero

variable {k R K L Ω : Type} [Field k] [CommRing R] [IsDomain R] [Algebra k R]
  [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
  [Field Ω] [Algebra K Ω]

-- Raising to the factorial of the degree puts every value back in the base value group.
private theorem exists_coordinate (v : Valuation K ℤᵐ⁰) (W : ValuationSubring Ω)
    [v.HasExtension W.valuation] (σ : L →ₐ[K] Ω) :
    ∃ d : Additive Lˣ →+ ℤ, ∀ u : Lˣ, d (.ofMul u) = 0 → σ u ∈ W := by
  let N := (Module.finrank K L).factorial
  let w := W.valuation
  have aux (u : Lˣ) : ∃ r : K, w (σ u) ^ N = w (algebraMap K Ω r) := by
    obtain ⟨n, r, hn, hd, he⟩ := w.exists_map_pow_eq_map_algebraMap_of_isAlgebraic
      ((Algebra.IsAlgebraic.isAlgebraic (u : L)).algHom σ)
    rw [minpoly.algHom_eq σ σ.injective] at hd
    obtain ⟨a, ha⟩ := Nat.dvd_factorial hn (hd.trans (minpoly.natDegree_le (u : L)))
    refine ⟨r ^ a, ?_⟩
    unfold N
    rw [ha, pow_mul, he, _root_.map_pow, _root_.map_pow]
  choose r hr using aux
  have hr0 (u : Lˣ) : v (r u) ≠ 0 := by
    apply v.ne_zero_iff.mpr
    intro h
    have e := hr u
    rw [h, map_zero, map_zero] at e
    exact pow_ne_zero _ (w.ne_zero_iff.mpr ((u.isUnit.map σ).ne_zero)) e
  let d : Additive Lˣ →+ ℤ := AddMonoidHom.mk' (fun u ↦ (v (r u.toMul)).log) (by
    intro x y
    change (v (r (x.toMul * y.toMul))).log = _
    have eq : v (r (x.toMul * y.toMul)) = v (r x.toMul * r y.toMul) := by
      apply (Valuation.HasExtension.val_map_eq_iff v W.valuation _ _).mp
      change w _ = w _
      rw [← hr, Units.val_mul, _root_.map_mul, _root_.map_mul, mul_pow, hr, hr,
        _root_.map_mul, _root_.map_mul]
    rw [eq, _root_.map_mul, WithZero.log_mul (hr0 _) (hr0 _)])
  refine ⟨d, fun u hu ↦ (W.valuation_le_one_iff _).mp ?_⟩
  change (v (r u)).log = 0 at hu
  have hv := WithZero.exp_log (hr0 u)
  rw [hu, WithZero.exp_zero] at hv
  have h1 := (Valuation.HasExtension.val_map_eq_one_iff v W.valuation _).mpr hv.symm
  by_contra! h
  exact (one_lt_pow₀ h (Nat.factorial_ne_zero (Module.finrank K L))).ne ((hr u).trans h1).symm

-- Work with the multiset of roots: the extension need not be separable.
private theorem coeff_mem [IsAlgClosed Ω] (W : ValuationSubring Ω) (x : L)
    (hx : ∀ σ : L →ₐ[K] Ω, σ x ∈ W) (i : ℕ) :
    algebraMap K Ω ((minpoly K x).coeff i) ∈ W := by
  classical
  let p := (minpoly K x).map (algebraMap K Ω)
  have hp : p.Monic := (minpoly.monic (Algebra.IsIntegral.isIntegral x)).map _
  have hl : p ∈ lifts W.subtype := by
    rw [(IsAlgClosed.splits p).eq_prod_roots_of_monic hp]
    apply Subsemiring.multiset_prod_mem
    intro f hf
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hf
    have hy' : y ∈ (minpoly K x).rootSet Ω := by
      rw [rootSet_def, Finset.mem_coe, Multiset.mem_toFinset]
      exact hy
    rw [← Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly Ω x] at hy'
    obtain ⟨σ, rfl⟩ := hy'
    refine ⟨X - C (⟨σ x, hx σ⟩ : W), ?_⟩
    change Polynomial.map W.subtype _ = _
    rw [Polynomial.map_sub, map_X, map_C]
    rfl
  obtain ⟨a, ha⟩ := (lifts_iff_coeff_lifts p).mp hl i
  rw [← coeff_map]
  exact ha ▸ a.property

private theorem exists_coordinates_of_finite {s : ℕ}
    [Algebra (MvPolynomial (Fin s) k) R] [IsScalarTower k (MvPolynomial (Fin s) k) R]
    [FaithfulSMul (MvPolynomial (Fin s) k) R] [Module.Finite (MvPolynomial (Fin s) k) R] :
    ∃ (ι : Type) (_ : Finite ι) (ν : Additive Rˣ →+ (ι → ℤ)),
      ∀ u : Rˣ, ν (.ofMul u) = 0 → IsAlgebraic k (u : R) := by
  let A := MvPolynomial (Fin s) k
  let K := FractionRing A
  let L := FractionRing R
  let Ω := AlgebraicClosure K
  let : Algebra K L := FractionRing.liftAlgebra A L
  obtain ⟨v, hv⟩ := exists_degreeValuation (k := k) (K := K) s
  obtain ⟨W, hW⟩ := exists_extension (Ω := Ω) v
  choose d hd using fun σ : L →ₐ[K] Ω ↦ exists_coordinate v W σ
  let j := (Units.map (algebraMap R L).toMonoidHom).toAdditive
  refine ⟨L →ₐ[K] Ω, inferInstance, (AddMonoidHom.pi d).comp j, ?_⟩
  intro u hu
  have hx (σ : L →ₐ[K] Ω) : σ (algebraMap R L (u : R)) ∈ W :=
    hd σ (j (.ofMul u)).toMul (congrFun hu σ)
  have hi : IsIntegral A (u : R) := Algebra.IsIntegral.isIntegral _
  have hl : minpoly A (u : R) ∈ lifts (algebraMap k A) := by
    rw [lifts_iff_coeff_lifts]
    intro i
    have hm := coeff_mem W _ hx i
    rw [minpoly.isIntegrallyClosed_eq_field_fractions K L hi, coeff_map,
      ← W.valuation_le_one_iff, Valuation.HasExtension.val_map_le_one_iff v W.valuation] at hm
    exact ⟨_, (hv _ hm).symm⟩
  obtain ⟨p, hp⟩ := hl
  change p.map (algebraMap k A) = minpoly A (u : R) at hp
  refine ⟨p, ?_, ?_⟩
  · intro h
    rw [h, Polynomial.map_zero] at hp
    exact minpoly.ne_zero hi hp.symm
  · rw [← aeval_map_algebraMap A, hp, minpoly.aeval]

/-- A finite tuple of integer-valued homomorphisms whose common kernel is algebraic
    over the base field. -/
private theorem exists_coordinates (k R : Type) [Field k] [CommRing R] [IsDomain R] [Algebra k R]
    [Algebra.FiniteType k R] :
    ∃ (ι : Type) (_ : Finite ι) (ν : Additive Rˣ →+ (ι → ℤ)),
      ∀ u : Rˣ, ν (.ofMul u) = 0 → IsAlgebraic k (u : R) := by
  obtain ⟨s, f, hf, hfin⟩ := exists_finite_inj_algHom_of_fg k R
  let A := MvPolynomial (Fin s) k
  let : Algebra A R := f.toRingHom.toAlgebra
  have : IsScalarTower k A R := IsScalarTower.of_algebraMap_eq fun x ↦ (f.commutes x).symm
  have : FaithfulSMul A R := (faithfulSMul_iff_algebraMap_injective A R).mpr hf
  have : Module.Finite A R := RingHom.finite_algebraMap.mp hfin
  exact exists_coordinates_of_finite (s := s)

end UnitRank

/-! ## A finite coefficient ring retaining the full order of a cyclic group -/

section CyclicCoefficient

open Polynomial

variable {k D : Type} [Field k] [Finite k] [CommRing D] [Nontrivial D] [Algebra k D]

/-- The group basis remembers equality of exponents modulo `m`, even in bad characteristic. -/
private theorem exists_cyclicCoefficient (k : Type) [Field k] [Finite k] (m : ℕ) (hm : 0 < m) :
    ∃ (D : Type) (_ : CommRing D) (_ : Nontrivial D) (_ : Algebra k D) (_ : Finite D) (z : D),
      IsUnit z ∧ ∀ i j : ℕ, z ^ i = z ^ j → (m : ℤ) ∣ (i : ℤ) - j := by
  have : NeZero m := ⟨hm.ne'⟩
  let G := Multiplicative (ZMod m)
  let g : G := .ofAdd 1
  let e := MonoidAlgebra.of k G
  refine ⟨MonoidAlgebra k G, inferInstance, inferInstance, inferInstance,
    Module.finite_of_finite k, e g, (Group.isUnit g).map e, ?_⟩
  intro i j h
  rw [← map_pow e g i, ← map_pow e g j] at h
  have he := congrArg Multiplicative.toAdd (MonoidAlgebra.of_injective h)
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
    sub_eq_zero]
  simpa [toAdd_pow, g, G] using he

/-- A monic relation whose degree kills all nonzero scalars and whose constant term
makes `Q` invertible in the finite quotient. -/
private theorem exists_testPolynomial [Finite D] {Q : k[X]} (hQ : Q.Monic) {z : D} (hz : IsUnit z) :
    ∃ h : D[X], h.Monic ∧ 0 < h.natDegree ∧ Even h.natDegree ∧
      (∀ a : k, a ≠ 0 → a ^ h.natDegree = 1) ∧
      Q.map (algebraMap k D) ∣ h - C z ∧
      Finite (AdjoinRoot h) ∧ IsUnit (AdjoinRoot.mk h (Q.map (algebraMap k D))) := by
  let := Fintype.ofFinite k
  let b := (Fintype.card k - 1) * (2 * (Q.natDegree + 1))
  have hb : Q.natDegree < b := by
    have ht : 0 < Fintype.card k - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
    exact lt_of_lt_of_le (by omega : Q.natDegree < 2 * (Q.natDegree + 1))
      (Nat.le_mul_of_pos_left _ ht)
  let q := Q.map (algebraMap k D)
  let p := X ^ (b - Q.natDegree) * q
  have hq : q.Monic := hQ.map _
  have hp : p.Monic := (monic_X_pow _).mul hq
  have hpb : p.natDegree = b := by
    rw [show p = _ from rfl, natDegree_X_pow_mul _ hq.ne_zero, hQ.natDegree_map]
    omega
  have hlt : (C z).natDegree < p.natDegree := by rw [natDegree_C, hpb]; omega
  let h := C z + p
  have hh : h.Monic := hp.add_of_right (degree_lt_degree hlt)
  have hd : h.natDegree = b := (natDegree_add_eq_right_of_natDegree_lt hlt).trans hpb
  have hdiv : q ∣ h - C z := by
    dsimp only [h]
    rw [add_sub_cancel_left]
    exact dvd_mul_left _ _
  have := hh.finite_adjoinRoot
  refine ⟨h, hh, by omega, ?_, ?_, hdiv, Module.finite_of_finite D, ?_⟩
  · rw [hd]
    exact Even.mul_left (even_two_mul _) _
  · intro a ha
    rw [hd, show b = _ from rfl, pow_mul, FiniteField.pow_card_sub_one_eq_one a ha, one_pow]
  · apply isUnit_of_dvd_unit (map_dvd (AdjoinRoot.mk h) hdiv)
    rw [map_sub, AdjoinRoot.mk_self, zero_sub]
    exact ((hz.map C).map (AdjoinRoot.mk h)).neg

end CyclicCoefficient

/-! ## Detecting the degree of a rational function by a finite quotient -/

section ResultantTest

open Polynomial

variable {k D : Type} [Field k] [CommRing D] [Nontrivial D] [Algebra k D]

omit [Nontrivial D] in
private theorem resultant_congr {h f g : D[X]} (hh : h.Monic)
    (he : AdjoinRoot.mk h f = AdjoinRoot.mk h g) : h.resultant f = h.resultant g := by
  obtain ⟨p, hp⟩ := AdjoinRoot.mk_eq_mk.mp he
  let N := f.natDegree + g.natDegree + (p.natDegree + h.natDegree)
  have pad (r : D[X]) (hr : r.natDegree ≤ N) : h.resultant r = h.resultant r h.natDegree N := by
    conv_rhs => rw [← Nat.add_sub_of_le hr, resultant_add_right_deg _ _ _ _ _ le_rfl,
      hh.coeff_natDegree, one_pow, one_mul]
  rw [pad f (by unfold N; omega), pad g (by unfold N; omega)]
  have hf : f = g + h * p := by rw [← hp]; abel
  rw [hf, resultant_add_mul_right _ _ _ _ _ (by unfold N; omega) le_rfl]

private theorem resultant_factor {h : D[X]} {z : D} (he : Even h.natDegree)
    (hc : ∀ a : k, a ≠ 0 → a ^ h.natDegree = 1) {f : k[X]} (hf : f ≠ 0)
    (hd : f.map (algebraMap k D) ∣ h - C z) (hh : 0 < h.natDegree) :
    h.resultant (f.map (algebraMap k D)) = z ^ f.natDegree := by
  let i := algebraMap k D
  have hi := i.injective
  have hf' : IsUnit (f.map i).leadingCoeff := by
    rw [leadingCoeff_map_of_injective hi]
    exact (isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hf)).map i
  obtain ⟨p, hp⟩ := hd
  have hdeg : (h - C z).natDegree = h.natDegree :=
    natDegree_sub_eq_left_of_natDegree_lt (by rwa [natDegree_C])
  have hp0 : p ≠ 0 := by
    intro e
    rw [hp, e, mul_zero, natDegree_zero] at hdeg
    exact hh.ne hdeg
  have hdp : p.natDegree + (f.map i).natDegree ≤ h.natDegree := by
    rw [add_comm, ← natDegree_mul' (hf'.mul_right_eq_zero.not.mpr (leadingCoeff_ne_zero.mpr hp0)),
      ← hp, hdeg]
  have heq : C z + f.map i * p = h := by rw [← hp]; abel
  have hres := resultant_add_mul_right (f.map i) (C z) p _ _ hdp le_rfl
  rw [heq] at hres
  change h.resultant (f.map i) = _
  rw [resultant_comm, (he.mul_right _).neg_one_pow, one_mul, hres, resultant_C_right,
    coeff_natDegree, leadingCoeff_map_of_injective hi, ← _root_.map_pow,
    hc _ (leadingCoeff_ne_zero.mpr hf), map_one, one_mul, natDegree_map_eq_of_injective hi]

private theorem resultant_divisor {h : D[X]} {z : D} (he : Even h.natDegree)
    (hc : ∀ a : k, a ≠ 0 → a ^ h.natDegree = 1) {Q : k[X]}
    (hd : Q.map (algebraMap k D) ∣ h - C z) (hh : 0 < h.natDegree)
    {f : k[X]} (hf : f ≠ 0) {n : ℕ} (hfn : f ∣ Q ^ n) :
    h.resultant (f.map (algebraMap k D)) = z ^ f.natDegree := by
  let i := algebraMap k D
  induction f using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => contradiction
  | h₂ a ha => exact resultant_factor he hc hf ((Polynomial.map_dvd i (ha.dvd : a ∣ Q)).trans hd) hh
  | h₃ a p ha hp ih =>
    have hpQ := hp.dvd_of_dvd_pow (dvd_of_mul_right_dvd hfn)
    have hp' := resultant_factor he hc hp.ne_zero ((map_dvd i hpQ).trans hd) hh
    have ha' := ih ha (dvd_of_mul_left_dvd hfn)
    have hdeg : ((p * a).map i).natDegree = (p.map i).natDegree + (a.map i).natDegree := by
      simp only [natDegree_map_eq_of_injective i.injective, natDegree_mul hp.ne_zero ha]
    change h.resultant ((p * a).map i) = _
    rw [hdeg, Polynomial.map_mul, resultant_mul_right _ _ _ _ le_rfl, hp', ha',
      natDegree_mul hp.ne_zero ha, pow_add]

/-- On the units of a localization at one monic polynomial, degree modulo `m`
vanishes on the kernel of reduction to a finite ring. -/
private theorem exists_scalar_test [Finite k] {Q : k[X]} (hQ : Q.Monic)
    (B : Subalgebra k[X] (RatFunc k)) [IsLocalization.Away Q B] (m : ℕ) (hm : 0 < m) :
    ∃ (S : Type) (_ : CommRing S) (_ : Finite S) (g : B →+* S),
      ∀ x : B, IsUnit x → g x = 1 → (m : ℤ) ∣ (x : RatFunc k).intDegree := by
  obtain ⟨D, _, _, _, _, z, hz, hz'⟩ := exists_cyclicCoefficient k m hm
  obtain ⟨h, hh, hd, he, hc, hdiv, hfin, hunit⟩ := exists_testPolynomial hQ hz
  let f := (AdjoinRoot.mk h).comp (mapRingHom (algebraMap k D))
  have hQ' : IsUnit (f Q) := hunit
  let g : B →+* AdjoinRoot h := IsLocalization.Away.lift Q hQ'
  refine ⟨AdjoinRoot h, inferInstance, hfin, g, ?_⟩
  intro x hx hxg
  obtain ⟨y, hxy⟩ := isUnit_iff_exists_inv.mp hx
  obtain ⟨n, F, hF⟩ := IsLocalization.Away.surj Q x
  obtain ⟨l, G, hG⟩ := IsLocalization.Away.surj Q y
  have hinj : Function.Injective (algebraMap k[X] B) :=
    fun a b e ↦ RatFunc.algebraMap_injective k (congrArg B.val e)
  have hFd : F ∣ Q ^ (n + l) := by
    refine ⟨G, hinj ?_⟩
    rw [_root_.map_pow, _root_.map_mul, ← hF, ← hG, mul_mul_mul_comm x, hxy, one_mul, pow_add]
  have hF0 := ne_zero_of_dvd_ne_zero (pow_ne_zero (n + l) hQ.ne_zero) hFd
  rw [← _root_.map_pow] at hF
  have hfg : f F = f (Q ^ n) := by
    have eq := congrArg g hF
    rw [_root_.map_mul, hxg, one_mul] at eq
    simpa only [g, IsLocalization.Away.lift_eq] using eq.symm
  have hr := resultant_congr hh (f := F.map (algebraMap k D))
    (g := (Q ^ n).map (algebraMap k D)) hfg
  rw [resultant_divisor he hc hdiv hd hF0 hFd,
    resultant_divisor he hc hdiv hd (pow_ne_zero n hQ.ne_zero) (dvd_refl _)] at hr
  have hB := congrArg B.val hF
  rw [_root_.map_mul, B.val.commutes, B.val.commutes] at hB
  have hdeg := congrArg RatFunc.intDegree hB
  have h0 : algebraMap k[X] (RatFunc k) (Q ^ n) ≠ 0 :=
    fun e ↦ pow_ne_zero n hQ.ne_zero ((RatFunc.algebraMap_injective k) (e.trans (map_zero _).symm))
  rw [RatFunc.intDegree_mul (hx.map B.val).ne_zero h0, RatFunc.intDegree_polynomial,
    RatFunc.intDegree_polynomial] at hdeg
  rw [Subalgebra.val_apply] at hdeg
  rw [eq_sub_of_add_eq hdeg]
  exact hz' _ _ hr

end ResultantTest

/-! ## Specialization at a transcendental element -/

section RationalSpecialization

open Polynomial

variable {k R : Type} [Field k] [CommRing R] [IsDomain R] [Algebra k R]
  [Algebra.FiniteType k R]

-- Extend scalars inside the fraction field, where the transcendental element can be inverted.
-- The maximal quotient need not be injective on the original ring.
private theorem exists_specialization {u : R} (hu : Transcendental k u) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra (RatFunc k) E) (_ : FiniteDimensional (RatFunc k) E)
      (f : R →+* E), f u = algebraMap (RatFunc k) E RatFunc.X := by
  let L := FractionRing R
  let j := algebraMap R L
  let e := j.comp (aeval (R := k) u).toRingHom
  have he : Function.Injective e := (IsFractionRing.injective R L).comp
    (transcendental_iff_injective.mp hu)
  let : Algebra (RatFunc k) L := (IsFractionRing.lift (K := RatFunc k) he).toAlgebra
  have h (p : k[X]) : algebraMap (RatFunc k) L (algebraMap k[X] (RatFunc k) p) =
      j (aeval u p) := IsFractionRing.lift_algebraMap he p
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := R)
  let B := Algebra.adjoin (RatFunc k) (j '' (s : Set R))
  have hB (x : R) : j x ∈ B := by
    have hx : x ∈ Algebra.adjoin k (s : Set R) := hs.symm ▸ Algebra.mem_top
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin ⟨x, hx, rfl⟩
    | algebraMap a =>
      rw [← aeval_C u a, ← h]
      exact B.algebraMap_mem _
    | add x y _ _ hx hy => rw [_root_.map_add]; exact B.add_mem hx hy
    | mul x y _ _ hx hy => rw [_root_.map_mul]; exact B.mul_mem hx hy
  let g : R →+* B := j.codRestrict B hB
  have hg : g u = algebraMap (RatFunc k) B RatFunc.X := by
    apply Subtype.ext
    change j u = algebraMap (RatFunc k) L RatFunc.X
    rw [← RatFunc.algebraMap_X, h, aeval_X]
  have : Algebra.FiniteType (RatFunc k) B := Algebra.FiniteType.adjoin_of_finite
    (s.finite_toSet.image j)
  obtain ⟨I, hI⟩ := Ideal.exists_maximal B
  let := Ideal.Quotient.field I
  refine ⟨B ⧸ I, inferInstance, inferInstance,
    finite_of_finite_type_of_isJacobsonRing (RatFunc k) (B ⧸ I),
    (Ideal.Quotient.mk I).comp g, ?_⟩
  rw [RingHom.comp_apply, hg]
  exact (Ideal.Quotient.mkₐ (RatFunc k) I).commutes _

/-- The determinant in a regular representation of the residue field sends `u` to
`X` raised to the positive dimension of that representation. -/
private theorem exists_matrix {u : R} (hu : Transcendental k u) :
    ∃ (n : ℕ) (_ : 0 < n) (f : R →+* Matrix (Fin n) (Fin n) (RatFunc k)),
      (f u).det = RatFunc.X ^ n := by
  obtain ⟨E, _, _, _, f, hf⟩ := exists_specialization hu
  let b := Module.finBasis (RatFunc k) E
  refine ⟨Module.finrank (RatFunc k) E, Module.finrank_pos,
    (Algebra.leftMulMatrix b).toRingHom.comp f, ?_⟩
  change (Algebra.leftMulMatrix b (f u)).det = _
  rw [← Algebra.norm_eq_matrix_det, hf, Algebra.norm_algebraMap]

end RationalSpecialization

/-! ## Pulling back the degree test along a matrix representation -/

section DeterminantOrder

open Polynomial
open scoped nonZeroDivisors

variable {k R : Type} [Field k] [CommRing R] [Algebra.FiniteType ℤ R]

-- A common denominator is only needed on the entries of a finite generating set.
private theorem exists_denominator {n : ℕ} (f : R →+* Matrix (Fin n) (Fin n) (RatFunc k)) :
    ∃ (Q : k[X]) (_ : Q.Monic) (B : Subalgebra k[X] (RatFunc k)) (_ : IsLocalization.Away Q B)
      (g : R →+* Matrix (Fin n) (Fin n) B), ∀ x, B.val.toRingHom.mapMatrix (g x) = f x := by
  classical
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := ℤ) (A := R)
  let d (a : s × Fin n × Fin n) := (f a.1 a.2.1 a.2.2).denom
  let Q := ∏ a, d a
  have hQ : Q.Monic := monic_prod_of_monic _ _ fun _ _ ↦ RatFunc.monic_denom _
  have h : Submonoid.powers Q ≤ k[X]⁰ :=
    Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hQ.ne_zero)
  let B := Localization.subalgebra.ofField (RatFunc k) (Submonoid.powers Q) h
  have hB (x : R) (hx : x ∈ s) (i j : Fin n) : f x i j ∈ B := by
    have hd : (f x i j).denom ∣ Q :=
      Finset.dvd_prod_of_mem d (Finset.mem_univ (⟨x, hx⟩, i, j))
    obtain ⟨a, ha⟩ := hd
    let y := f x i j
    refine ⟨y.num * a, Q, Submonoid.mem_powers _, ?_⟩
    have h0 : a ≠ 0 := by intro e; rw [e, mul_zero] at ha; exact hQ.ne_zero ha
    have ha0 : algebraMap k[X] (RatFunc k) a ≠ 0 :=
      fun e ↦ h0 ((RatFunc.algebraMap_injective k) (e.trans (map_zero _).symm))
    rw [ha, _root_.map_mul, _root_.map_mul, ← div_eq_mul_inv, mul_div_mul_right _ _ ha0]
    exact (RatFunc.num_div_denom y).symm
  let e : Matrix (Fin n) (Fin n) B →+* Matrix (Fin n) (Fin n) (RatFunc k) :=
    B.val.toRingHom.mapMatrix
  have he : Function.Injective e := Matrix.map_injective (show Function.Injective B.val from
    fun _ _ h ↦ Subtype.ext h)
  have hf (x : R) : f x ∈ e.range := by
    have hx : x ∈ Algebra.adjoin ℤ (s : Set R) := hs.symm ▸ Algebra.mem_top
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact ⟨Matrix.of fun i j ↦ ⟨f x i j, hB x hx i j⟩, rfl⟩
    | algebraMap z =>
      rw [Algebra.algebraMap_eq_smul_one, zsmul_eq_mul, mul_one, map_intCast]
      exact ⟨z, map_intCast e z⟩
    | add x y _ _ hx hy => rw [_root_.map_add]; exact e.range.add_mem hx hy
    | mul x y _ _ hx hy => rw [_root_.map_mul]; exact e.range.mul_mem hx hy
  choose g hg using fun x ↦ RingHom.mem_range.mp (hf x)
  refine ⟨Q, hQ, B, inferInstance,
    { toFun := g
      map_one' := he (by rw [hg, map_one, map_one])
      map_zero' := he (by rw [hg, map_zero, map_zero])
      map_mul' := fun x y ↦ he (by rw [hg, _root_.map_mul, _root_.map_mul, hg, hg])
      map_add' := fun x y ↦ he (by rw [hg, _root_.map_add, _root_.map_add, hg, hg]) }, hg⟩

/-- Every transcendental unit is detected by an integer character all of whose
reductions modulo positive integers factor through finite ring images. -/
private theorem exists_detectable_degree [IsDomain R] [Algebra k R] [Algebra.FiniteType k R]
    [Finite k] {u : Rˣ} (hu : Transcendental k (u : R)) :
    ∃ χ : Additive Rˣ →+ ℤ, χ (.ofMul u) ≠ 0 ∧ ∀ m : ℕ, 0 < m →
      ∃ (S : Type) (_ : Ring S) (_ : Finite S) (f : R →+* S),
        ∀ x : Rˣ, f x = 1 → (m : ℤ) ∣ χ (.ofMul x) := by
  obtain ⟨n, hn, f, hf⟩ := exists_matrix hu
  have hnz (x : Rˣ) : (f x).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp (x.isUnit.map f)).ne_zero
  let χ : Additive Rˣ →+ ℤ := AddMonoidHom.mk' (fun x ↦ (f x.toMul).det.intDegree) (by
    intro x y
    rw [toMul_add, Units.val_mul, _root_.map_mul, Matrix.det_mul,
      RatFunc.intDegree_mul (hnz _) (hnz _)])
  refine ⟨χ, ?_, ?_⟩
  · change (f u).det.intDegree ≠ 0
    rw [hf, ← RatFunc.algebraMap_X, ← _root_.map_pow, RatFunc.intDegree_polynomial,
      natDegree_X_pow]
    exact_mod_cast hn.ne'
  obtain ⟨Q, hQ, B, hB, g, hg⟩ := exists_denominator f
  intro m hm
  obtain ⟨S, _, _, r, hr⟩ := exists_scalar_test hQ B m hm
  refine ⟨Matrix (Fin n) (Fin n) S, inferInstance, inferInstance, r.mapMatrix.comp g, ?_⟩
  intro x hx
  change (m : ℤ) ∣ (f x).det.intDegree
  rw [← hg, ← RingHom.map_det B.val.toRingHom]
  apply hr _ ((Matrix.isUnit_iff_isUnit_det _).mp (x.isUnit.map g))
  rw [RingHom.comp_apply] at hx
  rw [RingHom.map_det, hx, Matrix.det_one]

end DeterminantOrder

/-! ## Cutting down the rank by one detectable character -/

section CongruenceInduction

variable {k R ι : Type} [Field k] [Finite k] [CommRing R] [IsDomain R] [Algebra k R]
  [Algebra.FiniteType k R] [Algebra.FiniteType ℤ R] [Finite ι]

-- The extra copy of ℤ maps onto the line generated by ν u. Its intersection with the
-- smaller image is trivial because χ vanishes on the kernel of ν but not on u.
omit [IsDomain R] [Algebra.FiniteType ℤ R] in
private theorem rank_lt (U : AddSubgroup (Additive Rˣ)) (ν : Additive Rˣ →+ (ι → ℤ))
    (χ : Additive Rˣ →+ ℤ) (hν : ν.ker ≤ χ.ker) {u : Additive Rˣ} (hu : u ∈ U) (hne : χ u ≠ 0) :
    Module.finrank ℤ ((U ⊓ χ.ker).map ν) < Module.finrank ℤ (U.map ν) := by
  let V := (U ⊓ χ.ker).map ν
  let W := U.map ν
  have hVW : V ≤ W := AddSubgroup.map_mono inf_le_left
  let v : W := ⟨ν u, u, hu, rfl⟩
  let F : V × ℤ →+ W := AddMonoidHom.mk' (fun x ↦ AddSubgroup.inclusion hVW x.1 + x.2 • v)
    (by intro a b; simp only [Prod.fst_add, Prod.snd_add, map_add, add_smul]; abel)
  have hinj : Function.Injective F := by
    apply (injective_iff_map_eq_zero F).mpr
    rintro ⟨x, n⟩ hx
    have he : (x : ι → ℤ) + n • ν u = 0 := congrArg Subtype.val hx
    obtain ⟨y, hy, hy'⟩ := AddSubgroup.mem_map.mp x.property
    have h : χ (y + n • u) = 0 := hν (show ν (y + n • u) = 0 by
      rw [map_add, map_zsmul, hy', he])
    rw [map_add, map_zsmul, show χ y = 0 from hy.2, zero_add, zsmul_eq_mul, Int.cast_id] at h
    have hn := (mul_eq_zero.mp h).resolve_right hne
    rw [hn, zero_smul, add_zero] at he
    exact Prod.ext (Subtype.ext he) hn
  have : Module.Finite ℤ V := inferInstanceAs (Module.Finite ℤ V.toIntSubmodule)
  have : Module.Finite ℤ W := inferInstanceAs (Module.Finite ℤ W.toIntSubmodule)
  have : Module.Free ℤ V := Module.free_iff_isTorsionFree.mpr inferInstance
  have h := LinearMap.finrank_le_finrank_of_injective (f := F.toIntLinearMap) hinj
  rw [Module.finrank_prod, Module.finrank_self] at h
  exact h

omit [Algebra.FiniteType k R] [Algebra.FiniteType ℤ R] in
private theorem algebraic_degree_zero {u : Rˣ} (hu : IsAlgebraic k (u : R))
    (χ : Additive Rˣ →+ ℤ) : χ (.ofMul u) = 0 := by
  let B := Algebra.adjoin k ({(u : R)} : Set R)
  have : Module.Finite k B := Algebra.finite_adjoin_simple_of_isIntegral hu.isIntegral
  have : Finite B := Module.finite_of_finite k
  let b : B := ⟨u, Algebra.subset_adjoin (Set.mem_singleton _)⟩
  have hb := (IsIntegral.of_finite k b).isUnit (fun h ↦ u.ne_zero (congrArg Subtype.val h))
  let v := hb.unit
  have e : u ^ orderOf v = 1 := by
    have e' : Units.map B.val.toRingHom.toMonoidHom v = u := Units.ext rfl
    rw [← e', ← map_pow, pow_orderOf_eq_one, map_one]
  have he := congrArg (fun x ↦ χ (Additive.ofMul x)) e
  simp only [ofMul_pow, map_nsmul, nsmul_eq_mul, ofMul_one, map_zero] at he
  exact (mul_eq_zero.mp he).resolve_left (by exact_mod_cast (orderOf_pos v).ne')

private def Separates (U : AddSubgroup (Additive Rˣ)) (H : Subgroup Rˣ) : Prop :=
  ∃ (S : Type) (_ : Ring S) (_ : Finite S) (f : R →+* S),
    ∀ x : Rˣ, Additive.ofMul x ∈ U → f x = 1 → x ∈ H

-- Combine the old quotient with a degree test. The modulus accounts for both the
-- index of H and the order of the chosen lift in the old quotient.
omit [IsDomain R] [Algebra.FiniteType ℤ R] in
private theorem separates_step {H : Subgroup Rˣ} [H.FiniteIndex]
    {U : AddSubgroup (Additive Rˣ)} (χ : Additive Rˣ →+ ℤ)
    (htest : ∀ m : ℕ, 0 < m → ∃ (S : Type) (_ : Ring S) (_ : Finite S) (f : R →+* S),
      ∀ x : Rˣ, f x = 1 → (m : ℤ) ∣ χ (.ofMul x))
    (h : Separates (U ⊓ χ.ker) H) : Separates U H := by
  obtain ⟨a, ha⟩ := IsAddCyclic.exists_zsmul_surjective (G := U.map χ)
  obtain ⟨t, ht, ht'⟩ := a.property
  have hex (x) (hx : x ∈ U) : ∃ l : ℤ, χ x = (a : ℤ) * l := by
    obtain ⟨l, hl⟩ := ha ⟨χ x, x, hx, rfl⟩
    refine ⟨l, ?_⟩
    have e : l • (a : ℤ) = χ x := congrArg Subtype.val hl
    rw [← e, zsmul_eq_mul, Int.cast_id, mul_comm]
  by_cases h0 : (a : ℤ) = 0
  · have hle : U ≤ χ.ker := by
      intro x hx
      obtain ⟨l, hl⟩ := hex x hx
      exact AddMonoidHom.mem_ker.mpr (by rw [hl, h0, zero_mul])
    rwa [inf_eq_left.mpr hle] at h
  obtain ⟨S, _, _, f, hf⟩ := h
  let ϕ := Units.map f.toMonoidHom
  let N := H.index * orderOf (ϕ t.toMul)
  have hN : 0 < N := Nat.mul_pos Subgroup.index_pos (orderOf_pos _)
  have hm : 0 < ((a : ℤ) * (N : ℤ)).natAbs :=
    Int.natAbs_pos.mpr (mul_ne_zero h0 (by exact_mod_cast hN.ne'))
  obtain ⟨T, _, _, g, hg⟩ := htest _ hm
  refine ⟨S × T, inferInstance, inferInstance, f.prod g, ?_⟩
  intro x hx he
  obtain ⟨l, hl⟩ := hex (.ofMul x) hx
  have hd := Int.natAbs_dvd.mp (hg x (congrArg Prod.snd he))
  rw [hl] at hd
  obtain ⟨q, hq⟩ := Int.dvd_of_mul_dvd_mul_left h0 hd
  let y := t.toMul ^ l
  have hy : y ∈ H := by
    unfold y
    rw [hq, zpow_mul, zpow_natCast, show N = H.index * _ from rfl, pow_mul]
    exact H.zpow_mem (H.pow_mem (H.pow_index_mem _) _) _
  have hyf : ϕ y = 1 := by
    unfold y
    rw [map_zpow, hq, zpow_mul, zpow_natCast, show N = H.index * _ from rfl,
      Nat.mul_comm, pow_mul, pow_orderOf_eq_one, one_pow, one_zpow]
  have hxy : x / y ∈ H := by
    apply hf
    · rw [ofMul_div, show Additive.ofMul y = l • t from ofMul_zpow _ _]
      refine ⟨U.sub_mem hx (U.zsmul_mem ht _), AddMonoidHom.mem_ker.mpr ?_⟩
      rw [map_sub, map_zsmul, ht', hl, zsmul_eq_mul, Int.cast_id, mul_comm, sub_self]
    · have hx' : ϕ x = 1 := Units.ext (congrArg Prod.fst he)
      have eq : ϕ (x / y) = 1 := by rw [map_div, hx', hyf, div_one]
      exact congrArg Units.val eq
  simpa using H.mul_mem hxy hy

private theorem separates (U : AddSubgroup (Additive Rˣ)) (H : Subgroup Rˣ) [H.FiniteIndex]
    (ν : Additive Rˣ →+ (ι → ℤ)) (hν : ∀ u : Rˣ, ν (.ofMul u) = 0 → IsAlgebraic k (u : R)) :
    Separates U H := by
  induction U using WellFounded.induction (measure (fun V : AddSubgroup (Additive Rˣ) ↦
      Module.finrank ℤ (V.map ν))).wf with
  | h U ih =>
    by_cases halg : ∀ u : Rˣ, Additive.ofMul u ∈ U → IsAlgebraic k (u : R)
    · obtain ⟨I, hI⟩ := Ideal.exists_maximal R
      let := Ideal.Quotient.field I
      have := finite_of_finite_type_of_isJacobsonRing k (R ⧸ I)
      refine ⟨R ⧸ I, inferInstance, Module.finite_of_finite k, Ideal.Quotient.mk I, ?_⟩
      intro x hx he
      suffices x = 1 by rw [this]; exact H.one_mem
      apply Units.ext
      change (x : R) = 1
      by_contra hne
      have hu := ((halg x hx).isIntegral.sub isIntegral_one).isUnit (sub_ne_zero.mpr hne)
      exact (hu.map (Ideal.Quotient.mk I)).ne_zero (by rw [map_sub, he, map_one, sub_self])
    push Not at halg
    obtain ⟨u, hu, htr⟩ := halg
    obtain ⟨χ, hχ, htest⟩ := exists_detectable_degree (k := k) (u := u) htr
    apply separates_step χ htest
    apply ih
    exact rank_lt U ν χ (fun x hx ↦ algebraic_degree_zero (hν x.toMul hx) χ) hu hχ

/-- A congruence subgroup inside a prescribed finite-index subgroup of units. -/
private theorem exists_ideal (k : Type) [Field k] [Finite k] [Algebra k R] [Algebra.FiniteType k R]
    (H : Subgroup Rˣ) [H.FiniteIndex] :
    ∃ I : Ideal R, Finite (R ⧸ I) ∧ (Units.map (Ideal.Quotient.mk I).toMonoidHom).ker ≤ H := by
  obtain ⟨ι, _, ν, hν⟩ := exists_coordinates k R
  obtain ⟨S, _, _, f, hf⟩ := separates ⊤ H ν hν
  refine ⟨RingHom.ker f, Finite.of_injective _ (RingHom.quotientKerEquivRange f).injective, ?_⟩
  intro x hx
  have he : Ideal.Quotient.mk (RingHom.ker f) (x : R) = 1 :=
    congrArg Units.val (MonoidHom.mem_ker.mp hx)
  rw [← map_one (Ideal.Quotient.mk (RingHom.ker f)), Ideal.Quotient.eq, RingHom.mem_ker,
    map_sub, map_one, sub_eq_zero] at he
  exact hf x (by trivial) he

end CongruenceInduction

end UnitsCongruence

@[expose] public section

namespace MathlibExt.Algebra.UnitsCongruenceTopologyKourovka5Problem6Wanted

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 5.6 (B. A. F.
Wehrfritz). UnsolvedMath record UM-00700290 (`KOU-5.6`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

Finitely generated means finitely generated as a ring (`Algebra.FiniteType ℤ R`), and positive
characteristic is `ringChar R ≠ 0`. The ideal topology of `R` has the ideals of finite index as a
base at `0`, so the topology it induces on `Rˣ` has the congruence subgroups `ker (Rˣ → (R ⧸ I)ˣ)`,
`R ⧸ I` finite, as a base at `1`. Each congruence subgroup has finite index in `Rˣ` (its quotient
embeds in the finite group `(R ⧸ I)ˣ`), so the two topologies on `Rˣ` agree exactly when every
subgroup of finite index of `Rˣ` contains a congruence subgroup; the target states this non-trivial
inclusion.
-/

/-- Kourovka 5.6 (B. A. F. Wehrfritz): if `R` is a finitely generated integral domain of positive
characteristic, the ideal (profinite) topology of `R` induces the profinite topology on `Rˣ`:
every subgroup of finite index of `Rˣ` contains the congruence subgroup `{u ∈ Rˣ | u ≡ 1 mod I}`
of some ideal `I` with `R ⧸ I` finite. -/
def unitsProfiniteTopologyInduced : Prop :=
  ∀ (R : Type) [CommRing R] [IsDomain R], Algebra.FiniteType ℤ R → ringChar R ≠ 0 →
    ∀ H : Subgroup Rˣ, H.FiniteIndex →
      ∃ I : Ideal R, Finite (R ⧸ I) ∧
        (Units.map (Ideal.Quotient.mk I).toMonoidHom).ker ≤ H

/--
Resolved true: Kourovka Archive, Problem 5.6, citing Segal (1979): for a finitely
generated integral domain `R` of positive characteristic, every subgroup of finite index of `Rˣ`
contains a congruence subgroup `{u ∈ Rˣ | u ≡ 1 mod I}` with `R ⧸ I` finite, so the ideal topology
induces the profinite topology on `Rˣ` (the characteristic `0` case was known before). Source: E. I.
Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka Notebook, 21st
issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 5.6 (B. A. F. Wehrfritz);
resolution: D. Segal, Congruence topologies in commutative rings, Bull. London Math. Soc. 11 (1979),
186-190, Kourovka Archive, Problem 5.6 (Segal), https://doi.org/10.1112/blms/11.2.186.
-/
public theorem unitsProfiniteTopologyInduced_holds : unitsProfiniteTopologyInduced := by
  intro R _ _ hR hp H hH
  let : Fact (ringChar R).Prime := ⟨(CharP.char_is_prime_or_zero R (ringChar R)).resolve_right hp⟩
  let := ZMod.algebra R (ringChar R)
  let := Algebra.FiniteType.of_restrictScalars_finiteType ℤ (ZMod (ringChar R)) R
  exact UnitsCongruence.exists_ideal (ZMod (ringChar R)) H

end MathlibExt.Algebra.UnitsCongruenceTopologyKourovka5Problem6Wanted
