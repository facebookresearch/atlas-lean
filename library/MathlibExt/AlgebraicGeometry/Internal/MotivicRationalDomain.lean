/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.RatFunc.Luroth
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Normal subalgebras of the function field of a rational curve

Over an algebraically closed field a normal affine curve with rational function field has
principal ideals. We choose the coordinate on the rational curve so that it is integral over
the given domain, then extend principal ideals from the polynomial ring.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal

open Polynomial IntermediateField

variable {k A K : Type} [Field k] [CommRing A] [IsDomain A] [Field K]
  [Algebra k A] [Algebra A K] [IsFractionRing A K] [Algebra k K] [IsScalarTower k A K]

private theorem reduced_frac {t : K} (ht : Transcendental k t) (hgen : k⟮t⟯ = ⊤) (x : K) :
    ∃ p q : k[X], IsCoprime p q ∧ x * aeval t q = aeval t p ∧ q ≠ 0 := by
  let f : k[X] →+* K := (aeval t).toRingHom
  let alg : Algebra k[X] K := f.toAlgebra
  have hi : Function.Injective (algebraMap k[X] K) := transcendental_iff_injective.mp ht
  have hfaith := (faithfulSMul_iff_algebraMap_injective k[X] K).mpr hi
  have hfrac : IsFractionRing k[X] K := by
    apply IsFractionRing.of_field
    intro y
    exact (IntermediateField.mem_adjoin_simple_iff k y).mp (hgen.symm ▸ mem_top)
  let a := IsFractionRing.num k[X] x
  let b := IsFractionRing.den k[X] x
  refine ⟨a, b, (IsFractionRing.num_den_reduced k[X] x).isCoprime, ?_, nonZeroDivisors.ne_zero b.2⟩
  exact (IsFractionRing.mk'_num_den k[X] x) ▸ IsLocalization.mk'_spec K a b

omit [IsDomain A] [IsFractionRing A K] in
private theorem integral_of_leading {p : A[X]} {t : K} (h : aeval t p = 0)
    (hu : IsUnit p.leadingCoeff) : IsIntegral A t := by
  obtain ⟨a, ha⟩ := isUnit_iff_exists_inv.mp hu
  have hi := (isIntegral_leadingCoeff_smul p t h).smul a
  rwa [smul_smul, mul_comm, ha, one_smul] at hi

omit [IsDomain A] [IsFractionRing A K] in
private theorem integral_of_constant [Nontrivial A] {p : A[X]} {t : K} (h : aeval t p = 0)
    (hu : IsUnit (p.eval 0)) : IsIntegral A t⁻¹ := by
  by_cases ht : t = 0
  · rw [ht, inv_zero]; exact isIntegral_zero
  let inst := invertibleOfNonzero ht
  have hr := (eval₂_reverse_eq_zero_iff (algebraMap A K) t p).mpr h
  rw [invOf_eq_inv] at hr
  apply integral_of_leading (p := p.reverse) hr
  have h₀ : p.coeff 0 ≠ 0 := by rw [coeff_zero_eq_eval_zero]; exact hu.ne_zero
  rw [reverse_leadingCoeff, trailingCoeff, natTrailingDegree_eq_zero.mpr (.inr h₀),
    coeff_zero_eq_eval_zero]
  exact hu

omit [IsFractionRing A K] in
private theorem integral_generator [IsAlgClosed k] {t : K} (ht : Transcendental k t)
    (hgen : k⟮t⟯ = ⊤) {x : A} (hx : Transcendental k (algebraMap A K x)) :
    ∃ u : K, Transcendental k u ∧ k⟮u⟯ = ⊤ ∧ IsIntegral A u := by
  obtain ⟨p, q, hcop, he, hq⟩ := reduced_frac ht hgen (algebraMap A K x)
  let i := algebraMap k A
  let P := p.map i - C x * q.map i
  have hP : aeval t P = 0 := by
    dsimp only [P, i]
    rw [map_sub, map_mul, aeval_C, aeval_map_algebraMap, aeval_map_algebraMap, he, sub_self]
  by_cases hqd : q.degree = 0
  · have hp : 0 < p.degree := by
      by_contra! h
      have heq := eq_C_of_degree_le_zero h
      have heq' := eq_C_of_degree_le_zero hqd.le
      have hc : q.coeff 0 ≠ 0 := fun hz => hq (heq'.trans (by rw [hz, map_zero]))
      have he' : algebraMap A K x = algebraMap k K (p.coeff 0 / q.coeff 0) := by
        rw [map_div₀, eq_div_iff ((_root_.map_ne_zero _).mpr hc)]
        rw [heq, heq', aeval_C, aeval_C] at he
        exact he
      exact hx (he'.symm ▸ isAlgebraic_algebraMap _)
    refine ⟨t, ht, hgen, integral_of_leading hP ?_⟩
    have hdeg : (C x * q.map i).degree < (p.map i).degree := by
      rw [degree_map_eq_of_injective i.injective]
      refine lt_of_le_of_lt (degree_mul_le ..) ?_
      rw [degree_map_eq_of_injective i.injective, hqd, add_zero]
      exact lt_of_le_of_lt degree_C_le hp
    rw [leadingCoeff_sub_of_degree_lt hdeg, leadingCoeff_map_of_injective i.injective]
    exact (isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr
      (ne_zero_of_degree_gt hp))).map i
  · obtain ⟨c, hc⟩ := IsAlgClosed.exists_root q hqd
    have hpc : p.eval c ≠ 0 := (hcop.map (evalRingHom c)).ne_zero_or_ne_zero.resolve_right
      (not_not.mpr hc)
    let a := algebraMap k K c
    refine ⟨(t-a)⁻¹, ?_, ?_, ?_⟩
    · intro ha
      have h := (IsAlgebraic.inv_iff.mp ha).add (isAlgebraic_algebraMap (R := k) c)
      exact ht (by simpa [a] using h)
    · apply top_unique
      rw [← hgen, adjoin_simple_le_iff]
      have h := k⟮(t-a)⁻¹⟯.inv_mem (mem_adjoin_simple_self k (t-a)⁻¹)
      simpa [a] using k⟮(t-a)⁻¹⟯.add_mem h (k⟮(t-a)⁻¹⟯.algebraMap_mem c)
    · apply integral_of_constant (p := P.comp (X + C (i c)))
      · rw [aeval_comp, map_add, aeval_X, aeval_C, ← IsScalarTower.algebraMap_apply k A K,
          sub_add_cancel, hP]
      · have hpc' : P.eval (i c) = i (p.eval c) := by
          dsimp only [P]
          rw [eval_sub, eval_mul, eval_C, eval_map, eval_map,
            eval₂_at_apply, eval₂_at_apply]
          simp [IsRoot.def.mp hc]
        rw [eval_comp, eval_add, eval_X, eval_C, zero_add, hpc']
        exact (isUnit_iff_ne_zero.mpr hpc).map i

omit [IsDomain A] in
private theorem principal_of_generator (u : A) (ht : Transcendental k (algebraMap A K u))
    (hgen : k⟮algebraMap A K u⟯ = ⊤) : IsPrincipalIdealRing A := by
  let ev := aeval (R := k) u
  constructor
  intro I
  let J := I.comap ev.toRingHom
  obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal J).principal
  change J = Ideal.span {g} at hg
  refine ⟨ev g, le_antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨p, q, hcop, he, _⟩ := reduced_frac ht hgen (algebraMap A K x)
    have he' : x * ev q = ev p := by
      apply IsFractionRing.injective A K
      rw [map_mul, ← aeval_algebraMap_apply, ← aeval_algebraMap_apply]
      exact he
    have hu : IsUnit (ev q) := (hcop.symm.map ev.toRingHom).isUnit_of_dvd
      ⟨x, he'.symm.trans (mul_comm _ _)⟩
    have hp : p ∈ J := show ev p ∈ I from he' ▸ I.mul_mem_right _ hx
    rw [hg, Ideal.mem_span_singleton] at hp
    rw [Ideal.mem_span_singleton, ← hu.dvd_mul_right, he']
    exact map_dvd ev hp
  · rw [Ideal.span_singleton_le_iff_mem]
    change g ∈ J
    rw [hg]
    exact Ideal.mem_span_singleton_self _

/-- A normal domain over an algebraically closed field `k` containing a transcendental element is a
PID if its fraction field is generated over `k` by one transcendental element. -/
private theorem principal_of_rational [IsAlgClosed k] [IsIntegrallyClosed A]
    {t : K} (ht : Transcendental k t) (hgen : k⟮t⟯ = ⊤) {x : A}
    (hx : Transcendental k (algebraMap A K x)) : IsPrincipalIdealRing A := by
  obtain ⟨u, hu, hg, hint⟩ := integral_generator ht hgen hx
  obtain ⟨u, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hint
  exact principal_of_generator u hu hg

/-- A normal domain of positive transcendence degree admitting a parametrisation by a line
is a principal ideal ring over an algebraically closed field. -/
theorem principal_of_parametrization [IsAlgClosed k] [IsIntegrallyClosed A]
    (f : K →ₐ[k] RatFunc k) {x : A} (hx : Transcendental k (algebraMap A K x)) :
    IsPrincipalIdealRing A := by
  let S := f.fieldRange
  let z := RatFunc.Luroth.generator S
  have hne : S ≠ ⊥ := by
    intro h
    have hm : f (algebraMap A K x) ∈ S := ⟨_, rfl⟩
    rw [h, IntermediateField.mem_bot] at hm
    obtain ⟨c, hc⟩ := hm
    rw [← f.commutes] at hc
    exact hx ((f.injective hc) ▸ isAlgebraic_algebraMap c)
  have ht : Transcendental k z := RatFunc.Luroth.transcendental_generator hne
  have he : S = k⟮z⟯ := RatFunc.Luroth.eq_adjoin_generator
  have hm : z ∈ S := he.symm ▸ mem_adjoin_simple_self k z
  obtain ⟨t, htz⟩ := AlgHom.mem_fieldRange.mp hm
  have ht' : Transcendental k t := fun h => ht (htz ▸ h.algHom f)
  have hg : k⟮t⟯ = ⊤ := by
    apply IntermediateField.map_injective f
    rw [IntermediateField.adjoin_map, Set.image_singleton, htz, ← he]
    exact (AlgHom.fieldRange_eq_map f)
  exact principal_of_rational ht' hg hx

end MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal
