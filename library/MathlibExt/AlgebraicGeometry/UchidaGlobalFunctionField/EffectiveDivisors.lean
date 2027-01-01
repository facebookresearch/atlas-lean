/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Curve.AdelicIndex
public import MathlibExt.AlgebraicGeometry.Curve.DivisorClassGroup
public import MathlibExt.AlgebraicGeometry.Curve.IsCurveOver
public import MathlibExt.AlgebraicGeometry.Curve.EffectiveDivisorsFiniteField
import MathlibExt.AlgebraicGeometry.Curve.IsCurveOverOfTranscendental
import MathlibExt.AlgebraicGeometry.Curve.RatFuncGenusExists
import MathlibExt.AlgebraicGeometry.Curve.SeparatingTranscendental

/-!
# Divisors of functions over a finite field

Let `X` be the function field of a curve over a finite field `F` (`IsCurveOver F X`), finitely
generated as a field extension of `F`. This file collects the divisor of a function, the finiteness
of the Riemann–Roch spaces `L(D)` and a bound for `deg D - ℓ(D)` over all divisors `D`.
-/

@[expose] public section

namespace MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal

open AlgebraicCurve

section Curve

variable (F X : Type*) [Field F] [Finite F] [Field X] [Algebra F X] [Algebra.EssFiniteType F X]
  [IsCurveOver F X]

section DivOf

omit [Finite F] [Algebra.EssFiniteType F X]

variable {X}

/-- The divisor of an element of the function field `X` of a curve over `F`; it is `0` for the zero
element. -/
noncomputable def divOf (f : X) : Divisor F X :=
  open scoped Classical in
  if hf : f = 0 then 0 else (HasPrincipalDivisors.exists_divisor (K := F) f hf).choose

-- The coefficient of the divisor of a function at a place is its order there.
@[simp]
theorem divOf_apply (f : X) (v : Place F X) : divOf F f v = v.ord f := by
  classical
  rw [divOf]
  split_ifs with hf
  · simp [hf]
  · exact (HasPrincipalDivisors.exists_divisor (K := F) f hf).choose_spec.1 v

-- A principal divisor has degree zero.
theorem degree_divOf (f : X) : Divisor.degree (divOf F f) = 0 := by
  classical
  rw [divOf]
  split_ifs with hf
  · simp
  · exact (HasPrincipalDivisors.exists_divisor (K := F) f hf).choose_spec.2

omit [IsCurveOver F X] in
-- The coefficient of an effective divisor at a place, times the degree of the place, is at most the
-- degree of the divisor.
private theorem coeff_mul_deg_le {D : Divisor F X} (hD : 0 ≤ D) (v : Place F X) :
    D v * v.deg ≤ Divisor.degree D := by
  classical
  have h : ∀ w, 0 ≤ (D - Finsupp.single v (D v)) w := by
    intro w
    rw [Finsupp.sub_apply]
    rcases eq_or_ne w v with rfl | hw
    · simp
    · rw [Finsupp.single_eq_of_ne hw, sub_zero]
      exact hD w
  have := Divisor.degree_nonneg_of_nonneg h
  rw [map_sub, Divisor.degree_single] at this
  linarith

-- An element whose order is nonnegative at every place has order zero at every place.
theorem ord_eq_zero_of_forall_nonneg {f : X} (h : ∀ v : Place F X, 0 ≤ v.ord f)
    (w : Place F X) : w.ord f = 0 := by
  have h1 := coeff_mul_deg_le F (D := divOf F f) (fun v => by simpa using h v) w
  rw [degree_divOf, divOf_apply] at h1
  have h2 : (1 : ℤ) ≤ w.deg := by exact_mod_cast IsCurveOver.one_le_deg w
  have h3 := h w
  nlinarith

-- A function without poles vanishing in the residue field of one place is zero.
theorem eq_zero_of_mem_lSpace_zero_of_mem_nonunits {f : X} (hf : f ∈ LSpace (0 : Divisor F X))
    (w : Place F X) (hw : f ∈ w.toValuationSubring.nonunits) : f = 0 := by
  by_contra hf0
  have h : ∀ v : Place F X, 0 ≤ v.ord f := fun v => by
    simpa using (mem_lSpace_iff_ord.mp hf).resolve_left hf0 v
  have h1 := ord_eq_zero_of_forall_nonneg F h w
  rw [ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal] at hw
  obtain ⟨hmem, hw⟩ := hw
  rw [w.ord_eq_zero_iff_adicValuation_eq_one hf0] at h1
  have := (w.adicValuation_coe_eq_one_iff ⟨f, hmem⟩).mp h1
  exact (IsLocalRing.mem_maximalIdeal _).mp hw this

end DivOf

-- For a finite field `F`, the functions without poles form a finite set.
theorem finite_lSpace_zero : Finite (LSpace (0 : Divisor F X)) := by
  have := infinite_place F X
  obtain ⟨P⟩ : Nonempty (Place F X) := inferInstance
  have := IsCurveOver.finiteResidueField P
  have : Finite P.ResidueField := Module.finite_of_finite F
  have hmem : ∀ f : LSpace (0 : Divisor F X), (f : X) ∈ P.toValuationSubring := by
    intro f
    rcases eq_or_ne (f : X) 0 with h0 | h0
    · rw [h0]
      exact zero_mem _
    · exact P.mem_of_ord_nonneg h0
        (by simpa using (mem_lSpace_iff_ord.mp f.2).resolve_left h0 P)
  refine Finite.of_injective
    (fun f : LSpace (0 : Divisor F X) =>
      IsLocalRing.residue _ (⟨(f : X), hmem f⟩ : P.toValuationSubring)) fun f g h => ?_
  apply Subtype.ext
  rw [← sub_eq_zero]
  refine eq_zero_of_mem_lSpace_zero_of_mem_nonunits F (Submodule.sub_mem _ f.2 g.2) P ?_
  rw [ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal]
  refine ⟨sub_mem (hmem f) (hmem g), ?_⟩
  have h' : IsLocalRing.residue P.toValuationSubring
      (⟨(f : X), hmem f⟩ - ⟨(g : X), hmem g⟩) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr h
  exact (IsLocalRing.residue_eq_zero_iff _).mp h'

-- For a finite field `F`, which need not be the field of constants, `deg D - ℓ(D)` is bounded above
-- over all divisors `D`.
theorem exists_degree_sub_ell_le : ∃ γ : ℤ, ∀ D : Divisor F X, Divisor.degree D - ell D ≤ γ := by
  classical
  obtain ⟨t, htr, hfd, hsep⟩ := IsCurveOver.exists_separating_transcendental (K := F) (F := X)
  obtain ⟨_, _, _, _, -, -⟩ := exists_ratFunc_algebra_of_transcendental htr hfd hsep
  have := infinite_place F X
  have := finite_lSpace_zero F X
  obtain ⟨-, -, γ, _, h⟩ := RationalFunctionField.stichtenothGenusExists_of_ratFunc_tower F X
  exact ⟨γ - 1, h.isMax⟩

-- For a finite field `F`, the Riemann–Roch space `L(D)` is finite, with `#F ^ ℓ(D)` elements.
theorem natCard_lSpace (D : Divisor F X) :
    Finite (LSpace D) ∧ Nat.card (LSpace D) = Nat.card F ^ ell D := by
  have := finite_lSpace_zero F X
  have : Module.Finite F (LSpace D) :=
    finiteDimensional_lSpace D
  exact ⟨Module.finite_of_finite F, Module.natCard_eq_pow_finrank⟩

end Curve

end MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal
