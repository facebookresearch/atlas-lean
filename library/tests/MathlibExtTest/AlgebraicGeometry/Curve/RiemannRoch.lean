/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Curve.RiemannRoch
import MathlibExt.AlgebraicGeometry.Curve.IsCurveOverOfTranscendental
import MathlibExt.AlgebraicGeometry.Curve.RatFuncPlaceClassification
import MathlibExt.AlgebraicGeometry.Curve.RatFuncPlaceInftyDeg
import MathlibExt.AlgebraicGeometry.Curve.RatFuncPlaceInftyOrd
import MathlibExt.AlgebraicGeometry.Curve.WeilDifferentialDimOne

/-!
# Tests for the Riemann–Roch theorem for the function field of a curve
-/

set_option autoImplicit false

namespace AlgebraicCurve

section

variable {K F : Type*} [Field K] [Field F] [Algebra K F] [IsCurveOver K F]

-- Over any field `K`, a canonical divisor exists as soon as `deg D - ℓ(D)` attains its maximum.
example [Nonempty (Place K F)] [FiniteDimensional K (LSpace (0 : Divisor K F))] {γ : ℤ}
    {D₀ : Divisor K F} (h : RiemannGenusReachedAt γ D₀) :
    ∃ W : Divisor K F, ∀ D : Divisor K F,
      (ell D : ℤ) - (ell (W - D) : ℤ) = Divisor.degree D + 1 - γ := by
  obtain ⟨φ, hφ, hφ0, -⟩ := exists_weilDifferential_basis_of_genusReached h
  obtain ⟨W, hW, hmax⟩ := hasWeilCanonicalDivisor_of_genusReached h hφ hφ0
  exact ⟨W, riemannRoch_of_genusReached h hW hφ0 hmax⟩

variable [PerfectField K] [Algebra.EssFiniteType K F]

-- A canonical divisor `W` has degree `2 g - 2` and `ℓ(W) = g`.
example (hC : ConstantsAreBase K F) :
    ∃ W : Divisor K F, Divisor.degree W = 2 * (genusFF K F : ℤ) - 2 ∧ ell W = genusFF K F := by
  obtain ⟨W, hW⟩ := riemannRoch hC
  have h0 := hW 0
  have h1 := hW W
  rw [sub_zero, map_zero, ell_zero_eq_one_of_constantsAreBase hC] at h0
  rw [sub_self, ell_zero_eq_one_of_constantsAreBase hC] at h1
  exact ⟨W, by omega, by omega⟩

-- The theorem provides the hypothesis `hRR` of the results of `Curve.LPolynomial`.
example (hC : ConstantsAreBase K F) (hg : genusFF K F = 1) {D : Divisor K F}
    (hD : 1 ≤ Divisor.degree D) : (ell D : ℤ) = Divisor.degree D :=
  ell_eq_degree_of_genusFF_eq_one_of_riemannRoch (riemannRoch hC) hg hD

end

section RatFunc

open Polynomial RationalFunctionField

variable (K : Type*) [Field K]

private theorem constantsAreBase_ratFunc : ConstantsAreBase K (RatFunc K) := by
  classical
  refine le_antisymm (fun f hf => ?_) ?_
  · rcases eq_or_ne f 0 with rfl | hf0
    · exact zero_mem _
    have hord (v : Place K (RatFunc K)) : 0 ≤ v.ord f := by
      simpa using (mem_lSpace_iff_ord.mp hf).resolve_left hf0 v
    obtain ⟨p, rfl⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
      (R := K[X]) (RatFunc K) f fun w =>
        (Place.isEquiv_adicValuation_ofHeightOneSpectrum (K := K) w).le_one_iff_le_one.mpr
          ((Place.mem_iff_adicValuation_le_one _).mp (Place.mem_of_ord_nonneg _ hf0 (hord _)))
    have hp := hord (placeInfty K)
    rw [ord_placeInfty hf0, RatFunc.intDegree_polynomial] at hp
    rw [eq_C_of_natDegree_eq_zero (p := p) (by omega)]
    exact ⟨p.coeff 0, rfl⟩
  · rintro _ ⟨c, rfl⟩
    exact algebraMap_mem_lSpace_zero c

-- Positive instance: the genus of `K(x)` is `0`.
example [PerfectField K] : genusFF K (RatFunc K) = 0 := by
  classical
  have : Algebra.EssFiniteType K[X] (RatFunc K) := .of_isLocalization _ (nonZeroDivisors K[X])
  have : Algebra.EssFiniteType K (RatFunc K) := .comp K K[X] (RatFunc K)
  let D : Divisor K (RatFunc K) := Finsupp.single (placeInfty K) (2 * genusFF K (RatFunc K) : ℤ)
  have hdeg : Divisor.degree D = 2 * genusFF K (RatFunc K) := by
    rw [Divisor.degree_single, deg_placeInfty, Nat.cast_one, mul_one]
  have hell := ell_eq_degree_add_one_sub_genusFF_of_riemannRoch
    (riemannRoch (constantsAreBase_ratFunc K)) (D := D) (by omega)
  -- The space `L(D)` has dimension `g + 1` and contains the polynomials of degree at most `2 g`.
  have : Module.Finite K (LSpace D) := Module.finite_of_finrank_pos (show 0 < ell D by omega)
  have hmem (p : degreeLT K (2 * genusFF K (RatFunc K) + 1)) :
      algebraMap K[X] (RatFunc K) p ∈ LSpace D := by
    refine mem_lSpace_iff_ord.mpr (or_iff_not_imp_left.mpr fun h0 v => ?_)
    rcases eq_ofHeightOneSpectrum_or_eq_placeInfty v with ⟨w, rfl⟩ | rfl
    · rw [Finsupp.single_eq_of_ne (placeInfty_ne_ofHeightOneSpectrum K w).symm, neg_zero]
      exact Place.ord_nonneg_of_mem _ (algebraMap_mem_ofHeightOneSpectrum K w p)
    · have hp0 : (p : K[X]) ≠ 0 := fun h => h0 (by rw [h, map_zero])
      have := (natDegree_lt_iff_degree_lt hp0).mpr (mem_degreeLT.mp p.2)
      rw [ord_placeInfty h0, RatFunc.intDegree_polynomial, Finsupp.single_eq_same]
      omega
  have hle := LinearMap.finrank_le_finrank_of_injective
    (f := LinearMap.codRestrict (LSpace D) ((IsScalarTower.toAlgHom K K[X]
      (RatFunc K)).toLinearMap.comp (Submodule.subtype _)) hmem) fun p q h =>
        Subtype.ext (IsFractionRing.injective K[X] (RatFunc K) (congrArg Subtype.val h))
  rw [(degreeLTEquiv K _).finrank_eq, Module.finrank_fin_fun] at hle
  change _ ≤ ell D at hle
  omega

end RatFunc

end AlgebraicCurve
