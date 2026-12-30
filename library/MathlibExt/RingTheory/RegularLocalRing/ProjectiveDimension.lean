/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.RegularLocalRing.Defs
public import MathlibExt.RingTheory.GlobalDimension
import Mathlib.Algebra.Category.ModuleCat.Ext.Baer
import Mathlib.RingTheory.Regular.IsSMulRegular
import MathlibExt.RingTheory.Regular.ProjectiveDimension
import MathlibExt.RingTheory.RegularLocalRing.IsDomain

/-!
# Projective dimension over regular local rings

Every module over a regular local ring `R`, in any universe in which `R` is small, has projective
dimension at most the Krull dimension of `R`
(`IsRegularLocalRing.projectiveDimension_le_ringKrullDim`), so the global dimension of `R` is at
most its Krull dimension (`IsRegularLocalRing.globalDimension_le_ringKrullDim`).

Source: [D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*, Graduate Texts in
Mathematics 150, Springer, 1995][eisenbud1995commutative], for these classical results; formalized
here.
-/

public section

open CategoryTheory IsLocalRing

universe v u

namespace IsRegularLocalRing

private theorem hasProjectiveDimensionLE_of_finite :
    ∀ (n : ℕ) (R : Type u) [CommRing R] [IsRegularLocalRing R] [Small.{v} R] (M : ModuleCat.{v} R)
      [Module.Finite R M], (maximalIdeal R).spanFinrank = n → HasProjectiveDimensionLE M n
  | 0, R, _, _, _, M, _, h => by
    let := (isField_iff_maximalIdeal_eq.2 ((Submodule.spanFinrank_eq_zero_iff_eq_bot
      (maximalIdeal R).fg_of_isNoetherianRing).1 h)).toField
    exact (projective_iff_hasProjectiveDimensionLE_zero M).1 inferInstance
  | n + 1, R, _, _, _, M, _, h => by
    have := isDomain R
    obtain ⟨x, hx, hx2, hxmin⟩ :=
      exists_mem_maximalIdeal_notMem_sq_forall_minimalPrimes_notMem R (by
        rw [← spanFinrank_maximalIdeal, h]; exact_mod_cast n.succ_pos)
    have hx0 : x ≠ 0 := fun h0 ↦ hx2 (h0 ▸ zero_mem _)
    have : Nontrivial (R ⧸ Ideal.span {x}) := Ideal.Quotient.nontrivial_iff.2
      (by rwa [Ne, Ideal.span_singleton_eq_top, ← mem_nonunits_iff, ← mem_maximalIdeal])
    have : IsLocalRing (R ⧸ Ideal.span {x}) :=
      .of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
    have : Small.{v} (R ⧸ Ideal.span {x}) := small_of_surjective Ideal.Quotient.mk_surjective
    obtain ⟨_, hrank⟩ :=
      quotient_span_singleton_of_notMem_sq_of_forall_minimalPrimes_notMem R hx hx2 hxmin
    obtain ⟨F, _, _, _, _, f, hf⟩ := Module.exists_finite_presentation R M
    have := Module.Finite.of_restrictScalars_finite R (R ⧸ Ideal.span {x})
      (QuotSMulTop x (LinearMap.ker f))
    have hK := hasProjectiveDimensionLE_of_finite n _
      (.of (R ⧸ Ideal.span {x}) (QuotSMulTop x (LinearMap.ker f))) (by omega)
    rw [← projectiveDimension_le_iff,
      ModuleCat.projectiveDimension_quotSMulTop_eq_of_isSMulRegular hx (.of_ne_zero hx0)
        (.of R (LinearMap.ker f)) (.of_ne_zero hx0), projectiveDimension_le_iff] at hK
    exact ((LinearMap.shortExact_shortComplexKer hf).hasProjectiveDimensionLT_X₃_iff n
      inferInstance).2 hK

/-- **Projective dimension over a regular local ring.** Let $R$ be a regular local ring. Every
$R$-module, finitely generated or not and in any universe in which $R$ is small, has projective
dimension at most the Krull dimension of $R$.

Source: [D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*, Graduate Texts in
Mathematics 150, Springer, 1995][eisenbud1995commutative], for this classical result; formalized
here. -/
theorem projectiveDimension_le_ringKrullDim {R : Type u} [CommRing R] [IsRegularLocalRing R]
    [Small.{v} R] (M : ModuleCat.{v} R) : projectiveDimension M ≤ ringKrullDim R := by
  rw [← spanFinrank_maximalIdeal]
  refine (projectiveDimension_le_iff M _).2
    (hasProjectiveDimensionLT_of_enoughInjectives M _ fun N ↦ ?_)
  have := ModuleCat.hasInjectiveDimensionLE_of_quotients N (maximalIdeal R).spanFinrank fun I ↦ by
    have := Module.Finite.equiv (Shrink.linearEquiv.{v} R (R ⧸ I)).symm
    have := hasProjectiveDimensionLE_of_finite _ R (ModuleCat.of R (Shrink.{v} (R ⧸ I))) rfl
    exact HasProjectiveDimensionLT.subsingleton _ _ _ le_rfl N
  exact HasInjectiveDimensionLT.subsingleton N _ _ le_rfl M

open MathlibExt.RingTheory.GlobalDimension in
/-- **Global dimension of a regular local ring.** The global dimension of a regular local ring is at
most its Krull dimension.

Source: [D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*, Graduate Texts in
Mathematics 150, Springer, 1995][eisenbud1995commutative], for this classical result; formalized
here. -/
theorem globalDimension_le_ringKrullDim (R : Type u) [CommRing R] [IsRegularLocalRing R] :
    (globalDimension R : WithBot ℕ∞) ≤ ringKrullDim R := by
  rw [← spanFinrank_maximalIdeal]
  exact WithBot.coe_le_coe.2 ((globalDimension_le_iff R _).2 fun M ↦
    (projectiveDimension_le_ringKrullDim M).trans spanFinrank_maximalIdeal.ge)

end IsRegularLocalRing
