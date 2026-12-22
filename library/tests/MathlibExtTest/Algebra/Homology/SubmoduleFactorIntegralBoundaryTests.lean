/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.SubmoduleFactorKernelChain
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Span.Basic
public meta import Lean.Elab.Tactic.Omega

/-!
# A nonsplit integral filtration and its boundary

The module is `ℤ`, the smaller submodule is zero and the larger one
is the kernel of the scalar map to `ZMod 2`. Its factor row is
short exact and nonsplit. The final class of one is nonzero and killed by two,
whereas the middle quotient has no nonzero element killed by two. integer coefficient maps give
zero/id controls on the boundary.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex

namespace MathlibExtTest.SubmoduleFactorIntegralBoundary

/-- **The parity map is the scalar map to the element one of `ZMod 2`.**
Its source and target are the integral modules.
-/
abbrev parity : ℤ →ₗ[ℤ] ZMod 2 := LinearMap.toSpanSingleton ℤ (ZMod 2) (1 : ZMod 2)

/-- **The smaller filtration submodule is zero.**
The middle quotient is kept as its quotient object.
-/
abbrev P : Submodule ℤ ℤ := ⊥

/-- **The larger submodule is the parity kernel.**
No quotient identification or predicted exactness property is stored in it.
-/
def Q : Submodule ℤ ℤ := LinearMap.ker parity

/-- **The two submodules are nested.**
-/
theorem nested : P ≤ Q := bot_le

/-- **The integer two belongs to the larger submodule.**
Its parity image is the scalar-two multiple of one in `ZMod 2`.
-/
theorem two_mem_Q : (2 : ℤ) ∈ Q := by
  change (2 : ℤ) • (1 : ZMod 2) = 0
  decide

/-- **The integer one is outside the larger submodule.**
The parity map reads it as the nonzero element one of `ZMod 2`.
-/
theorem one_not_mem_Q : (1 : ℤ) ∉ Q := by
  intro h
  change (1 : ℤ) • (1 : ZMod 2) = 0 at h
  rw [one_smul] at h
  exact (by decide : (1 : ZMod 2) ≠ 0) h

/-- **The middle quotient detects zero of each integer representative.**
This uses the quotient relation for the zero submodule.
-/
theorem middle_mkQ_zero_iff (n : ℤ) : P.mkQ n = 0 ↔ n = 0 := by
  change (Submodule.Quotient.mk n : ℤ ⧸ (⊥ : Submodule ℤ ℤ)) = 0 ↔ n = 0
  rw [Submodule.Quotient.mk_eq_zero]
  rfl

/-- **The final quotient has its class of one.**
The class is defined in `ℤ/Q`, without an isomorphism to a chosen model.
-/
def oneFinal : ℤ ⧸ Q := Q.mkQ 1

/-- **The middle quotient has its class of one.**
The same integer supplies the middle coefficient controls.
-/
def oneMiddle : ℤ ⧸ P := P.mkQ 1

/-- **The final class of one is nonzero.**
A quotient class vanishes exactly when its integer representative is even.
-/
theorem oneFinal_nonzero : oneFinal ≠ 0 :=
  fun h => one_not_mem_Q ((Submodule.Quotient.mk_eq_zero _).mp h)

/-- **The final class of one is killed by integer two.**
Its representative two belongs to the larger submodule.
-/
theorem oneFinal_two_zero : (2 : ℤ) • oneFinal = 0 := by
  change (2 : ℤ) • Q.mkQ 1 = 0
  rw [← Q.mkQ.map_smul]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  simpa only [smul_eq_mul, mul_one] using two_mem_Q

/-- **The middle quotient has no nonzero element killed by integer two.**
An integer representative and integral cancellation prove the claim.
-/
theorem middle_two_zero (x : ℤ ⧸ P) (hx : (2 : ℤ) • x = 0) : x = 0 := by
  obtain ⟨n, rfl⟩ := P.mkQ_surjective x
  apply (middle_mkQ_zero_iff n).mpr
  have hn : P.mkQ ((2 : ℤ) • n) = 0 := (P.mkQ.map_smul (2 : ℤ) n).trans hx
  have hmul : (2 : ℤ) * n = 0 := by
    simpa only [smul_eq_mul] using (middle_mkQ_zero_iff ((2 : ℤ) • n)).mp hn
  exact (mul_eq_zero.mp hmul).resolve_left (by decide)

/-- **The integral factor row is nonsplit.**
A section would lift the nonzero final two-torsion class to a two-torsion
middle element. The middle element is zero, contradicting the section identity.
-/
theorem original_row_nonsplit : ¬ Nonempty (submoduleFactorRow nested).Splitting := by
  rintro ⟨s⟩
  let y := s.s oneFinal
  have h2y : (2 : ℤ) • y = 0 := by
    change (2 : ℤ) • s.s oneFinal = 0
    rw [← s.s.hom.map_smul, oneFinal_two_zero, map_zero]
  have hy := middle_two_zero y h2y
  have hs := congrArg (fun f : (submoduleFactorRow nested).X₃ ⟶
    (submoduleFactorRow nested).X₃ => f oneFinal) s.s_g
  change Submodule.factor nested y = oneFinal at hs
  rw [hy, map_zero] at hs
  exact oneFinal_nonzero hs.symm

/-- **Every integer scalar preserves the parity kernel.**
This is the submodule scalar law for the linear coefficient map.
-/
theorem scalar_preserves_Q (n : ℤ) : Q ≤ Q.comap (n • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) :=
  fun _ hx => Q.smul_mem n hx

/-- **integer coefficients induce the factor-row maps.**
The containments are valid for the zero and parity-kernel submodules.
-/
def coefficient (n : ℤ) : submoduleFactorRow nested ⟶ submoduleFactorRow nested :=
  submoduleFactorRowMap nested nested (n • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))
    bot_le (scalar_preserves_Q n)

/-- **The middle coefficient map is integer scalar multiplication on the quotient.**
Its value follows from quotient representatives and linearity.
-/
theorem coefficient_middle_apply (n : ℤ) (x : ℤ ⧸ P) :
    (coefficient n).τ₂ x = n • x := by
  obtain ⟨m, rfl⟩ := P.mkQ_surjective x
  exact P.mkQ.map_smul n m

/-- **The final coefficient map is the same integer scalar action.**
No quotient-model identification is used to read it.
-/
theorem coefficient_final_apply (n : ℤ) (x : ℤ ⧸ Q) :
    (coefficient n).τ₃ x = n • x := by
  obtain ⟨m, rfl⟩ := Q.mkQ_surjective x
  exact Q.mkQ.map_smul n m

/-- **The scalar-two final coefficient is zero on the entire quotient.**
Every representative two times an integer belongs to the parity kernel.
-/
theorem coefficient_two_final_zero : (coefficient 2).τ₃ = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨m, rfl⟩ := Q.mkQ_surjective x
  change Q.mkQ ((2 : ℤ) • m) = 0
  apply (Submodule.Quotient.mk_eq_zero Q).mpr
  simpa only [smul_eq_mul, mul_comm] using Q.smul_mem m two_mem_Q

/-- **The scalar-three final coefficient is the identity.**
Its representative differs from the integer by an element of `Q`.
-/
theorem coefficient_three_final_id : (coefficient 3).τ₃ = 𝟙 _ := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨m, rfl⟩ := Q.mkQ_surjective x
  change Q.mkQ ((3 : ℤ) • m) = Q.mkQ m
  apply (Submodule.Quotient.eq Q).mpr
  have he : (3 : ℤ) * m - m = m * 2 := by omega
  rw [smul_eq_mul, he]
  simpa only [smul_eq_mul] using Q.smul_mem m two_mem_Q

/-- **The scalar-two middle coefficient is injective.**
The difference of two equal images is the middle two-torsion element.
-/
theorem coefficient_two_middle_injective : Function.Injective (coefficient 2).τ₂ := by
  intro x y hxy
  have he : (2 : ℤ) • x = (2 : ℤ) • y :=
    (coefficient_middle_apply 2 x).symm.trans
      (hxy.trans (coefficient_middle_apply 2 y))
  exact sub_eq_zero.mp (middle_two_zero (x - y) (by rw [smul_sub, he, sub_self]))

section NativeBoundary

variable [HasDerivedCategory.{0} (ModuleCat.{0} ℤ)]

/-- **The integral factor row has a nonzero connecting morphism of degree one.**
The parity quotient row is short exact and nonsplit.
-/
theorem original_boundary_nonzero : (submoduleFactorRow_shortExact nested).singleδ ≠ 0 :=
  singleDelta_ne_zero_of_nonsplit (submoduleFactorRow_shortExact nested) original_row_nonsplit

/-- **The first scalar-two coefficient annihilates the boundary.**
The scalar-two final coefficient is zero, so the connecting-map naturality square vanishes.
-/
theorem original_boundary_two_zero :
    (submoduleFactorRow_shortExact nested).singleδ ≫
      ((DerivedCategory.singleFunctor (ModuleCat.{0} ℤ) 0).map
        (coefficient 2).τ₁)⟦(1 : ℤ)⟧' = 0 := by
  have hn := submoduleFactorRow_singleDelta_naturality nested nested
    ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) bot_le (scalar_preserves_Q 2)
  change (submoduleFactorRow_shortExact nested).singleδ ≫
      ((DerivedCategory.singleFunctor (ModuleCat.{0} ℤ) 0).map (coefficient 2).τ₁)⟦(1 : ℤ)⟧' =
    (DerivedCategory.singleFunctor (ModuleCat.{0} ℤ) 0).map (coefficient 2).τ₃ ≫
      (submoduleFactorRow_shortExact nested).singleδ at hn
  simpa only [coefficient_two_final_zero, Functor.map_zero, zero_comp] using hn

/-- **The first scalar-three coefficient fixes the same nonzero boundary.**
The final coefficient is the identity, so naturality fixes it.
-/
theorem original_boundary_three_fixed :
    (submoduleFactorRow_shortExact nested).singleδ ≫
      ((DerivedCategory.singleFunctor (ModuleCat.{0} ℤ) 0).map (coefficient 3).τ₁)⟦(1 : ℤ)⟧' =
      (submoduleFactorRow_shortExact nested).singleδ := by
  have hn := submoduleFactorRow_singleDelta_naturality nested nested
    ((3 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) bot_le (scalar_preserves_Q 3)
  change (submoduleFactorRow_shortExact nested).singleδ ≫
      ((DerivedCategory.singleFunctor (ModuleCat.{0} ℤ) 0).map (coefficient 3).τ₁)⟦(1 : ℤ)⟧' =
    (DerivedCategory.singleFunctor (ModuleCat.{0} ℤ) 0).map (coefficient 3).τ₃ ≫
      (submoduleFactorRow_shortExact nested).singleδ at hn
  simpa only [coefficient_three_final_id, CategoryTheory.Functor.map_id,
    Category.id_comp] using hn

end NativeBoundary

end MathlibExtTest.SubmoduleFactorIntegralBoundary
