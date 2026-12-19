/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Preadditive.EndHomExactSequences

/-!
# Actual target-functor squares of end-Hom exact sequences

The original target functor Hom map induces native linear restrictions on
operator kernels and ranges. Together with its already constructed coimage
and cokernel maps, these satisfy the actual two squares of the corresponding
exact sequences on underlying integer modules.

Source and target Hom carrier universes remain independent. The statements
are native linear-map commutation equations, not a categorical morphism
between module categories with incorrectly identified carrier universes.
No exact target functor or expected sequence comparison is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uE vE uD vD

namespace MathlibExt.EndHom

variable {E : Type uE} [Category.{vE} E] [Preadditive E]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  (H : E ⥤ D) [H.Additive] {X Y : E}

/-- **The actual target functor restricts to the original operator kernel.**
The native integer-linear map sends \(f\in K_e\) to \(H(f)\in K_{H(e)}\).

**Context.** The actual operator equation is mapped by the additive
target functor. No faithfulness, exactness, or expected kernel comparison is required.

Source: derived here. -/
def targetKernelLinear (X : E) (e : End Y) :
    (postOperator X e).ker →ₗ[ℤ] (postOperator (H.obj X) (H.mapEndRingHom Y e)).ker :=
  ((H.mapLinearMap ℤ).domRestrict (postOperator X e).ker).codRestrict
    (postOperator (H.obj X) (H.mapEndRingHom Y e)).ker (by
      intro f
      change postOperator (H.obj X) (H.mapEndRingHom Y e) (H.map f) = 0
      rw [← map_postOperator, f.property, H.map_zero])

/-- **The actual target functor restricts to the original operator range.**
The map sends the retained source range value \(P_e(f)\) to \(H(P_e(f))\).

**Context.** The original native range-mapping inclusion supplies the
actual target range membership with no source lift assumption.

Source: derived here. -/
def targetRangeLinear (X : E) (e : End Y) :
    (postOperator X e).range →ₗ[ℤ] (postOperator (H.obj X) (H.mapEndRingHom Y e)).range :=
  ((H.mapLinearMap ℤ).domRestrict (postOperator X e).range).codRestrict
    (postOperator (H.obj X) (H.mapEndRingHom Y e)).range (fun f =>
      range_postOperator_map_le H e ⟨(f : X ⟶ Y), f.property, rfl⟩)

/-- **The actual kernel inclusion square commutes across independent Hom universes.**
The equation is \(H_*\circ\iota_K=\iota_{K'}\circ H_K\).

**Context.** All four maps are native integer-linear maps; source
and target categories retain their original Hom carrier universes.

Source: derived here. -/
theorem targetKernelLinear_square (e : End Y) :
    (H.mapLinearMap ℤ).comp (postOperator X e).ker.subtype =
      (postOperator (H.obj X) (H.mapEndRingHom Y e)).ker.subtype.comp
        (targetKernelLinear H X e) := by
  ext f
  rfl

/-- **The actual range projection square commutes across independent Hom universes.**
The equation is \(H_I\circ\pi_I=\pi_{I'}\circ H_*\).

**Context.** Original functorial operator composition proves the
equality on the retained Hom representatives, without an exactness premise.

Source: derived here. -/
theorem targetRangeLinear_square (e : End Y) :
    (targetRangeLinear H X e).comp (postOperator X e).rangeRestrict =
      (postOperator (H.obj X) (H.mapEndRingHom Y e)).rangeRestrict.comp (H.mapLinearMap ℤ) := by
  ext f
  apply Subtype.ext
  exact map_postOperator H e f

/-- **The native coimage projection square retains the actual target Hom map.**
One has \(Q_H\circ q_K=q_{K'}\circ H_*\).

**Context.** Both coimages are the original kernel quotients; native
quotient transport retains the actual Hom representative in independent universes.

Source: derived here. -/
theorem targetCoimageProjection_square (e : End Y) :
    (targetCoimageMap H X e).comp (postOperator X e).ker.mkQ =
      (postOperator (H.obj X) (H.mapEndRingHom Y e)).ker.mkQ.comp (H.mapLinearMap ℤ) := by
  ext f
  rfl

/-- **The native cokernel projection square retains the original target Hom map.**
One has \(C_H\circ q_I=q_{I'}\circ H_*\).

**Context.** Native range quotient transport retains the original
source and target module objects; a target Hom lift is not needed for this square.

Source: derived here. -/
theorem targetCokernelProjection_square (e : End Y) :
    (targetCokernelMap H X e).comp (postOperator X e).range.mkQ =
      (postOperator (H.obj X) (H.mapEndRingHom Y e)).range.mkQ.comp (H.mapLinearMap ℤ) := by
  ext f
  rfl

end MathlibExt.EndHom
