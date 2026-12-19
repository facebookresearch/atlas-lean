/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialLimOne
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic

/-!
# Coherent product maps and the actual sequential limit

For an inverse tower \(X\), write \(P_X\) for its countable product,
\(d_X=1-\mathrm{shift}\) for its signed difference, and
\(L_X:\lim X\to P_X\) for the actual limit inclusion. A map into \(P_X\)
whose difference vanishes has a unique factor through \(L_X\).

The constructions use the existing exact limit short complex. Test objects
are arbitrary; no projectivity or epimorphic bonding maps are needed.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

universe uC vC

namespace CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasCountableProducts C] [HasLimitsOfShape ℕᵒᵖ C]

/-- **Lift of a coherent product map.** For an inverse tower \(X\) in an
abelian category with countable products and sequential limits, a map
\(z:U\to P_X\) with \(z d_X=0\) factors through the actual limit inclusion.
The test object \(U\) is arbitrary.

Source: derived here. -/
def sequentialCoherentProductLift (X : ℕᵒᵖ ⥤ C) {U : C}
    (z : U ⟶ sequentialProduct X) (hz : z ≫ sequentialDifference X = 0) :
    U ⟶ limit X :=
  (sequentialLimitShortComplex_exact X).lift z hz

/-- **Readout of a coherent lift.** Under the preceding categorical
hypotheses, the constructed map \(U\to\lim X\) followed by \(L_X\) is
exactly the supplied coherent product map \(z\).

Source: derived here. -/
@[reassoc (attr := simp)]
theorem sequentialCoherentProductLift_toProduct (X : ℕᵒᵖ ⥤ C) {U : C}
    (z : U ⟶ sequentialProduct X) (hz : z ≫ sequentialDifference X = 0) :
    sequentialCoherentProductLift X z hz ≫ sequentialLimitToProduct X = z :=
  (sequentialLimitShortComplex_exact X).lift_f z hz

/-- **Uniqueness of a coherent lift.** For the same tower \(X\), the same
coherent \(z:U\to P_X\), and \(y:U\to\lim X\), the constructed lift equals
\(y\) exactly when \(yL_X=z\). This retains the original chosen limit.

Source: derived here. -/
theorem sequentialCoherentProductLift_eq_iff (X : ℕᵒᵖ ⥤ C) {U : C}
    (z : U ⟶ sequentialProduct X) (hz : z ≫ sequentialDifference X = 0)
    (y : U ⟶ limit X) :
    sequentialCoherentProductLift X z hz = y ↔ y ≫ sequentialLimitToProduct X = z := by
  constructor
  · intro h
    rw [← h, sequentialCoherentProductLift_toProduct]
  · intro h
    apply (cancel_mono (sequentialLimitToProduct X)).mp
    rw [sequentialCoherentProductLift_toProduct, h]

/-- **Recovery of an existing limit map.** In the same setting, lifting
\(yL_X\) with its actual coherence proof recovers \(y:U\to\lim X\).

Source: derived here. -/
@[simp]
theorem sequentialCoherentProductLift_of_limit (X : ℕᵒᵖ ⥤ C) {U : C}
    (y : U ⟶ limit X) :
    sequentialCoherentProductLift X (y ≫ sequentialLimitToProduct X)
      (by rw [Category.assoc, sequentialLimitToProduct_comp_difference, comp_zero]) = y := by
  apply (sequentialCoherentProductLift_eq_iff X _ _ y).mpr
  rfl

/-- **Precomposition of coherent product lifts.** For \(u:V\to U\) and a
coherent \(z:U\to P_X\), lifting \(uz\) gives \(u\) followed by the lift
of \(z\), in arbitrary abelian \(C\) with the stated products and limits.

Source: derived here. -/
theorem sequentialCoherentProductLift_precompose (X : ℕᵒᵖ ⥤ C) {U V : C}
    (u : V ⟶ U) (z : U ⟶ sequentialProduct X)
    (hz : z ≫ sequentialDifference X = 0) :
    sequentialCoherentProductLift X (u ≫ z)
      (by rw [Category.assoc, hz, comp_zero]) =
      u ≫ sequentialCoherentProductLift X z hz := by
  apply (sequentialCoherentProductLift_eq_iff X _ _ _).mpr
  rw [Category.assoc, sequentialCoherentProductLift_toProduct]

/-- **Transport along a tower map.** For \(\alpha:X\to Y\) between towers
in the same category, the actual limit map sends the lift of \(z\) to the
lift of \(zP(\alpha)\). The difference-naturality equation supplies coherence.

Source: derived here. -/
theorem sequentialCoherentProductLift_naturality {X Y : ℕᵒᵖ ⥤ C}
    (α : X ⟶ Y) {U : C} (z : U ⟶ sequentialProduct X)
    (hz : z ≫ sequentialDifference X = 0) :
    sequentialCoherentProductLift X z hz ≫ limMap α =
      sequentialCoherentProductLift Y (z ≫ sequentialProductMap α)
        (by rw [Category.assoc, sequentialDifference_naturality,
          ← Category.assoc, hz, zero_comp]) := by
  apply (cancel_mono (sequentialLimitToProduct Y)).mp
  rw [sequentialCoherentProductLift_toProduct, Category.assoc,
    ← sequentialLimitToProduct_naturality, ← Category.assoc,
    sequentialCoherentProductLift_toProduct]

/-- **The module of coherent product maps.** For \(X\) and a test object
\(U\) in the same category, this is the kernel of postcomposition by
\(d_X\) on \(\operatorname{Hom}(U,P_X)\), over \(\operatorname{End}(U)^{op}\).
Its elements are actual product maps with zero difference.

Source: derived here. -/
abbrev SequentialCoherentProducts (X : ℕᵒᵖ ⥤ C) (U : C) :
    Submodule (End U)ᵐᵒᵖ (U ⟶ sequentialProduct X) :=
  LinearMap.ker (((preadditiveCoyonedaObj U).map (sequentialDifference X)).hom)

/-- **Linear coordinates for maps to the chosen limit.** For \(X,U\) under
the stated hypotheses, composition with \(L_X\) is a linear equivalence
\(\operatorname{Hom}(U,\lim X)\cong\ker(-\circ d_X)\), over
\(\operatorname{End}(U)^{op}\). Its inverse is the existing-kernel lift.

Source: derived here. -/
def sequentialCoherentProductLinearEquiv (X : ℕᵒᵖ ⥤ C) (U : C) :
    (U ⟶ limit X) ≃ₗ[(End U)ᵐᵒᵖ] SequentialCoherentProducts X U where
  toFun y := ⟨y ≫ sequentialLimitToProduct X, by
    change (y ≫ sequentialLimitToProduct X) ≫ sequentialDifference X = 0
    rw [Category.assoc, sequentialLimitToProduct_comp_difference, comp_zero]⟩
  invFun z := sequentialCoherentProductLift X z.val z.property
  left_inv y := sequentialCoherentProductLift_of_limit X y
  right_inv z := by
    apply Subtype.ext
    exact sequentialCoherentProductLift_toProduct X z.val z.property
  map_add' x y := by
    apply Subtype.ext
    exact Preadditive.add_comp x y (sequentialLimitToProduct X)
  map_smul' r y := by
    apply Subtype.ext
    exact (((preadditiveCoyonedaObj U).map (sequentialLimitToProduct X)).hom).map_smul r y

/-- **Forward linear readout.** The coherent product associated to
\(y:U\to\lim X\) by the preceding linear equivalence has underlying map
\(yL_X\), with \(X,U\) and the category as above.

Source: derived here. -/
@[simp]
theorem sequentialCoherentProductLinearEquiv_apply (X : ℕᵒᵖ ⥤ C)
    (U : C) (y : U ⟶ limit X) :
    (sequentialCoherentProductLinearEquiv X U y).val =
      y ≫ sequentialLimitToProduct X := rfl

/-- **Inverse linear readout.** For a coherent product map \(z\), the
inverse linear coordinate followed by \(L_X\) is exactly \(z\), for the
same chosen limit and arbitrary test object \(U\).

Source: derived here. -/
@[reassoc (attr := simp)]
theorem sequentialCoherentProductLinearEquiv_symm_toProduct (X : ℕᵒᵖ ⥤ C)
    (U : C) (z : SequentialCoherentProducts X U) :
    (sequentialCoherentProductLinearEquiv X U).symm z ≫
      sequentialLimitToProduct X = z.val :=
  sequentialCoherentProductLift_toProduct X z.val z.property

end CategoryTheory.Limits
