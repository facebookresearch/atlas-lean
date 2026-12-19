/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialSplitPrimitiveChange
public meta import Mathlib.Tactic.Abel

/-!
# Naturality of actual coherent lifts and primitive coordinates

An actual morphism of tower short complexes sends a coherent middle lift to
a coherent lift of the transported quotient map. Passing through the
primitive-lift bijections transports primitives even when the chosen
objectwise splittings are unrelated.

The explicit transport correction is the retracted difference between the
transported source product lift and the chosen target product lift. Its
subtraction gives the target primitive and preserves the actual limit map.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

universe uC vC

namespace CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasCountableProducts C]
  [HasExactLimitsOfShape (Discrete ℕ) C] [HasLimitsOfShape ℕᵒᵖ C]

/-- **Transport of an actual coherent lift.** For \(\mu:S\to S'\), the
map \(y\lim(\mu_2)\) lifts \(x\lim(\mu_3)\) whenever
\(y\lim(g)=x\). The original short-complex square supplies its proof.

Source: derived here. -/
def sequentialCoherentLiftMap {S S' : ShortComplex (ℕᵒᵖ ⥤ C)} (μ : S ⟶ S')
    {U : C} (x : U ⟶ limit S.X₃) (y : SequentialCoherentLift S x) :
    SequentialCoherentLift S' (x ≫ limMap μ.τ₃) := by
  have hg : limMap μ.τ₂ ≫ limMap S'.g = limMap S.g ≫ limMap μ.τ₃ := by
    change (lim (J := ℕᵒᵖ) (C := C)).map μ.τ₂ ≫ _ = _
    rw [← Functor.map_comp, ← Functor.map_comp, μ.comm₂₃]
  refine ⟨y.val ≫ limMap μ.τ₂, ?_⟩
  rw [Category.assoc, hg, ← Category.assoc, y.property]

/-- **Precomposition of an actual coherent lift.** For \(u:V\to U\),
\(uy\) is a coherent lift of \(ux\), in the same split tower setting.
No projectivity of either test object is used.

Source: derived here. -/
def sequentialCoherentLiftPrecompose (S : ShortComplex (ℕᵒᵖ ⥤ C))
    {U V : C} (u : V ⟶ U) (x : U ⟶ limit S.X₃)
    (y : SequentialCoherentLift S x) : SequentialCoherentLift S (u ≫ x) :=
  ⟨u ≫ y.val, by rw [Category.assoc, y.property]⟩

/-- **Identity transport readout.** The underlying coherent lift is
unchanged by the identity morphism of \(S\), for arbitrary \(U,x,y\).

Source: derived here. -/
@[simp]
theorem sequentialCoherentLiftMap_id_val (S : ShortComplex (ℕᵒᵖ ⥤ C))
    {U : C} (x : U ⟶ limit S.X₃) (y : SequentialCoherentLift S x) :
    (sequentialCoherentLiftMap (𝟙 S) x y).val = y.val := by
  change y.val ≫ (lim (J := ℕᵒᵖ) (C := C)).map (𝟙 S.X₂) = y.val
  rw [Functor.map_id, Category.comp_id]

/-- **Composition of lift transports.** For \(\mu:S\to S'\) and
\(\nu:S'\to S''\), the underlying map transported along their composite
is the map transported successively, with the original quotient indices.

Source: derived here. -/
theorem sequentialCoherentLiftMap_comp_val
    {S S' S'' : ShortComplex (ℕᵒᵖ ⥤ C)} (μ : S ⟶ S') (ν : S' ⟶ S'')
    {U : C} (x : U ⟶ limit S.X₃) (y : SequentialCoherentLift S x) :
    (sequentialCoherentLiftMap (μ ≫ ν) x y).val =
      (sequentialCoherentLiftMap ν (x ≫ limMap μ.τ₃)
        (sequentialCoherentLiftMap μ x y)).val := by
  change y.val ≫ (lim (J := ℕᵒᵖ) (C := C)).map (μ.τ₂ ≫ ν.τ₂) = _
  rw [Functor.map_comp, Category.assoc]

/-- **Source and sequence transport commute.** For \(u:V\to U\) and
\(\mu:S\to S'\), precomposition and transport of an actual lift give the
same underlying map to \(\lim S'_2\). The quotient maps agree by associativity.

Source: derived here. -/
theorem sequentialCoherentLiftMap_precompose_val
    {S S' : ShortComplex (ℕᵒᵖ ⥤ C)} (μ : S ⟶ S') {U V : C}
    (u : V ⟶ U) (x : U ⟶ limit S.X₃) (y : SequentialCoherentLift S x) :
    (sequentialCoherentLiftMap μ (u ≫ x) (sequentialCoherentLiftPrecompose S u x y)).val =
      (sequentialCoherentLiftPrecompose S' u (x ≫ limMap μ.τ₃)
        (sequentialCoherentLiftMap μ x y)).val :=
  Category.assoc _ _ _

/-- **Primitive transport through the actual lift.** For \(\mu:S\to S'\)
and arbitrary actual splittings \(h,h'\), send a primitive to its coherent
lift, transport that lift, and recover its primitive in the target splitting.
This retains the original \(\mu_2\) and \(\mu_3\).

Source: derived here. -/
def sequentialPrimitiveMap {S S' : ShortComplex (ℕᵒᵖ ⥤ C)} (μ : S ⟶ S')
    (h : SequentialObjectwiseSplitting S) (h' : SequentialObjectwiseSplitting S')
    {U : C} (x : U ⟶ limit S.X₃) (a : SequentialBoundaryPrimitive S h x) :
    SequentialBoundaryPrimitive S' h' (x ≫ limMap μ.τ₃) :=
  sequentialLiftToPrimitive S' h' _
    (sequentialCoherentLiftMap μ x (sequentialPrimitiveToLift S h x a))

/-- **Primitive transport preserves the actual transported lift.** With
\(\mu,h,h',x,a\) as above, correcting the target primitive gives exactly
\(y\lim(\mu_2)\), where \(y\) is the source primitive's actual lift.

Source: derived here. -/
@[simp]
theorem sequentialPrimitiveMap_toLift {S S' : ShortComplex (ℕᵒᵖ ⥤ C)}
    (μ : S ⟶ S') (h : SequentialObjectwiseSplitting S)
    (h' : SequentialObjectwiseSplitting S') {U : C} (x : U ⟶ limit S.X₃)
    (a : SequentialBoundaryPrimitive S h x) :
    sequentialPrimitiveToLift S' h' (x ≫ limMap μ.τ₃) (sequentialPrimitiveMap μ h h' x a) =
      sequentialCoherentLiftMap μ x (sequentialPrimitiveToLift S h x a) :=
  sequentialPrimitiveToLift_ofLift S' h' _ _

/-- **Correction for unrelated source and target splittings.** For the
same sequence map and quotient input, retract the difference
\(L_h(x)P(\mu_2)-L_{h'}(x\lim(\mu_3))\) in the target product row.
It is actual structural data, with no assumed boundary-square outcome.

Source: derived here. -/
def sequentialPrimitiveMapCorrection {S S' : ShortComplex (ℕᵒᵖ ⥤ C)} (μ : S ⟶ S')
    (h : SequentialObjectwiseSplitting S) (h' : SequentialObjectwiseSplitting S')
    {U : C} (x : U ⟶ limit S.X₃) : U ⟶ sequentialProduct S'.X₁ :=
  (sequentialSplitBoundaryLift S h x ≫ sequentialProductMap μ.τ₂ -
    sequentialSplitBoundaryLift S' h' (x ≫ limMap μ.τ₃)) ≫
      sequentialSplitProductRetraction S' h'

/-- **Readout of the map correction.** For \(\mu,h,h',x\), inclusion of
the correction is the actual difference of the two target product lifts.
The natural short-complex square and limit-product square place it in the kernel.

Source: derived here. -/
@[reassoc]
theorem sequentialPrimitiveMapCorrection_f {S S' : ShortComplex (ℕᵒᵖ ⥤ C)}
    (μ : S ⟶ S') (h : SequentialObjectwiseSplitting S)
    (h' : SequentialObjectwiseSplitting S') {U : C} (x : U ⟶ limit S.X₃) :
    sequentialPrimitiveMapCorrection μ h h' x ≫ sequentialProductMap S'.f =
      sequentialSplitBoundaryLift S h x ≫ sequentialProductMap μ.τ₂ -
        sequentialSplitBoundaryLift S' h' (x ≫ limMap μ.τ₃) := by
  have hg : sequentialProductMap μ.τ₂ ≫ sequentialProductMap S'.g =
      sequentialProductMap S.g ≫ sequentialProductMap μ.τ₃ := by
    rw [sequentialProductMap_comp, sequentialProductMap_comp, μ.comm₂₃]
  apply sequentialSplitProductRetraction_of_kernel
  rw [Preadditive.sub_comp, Category.assoc, hg, ← Category.assoc,
    sequentialSplitBoundaryLift_g, Category.assoc, sequentialLimitToProduct_naturality,
    ← Category.assoc, sequentialSplitBoundaryLift_g, sub_self]

/-- **Explicit primitive-map formula.** For the actual data above,
the transported primitive has underlying map
\(aP(\mu_1)-c_\mu(x)\). Subtracting the structural correction accounts for
unrelated splittings while retaining the original coefficient maps.

Source: derived here. -/
theorem sequentialPrimitiveMap_val {S S' : ShortComplex (ℕᵒᵖ ⥤ C)}
    (μ : S ⟶ S') (h : SequentialObjectwiseSplitting S)
    (h' : SequentialObjectwiseSplitting S') {U : C} (x : U ⟶ limit S.X₃)
    (a : SequentialBoundaryPrimitive S h x) :
    (sequentialPrimitiveMap μ h h' x a).val =
      a.val ≫ sequentialProductMap μ.τ₁ - sequentialPrimitiveMapCorrection μ h h' x := by
  have hf : sequentialProductMap μ.τ₁ ≫ sequentialProductMap S'.f =
      sequentialProductMap S.f ≫ sequentialProductMap μ.τ₂ := by
    rw [sequentialProductMap_comp, sequentialProductMap_comp, μ.comm₁₂]
  letI : Mono (sequentialProductMap S'.f) := (sequentialProductRowSplitting S' h').mono_f
  apply (cancel_mono (sequentialProductMap S'.f)).mp
  change (sequentialLiftToPrimitive S' h' _
    (sequentialCoherentLiftMap μ x (sequentialPrimitiveToLift S h x a))).val ≫ _ = _
  rw [sequentialLiftToPrimitive_f, Preadditive.sub_comp, sequentialPrimitiveMapCorrection_f]
  change sequentialSplitBoundaryLift S' h' (x ≫ limMap μ.τ₃) -
    ((sequentialPrimitiveToLift S h x a).val ≫ limMap μ.τ₂) ≫
      sequentialLimitToProduct S'.X₂ = _
  rw [Category.assoc, ← sequentialLimitToProduct_naturality, ← Category.assoc,
    sequentialPrimitiveToLift_toProduct]
  dsimp [sequentialPrimitiveMiddleProduct]
  rw [Category.assoc, hf, ← Category.assoc, Preadditive.sub_comp]
  abel


/-- **Raw representative difference for sequence transport.** For the
actual \(\mu,h,h',x\), the correction satisfies
\(c_\mu(x)d_{S'_1}=r_h(x)P(\mu_1)-r_{h'}(x\lim(\mu_3))\).
Thus its difference is the actual discrepancy of representatives.

Source: derived here. -/
theorem sequentialPrimitiveMapCorrection_difference
    {S S' : ShortComplex (ℕᵒᵖ ⥤ C)} (μ : S ⟶ S')
    (h : SequentialObjectwiseSplitting S) (h' : SequentialObjectwiseSplitting S')
    {U : C} (x : U ⟶ limit S.X₃) :
    sequentialPrimitiveMapCorrection μ h h' x ≫ sequentialDifference S'.X₁ =
      sequentialSplitBoundaryRepresentative S h x ≫ sequentialProductMap μ.τ₁ -
        sequentialSplitBoundaryRepresentative S' h' (x ≫ limMap μ.τ₃) := by
  have hf : sequentialProductMap μ.τ₁ ≫ sequentialProductMap S'.f =
      sequentialProductMap S.f ≫ sequentialProductMap μ.τ₂ := by
    rw [sequentialProductMap_comp, sequentialProductMap_comp, μ.comm₁₂]
  letI : Mono (sequentialProductMap S'.f) := (sequentialProductRowSplitting S' h').mono_f
  apply (cancel_mono (sequentialProductMap S'.f)).mp
  calc
    (sequentialPrimitiveMapCorrection μ h h' x ≫ sequentialDifference S'.X₁) ≫
        sequentialProductMap S'.f =
        (sequentialPrimitiveMapCorrection μ h h' x ≫ sequentialProductMap S'.f) ≫
          sequentialDifference S'.X₂ := by
      rw [Category.assoc, ← sequentialDifference_naturality, ← Category.assoc]
    _ = (sequentialSplitBoundaryLift S h x ≫ sequentialProductMap μ.τ₂ -
        sequentialSplitBoundaryLift S' h' (x ≫ limMap μ.τ₃)) ≫
          sequentialDifference S'.X₂ := by rw [sequentialPrimitiveMapCorrection_f]
    _ = (sequentialSplitBoundaryLift S h x ≫ sequentialDifference S.X₂) ≫
        sequentialProductMap μ.τ₂ -
          sequentialSplitBoundaryLift S' h' (x ≫ limMap μ.τ₃) ≫
            sequentialDifference S'.X₂ := by
      rw [Preadditive.sub_comp, Category.assoc, sequentialDifference_naturality,
        ← Category.assoc]
    _ = (sequentialSplitBoundaryRepresentative S h x ≫ sequentialProductMap S.f) ≫
        sequentialProductMap μ.τ₂ -
          sequentialSplitBoundaryRepresentative S' h' (x ≫ limMap μ.τ₃) ≫
            sequentialProductMap S'.f := by
      rw [← sequentialSplitBoundaryRepresentative_f,
        ← sequentialSplitBoundaryRepresentative_f]
    _ = (sequentialSplitBoundaryRepresentative S h x ≫ sequentialProductMap μ.τ₁ -
        sequentialSplitBoundaryRepresentative S' h' (x ≫ limMap μ.τ₃)) ≫
          sequentialProductMap S'.f := by
      have heq : (sequentialSplitBoundaryRepresentative S h x ≫
          sequentialProductMap S.f) ≫ sequentialProductMap μ.τ₂ =
          (sequentialSplitBoundaryRepresentative S h x ≫ sequentialProductMap μ.τ₁) ≫
            sequentialProductMap S'.f := by rw [Category.assoc, Category.assoc, hf]
      rw [Preadditive.sub_comp, heq]

/-- **Precomposition of actual primitives.** For \(u:V\to U\) and an
actual primitive \(a\) of \(x\), the map \(ua\) is a primitive of \(ux\)
for the same tower sequence and splitting.

Source: derived here. -/
def sequentialBoundaryPrimitivePrecompose (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (h : SequentialObjectwiseSplitting S) {U V : C} (u : V ⟶ U)
    (x : U ⟶ limit S.X₃) (a : SequentialBoundaryPrimitive S h x) :
    SequentialBoundaryPrimitive S h (u ≫ x) :=
  ⟨u ≫ a.val, by rw [Category.assoc, a.property,
    sequentialSplitBoundaryRepresentative_comp_left]⟩

/-- **Precomposition of the actual map correction.** For the same
\(\mu,h,h'\) and \(u:V\to U\), the correction on \(ux\) is \(u c_\mu(x)\).
The statement uses original product maps and both actual splittings.

Source: derived here. -/
theorem sequentialPrimitiveMapCorrection_precompose
    {S S' : ShortComplex (ℕᵒᵖ ⥤ C)} (μ : S ⟶ S')
    (h : SequentialObjectwiseSplitting S) (h' : SequentialObjectwiseSplitting S')
    {U V : C} (u : V ⟶ U) (x : U ⟶ limit S.X₃) :
    sequentialPrimitiveMapCorrection μ h h' (u ≫ x) =
      u ≫ sequentialPrimitiveMapCorrection μ h h' x := by
  simp only [sequentialPrimitiveMapCorrection, sequentialSplitBoundaryLift,
    Category.assoc, Preadditive.comp_sub, Preadditive.sub_comp]

/-- **Source and primitive transport commute.** For \(\mu,h,h',u,x,a\)
as above, transporting the precomposed primitive has underlying map \(u\)
followed by the transported primitive. No compatibility of splittings is assumed.

Source: derived here. -/
theorem sequentialPrimitiveMap_precompose_val
    {S S' : ShortComplex (ℕᵒᵖ ⥤ C)} (μ : S ⟶ S')
    (h : SequentialObjectwiseSplitting S) (h' : SequentialObjectwiseSplitting S')
    {U V : C} (u : V ⟶ U) (x : U ⟶ limit S.X₃)
    (a : SequentialBoundaryPrimitive S h x) :
    (sequentialPrimitiveMap μ h h' (u ≫ x)
      (sequentialBoundaryPrimitivePrecompose S h u x a)).val =
        u ≫ (sequentialPrimitiveMap μ h h' x a).val := by
  rw [sequentialPrimitiveMap_val, sequentialPrimitiveMap_val,
    sequentialPrimitiveMapCorrection_precompose]
  change (u ≫ a.val) ≫ sequentialProductMap μ.τ₁ -
    u ≫ sequentialPrimitiveMapCorrection μ h h' x = _
  rw [Category.assoc, Preadditive.comp_sub]

/-- **Identity primitive transport readout.** For \(S,h,x,a\), transporting
through the identity short-complex map with the same splitting leaves the
underlying primitive map unchanged.

Source: derived here. -/
@[simp]
theorem sequentialPrimitiveMap_id_val (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (h : SequentialObjectwiseSplitting S) {U : C} (x : U ⟶ limit S.X₃)
    (a : SequentialBoundaryPrimitive S h x) :
    (sequentialPrimitiveMap (𝟙 S) h h x a).val = a.val := by
  rw [sequentialPrimitiveMap_val]
  simp [sequentialPrimitiveMapCorrection]

end CategoryTheory.Limits
