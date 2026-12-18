/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Homology.OriginalDoubleBoundaryNaturality
public import MathlibExt.CategoryTheory.Limits.Shapes.OriginalArrowKernelCokernelFunctors
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Actual boundary natural transformation on original short exact coefficient diagrams

The native full subcategory records only the structural short exactness
of the two original rows. Native projection, Arrow and kernel/cokernel
functors supply the actual endpoint functors. The constructed double-row
boundary is their natural transformation by original diagram naturality.
No boundary square or desired Iso is stored in the objects.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace HomologicalComplex

variable (C : Type u) [Category.{v} C] [Abelian C]

/-- **Structural property of actual original short exact coefficient diagrams.**
Local data: $C$ is abelian with independent universes. Native original short-complex arrows
satisfy $P(a)\equiv a.left.ShortExact\land a.right.ShortExact$.
The actual native full subcategory of $P$ has endpoint functors
$K_3(a)=\operatorname{ker}(a.hom.\tau_3)$, $L_1(a)=\operatorname{coker}(a.hom.\tau_1)$.
The boundary is constructed from the original rows; no boundary data are stored in $P$.

Fix abelian $C$ with independent universes. A native object
$a\in\operatorname{Arrow}(\operatorname{ShortComplex}C)$ is an actual row map.
The property requires only that $a.left,a.right$ are short exact original rows;
it contains no expected boundary, comparison map or outcome equality.

Source: derived here.
-/
def originalShortExactCoefficientDiagrams :
    ObjectProperty (Arrow (ShortComplex C)) :=
  fun a => a.left.ShortExact ∧ a.right.ShortExact

/-- **Actual kernel endpoint functor on original short exact coefficient diagrams.**
Local data: $C$ is abelian with independent universes. Native original short-complex arrows
satisfy $P(a)\equiv a.left.ShortExact\land a.right.ShortExact$.
The actual native full subcategory of $P$ has endpoint functors
$K_3(a)=\operatorname{ker}(a.hom.\tau_3)$, $L_1(a)=\operatorname{coker}(a.hom.\tau_1)$.
The boundary is constructed from the original rows; no boundary data are stored in $P$.

Fix $C$ and the structural property $P$ above.
The native inclusion, third row projection and original-arrow kernel functor give
$K_3(a)=\operatorname{ker}(a.hom.\tau_3)$ on $P$'s native full subcategory.
The maps are the actual original coefficient kernel maps.

Source: derived here.
-/
def originalShortExactDiagramKernelFunctor :
    (originalShortExactCoefficientDiagrams C).FullSubcategory ⥤ C :=
  (originalShortExactCoefficientDiagrams C).ι ⋙
    (ShortComplex.π₃ : ShortComplex C ⥤ C).mapArrow ⋙ originalArrowKernelFunctor C

/-- **Actual cokernel endpoint functor on original short exact coefficient diagrams.**
Local data: $C$ is abelian with independent universes. Native original short-complex arrows
satisfy $P(a)\equiv a.left.ShortExact\land a.right.ShortExact$.
The actual native full subcategory of $P$ has endpoint functors
$K_3(a)=\operatorname{ker}(a.hom.\tau_3)$, $L_1(a)=\operatorname{coker}(a.hom.\tau_1)$.
The boundary is constructed from the original rows; no boundary data are stored in $P$.

Fix $C,P$ as above. The native first row projection and original-arrow cokernel functor give
$L_1(a)=\operatorname{coker}(a.hom.\tau_1)$ on the same actual full subcategory.
No object or coefficient-map comparison is assumed.

Source: derived here.
-/
def originalShortExactDiagramCokernelFunctor :
    (originalShortExactCoefficientDiagrams C).FullSubcategory ⥤ C :=
  (originalShortExactCoefficientDiagrams C).ι ⋙
    (ShortComplex.π₁ : ShortComplex C ⥤ C).mapArrow ⋙ originalArrowCokernelFunctor C

/-- **Actual original kernel-to-cokernel boundary natural transformation.**
Local data: $C$ is abelian with independent universes. Native original short-complex arrows
satisfy $P(a)\equiv a.left.ShortExact\land a.right.ShortExact$.
The actual native full subcategory of $P$ has endpoint functors
$K_3(a)=\operatorname{ker}(a.hom.\tau_3)$, $L_1(a)=\operatorname{coker}(a.hom.\tau_1)$.
The boundary is constructed from the original rows; no boundary data are stored in $P$.

Fix $C,P,K_3,L_1$ as above. The actual native double-row boundary gives
$\partial:K_3\to L_1$ on the native full subcategory of original short exact diagrams.
Its naturality follows from the arbitrary original coefficient square, not an expected
boundary equality or invertibility premise.

Source: derived here.
-/
def originalShortExactDiagramBoundaryNatTrans :
    originalShortExactDiagramKernelFunctor C ⟶ originalShortExactDiagramCokernelFunctor C :=
  { app := fun a => originalDoubleKernelCokernelBoundary a.obj.hom a.property.1 a.property.2
    naturality := by
      intro a b σ
      let α := σ.hom.left
      let β := σ.hom.right
      have w : a.obj.hom ≫ β = α ≫ b.obj.hom := (Arrow.w σ.hom).symm
      change kernel.map a.obj.hom.τ₃ b.obj.hom.τ₃ α.τ₃ β.τ₃
          (by simpa only [ShortComplex.comp_τ₃] using
            congrArg (fun q : a.obj.left ⟶ b.obj.right => q.τ₃) w) ≫
        originalDoubleKernelCokernelBoundary b.obj.hom b.property.1 b.property.2 =
        originalDoubleKernelCokernelBoundary a.obj.hom a.property.1 a.property.2 ≫
          cokernel.map a.obj.hom.τ₁ b.obj.hom.τ₁ α.τ₁ β.τ₁
            (by simpa only [ShortComplex.comp_τ₁] using
              congrArg (fun q : a.obj.left ⟶ b.obj.right => q.τ₁) w)
      exact (originalDoubleKernelCokernelBoundary_naturality α β w
        a.property.1 a.property.2 b.property.1 b.property.2).symm }

/-- **The actual boundary natural transformation retains its constructed component.**
Local data: $C$ is abelian with independent universes. Native original short-complex arrows
satisfy $P(a)\equiv a.left.ShortExact\land a.right.ShortExact$.
The actual native full subcategory of $P$ has endpoint functors
$K_3(a)=\operatorname{ker}(a.hom.\tau_3)$, $L_1(a)=\operatorname{coker}(a.hom.\tau_1)$.
The boundary is constructed from the original rows; no boundary data are stored in $P$.

Fix $C,P,K_3,L_1,\partial$ as above and an actual original diagram $a$.
Its component is the native double-row boundary with the two original short exactness proofs.

Source: derived here.
-/
theorem originalShortExactDiagramBoundaryNatTrans_app
    (a : (originalShortExactCoefficientDiagrams C).FullSubcategory) :
    (originalShortExactDiagramBoundaryNatTrans C).app a =
      originalDoubleKernelCokernelBoundary a.obj.hom a.property.1 a.property.2 := rfl

end HomologicalComplex
