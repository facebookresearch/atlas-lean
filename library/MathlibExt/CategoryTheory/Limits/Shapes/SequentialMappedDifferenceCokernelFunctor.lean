/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialMappedDifferenceCokernelComparison

/-!
# Actual functor of mapped original sequential-difference cokernels

When the displayed mapped difference cokernels exist for each inverse
sequence, their actual native maps form a functor. The product-induced
comparisons give a natural transformation to the original difference
cokernel functor of mapped towers. The identity and composition laws
use the actual cokernel projections rather than expected functor laws.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite

universe u v uD vD

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCountableProducts C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [HasCountableProducts D]
  (F : C ⥤ D) [F.Additive]
  [∀ A : ℕᵒᵖ ⥤ C, HasCokernel (F.map (sequentialDifference A))]

/-- **Actual native functor of mapped original difference cokernels.**
Fix preadditive $C,D$ with countable products and independent universes, additive $F:C\to D$,
and the named inverse sequences $A,B$. Put $P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$ and
$AF=F\circ A$.
Write $\pi_f$ for the native cokernel projection, $\Phi_{F,A}:F(P_A)\to P_{AF}$ and
$\chi_{F,A}:\operatorname{coker}(F(D_A))\to\operatorname{coker}(D_{AF})$.
Only the stated individual or pointwise cokernel existence assumptions are used.
Each pointwise cokernel family is stated separately; unrelated $D$-tower cokernels are not assumed.

Fix additive $F:C\to D$ between preadditive categories with countable products and
independent universes. Assume for each inverse $A$ that the displayed mapped difference
$F(D_A)$ has a cokernel. The actual functor sends $A$ to $\operatorname{coker}(F(D_A))$
and a coefficient $f:A\to B$ to the native cokernel map with both product components $F(P(f))$.
Its identity and composition laws follow from the original quotient projections.

Source: derived here.
-/
def mappedDifferenceCokernelFunctor : (ℕᵒᵖ ⥤ C) ⥤ D where
  obj A := cokernel (F.map (sequentialDifference A))
  map f := cokernel.map (F.map (sequentialDifference _)) (F.map (sequentialDifference _))
    (F.map (sequentialProductMap f)) (F.map (sequentialProductMap f))
    (by simpa only [← F.map_comp] using
      F.congr_map (sequentialDifference_naturality f).symm)
  map_id A := by
    apply (cancel_epi (cokernel.π (F.map (sequentialDifference A)))).1
    simp only [cokernel.map, cokernel.π_desc, sequentialProductMap_id,
      F.map_id, Category.id_comp, Category.comp_id]
  map_comp f g := by
    apply (cancel_epi (cokernel.π (F.map (sequentialDifference _)))).1
    simp only [cokernel.map, cokernel.π_desc_assoc, cokernel.π_desc, Category.assoc,
      ← sequentialProductMap_comp, F.map_comp]

/-- **The actual mapped-difference functor has its original quotient-map characteristic.**
Fix preadditive $C,D$ with countable products and independent universes, additive $F:C\to D$,
and the named inverse sequences $A,B$. Put $P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$ and
$AF=F\circ A$.
Write $\pi_f$ for the native cokernel projection, $\Phi_{F,A}:F(P_A)\to P_{AF}$ and
$\chi_{F,A}:\operatorname{coker}(F(D_A))\to\operatorname{coker}(D_{AF})$.
Only the stated individual or pointwise cokernel existence assumptions are used.
Each pointwise cokernel family is stated separately; unrelated $D$-tower cokernels are not assumed.

Fix $C,D,F$ and the pointwise cokernels as above, and an actual coefficient $f:A\to B$.
For $K_F$ the constructed functor, the native map satisfies
$\pi_{F(D_A)};K_F(f)=F(P(f));\pi_{F(D_B)}$.

Source: derived here.
-/
@[reassoc]
theorem mappedDifferenceCokernelFunctor_projection {A B : ℕᵒᵖ ⥤ C} (f : A ⟶ B) :
    cokernel.π (F.map (sequentialDifference A)) ≫ (mappedDifferenceCokernelFunctor F).map f =
      F.map (sequentialProductMap f) ≫ cokernel.π (F.map (sequentialDifference B)) := by
  simp only [mappedDifferenceCokernelFunctor, cokernel.map, cokernel.π_desc]

/-- **Actual native functor of original differences of mapped towers.**
Fix preadditive $C,D$ with countable products and independent universes, additive $F:C\to D$,
and the named inverse sequences $A,B$. Put $P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$ and
$AF=F\circ A$.
Write $\pi_f$ for the native cokernel projection, $\Phi_{F,A}:F(P_A)\to P_{AF}$ and
$\chi_{F,A}:\operatorname{coker}(F(D_A))\to\operatorname{coker}(D_{AF})$.
Only the stated individual or pointwise cokernel existence assumptions are used.
Each pointwise cokernel family is stated separately; unrelated $D$-tower cokernels are not assumed.

Fix $C,D,F$ as above and suppose $D_{AF}$ has a cokernel for each original inverse $A$.
The actual functor sends $A$ to $\operatorname{coker}(D_{AF})$ and $f:A\to B$ to
the native cokernel map of the actual coefficient $Ff$. No cokernels of unrelated
towers in $D$ are assumed.

Source: derived here.
-/
def mappedTowerDifferenceCokernelFunctor
    [∀ A : ℕᵒᵖ ⥤ C, HasCokernel (sequentialDifference (A ⋙ F))] : (ℕᵒᵖ ⥤ C) ⥤ D where
  obj A := cokernel (sequentialDifference (A ⋙ F))
  map f := cokernel.map (sequentialDifference (_ ⋙ F)) (sequentialDifference (_ ⋙ F))
    (sequentialProductMap (Functor.whiskerRight f F))
    (sequentialProductMap (Functor.whiskerRight f F))
    (sequentialDifference_naturality (Functor.whiskerRight f F)).symm
  map_id A := by
    apply (cancel_epi (cokernel.π (sequentialDifference (A ⋙ F)))).1
    simp only [cokernel.map, cokernel.π_desc, Functor.whiskerRight_id',
      sequentialProductMap_id, Category.id_comp, Category.comp_id]
  map_comp f g := by
    apply (cancel_epi (cokernel.π (sequentialDifference (_ ⋙ F)))).1
    simp only [cokernel.map, cokernel.π_desc_assoc, cokernel.π_desc, Category.assoc,
      Functor.whiskerRight_comp, ← sequentialProductMap_comp]

/-- **Actual natural comparison to original cokernels of the mapped towers.**
Fix preadditive $C,D$ with countable products and independent universes, additive $F:C\to D$,
and the named inverse sequences $A,B$. Put $P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$ and
$AF=F\circ A$.
Write $\pi_f$ for the native cokernel projection, $\Phi_{F,A}:F(P_A)\to P_{AF}$ and
$\chi_{F,A}:\operatorname{coker}(F(D_A))\to\operatorname{coker}(D_{AF})$.
Only the stated individual or pointwise cokernel existence assumptions are used.
Each pointwise cokernel family is stated separately; unrelated $D$-tower cokernels are not assumed.

Fix $C,D,F$ and pointwise mapped original cokernels as above. Also assume that
every actual mapped tower difference $D_{AF}$ has a cokernel. The maps
$\chi_{F,A}:\operatorname{coker}(F(D_A))\to\operatorname{coker}(D_{AF})$
form a natural transformation between the two actual native functors.

Source: derived here.
-/
def mappedDifferenceCokernelComparisonNatTrans
    [∀ A : ℕᵒᵖ ⥤ C, HasCokernel (sequentialDifference (A ⋙ F))] :
    mappedDifferenceCokernelFunctor F ⟶ mappedTowerDifferenceCokernelFunctor F :=
  { app := mappedDifferenceCokernelComparison F
    naturality := by
      intro A B f
      exact mappedDifferenceCokernelComparison_naturality F f }

end CategoryTheory.Limits
