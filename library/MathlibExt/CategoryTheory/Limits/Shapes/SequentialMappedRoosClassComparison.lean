/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Homology.DoubleCokernelHomologyClasses
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialMappedRoosHomologyOneCokernel

/-!
# Actual mapped original Roos class and native double chart comparison

The native class of the mapped original Roos complex is the generic
mapped-difference double class carried back through the actual native
double/functor Iso. This retains the original cokernel projection and
the actual chosen homology objects. It supplies concrete normalization
for later coefficient and functor-comparison homology readouts.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite
open HomologicalComplex

universe u v uD vD

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [HasCountableProducts C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.Additive]

/-- **The actual mapped original Roos class is the generic double class through the native Iso.**
Local data: $C$ is preadditive with a zero object and countable products, $D$ is abelian,
and $F:C\to D$ is additive with independent universes. For $A:\mathbb N^{op}\to C$, put
$P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$ and $\mathcal R_A=[P_A\xrightarrow{D_A}P_A]$.
The target countable products are assumed only for the named original functor comparison.

Fix preadditive $C$ with zero object and countable products, abelian $D$ with independent universes,
additive $F:C\to D$ and inverse $A$. Put $D_A=1-\mathrm{shift}_A$ and let
$e:F_*\mathcal R_A\cong\operatorname{double}(F(D_A))$ be the actual native Iso.
The actual mapped class satisfies
$q_{F,A}=q_{F(D_A)};H^1(e^{-1})$, with the original native cokernel objects retained.

Source: derived here.
-/
theorem mappedRoosCochainClass_eq_double (A : ℕᵒᵖ ⥤ C) :
    mappedRoosCochainClass F A =
      doubleCochainClass (F.map (sequentialDifference A)) ≫
        homologyMap (doubleAdditiveFunctorIso F (sequentialDifference A)).inv 1 := by
  simp only [mappedRoosCochainClass, mappedRoosHomologyOneCokernel, doubleCochainClass,
    Iso.trans_inv, homologyMapIso_inv, Category.assoc]

/-- **The actual mapped native class carried forward is the original mapped-difference double
class.**
Local data: $C$ is preadditive with a zero object and countable products, $D$ is abelian,
and $F:C\to D$ is additive with independent universes. For $A:\mathbb N^{op}\to C$, put
$P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$ and $\mathcal R_A=[P_A\xrightarrow{D_A}P_A]$.
The target countable products are assumed only for the named original functor comparison.

Fix $C,D,F,A,D_A,e$ as above. The actual native map satisfies
$q_{F,A};H^1(e)=q_{F(D_A)}$ by the native double Iso return and original cokernel class.

Source: derived here.
-/
theorem mappedRoosCochainClass_double_forward (A : ℕᵒᵖ ⥤ C) :
    mappedRoosCochainClass F A ≫
        homologyMap (doubleAdditiveFunctorIso F (sequentialDifference A)).hom 1 =
      doubleCochainClass (F.map (sequentialDifference A)) := by
  rw [mappedRoosCochainClass_eq_double]
  simp only [Category.assoc, ← homologyMap_comp, Iso.inv_hom_id, homologyMap_id,
    Category.comp_id]

/-- **The actual generic mapped-difference class carried back is the mapped original Roos class.**
Local data: $C$ is preadditive with a zero object and countable products, $D$ is abelian,
and $F:C\to D$ is additive with independent universes. For $A:\mathbb N^{op}\to C$, put
$P_A=\prod_n A_n$, $D_A=1-\mathrm{shift}_A$ and $\mathcal R_A=[P_A\xrightarrow{D_A}P_A]$.
The target countable products are assumed only for the named original functor comparison.

Fix $C,D,F,A,D_A,e$ as above. The actual inverse map satisfies
$q_{F(D_A)};H^1(e^{-1})=q_{F,A}$, with no image-of-homology comparison premise.

Source: derived here.
-/
theorem mappedRoosCochainClass_double_backward (A : ℕᵒᵖ ⥤ C) :
    doubleCochainClass (F.map (sequentialDifference A)) ≫
        homologyMap (doubleAdditiveFunctorIso F (sequentialDifference A)).inv 1 =
      mappedRoosCochainClass F A :=
  (mappedRoosCochainClass_eq_double F A).symm

end CategoryTheory.Limits
