/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import MathlibExt.CategoryTheory.Preadditive.WeightedKernelMaps

/-!
# Actual kernel biproduct isomorphisms from structural weighted Bezout data

In a preadditive category with kernels, let $A,B$ commute and let
$UA+VB=1$, $AV=VA$, $BU=UB$. The original weighted projections and kernel
inclusions give $\ker(AB)\cong\ker A\oplus\ker B$. The inverse adds the original
kernel elements. No expected splitting or isomorphism is input data, and the
coefficients are actual endomorphisms rather than central scalar parameters.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits.WeightedKernel

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasKernels C]
variable {X : C} (A B U V : End X)
variable (hAB : Commute A B) (hAV : Commute A V) (hBU : Commute B U)
variable (h : U * A + V * B = 1)

/-- **Weighted Bezout retains the original first kernel.** For actual endomorphisms
$A,B,U,V$ with $UA+VB=1$, the original restricted map $VB$ is the identity on
$\ker A$, as read by its native inclusion in the preadditive category.

Let $C$ be a preadditive category with kernels and let the indicated operators be actual
endomorphisms of its objects. Any biproduct used below is the native biproduct of the
specified actual kernel objects.

Source: derived here.
-/
theorem leftWeighted_on_kernel : kernel.ι A.asHom ≫ (V * B).asHom = kernel.ι A.asHom := by
  have hz : kernel.ι A.asHom ≫ (U * A).asHom = 0 := by
    change kernel.ι A.asHom ≫ (A.asHom ≫ U.asHom) = 0
    rw [← Category.assoc, kernel.condition, zero_comp]
  have he : (U * A).asHom + (V * B).asHom = 𝟙 X := congrArg End.asHom h
  have hh := congrArg (fun f : X ⟶ X => kernel.ι A.asHom ≫ f) he
  rw [Preadditive.comp_add, hz, zero_add, Category.comp_id] at hh
  exact hh

/-- **Weighted Bezout retains the original second kernel.** For actual endomorphisms
$A,B,U,V$ with $UA+VB=1$, the original restricted map $UA$ is the identity on
$\ker B$, as read by its native inclusion in the preadditive category.

Let $C$ be a preadditive category with kernels and let the indicated operators be actual
endomorphisms of its objects. Any biproduct used below is the native biproduct of the
specified actual kernel objects.

Source: derived here.
-/
theorem rightWeighted_on_kernel : kernel.ι B.asHom ≫ (U * A).asHom = kernel.ι B.asHom := by
  have hz : kernel.ι B.asHom ≫ (V * B).asHom = 0 := by
    change kernel.ι B.asHom ≫ (B.asHom ≫ V.asHom) = 0
    rw [← Category.assoc, kernel.condition, zero_comp]
  have he : (U * A).asHom + (V * B).asHom = 𝟙 X := congrArg End.asHom h
  have hh := congrArg (fun f : X ⟶ X => kernel.ι B.asHom ≫ f) he
  rw [Preadditive.comp_add, hz, add_zero, Category.comp_id] at hh
  exact hh

/-- **The first projection recovers the original first primary summand.**
In a preadditive category with kernels, the structural relations
$AB=BA$, $AV=VA$, $BU=UB$, $UA+VB=1$ give inclusion followed by first
projection equal to the identity on the actual kernel of $A$.

Let $C$ be a preadditive category with kernels and let the indicated operators be actual
endomorphisms of its objects. Any biproduct used below is the native biproduct of the
specified actual kernel objects.

Source: derived here.
-/
@[reassoc (attr := simp)] theorem leftInclusion_leftProjection :
    leftInclusion A B hAB ≫ leftProjection A B V hAV = 𝟙 (kernel A.asHom) := by
  apply (cancel_mono (kernel.ι A.asHom)).mp
  simp only [Category.assoc, leftProjection_ι, leftInclusion_ι_assoc, Category.id_comp]
  exact leftWeighted_on_kernel A B U V h

/-- **The first projection kills the original second primary summand.**
In a preadditive category with kernels, $AV=VA$ makes the first weighted
projection after the actual second primary inclusion equal to zero.

Let $C$ be a preadditive category with kernels and let the indicated operators be actual
endomorphisms of its objects. Any biproduct used below is the native biproduct of the
specified actual kernel objects.

Source: derived here.
-/
@[reassoc (attr := simp)] theorem rightInclusion_leftProjection :
    rightInclusion A B ≫ leftProjection A B V hAV = 0 := by
  apply (cancel_mono (kernel.ι A.asHom)).mp
  simp only [Category.assoc, leftProjection_ι, rightInclusion_ι_assoc, zero_comp]
  change kernel.ι B.asHom ≫ (B.asHom ≫ V.asHom) = 0
  rw [← Category.assoc, kernel.condition, zero_comp]

/-- **The second projection kills the original first primary summand.**
In a preadditive category with kernels, $AB=BA$ and $BU=UB$ make the
second weighted projection after the actual first primary inclusion zero.

Let $C$ be a preadditive category with kernels and let the indicated operators be actual
endomorphisms of its objects. Any biproduct used below is the native biproduct of the
specified actual kernel objects.

Source: derived here.
-/
@[reassoc (attr := simp)] theorem leftInclusion_rightProjection :
    leftInclusion A B hAB ≫ rightProjection A B U hAB hBU = 0 := by
  apply (cancel_mono (kernel.ι B.asHom)).mp
  simp only [Category.assoc, rightProjection_ι, leftInclusion_ι_assoc, zero_comp]
  change kernel.ι A.asHom ≫ (A.asHom ≫ U.asHom) = 0
  rw [← Category.assoc, kernel.condition, zero_comp]

/-- **The second projection recovers the original second primary summand.**
In a preadditive category with kernels, the structural weighted Bezout
relations give inclusion followed by second projection equal to the identity
on the actual original kernel of $B$.

Let $C$ be a preadditive category with kernels and let the indicated operators be actual
endomorphisms of its objects. Any biproduct used below is the native biproduct of the
specified actual kernel objects.

Source: derived here.
-/
@[reassoc (attr := simp)] theorem rightInclusion_rightProjection :
    rightInclusion A B ≫ rightProjection A B U hAB hBU = 𝟙 (kernel B.asHom) := by
  apply (cancel_mono (kernel.ι B.asHom)).mp
  simp only [Category.assoc, rightProjection_ι, rightInclusion_ι_assoc, Category.id_comp]
  exact rightWeighted_on_kernel A B U V h

variable [HasBinaryBiproduct (kernel A.asHom) (kernel B.asHom)]

/-- **The actual weighted pair of primary projections.** In a preadditive
category with kernels and the indicated binary biproduct, $AB=BA$, $AV=VA$
and $BU=UB$ give the native pair map from $\ker(AB)$ to $\ker A\oplus\ker B$.

Let $C$ be a preadditive category with kernels and let the indicated operators be actual
endomorphisms of its objects. Any biproduct used below is the native biproduct of the
specified actual kernel objects.

Source: derived here.
-/
def pairProjection : kernel (A * B).asHom ⟶ kernel A.asHom ⊞ kernel B.asHom :=
  biprod.lift (leftProjection A B V hAV) (rightProjection A B U hAB hBU)

/-- **The original addition of the two primary kernel summands.** In a
preadditive category with kernels, for commuting $A,B$ the native biproduct
descent of the original inclusions gives $\ker A\oplus\ker B\to\ker(AB)$.

Let $C$ be a preadditive category with kernels and let the indicated operators be actual
endomorphisms of its objects. Any biproduct used below is the native biproduct of the
specified actual kernel objects.

Source: derived here.
-/
def pairJoin : kernel A.asHom ⊞ kernel B.asHom ⟶ kernel (A * B).asHom :=
  biprod.desc (leftInclusion A B hAB) (rightInclusion A B)

/-- **Weighted projection followed by original primary addition is the identity.**
In a preadditive category with kernels and the indicated biproduct, the
structural relations $AB=BA$, $AV=VA$, $BU=UB$, $UA+VB=1$ recover every
original product-kernel element after projection and addition.

Let $C$ be a preadditive category with kernels and let the indicated operators be actual
endomorphisms of its objects. Any biproduct used below is the native biproduct of the
specified actual kernel objects.

Source: derived here.
-/
theorem pairProjection_join :
    pairProjection A B U V hAB hAV hBU ≫ pairJoin A B hAB = 𝟙 (kernel (A * B).asHom) := by
  apply (cancel_mono (kernel.ι (A * B).asHom)).mp
  rw [pairProjection, pairJoin, biprod.lift_desc]
  simp only [Preadditive.add_comp, Category.assoc, leftInclusion_ι, rightInclusion_ι,
    leftProjection_ι, rightProjection_ι, Category.id_comp]
  have he : (V * B).asHom + (U * A).asHom = 𝟙 X := by
    simpa only [add_comm] using congrArg End.asHom h
  rw [← Preadditive.comp_add, he, Category.comp_id]

/-- **Original primary addition followed by weighted projection recovers both summands.**
In a preadditive category with kernels and the indicated biproduct, the same
structural weighted Bezout relations recover both original primary kernel
summands separately, including the two zero off-diagonal maps.

Let $C$ be a preadditive category with kernels and let the indicated operators be actual
endomorphisms of its objects. Any biproduct used below is the native biproduct of the
specified actual kernel objects.

Source: derived here.
-/
theorem pairJoin_projection :
    pairJoin A B hAB ≫ pairProjection A B U V hAB hAV hBU =
      𝟙 (kernel A.asHom ⊞ kernel B.asHom) := by
  apply biprod.hom_ext
  · apply biprod.hom_ext'
    · simpa only [pairJoin, pairProjection, Category.assoc, biprod.lift_fst,
        biprod.inl_desc_assoc, Category.id_comp, biprod.inl_fst] using
        leftInclusion_leftProjection A B U V hAB hAV h
    · simpa only [pairJoin, pairProjection, Category.assoc, biprod.lift_fst,
        biprod.inr_desc_assoc, Category.id_comp, biprod.inr_fst] using
        rightInclusion_leftProjection A B V hAV
  · apply biprod.hom_ext'
    · simpa only [pairJoin, pairProjection, Category.assoc, biprod.lift_snd,
        biprod.inl_desc_assoc, Category.id_comp, biprod.inl_snd] using
        leftInclusion_rightProjection A B U hAB hBU
    · simpa only [pairJoin, pairProjection, Category.assoc, biprod.lift_snd,
        biprod.inr_desc_assoc, Category.id_comp, biprod.inr_snd] using
        rightInclusion_rightProjection A B U V hAB hBU h

/-- **Actual kernel biproduct isomorphism from weighted endomorphism Bezout data.**
In a preadditive category with kernels and the indicated biproduct, actual
endomorphisms satisfying $AB=BA$, $AV=VA$, $BU=UB$, $UA+VB=1$ give
$\ker(AB)\cong\ker A\oplus\ker B$. The inverse is original addition.

Let $C$ be a preadditive category with kernels and let the indicated operators be actual
endomorphisms of its objects. Any biproduct used below is the native biproduct of the
specified actual kernel objects.

Source: derived here.
-/
def pairIso : kernel (A * B).asHom ≅ kernel A.asHom ⊞ kernel B.asHom where
  hom := pairProjection A B U V hAB hAV hBU
  inv := pairJoin A B hAB
  hom_inv_id := pairProjection_join A B U V hAB hAV hBU h
  inv_hom_id := pairJoin_projection A B U V hAB hAV hBU h

end CategoryTheory.Limits.WeightedKernel
