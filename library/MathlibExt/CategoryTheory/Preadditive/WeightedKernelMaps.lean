/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels

/-!
# Actual primary kernel maps for commuting weighted endomorphisms

Let $C$ be a preadditive category with kernels and let $X$ be an object.
Commuting endomorphisms $A,B$ give the original inclusions from their kernels
to $\ker(AB)$. Endomorphisms $U,V$ with $AV=VA$ and $BU=UB$ give actual
primary projections by the formulas $VB$ and $UA$. These coefficients need
not be chosen in a commutative coefficient ring. A structural Bezout equation
$UA+VB=1$ will give the two inverse laws for these same original maps.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits.WeightedKernel

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasKernels C]
variable {X : C} (A B : End X)

/-- **The original first primary kernel lies in the product kernel.**
For endomorphisms $A,B$ of an object in a preadditive category with kernels,
$AB=BA$ makes the original kernel inclusion factor through $\ker(AB)$.

Let $C$ be a preadditive category with kernels and let the indicated operators be actual
endomorphisms of its objects. Any biproduct used below is the native biproduct of the
specified actual kernel objects.

Source: derived here.
-/
def leftInclusion (hAB : Commute A B) : kernel A.asHom ⟶ kernel (A * B).asHom :=
  kernel.lift (A * B).asHom (kernel.ι A.asHom) (by
    rw [hAB.eq, End.mul_asHom, ← Category.assoc, kernel.condition, zero_comp])

/-- **The original second primary kernel lies in the product kernel.**
For endomorphisms $A,B$ of an object in a preadditive category with kernels,
the original inclusion of $\ker B$ factors through $\ker(AB)$.

Let $C$ be a preadditive category with kernels and let the indicated operators be actual
endomorphisms of its objects. Any biproduct used below is the native biproduct of the
specified actual kernel objects.

Source: derived here.
-/
def rightInclusion : kernel B.asHom ⟶ kernel (A * B).asHom :=
  kernel.lift (A * B).asHom (kernel.ι B.asHom) (by
    rw [End.mul_asHom, ← Category.assoc, kernel.condition, zero_comp])

/-- **The weighted first primary operator is killed by the original first operator.**
For endomorphisms $A,B,V$ in a preadditive category with kernels and $AV=VA$,
the original map $VB$ on $\ker(AB)$ is killed by $A$.

Let $C$ be a preadditive category with kernels and let the indicated operators be actual
endomorphisms of its objects. Any biproduct used below is the native biproduct of the
specified actual kernel objects.

Source: derived here.
-/
theorem leftWeighted_condition (V : End X) (hAV : Commute A V) :
    (kernel.ι (A * B).asHom ≫ (V * B).asHom) ≫ A.asHom = 0 := by
  have hc : A * (V * B) = V * (A * B) := by
    rw [← mul_assoc, hAV.eq, mul_assoc]
  have he : (V * B).asHom ≫ A.asHom = (A * B).asHom ≫ V.asHom :=
    congrArg End.asHom hc
  rw [Category.assoc, he, ← Category.assoc, kernel.condition, zero_comp]

/-- **The weighted second primary operator is killed by the original second operator.**
For endomorphisms $A,B,U$ in a preadditive category with kernels, $AB=BA$
and $BU=UB$ imply that the original map $UA$ on $\ker(AB)$ is killed by $B$.

Let $C$ be a preadditive category with kernels and let the indicated operators be actual
endomorphisms of its objects. Any biproduct used below is the native biproduct of the
specified actual kernel objects.

Source: derived here.
-/
theorem rightWeighted_condition (U : End X) (hAB : Commute A B) (hBU : Commute B U) :
    (kernel.ι (A * B).asHom ≫ (U * A).asHom) ≫ B.asHom = 0 := by
  have hc : B * (U * A) = U * (A * B) := by
    rw [← mul_assoc, hBU.eq, mul_assoc, hAB.symm.eq]
  have he : (U * A).asHom ≫ B.asHom = (A * B).asHom ≫ U.asHom :=
    congrArg End.asHom hc
  rw [Category.assoc, he, ← Category.assoc, kernel.condition, zero_comp]

/-- **The actual first primary projection is the weighted operator on the original kernel.**
For endomorphisms $A,B,V$ with $AV=VA$ in a preadditive category with kernels,
the native kernel lift of the original map $VB$ gives $\ker(AB)\to\ker A$.

Let $C$ be a preadditive category with kernels and let the indicated operators be actual
endomorphisms of its objects. Any biproduct used below is the native biproduct of the
specified actual kernel objects.

Source: derived here.
-/
def leftProjection (V : End X) (hAV : Commute A V) :
    kernel (A * B).asHom ⟶ kernel A.asHom :=
  kernel.lift A.asHom (kernel.ι (A * B).asHom ≫ (V * B).asHom)
    (leftWeighted_condition A B V hAV)

/-- **The actual second primary projection is the weighted operator on the original kernel.**
For endomorphisms $A,B,U$ with $AB=BA$ and $BU=UB$ in a preadditive category
with kernels, the native lift of $UA$ gives $\ker(AB)\to\ker B$.

Let $C$ be a preadditive category with kernels and let the indicated operators be actual
endomorphisms of its objects. Any biproduct used below is the native biproduct of the
specified actual kernel objects.

Source: derived here.
-/
def rightProjection (U : End X) (hAB : Commute A B) (hBU : Commute B U) :
    kernel (A * B).asHom ⟶ kernel B.asHom :=
  kernel.lift B.asHom (kernel.ι (A * B).asHom ≫ (U * A).asHom)
    (rightWeighted_condition A B U hAB hBU)

/-- **The first actual inclusion retains the original kernel inclusion.**
For commuting $A,B$, the first primary inclusion followed by the native
product-kernel inclusion is the original inclusion of $\ker A$ in $X$.

Let $C$ be a preadditive category with kernels and let the indicated operators be actual
endomorphisms of its objects. Any biproduct used below is the native biproduct of the
specified actual kernel objects.

Source: derived here.
-/
@[reassoc (attr := simp)] theorem leftInclusion_ι (hAB : Commute A B) :
    leftInclusion A B hAB ≫ kernel.ι (A * B).asHom = kernel.ι A.asHom := by
  simp [leftInclusion]

/-- **The second actual inclusion retains the original kernel inclusion.**
For endomorphisms $A,B$, the second primary inclusion followed by the
native product-kernel inclusion is the original inclusion of $\ker B$ in $X$.

Let $C$ be a preadditive category with kernels and let the indicated operators be actual
endomorphisms of its objects. Any biproduct used below is the native biproduct of the
specified actual kernel objects.

Source: derived here.
-/
@[reassoc (attr := simp)] theorem rightInclusion_ι :
    rightInclusion A B ≫ kernel.ι (A * B).asHom = kernel.ι B.asHom := by
  simp [rightInclusion]

/-- **The first actual projection retains the original weighted map.**
For $AV=VA$, the first primary projection followed by the native inclusion
of $\ker A$ is exactly the original map $VB$ restricted to $\ker(AB)$.

Let $C$ be a preadditive category with kernels and let the indicated operators be actual
endomorphisms of its objects. Any biproduct used below is the native biproduct of the
specified actual kernel objects.

Source: derived here.
-/
@[reassoc (attr := simp)] theorem leftProjection_ι (V : End X) (hAV : Commute A V) :
    leftProjection A B V hAV ≫ kernel.ι A.asHom =
      kernel.ι (A * B).asHom ≫ (V * B).asHom := by
  simp [leftProjection]

/-- **The second actual projection retains the original weighted map.**
For $AB=BA$ and $BU=UB$, the second primary projection followed by the native
inclusion of $\ker B$ is exactly the restricted original map $UA$.

Let $C$ be a preadditive category with kernels and let the indicated operators be actual
endomorphisms of its objects. Any biproduct used below is the native biproduct of the
specified actual kernel objects.

Source: derived here.
-/
@[reassoc (attr := simp)] theorem rightProjection_ι (U : End X)
    (hAB : Commute A B) (hBU : Commute B U) :
    rightProjection A B U hAB hBU ≫ kernel.ι B.asHom =
      kernel.ι (A * B).asHom ≫ (U * A).asHom := by
  simp [rightProjection]

end CategoryTheory.Limits.WeightedKernel
