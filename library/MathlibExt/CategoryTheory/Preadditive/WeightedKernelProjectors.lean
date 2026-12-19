/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import MathlibExt.CategoryTheory.Preadditive.WeightedKernelIso

/-!
# Original weighted primary projectors on the actual product kernel

Let $C$ be a preadditive category with kernels and let $A,B,U,V$ be actual
endomorphisms of $X$ with $AB=BA$, $AV=VA$, $BU=UB$, $UA+VB=1$.
Projecting to each original kernel and then including it in $\ker(AB)$ gives
two complementary orthogonal idempotents. Their native inclusion readouts
are exactly $VB$ and $UA$ on the original product kernel.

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

/-- **The original first primary projector on the actual product kernel.**
In a preadditive category with kernels, for $AB=BA$ and $AV=VA$, compose
the actual weighted first projection with its original kernel inclusion.

Let $C$ be a preadditive category with kernels and let the indicated operators be actual
endomorphisms of its objects. Any biproduct used below is the native biproduct of the
specified actual kernel objects.

Source: derived here.
-/
def leftProjector : End (kernel (A * B).asHom) :=
  End.of (leftProjection A B V hAV ≫ leftInclusion A B hAB)

/-- **The original second primary projector on the actual product kernel.**
In a preadditive category with kernels, for $AB=BA$ and $BU=UB$, compose
the actual weighted second projection with its original kernel inclusion.

Let $C$ be a preadditive category with kernels and let the indicated operators be actual
endomorphisms of its objects. Any biproduct used below is the native biproduct of the
specified actual kernel objects.

Source: derived here.
-/
def rightProjector : End (kernel (A * B).asHom) :=
  End.of (rightProjection A B U hAB hBU ≫ rightInclusion A B)

/-- **The first original projector reads as the weighted endomorphism $VB$.**
For commuting $A,B$ and $AV=VA$, the first native product-kernel projector
followed by its original inclusion in $X$ is exactly the restricted map $VB$.

Let $C$ be a preadditive category with kernels and let the indicated operators be actual
endomorphisms of its objects. Any biproduct used below is the native biproduct of the
specified actual kernel objects.

Source: derived here.
-/
@[reassoc (attr := simp)] theorem leftProjector_ι :
    (leftProjector A B V hAB hAV).asHom ≫ kernel.ι (A * B).asHom =
      kernel.ι (A * B).asHom ≫ (V * B).asHom := by
  simp [leftProjector, Category.assoc]

/-- **The second original projector reads as the weighted endomorphism $UA$.**
For commuting $A,B$ and $BU=UB$, the second native product-kernel projector
followed by its original inclusion in $X$ is exactly the restricted map $UA$.

Let $C$ be a preadditive category with kernels and let the indicated operators be actual
endomorphisms of its objects. Any biproduct used below is the native biproduct of the
specified actual kernel objects.

Source: derived here.
-/
@[reassoc (attr := simp)] theorem rightProjector_ι :
    (rightProjector A B U hAB hBU).asHom ≫ kernel.ι (A * B).asHom =
      kernel.ι (A * B).asHom ≫ (U * A).asHom := by
  simp [rightProjector, Category.assoc]

/-- **The actual weighted first primary projector is idempotent.**
In a preadditive category with kernels, the structural weighted Bezout
relations make original first projection followed by inclusion an idempotent.

Let $C$ be a preadditive category with kernels and let the indicated operators be actual
endomorphisms of its objects. Any biproduct used below is the native biproduct of the
specified actual kernel objects.

Source: derived here.
-/
theorem leftProjector_idempotent :
    leftProjector A B V hAB hAV * leftProjector A B V hAB hAV =
      leftProjector A B V hAB hAV := by
  apply End.ext
  simp only [leftProjector, End.mul_asHom, Category.assoc,
    leftInclusion_leftProjection_assoc A B U V hAB hAV h, Category.id_comp]

/-- **The actual weighted second primary projector is idempotent.**
In a preadditive category with kernels, the structural weighted Bezout
relations make original second projection followed by inclusion an idempotent.

Let $C$ be a preadditive category with kernels and let the indicated operators be actual
endomorphisms of its objects. Any biproduct used below is the native biproduct of the
specified actual kernel objects.

Source: derived here.
-/
theorem rightProjector_idempotent :
    rightProjector A B U hAB hBU * rightProjector A B U hAB hBU =
      rightProjector A B U hAB hBU := by
  apply End.ext
  simp only [rightProjector, End.mul_asHom, Category.assoc,
    rightInclusion_rightProjection_assoc A B U V hAB hBU h, Category.id_comp]

/-- **The two original weighted primary projectors are orthogonal in the first order.**
In a preadditive category with kernels, $AB=BA$, $AV=VA$, $BU=UB$ make
second projection followed by first projection zero on the original product kernel.

Let $C$ be a preadditive category with kernels and let the indicated operators be actual
endomorphisms of its objects. Any biproduct used below is the native biproduct of the
specified actual kernel objects.

Source: derived here.
-/
theorem leftProjector_mul_rightProjector :
    leftProjector A B V hAB hAV * rightProjector A B U hAB hBU = 0 := by
  apply End.ext
  simp only [leftProjector, rightProjector, End.mul_asHom, Category.assoc,
    rightInclusion_leftProjection_assoc, zero_comp, comp_zero]

/-- **The two original weighted primary projectors are orthogonal in the reverse order.**
In a preadditive category with kernels, the same cross-commutation relations
make first projection followed by second projection zero on the original product kernel.

Let $C$ be a preadditive category with kernels and let the indicated operators be actual
endomorphisms of its objects. Any biproduct used below is the native biproduct of the
specified actual kernel objects.

Source: derived here.
-/
theorem rightProjector_mul_leftProjector :
    rightProjector A B U hAB hBU * leftProjector A B V hAB hAV = 0 := by
  apply End.ext
  simp only [leftProjector, rightProjector, End.mul_asHom, Category.assoc,
    leftInclusion_rightProjection_assoc, zero_comp, comp_zero]

/-- **The original weighted primary projectors sum to the identity.**
In a preadditive category with kernels and the indicated binary biproduct,
the structural weighted Bezout data give a complementary pair of actual
endomorphisms on the original product kernel.

Let $C$ be a preadditive category with kernels and let the indicated operators be actual
endomorphisms of its objects. Any biproduct used below is the native biproduct of the
specified actual kernel objects.

Source: derived here.
-/
theorem projectors_total [HasBinaryBiproduct (kernel A.asHom) (kernel B.asHom)] :
    leftProjector A B V hAB hAV + rightProjector A B U hAB hBU = 1 := by
  apply End.ext
  have ht := pairProjection_join A B U V hAB hAV hBU h
  rw [pairProjection, pairJoin, biprod.lift_desc] at ht
  exact ht

end CategoryTheory.Limits.WeightedKernel
