/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import MathlibExt.CategoryTheory.Preadditive.WeightedKernelFamilyMaps

/-!
# Actual finite weighted kernel biproduct and projector laws

Let $P=A_iT_i=T_iA_i$ be a common product of actual endomorphisms in a
preadditive category with kernels. Suppose $A_iW_i=W_iA_i$, every other
cofactor $T_j$ is right-divisible by $A_i$, and $\sum_iW_iT_i=1$.
The original weighted kernel maps form a native bicone on $\ker P$.
Its actual total identity gives the finite kernel biproduct isomorphism,
whose inverse adds the original kernel inclusions. The same maps give
orthogonal idempotent primary projectors without an expected splitting premise.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits.WeightedKernel

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasKernels C]
variable {X : C} {n : ℕ}
variable (P : End X) (A T W : Fin n → End X)
variable (hAT : ∀ i, A i * T i = P) (hTA : ∀ i, T i * A i = P)
variable (hAW : ∀ i, Commute (A i) (W i))
variable (hdiv : ∀ i j, i ≠ j → ∃ D : End X, T j = D * A i)
variable (htotal : ∑ i, W i * T i = 1)

/-- **The actual weighted maps form a finite primary bicone on the original kernel.**
In a preadditive category with kernels, the structural common-product,
cross-divisibility, commutation and weighted total equations give the native
primary bicone, with point $\ker P$ and original inclusions and projections.

Let $C$ be a preadditive category with kernels and let the indicated operators be actual
endomorphisms of its objects. Any biproduct used below is the native biproduct of the
specified actual kernel objects.

Source: derived here.
-/
def familyBicone : Bicone (fun i => kernel (A i).asHom) where
  pt := kernel P.asHom
  π i := factorProjection P A T W hAT hAW i
  ι i := factorInclusion P A T hTA i
  ι_π i j := by
    by_cases hij : i = j
    · subst j
      simpa using factorInclusion_projection_self P A T W hAT hTA hAW hdiv htotal i
    · simpa only [dif_neg hij] using
        factorInclusion_projection_ne P A T W hAT hTA hAW hdiv i j hij

/-- **The actual finite weighted primary projectors sum to the original identity.**
In a preadditive category with kernels, the structural equation
$\sum_iW_iT_i=1$ makes the sum of actual projection-inclusion composites
the identity on the original common-product kernel.

Let $C$ be a preadditive category with kernels and let the indicated operators be actual
endomorphisms of its objects. Any biproduct used below is the native biproduct of the
specified actual kernel objects.

Source: derived here.
-/
theorem family_total :
    (∑ i, factorProjection P A T W hAT hAW i ≫ factorInclusion P A T hTA i) =
      𝟙 (kernel P.asHom) := by
  apply (cancel_mono (kernel.ι P.asHom)).mp
  simp only [Preadditive.sum_comp, Category.assoc, factorInclusion_ι,
    factorProjection_ι, Category.id_comp]
  have he : (∑ i, (W i * T i).asHom) = 𝟙 X := by
    simpa only [End.sum_asHom] using congrArg End.asHom htotal
  rw [← Preadditive.comp_sum, he, Category.comp_id]

variable [HasBiproduct (fun i => kernel (A i).asHom)]

/-- **Actual finite weighted primary kernel isomorphism.** In a preadditive
category with kernels and the indicated finite biproduct, the structural
factorizations, commutations, cross-divisibility and weighted total give
$\ker P\cong\bigoplus_i\ker A_i$ through the original native bicone maps.

Let $C$ be a preadditive category with kernels and let the indicated operators be actual
endomorphisms of its objects. Any biproduct used below is the native biproduct of the
specified actual kernel objects.

Source: derived here.
-/
def familyIso : kernel P.asHom ≅ ⨁ fun i => kernel (A i).asHom :=
  biproduct.uniqueUpToIso (fun i => kernel (A i).asHom)
    (isBilimitOfTotal (familyBicone P A T W hAT hTA hAW hdiv htotal)
      (family_total P A T W hAT hTA hAW htotal))

/-- **Every actual finite primary projection is the original weighted map.**
For the structural weighted factorization data, the finite kernel isomorphism
followed by native projection is the original kernel lift of $W_iT_i$.

Let $C$ be a preadditive category with kernels and let the indicated operators be actual
endomorphisms of its objects. Any biproduct used below is the native biproduct of the
specified actual kernel objects.

Source: derived here.
-/
@[reassoc (attr := simp)] theorem familyIso_hom_π (i : Fin n) :
    (familyIso P A T W hAT hTA hAW hdiv htotal).hom ≫ biproduct.π _ i =
      factorProjection P A T W hAT hAW i := by
  simp [familyIso, familyBicone]

/-- **Every actual inverse primary summand is the original kernel inclusion.**
For the structural weighted factorization data, native summand inclusion
followed by the inverse finite kernel isomorphism is the original inclusion.

Let $C$ be a preadditive category with kernels and let the indicated operators be actual
endomorphisms of its objects. Any biproduct used below is the native biproduct of the
specified actual kernel objects.

Source: derived here.
-/
@[reassoc (attr := simp)] theorem ι_familyIso_inv (i : Fin n) :
    biproduct.ι _ i ≫ (familyIso P A T W hAT hTA hAW hdiv htotal).inv =
      factorInclusion P A T hTA i := by
  simp [familyIso, familyBicone]

/-- **The actual inverse finite kernel comparison is original addition.**
For the structural weighted factorization data, the inverse finite kernel
isomorphism is the native biproduct descent of all original kernel inclusions.

Let $C$ be a preadditive category with kernels and let the indicated operators be actual
endomorphisms of its objects. Any biproduct used below is the native biproduct of the
specified actual kernel objects.

Source: derived here.
-/
theorem familyIso_inv_eq_desc :
    (familyIso P A T W hAT hTA hAW hdiv htotal).inv =
      biproduct.desc (factorInclusion P A T hTA) := by
  apply biproduct.hom_ext'
  intro i
  simp only [ι_familyIso_inv, biproduct.ι_desc]

/-- **The actual finite primary projector retains its original summand.**
For the structural weighted factorization data, projection to the $i$th
original kernel followed by its inclusion gives an actual endomorphism
of the original common-product kernel.

Let $C$ be a preadditive category with kernels and let the indicated operators be actual
endomorphisms of its objects. Any biproduct used below is the native biproduct of the
specified actual kernel objects.

Source: derived here.
-/
def familyProjector (i : Fin n) : End (kernel P.asHom) :=
  End.of (factorProjection P A T W hAT hAW i ≫ factorInclusion P A T hTA i)

/-- **Every actual finite weighted primary projector is idempotent.**
In a preadditive category with kernels, the structural factorization and
weighted total data give idempotency on the original common-product kernel.

Let $C$ be a preadditive category with kernels and let the indicated operators be actual
endomorphisms of its objects. Any biproduct used below is the native biproduct of the
specified actual kernel objects.

Source: derived here.
-/
theorem familyProjector_idempotent (i : Fin n) :
    familyProjector P A T W hAT hTA hAW i * familyProjector P A T W hAT hTA hAW i =
      familyProjector P A T W hAT hTA hAW i := by
  apply End.ext
  simp only [familyProjector, End.mul_asHom, Category.assoc,
    factorInclusion_projection_self_assoc P A T W hAT hTA hAW hdiv htotal,
    Category.id_comp]

/-- **Different actual finite primary projectors are orthogonal in the stated order.**
For structural weighted factorization data and $i\ne j$, their original
projection-inclusion endomorphisms have zero product on the common-product kernel.

Let $C$ be a preadditive category with kernels and let the indicated operators be actual
endomorphisms of its objects. Any biproduct used below is the native biproduct of the
specified actual kernel objects.

Source: derived here.
-/
theorem familyProjector_mul_ne (i j : Fin n) (hij : i ≠ j) :
    familyProjector P A T W hAT hTA hAW i * familyProjector P A T W hAT hTA hAW j = 0 := by
  apply End.ext
  simp only [familyProjector, End.mul_asHom, Category.assoc,
    factorInclusion_projection_ne_assoc P A T W hAT hTA hAW hdiv j i hij.symm,
    zero_comp, comp_zero]

/-- **The actual finite weighted primary projectors sum to one.**
For structural weighted factorization data, the original projector total
is the identity endomorphism of the actual common-product kernel.

Let $C$ be a preadditive category with kernels and let the indicated operators be actual
endomorphisms of its objects. Any biproduct used below is the native biproduct of the
specified actual kernel objects.

Source: derived here.
-/
theorem familyProjectors_total : (∑ i, familyProjector P A T W hAT hTA hAW i) = 1 := by
  apply End.ext
  simpa only [End.sum_asHom, familyProjector] using family_total P A T W hAT hTA hAW htotal

end CategoryTheory.Limits.WeightedKernel
