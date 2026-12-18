/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialOriginalRoosDoubleComplex
public import Mathlib.Algebra.Homology.Homotopy

/-!
# Original product readouts of arbitrary native Roos cochain maps

An arbitrary actual cochain map between the original native Roos doubles
has two canonical original product components. Its actual cochain square
earns their difference square. The readouts retain identity, composition
and equality of cochain maps; their cokernel map is constructed natively.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite

universe u v

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [HasCountableProducts C]

/-- **Original degree-zero product readout of an actual native cochain map.**
Here $C$ is preadditive with a zero object and countable products, $A,B$ are inverse
sequences and $\phi:\mathcal R(A)\to\mathcal R(B)$ is an actual native cochain map.
Put $R_\phi=(e_0^A)^{-1};\phi^0;e_0^B:P(A)\to P(B)$.

Source: derived here.
-/
def originalRoosReadZero {A B : ℕᵒᵖ ⥤ C}
    (φ : originalRoosComplex A ⟶ originalRoosComplex B) :
    sequentialProduct A ⟶ sequentialProduct B :=
  (originalRoosTermZero A).inv ≫ φ.f 0 ≫ (originalRoosTermZero B).hom

/-- **Original degree-one product readout of an actual native cochain map.**
$C$ is preadditive with a zero object and countable products.
The named inverse sequences are functors $\mathbb N^{\mathrm{op}}\to C$.
Here $C,A,B,\phi$ have the preceding local data. Put
$Q_\phi=(e_1^A)^{-1};\phi^1;e_1^B:P(A)\to P(B)$, with the original defect products.

Source: derived here.
-/
def originalRoosReadOne {A B : ℕᵒᵖ ⥤ C}
    (φ : originalRoosComplex A ⟶ originalRoosComplex B) :
    sequentialProduct A ⟶ sequentialProduct B :=
  (originalRoosTermOne A).inv ≫ φ.f 1 ≫ (originalRoosTermOne B).hom

/-- **The actual native cochain square earns the original product difference square.**
$C$ is preadditive with a zero object and countable products.
The named inverse sequences are functors $\mathbb N^{\mathrm{op}}\to C$.
Here $C,A,B,\phi$ have the preceding data. Then $D_A;Q_\phi=R_\phi;D_B$.
The square is derived from the native field $\phi^0d_B=d_A\phi^1$, not assumed.

Source: derived here.
-/
theorem originalRoosRead_difference {A B : ℕᵒᵖ ⥤ C}
    (φ : originalRoosComplex A ⟶ originalRoosComplex B) :
    sequentialDifference A ≫ originalRoosReadOne φ =
      originalRoosReadZero φ ≫ sequentialDifference B := by
  apply (cancel_epi (originalRoosTermZero A).hom).1
  apply (cancel_mono (originalRoosTermOne B).inv).1
  simpa only [originalRoosReadZero, originalRoosReadOne, originalRoosComplex_d,
    Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
    using (φ.comm 0 1).symm

/-- **Identity native cochain maps retain the original degree-zero product.**
$C$ is preadditive with a zero object and countable products.
The named inverse sequences are functors $\mathbb N^{\mathrm{op}}\to C$.
Here $C$ has the preceding hypotheses and $A$ is an inverse sequence.
Then $R_{1_{\mathcal R(A)}}=1_{P(A)}$.

Source: derived here.
-/
@[simp]
theorem originalRoosReadZero_id (A : ℕᵒᵖ ⥤ C) :
    originalRoosReadZero (𝟙 (originalRoosComplex A)) = 𝟙 (sequentialProduct A) := by
  simp only [originalRoosReadZero, HomologicalComplex.id_f, Category.id_comp,
    Iso.inv_hom_id]

/-- **Identity native cochain maps retain the original degree-one product.**
$C$ is preadditive with a zero object and countable products.
The named inverse sequences are functors $\mathbb N^{\mathrm{op}}\to C$.
Here $C$ has the preceding hypotheses and $A$ is an inverse sequence.
Then $Q_{1_{\mathcal R(A)}}=1_{P(A)}$.

Source: derived here.
-/
@[simp]
theorem originalRoosReadOne_id (A : ℕᵒᵖ ⥤ C) :
    originalRoosReadOne (𝟙 (originalRoosComplex A)) = 𝟙 (sequentialProduct A) := by
  simp only [originalRoosReadOne, HomologicalComplex.id_f, Category.id_comp,
    Iso.inv_hom_id]

/-- **The actual original degree-zero cochain readouts compose.**
$C$ is preadditive with a zero object and countable products.
The named inverse sequences are functors $\mathbb N^{\mathrm{op}}\to C$.
Here $C$ has the preceding hypotheses, $A,B,E$ are inverse sequences and
$\phi:\mathcal R(A)\to\mathcal R(B)$, $\psi:\mathcal R(B)\to\mathcal R(E)$ are actual maps.
Then $R_{\phi;\psi}=R_\phi;R_\psi$.

Source: derived here.
-/
theorem originalRoosReadZero_comp {A B E : ℕᵒᵖ ⥤ C}
    (φ : originalRoosComplex A ⟶ originalRoosComplex B)
    (ψ : originalRoosComplex B ⟶ originalRoosComplex E) :
    originalRoosReadZero (φ ≫ ψ) = originalRoosReadZero φ ≫ originalRoosReadZero ψ := by
  simp only [originalRoosReadZero, HomologicalComplex.comp_f, Category.assoc,
    Iso.hom_inv_id_assoc]

/-- **The actual original degree-one cochain readouts compose.**
$C$ is preadditive with a zero object and countable products.
The named inverse sequences are functors $\mathbb N^{\mathrm{op}}\to C$.
Here $C,A,B,E,\phi,\psi$ have the preceding local data.
Then $Q_{\phi;\psi}=Q_\phi;Q_\psi$.

Source: derived here.
-/
theorem originalRoosReadOne_comp {A B E : ℕᵒᵖ ⥤ C}
    (φ : originalRoosComplex A ⟶ originalRoosComplex B)
    (ψ : originalRoosComplex B ⟶ originalRoosComplex E) :
    originalRoosReadOne (φ ≫ ψ) = originalRoosReadOne φ ≫ originalRoosReadOne ψ := by
  simp only [originalRoosReadOne, HomologicalComplex.comp_f, Category.assoc,
    Iso.hom_inv_id_assoc]

/-- **The two actual original product readouts determine the native cochain map.**
$C$ is preadditive with a zero object and countable products.
The named inverse sequences are functors $\mathbb N^{\mathrm{op}}\to C$.
Here $C,A,B$ have the preceding data and $\phi,\psi:\mathcal R(A)\to\mathcal R(B)$ are
actual maps. If $R_\phi=R_\psi$ and $Q_\phi=Q_\psi$, then $\phi=\psi$.
The native double-complex extensionality supplies the other zero degrees.

Source: derived here.
-/
theorem originalRoosRead_faithful {A B : ℕᵒᵖ ⥤ C}
    (φ ψ : originalRoosComplex A ⟶ originalRoosComplex B)
    (hR : originalRoosReadZero φ = originalRoosReadZero ψ)
    (hQ : originalRoosReadOne φ = originalRoosReadOne ψ) : φ = ψ := by
  apply HomologicalComplex.from_double_hom_ext
  · apply (cancel_epi (originalRoosTermZero A).inv).1
    apply (cancel_mono (originalRoosTermZero B).hom).1
    simpa only [originalRoosReadZero, Category.assoc] using hR
  · apply (cancel_epi (originalRoosTermOne A).inv).1
    apply (cancel_mono (originalRoosTermOne B).hom).1
    simpa only [originalRoosReadOne, Category.assoc] using hQ

/-- **Actual original tower coefficients have their native degree-zero readout.**
$C$ is preadditive with a zero object and countable products.
The named inverse sequences are functors $\mathbb N^{\mathrm{op}}\to C$.
Here $C,A,B$ have the preceding data and $f:A\to B$ is an actual natural transformation.
Then $R_{\mathcal R(f)}=P(f)$.

Source: derived here.
-/
@[simp]
theorem originalRoosReadZero_coefficient {A B : ℕᵒᵖ ⥤ C} (f : A ⟶ B) :
    originalRoosReadZero (originalRoosComplexMap f) = sequentialProductMap f := by
  simp only [originalRoosReadZero, originalRoosComplexMap_zero, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]

/-- **Actual original tower coefficients have their native degree-one readout.**
$C$ is preadditive with a zero object and countable products.
The named inverse sequences are functors $\mathbb N^{\mathrm{op}}\to C$.
Here $C,A,B,f$ have the preceding local data. Then $Q_{\mathcal R(f)}=P(f)$.

Source: derived here.
-/
@[simp]
theorem originalRoosReadOne_coefficient {A B : ℕᵒᵖ ⥤ C} (f : A ⟶ B) :
    originalRoosReadOne (originalRoosComplexMap f) = sequentialProductMap f := by
  simp only [originalRoosReadOne, originalRoosComplexMap_one, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]

section Cokernels

variable [HasCokernels C]

/-- **The actual original cokernel map of an arbitrary native Roos cochain map.**
Here $C$ also has cokernels and $\phi:\mathcal R(A)\to\mathcal R(B)$ is actual.
Its earned original product square defines
$L^1(\phi)=\operatorname{cokernel.map}(D_A,D_B,R_\phi,Q_\phi)$.

Source: derived here.
-/
def originalRoosReadCokernel {A B : ℕᵒᵖ ⥤ C}
    (φ : originalRoosComplex A ⟶ originalRoosComplex B) :
    sequentialLimOne A ⟶ sequentialLimOne B :=
  cokernel.map (sequentialDifference A) (sequentialDifference B)
    (originalRoosReadZero φ) (originalRoosReadOne φ) (originalRoosRead_difference φ)

/-- **The actual arbitrary native cochain cokernel readout has the original projection equation.**
$C$ is preadditive with a zero object and countable products.
The named inverse sequences are functors $\mathbb N^{\mathrm{op}}\to C$.
Here $C,A,B,\phi$ have the preceding data with cokernels. Then
$\pi_A;L^1(\phi)=Q_\phi;\pi_B$ on the original actual product and quotient objects.

Source: derived here.
-/
@[reassoc]
theorem originalRoosReadCokernel_projection {A B : ℕᵒᵖ ⥤ C}
    (φ : originalRoosComplex A ⟶ originalRoosComplex B) :
    sequentialLimOneπ A ≫ originalRoosReadCokernel φ =
      originalRoosReadOne φ ≫ sequentialLimOneπ B := by
  dsimp only [originalRoosReadCokernel, sequentialLimOneπ, cokernel.map]
  exact cokernel.π_desc _ _ _

/-- **Actual original tower coefficients retain the native original cokernel map.**
$C$ is preadditive with a zero object and countable products.
The named inverse sequences are functors $\mathbb N^{\mathrm{op}}\to C$.
Here $C,A,B$ have the preceding data with cokernels and $f:A\to B$ is an actual map.
Then $L^1(\mathcal R(f))=L^1(f)$ on the original native cokernel objects.

Source: derived here.
-/
@[simp]
theorem originalRoosReadCokernel_coefficient {A B : ℕᵒᵖ ⥤ C} (f : A ⟶ B) :
    originalRoosReadCokernel (originalRoosComplexMap f) = sequentialLimOneMap f := by
  apply (cancel_epi (sequentialLimOneπ A)).1
  rw [originalRoosReadCokernel_projection, originalRoosReadOne_coefficient,
    sequentialLimOneπ_comp_map]

/-- **Actual arbitrary native Roos cochain cokernel readouts compose.**
$C$ is preadditive with a zero object and countable products.
The named inverse sequences are functors $\mathbb N^{\mathrm{op}}\to C$.
Here $C,A,B,E,\phi,\psi$ have the preceding data with cokernels.
Then $L^1(\phi;\psi)=L^1(\phi);L^1(\psi)$ on the original quotient objects.

Source: derived here.
-/
theorem originalRoosReadCokernel_comp {A B E : ℕᵒᵖ ⥤ C}
    (φ : originalRoosComplex A ⟶ originalRoosComplex B)
    (ψ : originalRoosComplex B ⟶ originalRoosComplex E) :
    originalRoosReadCokernel (φ ≫ ψ) =
      originalRoosReadCokernel φ ≫ originalRoosReadCokernel ψ := by
  apply (cancel_epi (sequentialLimOneπ A)).1
  simp only [originalRoosReadCokernel_projection, originalRoosReadOne_comp,
    Category.assoc, originalRoosReadCokernel_projection_assoc]

end Cokernels

end CategoryTheory.Limits
