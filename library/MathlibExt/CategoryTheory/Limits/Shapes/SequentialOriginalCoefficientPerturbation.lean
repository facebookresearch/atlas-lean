/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialFiniteMatrixHomotopy
public import Mathlib.Algebra.Homology.ShortComplex.Preadditive

/-!
# Finite homotopy perturbations of an actual original tower coefficient

An arbitrary actual product homotopy changes the two product components of a
given tower map. The native null-homotopic constructor supplies both original
three-term diagrams. Their endpoints are the original limit and difference
cokernel maps; no componentwise invertibility is needed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite

universe u v uI

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCountableProducts C]

/-- **Degree-zero perturbation of the original tower coefficient.**
Here $C$ is preadditive with countable products, $A,B:\mathbb N^{\mathrm{op}}\to C$,
$f:A\to B$ and $H:P(A)\to P(B)$ is an actual product morphism. Put
$R(f,H)=P(f)+D_A;H:P(A)\to P(B)$.

Source: derived here.
-/
def originalCoefficientProduct {A B : ℕᵒᵖ ⥤ C} (f : A ⟶ B)
    (H : sequentialProduct A ⟶ sequentialProduct B) :
    sequentialProduct A ⟶ sequentialProduct B :=
  sequentialProductMap f + sequentialDifference A ≫ H

/-- **Degree-one perturbation of the original tower coefficient.**
The actual map data are $f:A\to B$, $H:P(A)\to P(B)$.
$C$ is preadditive with countable products. Every named
sequence in this statement is a functor $\mathbb N^{\mathrm{op}}\to C$.
Here $C,A,B,f,H$ have the data specified above. Put
$Q(f,H)=P(f)+H;D_B:P(A)\to P(B)$, using the original target difference.

Source: derived here.
-/
def originalCoefficientDefect {A B : ℕᵒᵖ ⥤ C} (f : A ⟶ B)
    (H : sequentialProduct A ⟶ sequentialProduct B) :
    sequentialProduct A ⟶ sequentialProduct B :=
  sequentialProductMap f + H ≫ sequentialDifference B

/-- **The perturbed original components form the actual difference square.**
The actual map data are $f:A\to B$, $H:P(A)\to P(B)$.
$C$ is preadditive with countable products. Every named
sequence in this statement is a functor $\mathbb N^{\mathrm{op}}\to C$.
Here $C,A,B,f,H$ are as above. The native coefficient naturality yields
$D_A;Q(f,H)=R(f,H);D_B$ in $\operatorname{Hom}_C(P(A),P(B))$.

Source: derived here.
-/
theorem originalCoefficient_difference {A B : ℕᵒᵖ ⥤ C} (f : A ⟶ B)
    (H : sequentialProduct A ⟶ sequentialProduct B) :
    sequentialDifference A ≫ originalCoefficientDefect f H =
      originalCoefficientProduct f H ≫ sequentialDifference B := by
  simp only [originalCoefficientDefect, originalCoefficientProduct,
    Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
  rw [sequentialDifference_naturality]

/-- **Zero homotopy retains the original product coefficient.**
Here $C$ is preadditive with countable products and $f:A\to B$ is an inverse-sequence map.
Then $R(f,0)=P(f)$.

Source: derived here.
-/
@[simp]
theorem originalCoefficientProduct_zero {A B : ℕᵒᵖ ⥤ C} (f : A ⟶ B) :
    originalCoefficientProduct f 0 = sequentialProductMap f := by
  simp only [originalCoefficientProduct, comp_zero, add_zero]

/-- **Zero homotopy retains the original defect coefficient.**
Here $C$ is preadditive with countable products and $f:A\to B$ is an inverse-sequence map.
Then $Q(f,0)=P(f)$.

Source: derived here.
-/
@[simp]
theorem originalCoefficientDefect_zero {A B : ℕᵒᵖ ⥤ C} (f : A ⟶ B) :
    originalCoefficientDefect f 0 = sequentialProductMap f := by
  simp only [originalCoefficientDefect, zero_comp, add_zero]

/-- **The original limit inclusion kills every product homotopy derivative.**
The actual map data are $H:P(A)\to P(B)$.
$C$ is preadditive with countable products. Every named
sequence in this statement is a functor $\mathbb N^{\mathrm{op}}\to C$.
Here $C,A,B,H$ are as above and the actual limit of $A$ exists. If
$\iota_A:\lim A\to P(A)$ is the native limit inclusion, then
$\iota_A;D_A;H=0$.

Source: derived here.
-/
theorem originalLimit_homotopy_zero {A B : ℕᵒᵖ ⥤ C} [HasLimit A]
    (H : sequentialProduct A ⟶ sequentialProduct B) :
    sequentialLimitToProduct A ≫ sequentialDifference A ≫ H = 0 := by
  rw [sequentialLimitToProduct_comp_difference_assoc, zero_comp]

/-- **The perturbed product component keeps the actual native limit map.**
The actual map data are $f:A\to B$, $H:P(A)\to P(B)$.
$C$ is preadditive with countable products. Every named
sequence in this statement is a functor $\mathbb N^{\mathrm{op}}\to C$.
Here $C,A,B,f,H$ are as above and both actual limits exist. Then
$\iota_A;R(f,H)=\operatorname{limMap}(f);\iota_B$.

Source: derived here.
-/
theorem originalCoefficient_limit_square {A B : ℕᵒᵖ ⥤ C}
    [HasLimit A] [HasLimit B] (f : A ⟶ B)
    (H : sequentialProduct A ⟶ sequentialProduct B) :
    sequentialLimitToProduct A ≫ originalCoefficientProduct f H =
      limMap f ≫ sequentialLimitToProduct B := by
  simp only [originalCoefficientProduct, Preadditive.comp_add,
    originalLimit_homotopy_zero, add_zero, sequentialLimitToProduct_naturality]

/-- **The actual perturbed original limit short-complex map.**
The actual map data are $f:A\to B$, $H:P(A)\to P(B)$.
$C$ is preadditive with countable products. Every named
sequence in this statement is a functor $\mathbb N^{\mathrm{op}}\to C$.
Here $C,A,B,f,H$ are as above and both limits exist. The native diagrams
$S(A)=(\lim A\xrightarrow{\iota_A}P(A)\xrightarrow{D_A}P(A))$ and $S(B)$
have an actual morphism with components $\operatorname{limMap}(f),R(f,H),Q(f,H)$.
It is the original coefficient diagram plus the native null-homotopic map with $h_2=H$.

Source: derived here.
-/
def originalCoefficientLimitMap {A B : ℕᵒᵖ ⥤ C} [HasLimit A] [HasLimit B]
    (f : A ⟶ B) (H : sequentialProduct A ⟶ sequentialProduct B) :
    sequentialLimitShortComplex A ⟶ sequentialLimitShortComplex B :=
  ShortComplex.homMk (limMap f) (sequentialProductMap f) (sequentialProductMap f)
      (sequentialLimitToProduct_naturality f).symm (sequentialDifference_naturality f) +
    ShortComplex.nullHomotopic (sequentialLimitShortComplex A)
      (sequentialLimitShortComplex B) 0 (by simp) 0 H 0 (by simp)

/-- **The limit endpoint of the actual perturbed diagram is unchanged.**
The actual map data are $f:A\to B$, $H:P(A)\to P(B)$.
$C$ is preadditive with countable products. Every named
sequence in this statement is a functor $\mathbb N^{\mathrm{op}}\to C$.
Here $C,A,B,f,H$ are as above and both limits exist.
The first component is $\operatorname{limMap}(f)$ on the original limit objects.

Source: derived here.
-/
@[simp]
theorem originalCoefficientLimitMap_τ₁ {A B : ℕᵒᵖ ⥤ C}
    [HasLimit A] [HasLimit B] (f : A ⟶ B)
    (H : sequentialProduct A ⟶ sequentialProduct B) :
    (originalCoefficientLimitMap f H).τ₁ = limMap f := by
  simp [originalCoefficientLimitMap, ShortComplex.nullHomotopic]

/-- **The middle component is the original perturbed product map.**
The actual map data are $f:A\to B$, $H:P(A)\to P(B)$.
$C$ is preadditive with countable products. Every named
sequence in this statement is a functor $\mathbb N^{\mathrm{op}}\to C$.
Here $C,A,B,f,H$ are as above and both limits exist.
The second component of the native diagram is $R(f,H)$.

Source: derived here.
-/
@[simp]
theorem originalCoefficientLimitMap_τ₂ {A B : ℕᵒᵖ ⥤ C}
    [HasLimit A] [HasLimit B] (f : A ⟶ B)
    (H : sequentialProduct A ⟶ sequentialProduct B) :
    (originalCoefficientLimitMap f H).τ₂ = originalCoefficientProduct f H := by
  simp [originalCoefficientLimitMap, originalCoefficientProduct, ShortComplex.nullHomotopic]

/-- **The right component is the original perturbed defect map.**
The actual map data are $f:A\to B$, $H:P(A)\to P(B)$.
$C$ is preadditive with countable products. Every named
sequence in this statement is a functor $\mathbb N^{\mathrm{op}}\to C$.
Here $C,A,B,f,H$ are as above and both limits exist.
The third component of the native diagram is $Q(f,H)$.

Source: derived here.
-/
@[simp]
theorem originalCoefficientLimitMap_τ₃ {A B : ℕᵒᵖ ⥤ C}
    [HasLimit A] [HasLimit B] (f : A ⟶ B)
    (H : sequentialProduct A ⟶ sequentialProduct B) :
    (originalCoefficientLimitMap f H).τ₃ = originalCoefficientDefect f H := by
  simp [originalCoefficientLimitMap, originalCoefficientDefect, ShortComplex.nullHomotopic]

/-- **Native homotopy removes the original product perturbation.**
The actual map data are $f:A\to B$, $H:P(A)\to P(B)$.
$C$ is preadditive with countable products. Every named
sequence in this statement is a functor $\mathbb N^{\mathrm{op}}\to C$.
Here $C,A,B,f,H$ are as above and both limits exist. The actual perturbed map
$S(f,H):S(A)\to S(B)$ is homotopic to $S(f,0)$. This uses the native
null-homotopy constructor and addition, with only its $h_2$ field equal to $H$.

Source: derived here.
-/
def originalCoefficientLimitHomotopy {A B : ℕᵒᵖ ⥤ C}
    [HasLimit A] [HasLimit B] (f : A ⟶ B)
    (H : sequentialProduct A ⟶ sequentialProduct B) :
    ShortComplex.Homotopy (originalCoefficientLimitMap f H)
      (originalCoefficientLimitMap f 0) := by
  let φ : sequentialLimitShortComplex A ⟶ sequentialLimitShortComplex B :=
    ShortComplex.homMk (limMap f) (sequentialProductMap f) (sequentialProductMap f)
      (sequentialLimitToProduct_naturality f).symm (sequentialDifference_naturality f)
  have hz : ShortComplex.nullHomotopic (sequentialLimitShortComplex A)
      (sequentialLimitShortComplex B) 0 (by simp) 0 0 0 (by simp) = 0 := by
    apply ShortComplex.hom_ext <;> simp [ShortComplex.nullHomotopic]
  simpa only [originalCoefficientLimitMap, hz] using
    (ShortComplex.Homotopy.refl φ).add
      (ShortComplex.Homotopy.ofNullHomotopic (sequentialLimitShortComplex A)
        (sequentialLimitShortComplex B) 0 (by simp) 0 H 0 (by simp))

section Cokernels

variable [HasCokernels C]

/-- **The native quotient kills the target derivative of every actual homotopy.**
$C$ is preadditive with countable products and cokernels. Every named
sequence in this statement is a functor $\mathbb N^{\mathrm{op}}\to C$.
Here $C$ also has cokernels, $A,B$ are inverse sequences and $H:P(A)\to P(B)$.
For $\pi_B:P(B)\to L^1(B)=\operatorname{coker}(D_B)$, $H;D_B;\pi_B=0$.

Source: derived here.
-/
theorem originalCokernel_homotopy_zero {A B : ℕᵒᵖ ⥤ C}
    (H : sequentialProduct A ⟶ sequentialProduct B) :
    H ≫ sequentialDifference B ≫ sequentialLimOneπ B = 0 := by
  rw [sequentialDifference_comp_limOneπ, comp_zero]

/-- **The perturbed defect component keeps the actual native cokernel map.**
Here $C$ is preadditive with countable products and cokernels, $f:A\to B$ and
$H:P(A)\to P(B)$. Then
$Q(f,H);\pi_B=\pi_A;L^1(f)$ on the original difference cokernels.

Source: derived here.
-/
theorem originalCoefficient_cokernel_square {A B : ℕᵒᵖ ⥤ C} (f : A ⟶ B)
    (H : sequentialProduct A ⟶ sequentialProduct B) :
    originalCoefficientDefect f H ≫ sequentialLimOneπ B =
      sequentialLimOneπ A ≫ sequentialLimOneMap f := by
  simp only [originalCoefficientDefect, Preadditive.add_comp, Category.assoc,
    originalCokernel_homotopy_zero, add_zero, sequentialLimOneπ_comp_map]

/-- **The native cokernel map of the perturbed product square.**
The actual map data are $f:A\to B$, $H:P(A)\to P(B)$.
$C$ is preadditive with countable products and cokernels. Every named
sequence in this statement is a functor $\mathbb N^{\mathrm{op}}\to C$.
Here $C,A,B,f,H$ are as above. Applying the native cokernel map to the actual
square $(R(f,H),Q(f,H))$ gives an actual map $L^1(A)\to L^1(B)$.
No desired equality of endpoint maps is an input.

Source: derived here.
-/
def originalCoefficientCokernelMap {A B : ℕᵒᵖ ⥤ C} (f : A ⟶ B)
    (H : sequentialProduct A ⟶ sequentialProduct B) :
    sequentialLimOne A ⟶ sequentialLimOne B :=
  cokernel.map (sequentialDifference A) (sequentialDifference B)
    (originalCoefficientProduct f H) (originalCoefficientDefect f H)
    (originalCoefficient_difference f H)

/-- **Projection characteristic of the actual perturbed cokernel map.**
The actual map data are $f:A\to B$, $H:P(A)\to P(B)$.
$C$ is preadditive with countable products and cokernels. Every named
sequence in this statement is a functor $\mathbb N^{\mathrm{op}}\to C$.
Here $C,A,B,f,H$ are as above. The native projection equation is
$\pi_A;L^1(f,H)=Q(f,H);\pi_B$.

Source: derived here.
-/
@[reassoc]
theorem originalCoefficientCokernelMap_projection {A B : ℕᵒᵖ ⥤ C} (f : A ⟶ B)
    (H : sequentialProduct A ⟶ sequentialProduct B) :
    sequentialLimOneπ A ≫ originalCoefficientCokernelMap f H =
      originalCoefficientDefect f H ≫ sequentialLimOneπ B := by
  dsimp only [originalCoefficientCokernelMap, sequentialLimOneπ, cokernel.map]
  exact cokernel.π_desc _ _ _

/-- **The actual perturbation induces the original cokernel coefficient.**
The actual map data are $f:A\to B$, $H:P(A)\to P(B)$.
$C$ is preadditive with countable products and cokernels. Every named
sequence in this statement is a functor $\mathbb N^{\mathrm{op}}\to C$.
Here $C,A,B,f,H$ are as above. Cancelling the actual epimorphism $\pi_A$ proves
$L^1(f,H)=L^1(f)$, independently of the product-map components being mono or epi.

Source: derived here.
-/
theorem originalCoefficientCokernelMap_eq {A B : ℕᵒᵖ ⥤ C} (f : A ⟶ B)
    (H : sequentialProduct A ⟶ sequentialProduct B) :
    originalCoefficientCokernelMap f H = sequentialLimOneMap f := by
  apply (cancel_epi (sequentialLimOneπ A)).1
  rw [originalCoefficientCokernelMap_projection, originalCoefficient_cokernel_square]

/-- **The perturbed cokernel map is independent of the actual product homotopy.**
The actual map data are $f:A\to B$.
$C$ is preadditive with countable products and cokernels. Every named
sequence in this statement is a functor $\mathbb N^{\mathrm{op}}\to C$.
Here $C,A,B,f$ are as above and $H,K:P(A)\to P(B)$ are arbitrary actual maps.
Then $L^1(f,H)=L^1(f,K)$ on the same original cokernel objects.

Source: derived here.
-/
theorem originalCoefficientCokernelMap_independent {A B : ℕᵒᵖ ⥤ C} (f : A ⟶ B)
    (H K : sequentialProduct A ⟶ sequentialProduct B) :
    originalCoefficientCokernelMap f H = originalCoefficientCokernelMap f K := by
  rw [originalCoefficientCokernelMap_eq, originalCoefficientCokernelMap_eq]

/-- **The actual perturbed difference-cokernel short-complex morphism.**
The actual map data are $f:A\to B$, $H:P(A)\to P(B)$.
$C$ is preadditive with countable products and cokernels. Every named
sequence in this statement is a functor $\mathbb N^{\mathrm{op}}\to C$.
Here $C,A,B,f,H$ are as above. On the original diagrams
$T(A)=(P(A)\xrightarrow{D_A}P(A)\xrightarrow{\pi_A}L^1(A))$ and $T(B)$,
the map has components $R(f,H),Q(f,H),L^1(f)$. It is the ordinary coefficient
diagram plus the native null-homotopic map with $h_1=H$.

Source: derived here.
-/
def originalCoefficientQuotientMap {A B : ℕᵒᵖ ⥤ C} (f : A ⟶ B)
    (H : sequentialProduct A ⟶ sequentialProduct B) :
    ShortComplex.mk (sequentialDifference A) (sequentialLimOneπ A)
        (sequentialDifference_comp_limOneπ A) ⟶
      ShortComplex.mk (sequentialDifference B) (sequentialLimOneπ B)
        (sequentialDifference_comp_limOneπ B) :=
  ShortComplex.homMk (sequentialProductMap f) (sequentialProductMap f)
      (sequentialLimOneMap f) (sequentialDifference_naturality f)
      (sequentialLimOneπ_comp_map f).symm +
    ShortComplex.nullHomotopic
      (ShortComplex.mk (sequentialDifference A) (sequentialLimOneπ A)
        (sequentialDifference_comp_limOneπ A))
      (ShortComplex.mk (sequentialDifference B) (sequentialLimOneπ B)
        (sequentialDifference_comp_limOneπ B)) 0 (by simp) H 0 0 (by simp)

/-- **The left quotient-diagram component is the perturbed product map.**
The actual map data are $f:A\to B$, $H:P(A)\to P(B)$.
$C$ is preadditive with countable products and cokernels. Every named
sequence in this statement is a functor $\mathbb N^{\mathrm{op}}\to C$.
Here $C,A,B,f,H$ are as above. The first component of $T(f,H)$ is $R(f,H)$.

Source: derived here.
-/
@[simp]
theorem originalCoefficientQuotientMap_τ₁ {A B : ℕᵒᵖ ⥤ C} (f : A ⟶ B)
    (H : sequentialProduct A ⟶ sequentialProduct B) :
    (originalCoefficientQuotientMap f H).τ₁ = originalCoefficientProduct f H := by
  simp [originalCoefficientQuotientMap, originalCoefficientProduct,
    ShortComplex.nullHomotopic]

/-- **The middle quotient-diagram component is the perturbed defect map.**
The actual map data are $f:A\to B$, $H:P(A)\to P(B)$.
$C$ is preadditive with countable products and cokernels. Every named
sequence in this statement is a functor $\mathbb N^{\mathrm{op}}\to C$.
Here $C,A,B,f,H$ are as above. The second component of $T(f,H)$ is $Q(f,H)$.

Source: derived here.
-/
@[simp]
theorem originalCoefficientQuotientMap_τ₂ {A B : ℕᵒᵖ ⥤ C} (f : A ⟶ B)
    (H : sequentialProduct A ⟶ sequentialProduct B) :
    (originalCoefficientQuotientMap f H).τ₂ = originalCoefficientDefect f H := by
  simp [originalCoefficientQuotientMap, originalCoefficientDefect,
    ShortComplex.nullHomotopic]

/-- **The quotient endpoint is the original coefficient map.**
The actual map data are $f:A\to B$, $H:P(A)\to P(B)$.
$C$ is preadditive with countable products and cokernels. Every named
sequence in this statement is a functor $\mathbb N^{\mathrm{op}}\to C$.
Here $C,A,B,f,H$ are as above. The third component of $T(f,H)$ is $L^1(f)$
on the actual native difference cokernels.

Source: derived here.
-/
@[simp]
theorem originalCoefficientQuotientMap_τ₃ {A B : ℕᵒᵖ ⥤ C} (f : A ⟶ B)
    (H : sequentialProduct A ⟶ sequentialProduct B) :
    (originalCoefficientQuotientMap f H).τ₃ = sequentialLimOneMap f := by
  simp [originalCoefficientQuotientMap, ShortComplex.nullHomotopic]

/-- **Native homotopy removes the actual quotient-diagram perturbation.**
The actual map data are $f:A\to B$, $H:P(A)\to P(B)$.
$C$ is preadditive with countable products and cokernels. Every named
sequence in this statement is a functor $\mathbb N^{\mathrm{op}}\to C$.
Here $C,A,B,f,H$ are as above. The actual maps $T(f,H)$ and $T(f,0)$ are
homotopic, via the native null-homotopy constructor and addition with $h_1=H$.

Source: derived here.
-/
def originalCoefficientQuotientHomotopy {A B : ℕᵒᵖ ⥤ C} (f : A ⟶ B)
    (H : sequentialProduct A ⟶ sequentialProduct B) :
    ShortComplex.Homotopy (originalCoefficientQuotientMap f H)
      (originalCoefficientQuotientMap f 0) := by
  let SA := ShortComplex.mk (sequentialDifference A) (sequentialLimOneπ A)
    (sequentialDifference_comp_limOneπ A)
  let SB := ShortComplex.mk (sequentialDifference B) (sequentialLimOneπ B)
    (sequentialDifference_comp_limOneπ B)
  let φ : SA ⟶ SB := ShortComplex.homMk (sequentialProductMap f)
    (sequentialProductMap f) (sequentialLimOneMap f)
    (sequentialDifference_naturality f) (sequentialLimOneπ_comp_map f).symm
  have hz : ShortComplex.nullHomotopic SA SB 0 (by simp) 0 0 0 (by simp) = 0 := by
    apply ShortComplex.hom_ext <;> simp [ShortComplex.nullHomotopic]
  simpa only [originalCoefficientQuotientMap, hz] using
    (ShortComplex.Homotopy.refl φ).add
      (ShortComplex.Homotopy.ofNullHomotopic SA SB 0 (by simp) H 0 0 (by simp))

end Cokernels

end CategoryTheory.Limits
