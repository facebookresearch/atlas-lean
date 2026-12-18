/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialOriginalCoefficientPerturbation
public meta import Mathlib.Tactic.Abel

/-!
# Coefficient transport and composition of original finite perturbations

Actual source and target tower coefficients transport the homotopy matrix.
Composition has a concrete additional finite term. The resulting native
limit and cokernel diagrams compose on the original endpoint objects.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite

universe u v uI

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCountableProducts C]

/-- **Actual coefficient transport of an original product homotopy.**
Here $C$ is preadditive with countable products, $A',A,B,B'$ are inverse sequences,
$a:A'\to A$, $b:B\to B'$ and $H:P(A)\to P(B)$. The transported map is
$P(a);H;P(b):P(A')\to P(B')$.

Source: derived here.
-/
def originalHomotopyCoefficients {A' A B B' : ℕᵒᵖ ⥤ C}
    (a : A' ⟶ A) (b : B ⟶ B') (H : sequentialProduct A ⟶ sequentialProduct B) :
    sequentialProduct A' ⟶ sequentialProduct B' :=
  sequentialProductMap a ≫ H ≫ sequentialProductMap b

/-- **Source and target coefficients retain the perturbed degree-zero map.**
The actual map data are $a:A'\to A$, $f:A\to B$, $b:B\to B'$, $H:P(A)\to P(B)$.
$C$ is preadditive with countable products. Every named
sequence in this statement is a functor $\mathbb N^{\mathrm{op}}\to C$.
Here $C,A',A,B,B',a,b,H$ are as above and $f:A\to B$ is an actual tower map.
Then $P(a);R(f,H);P(b)=R(a;f;b,P(a);H;P(b))$.

Source: derived here.
-/
theorem originalCoefficientProduct_coefficients {A' A B B' : ℕᵒᵖ ⥤ C}
    (a : A' ⟶ A) (f : A ⟶ B) (b : B ⟶ B')
    (H : sequentialProduct A ⟶ sequentialProduct B) :
    sequentialProductMap a ≫ originalCoefficientProduct f H ≫ sequentialProductMap b =
      originalCoefficientProduct (a ≫ f ≫ b) (originalHomotopyCoefficients a b H) := by
  calc
    _ = (sequentialProductMap a ≫ sequentialProductMap f) ≫ sequentialProductMap b +
        (sequentialProductMap a ≫ sequentialDifference A) ≫ H ≫ sequentialProductMap b := by
      simp only [originalCoefficientProduct, Preadditive.comp_add, Preadditive.add_comp,
        Category.assoc]
    _ = sequentialProductMap (a ≫ f ≫ b) +
        sequentialDifference A' ≫ originalHomotopyCoefficients a b H := by
      rw [sequentialProductMap_comp, sequentialProductMap_comp,
        sequentialDifference_naturality]
      simp only [originalHomotopyCoefficients, Category.assoc]
    _ = _ := rfl

/-- **Source and target coefficients retain the perturbed degree-one map.**
The actual map data are $a:A'\to A$, $f:A\to B$, $b:B\to B'$, $H:P(A)\to P(B)$.
$C$ is preadditive with countable products. Every named
sequence in this statement is a functor $\mathbb N^{\mathrm{op}}\to C$.
Here $C,A',A,B,B',a,b,f,H$ have the preceding data.
Then $P(a);Q(f,H);P(b)=Q(a;f;b,P(a);H;P(b))$.

Source: derived here.
-/
theorem originalCoefficientDefect_coefficients {A' A B B' : ℕᵒᵖ ⥤ C}
    (a : A' ⟶ A) (f : A ⟶ B) (b : B ⟶ B')
    (H : sequentialProduct A ⟶ sequentialProduct B) :
    sequentialProductMap a ≫ originalCoefficientDefect f H ≫ sequentialProductMap b =
      originalCoefficientDefect (a ≫ f ≫ b) (originalHomotopyCoefficients a b H) := by
  calc
    _ = (sequentialProductMap a ≫ sequentialProductMap f) ≫ sequentialProductMap b +
        sequentialProductMap a ≫ H ≫
          (sequentialDifference B ≫ sequentialProductMap b) := by
      simp only [originalCoefficientDefect, Preadditive.comp_add, Preadditive.add_comp,
        Category.assoc]
    _ = sequentialProductMap (a ≫ f ≫ b) +
        originalHomotopyCoefficients a b H ≫ sequentialDifference B' := by
      rw [sequentialProductMap_comp, sequentialProductMap_comp,
        ← sequentialDifference_naturality]
      simp only [originalHomotopyCoefficients, Category.assoc]
    _ = _ := rfl

/-- **Actual finite coefficients stay a finite homotopy family.**
$C$ is preadditive with countable products. Every named
sequence in this statement is a functor $\mathbb N^{\mathrm{op}}\to C$.
Here $I$ is a finite type in an independent universe, $i,j:I\to\mathbb N$,
$h_c:A_{j(c)}\to B_{i(c)}$ and $a:A'\to A$, $b:B\to B'$ are actual coefficients.
Transport of $H(h)$ is $H(a_{j(c)};h_c;b_{i(c)})$ on the original products.

Source: derived here.
-/
theorem originalHomotopyCoefficients_finite {I : Type uI} [Fintype I]
    {A' A B B' : ℕᵒᵖ ⥤ C} (a : A' ⟶ A) (b : B ⟶ B')
    (i j : I → ℕ) (h : ∀ c, A.obj (op (j c)) ⟶ B.obj (op (i c))) :
    originalHomotopyCoefficients a b (finiteRoosMatrix i j h) =
      finiteRoosMatrix i j (fun c => a.app (op (j c)) ≫ h c ≫ b.app (op (i c))) :=
  finiteRoosMatrix_coefficients a b i j h

/-- **Two actual coefficient transports compose in their original order.**
$C$ is preadditive with countable products. Every named
sequence in this statement is a functor $\mathbb N^{\mathrm{op}}\to C$.
Here $a':A''\to A'$, $a:A'\to A$, $b:B\to B'$ and $b':B'\to B''$ are actual
tower maps and $H:P(A)\to P(B)$. Then transport first by $a,b$ and then by
$a',b'$ equals transport by $a';a,b;b'$.

Source: derived here.
-/
theorem originalHomotopyCoefficients_comp {A'' A' A B B' B'' : ℕᵒᵖ ⥤ C}
    (a' : A'' ⟶ A') (a : A' ⟶ A) (b : B ⟶ B') (b' : B' ⟶ B'')
    (H : sequentialProduct A ⟶ sequentialProduct B) :
    originalHomotopyCoefficients a' b' (originalHomotopyCoefficients a b H) =
      originalHomotopyCoefficients (a' ≫ a) (b ≫ b') H := by
  simp only [originalHomotopyCoefficients, Category.assoc,
    ← sequentialProductMap_comp a' a, ← sequentialProductMap_comp b b']

/-- **Identity coefficients retain the actual original homotopy.**
Here $C$ is preadditive with countable products, $A,B$ are inverse sequences and
$H:P(A)\to P(B)$. Transport by both identity tower maps equals $H$.

Source: derived here.
-/
@[simp]
theorem originalHomotopyCoefficients_id {A B : ℕᵒᵖ ⥤ C}
    (H : sequentialProduct A ⟶ sequentialProduct B) :
    originalHomotopyCoefficients (𝟙 A) (𝟙 B) H = H := by
  simp only [originalHomotopyCoefficients, sequentialProductMap_id,
    Category.id_comp, Category.comp_id]

/-- **Concrete homotopy term for composition of actual perturbations.**
$C$ is preadditive with countable products. Every named
sequence in this statement is a functor $\mathbb N^{\mathrm{op}}\to C$.
Here $A,B,E$ are inverse sequences in $C$, $f:A\to B$, $g:B\to E$ and
$H:P(A)\to P(B)$, $K:P(B)\to P(E)$ are actual homotopies. Put
$H\star_{f,g}K=H;R(g,K)+P(f);K$. The mixed term $H;D_B;K$ is retained.

Source: derived here.
-/
def originalHomotopyComposition {A B E : ℕᵒᵖ ⥤ C} (f : A ⟶ B) (g : B ⟶ E)
    (H : sequentialProduct A ⟶ sequentialProduct B)
    (K : sequentialProduct B ⟶ sequentialProduct E) :
    sequentialProduct A ⟶ sequentialProduct E :=
  H ≫ originalCoefficientProduct g K + sequentialProductMap f ≫ K

/-- **Actual perturbed degree-zero maps compose with the mixed homotopy term.**
The actual map data are $f:A\to B$, $g:B\to E$, $H:P(A)\to P(B)$, $K:P(B)\to P(E)$.
$C$ is preadditive with countable products. Every named
sequence in this statement is a functor $\mathbb N^{\mathrm{op}}\to C$.
Here $C,A,B,E,f,g,H,K$ have the preceding data.
Then $R(f,H);R(g,K)=R(f;g,H\star_{f,g}K)$ on the original products.

Source: derived here.
-/
theorem originalCoefficientProduct_comp {A B E : ℕᵒᵖ ⥤ C} (f : A ⟶ B)
    (g : B ⟶ E) (H : sequentialProduct A ⟶ sequentialProduct B)
    (K : sequentialProduct B ⟶ sequentialProduct E) :
    originalCoefficientProduct f H ≫ originalCoefficientProduct g K =
      originalCoefficientProduct (f ≫ g) (originalHomotopyComposition f g H K) := by
  simp only [originalCoefficientProduct, originalHomotopyComposition,
    Preadditive.comp_add, Preadditive.add_comp, ← Category.assoc]
  rw [sequentialProductMap_comp, sequentialDifference_naturality]
  simp only [Category.assoc]
  abel

/-- **Actual perturbed degree-one maps have the same composition homotopy.**
The actual map data are $f:A\to B$, $g:B\to E$, $H:P(A)\to P(B)$, $K:P(B)\to P(E)$.
$C$ is preadditive with countable products. Every named
sequence in this statement is a functor $\mathbb N^{\mathrm{op}}\to C$.
Here $C,A,B,E,f,g,H,K$ have the preceding data.
Then $Q(f,H);Q(g,K)=Q(f;g,H\star_{f,g}K)$, with no resampling of the sequences.

Source: derived here.
-/
theorem originalCoefficientDefect_comp {A B E : ℕᵒᵖ ⥤ C} (f : A ⟶ B)
    (g : B ⟶ E) (H : sequentialProduct A ⟶ sequentialProduct B)
    (K : sequentialProduct B ⟶ sequentialProduct E) :
    originalCoefficientDefect f H ≫ originalCoefficientDefect g K =
      originalCoefficientDefect (f ≫ g) (originalHomotopyComposition f g H K) := by
  simp only [originalCoefficientDefect, originalCoefficientProduct,
    originalHomotopyComposition, Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
  rw [← sequentialDifference_naturality g]
  simp only [← Category.assoc, sequentialProductMap_comp]
  abel

private theorem originalLimMap_comp {A B E : ℕᵒᵖ ⥤ C}
    [HasLimit A] [HasLimit B] [HasLimit E] (f : A ⟶ B) (g : B ⟶ E) :
    limMap f ≫ limMap g = limMap (f ≫ g) := by
  apply limit.hom_ext
  intro n
  simp only [Category.assoc, limMap_π, limMap_π_assoc, NatTrans.comp_app]

/-- **The original perturbed limit diagrams compose on the actual chosen limits.**
The actual map data are $f:A\to B$, $g:B\to E$, $H:P(A)\to P(B)$, $K:P(B)\to P(E)$.
$C$ is preadditive with countable products. Every named
sequence in this statement is a functor $\mathbb N^{\mathrm{op}}\to C$.
Here $C,A,B,E,f,g,H,K$ have the preceding data and the three actual limits exist.
The native short-complex composite $S(f,H);S(g,K)$ equals
$S(f;g,H\star_{f,g}K)$; its limit endpoint is the ordinary composite limit map.

Source: derived here.
-/
theorem originalCoefficientLimitMap_comp {A B E : ℕᵒᵖ ⥤ C}
    [HasLimit A] [HasLimit B] [HasLimit E] (f : A ⟶ B) (g : B ⟶ E)
    (H : sequentialProduct A ⟶ sequentialProduct B)
    (K : sequentialProduct B ⟶ sequentialProduct E) :
    originalCoefficientLimitMap f H ≫ originalCoefficientLimitMap g K =
      originalCoefficientLimitMap (f ≫ g) (originalHomotopyComposition f g H K) := by
  apply ShortComplex.hom_ext
  · simp only [ShortComplex.comp_τ₁, originalCoefficientLimitMap_τ₁, originalLimMap_comp]
  · simp only [ShortComplex.comp_τ₂, originalCoefficientLimitMap_τ₂,
      originalCoefficientProduct_comp]
  · simp only [ShortComplex.comp_τ₃, originalCoefficientLimitMap_τ₃,
      originalCoefficientDefect_comp]

section Cokernels

variable [HasCokernels C]

/-- **The actual perturbed cokernel endpoints compose.**
The actual map data are $f:A\to B$, $g:B\to E$, $H:P(A)\to P(B)$, $K:P(B)\to P(E)$.
$C$ is preadditive with countable products and cokernels. Every named
sequence in this statement is a functor $\mathbb N^{\mathrm{op}}\to C$.
Here $C$ also has cokernels and $C,A,B,E,f,g,H,K$ have the preceding data.
Then $L^1(f,H);L^1(g,K)=L^1(f;g,H\star_{f,g}K)$ on the original cokernels.

Source: derived here.
-/
theorem originalCoefficientCokernelMap_comp {A B E : ℕᵒᵖ ⥤ C}
    (f : A ⟶ B) (g : B ⟶ E) (H : sequentialProduct A ⟶ sequentialProduct B)
    (K : sequentialProduct B ⟶ sequentialProduct E) :
    originalCoefficientCokernelMap f H ≫ originalCoefficientCokernelMap g K =
      originalCoefficientCokernelMap (f ≫ g) (originalHomotopyComposition f g H K) := by
  simp only [originalCoefficientCokernelMap_eq, sequentialLimOneMap_comp]

/-- **Identity tower coefficients give identity cokernel maps for every actual homotopy.**
$C$ is preadditive with countable products and cokernels. Every named
sequence in this statement is a functor $\mathbb N^{\mathrm{op}}\to C$.
Here $C$ has countable products and cokernels, $A$ is an inverse sequence and
$H:P(A)\to P(A)$. Then $L^1(1_A,H)=1_{L^1(A)}$.

Source: derived here.
-/
@[simp]
theorem originalCoefficientCokernelMap_id {A : ℕᵒᵖ ⥤ C}
    (H : sequentialProduct A ⟶ sequentialProduct A) :
    originalCoefficientCokernelMap (𝟙 A) H = 𝟙 (sequentialLimOne A) := by
  simp only [originalCoefficientCokernelMap_eq, sequentialLimOneMap_id]

/-- **The actual quotient diagrams compose with the concrete mixed homotopy term.**
The actual map data are $f:A\to B$, $g:B\to E$, $H:P(A)\to P(B)$, $K:P(B)\to P(E)$.
$C$ is preadditive with countable products and cokernels. Every named
sequence in this statement is a functor $\mathbb N^{\mathrm{op}}\to C$.
Here $C,A,B,E,f,g,H,K$ have the preceding data, with cokernels in $C$.
The native composite $T(f,H);T(g,K)$ equals $T(f;g,H\star_{f,g}K)$.

Source: derived here.
-/
theorem originalCoefficientQuotientMap_comp {A B E : ℕᵒᵖ ⥤ C} (f : A ⟶ B)
    (g : B ⟶ E) (H : sequentialProduct A ⟶ sequentialProduct B)
    (K : sequentialProduct B ⟶ sequentialProduct E) :
    originalCoefficientQuotientMap f H ≫ originalCoefficientQuotientMap g K =
      originalCoefficientQuotientMap (f ≫ g) (originalHomotopyComposition f g H K) := by
  apply ShortComplex.hom_ext
  · simp only [ShortComplex.comp_τ₁, originalCoefficientQuotientMap_τ₁,
      originalCoefficientProduct_comp]
  · simp only [ShortComplex.comp_τ₂, originalCoefficientQuotientMap_τ₂,
      originalCoefficientDefect_comp]
  · simp only [ShortComplex.comp_τ₃, originalCoefficientQuotientMap_τ₃,
      sequentialLimOneMap_comp]

/-- **Source and target coefficients retain the actual cokernel perturbation.**
The actual map data are $a:A'\to A$, $f:A\to B$, $b:B\to B'$, $H:P(A)\to P(B)$.
$C$ is preadditive with countable products and cokernels. Every named
sequence in this statement is a functor $\mathbb N^{\mathrm{op}}\to C$.
Here $C,A',A,B,B',a,f,b,H$ have the preceding data, with cokernels in $C$.
Then $L^1(a);L^1(f,H);L^1(b)=L^1(a;f;b,P(a);H;P(b))$.

Source: derived here.
-/
theorem originalCoefficientCokernelMap_coefficients {A' A B B' : ℕᵒᵖ ⥤ C}
    (a : A' ⟶ A) (f : A ⟶ B) (b : B ⟶ B')
    (H : sequentialProduct A ⟶ sequentialProduct B) :
    sequentialLimOneMap a ≫ originalCoefficientCokernelMap f H ≫ sequentialLimOneMap b =
      originalCoefficientCokernelMap (a ≫ f ≫ b) (originalHomotopyCoefficients a b H) := by
  simp only [originalCoefficientCokernelMap_eq, sequentialLimOneMap_comp]

end Cokernels

end CategoryTheory.Limits
