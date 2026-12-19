/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
public import Mathlib.Algebra.Homology.ShortComplex.Limits
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
public import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# A native composition snake input for norm factors

For composable maps \(f:X\to Y\) and \(g:Y\to Z\) in an abelian category,
the block map \(B(x,y)=(-fx+y,gy)\) gives a map between the two canonical
split rows. The actual kernel and cokernel of this short-complex map
supply the outer rows of a native snake input. No factor is assumed
monic, epic or invertible.

These canonical outer rows provide the data for comparing the middle
kernel and cokernel with those of \(f;g\). The construction retains
the native objects and their signed block map.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.Abelian

variable {C : Type u} [Category.{v} C] [Abelian C]
  {X Y Z : C}

/-- **The actual block map of two composable factors.**
Let \(C\) be abelian, with independent object and morphism universes,
and let \(f:X\to Y\), \(g:Y\to Z\) be arbitrary composable maps.
The map \(B_{f,g}:X\oplus Y\to Y\oplus Z\) has block matrix
\(\begin{pmatrix}-f&1_Y\\0&g\end{pmatrix}\), so
\(B_{f,g}(x,y)=(-fx+y,gy)\).

Source: derived here.
-/
def normFactorizationBlock (f : X ⟶ Y) (g : Y ⟶ Z) : X ⊞ Y ⟶ Y ⊞ Z :=
  biprod.desc (biprod.lift (-f) 0) (biprod.lift (𝟙 Y) g)

/-- **The actual first-coordinate block formula.**
For abelian \(C\), \(f:X\to Y\), \(g:Y\to Z\), and
\(B_{f,g}:X\oplus Y\to Y\oplus Z\), one has
\(B_{f,g};\pi_Y=[-f,1_Y]\).

Source: derived here.
-/
@[reassoc]
theorem normFactorizationBlock_fst (f : X ⟶ Y) (g : Y ⟶ Z) :
    normFactorizationBlock f g ≫ biprod.fst = biprod.desc (-f) (𝟙 Y) := by
  apply biprod.hom_ext'
  · simp [normFactorizationBlock, Category.assoc]
  · simp [normFactorizationBlock, Category.assoc]

/-- **The actual second-coordinate block formula.**
For abelian \(C\), \(f:X\to Y\), \(g:Y\to Z\), and
\(B_{f,g}:X\oplus Y\to Y\oplus Z\), one has
\(B_{f,g};\pi_Z=[0,g]\).

Source: derived here.
-/
@[reassoc]
theorem normFactorizationBlock_snd (f : X ⟶ Y) (g : Y ⟶ Z) :
    normFactorizationBlock f g ≫ biprod.snd = biprod.desc (0 : X ⟶ Z) g := by
  apply biprod.hom_ext'
  · simp [normFactorizationBlock, Category.assoc]
  · simp [normFactorizationBlock, Category.assoc]

/-- **The first block column retains the negative original factor.**
For abelian \(C\), composable \(f:X\to Y\), \(g:Y\to Z\), and
the actual block map \(B_{f,g}:X\oplus Y\to Y\oplus Z\),
\(\iota_X;B_{f,g};\pi_Y=-f\).

Source: derived here.
-/
@[reassoc]
theorem normFactorizationBlock_inl_fst (f : X ⟶ Y) (g : Y ⟶ Z) :
    biprod.inl ≫ normFactorizationBlock f g ≫ biprod.fst = -f := by
  simp [normFactorizationBlock]

/-- **The first block column has zero second coordinate.**
For abelian \(C\) and arbitrary \(f:X\to Y\), \(g:Y\to Z\),
the actual map \(B_{f,g}\) satisfies \(\iota_X;B_{f,g};\pi_Z=0\).

Source: derived here.
-/
@[reassoc]
theorem normFactorizationBlock_inl_snd (f : X ⟶ Y) (g : Y ⟶ Z) :
    biprod.inl ≫ normFactorizationBlock f g ≫ biprod.snd = 0 := by
  simp [normFactorizationBlock]

/-- **The second block column retains the identity coordinate.**
For abelian \(C\) and arbitrary \(f:X\to Y\), \(g:Y\to Z\),
the actual map \(B_{f,g}\) satisfies \(\iota_Y;B_{f,g};\pi_Y=1_Y\).

Source: derived here.
-/
@[reassoc]
theorem normFactorizationBlock_inr_fst (f : X ⟶ Y) (g : Y ⟶ Z) :
    biprod.inr ≫ normFactorizationBlock f g ≫ biprod.fst = 𝟙 Y := by
  simp [normFactorizationBlock]

/-- **The second block column retains the original second factor.**
For abelian \(C\) and arbitrary \(f:X\to Y\), \(g:Y\to Z\),
the actual map \(B_{f,g}\) satisfies \(\iota_Y;B_{f,g};\pi_Z=g\).

Source: derived here.
-/
@[reassoc]
theorem normFactorizationBlock_inr_snd (f : X ⟶ Y) (g : Y ⟶ Z) :
    biprod.inr ≫ normFactorizationBlock f g ≫ biprod.snd = g := by
  simp [normFactorizationBlock]

/-- **The original composite has an explicit block preimage.**
For abelian \(C\), arbitrary \(f:X\to Y\), \(g:Y\to Z\), and
\(B_{f,g}=\begin{pmatrix}-f&1_Y\\0&g\end{pmatrix}\), the actual map
\(\iota_X+f;\iota_Y:X\to X\oplus Y\) satisfies
\((\iota_X+f;\iota_Y);B_{f,g}=f;g;\iota_Z\).
Thus the composite is represented by a native block relation.

Source: derived here.
-/
@[reassoc]
theorem normFactorizationBlock_factor (f : X ⟶ Y) (g : Y ⟶ Z) :
    (biprod.inl + f ≫ biprod.inr) ≫ normFactorizationBlock f g =
      (f ≫ g) ≫ biprod.inr := by
  apply biprod.hom_ext
  · simp only [Preadditive.add_comp, Category.assoc,
      normFactorizationBlock_inl_fst, normFactorizationBlock_inr_fst,
      Category.comp_id, biprod.inr_fst, comp_zero, neg_add_cancel]
  · simp only [Preadditive.add_comp, Category.assoc,
      normFactorizationBlock_inl_snd, normFactorizationBlock_inr_snd,
      biprod.inr_snd, Category.comp_id, zero_add]

/-- **Actual native snake input for two composable factors.**
Let \(C\) be abelian, \(f:X\to Y\), \(g:Y\to Z\), and
\(B_{f,g}=\begin{pmatrix}-f&1_Y\\0&g\end{pmatrix}\).
The split rows are \(X\xrightarrow{\iota_X}X\oplus Y\xrightarrow{\pi_Y}Y\)
and \(Y\xrightarrow{\iota_Y}Y\oplus Z\xrightarrow{\pi_Z}Z\).
Their actual short-complex map has components \((-f,B_{f,g},g)\).
Its canonical native kernel and cokernel give the outer rows of a
\(\operatorname{SnakeInput}(C)\). Exactness and the required mono/epi
properties come from the displayed split rows, with no condition on \(f,g\).

Source: derived here.
-/
def normFactorizationSnakeInput (f : X ⟶ Y) (g : Y ⟶ Z) :
    ShortComplex.SnakeInput C := by
  let S : ShortComplex C := ShortComplex.mk
    (biprod.inl : X ⟶ X ⊞ Y) (biprod.snd : X ⊞ Y ⟶ Y) (by simp)
  let T : ShortComplex C := ShortComplex.mk
    (biprod.inl : Y ⟶ Y ⊞ Z) (biprod.snd : Y ⊞ Z ⟶ Z) (by simp)
  let φ : S ⟶ T :=
    { τ₁ := -f
      τ₂ := normFactorizationBlock f g
      τ₃ := g
      comm₁₂ := by
        dsimp [S, T]
        apply biprod.hom_ext
        · simp [normFactorizationBlock, Category.assoc]
        · simp [normFactorizationBlock, Category.assoc]
      comm₂₃ := by
        dsimp [S, T]
        apply biprod.hom_ext'
        · simp [normFactorizationBlock, Category.assoc]
        · simp [normFactorizationBlock, Category.assoc] }
  have hS : S.Exact := by
    let σ : S.Splitting :=
      { r := biprod.fst
        s := biprod.inr
        f_r := by simpa only [S] using (biprod.inl_fst (X := X) (Y := Y))
        s_g := by simpa only [S] using (biprod.inr_snd (X := X) (Y := Y))
        id := by
          simpa only [S] using (biprod.total (X := X) (Y := Y)) }
    exact σ.exact
  have hT : T.Exact := by
    let σ : T.Splitting :=
      { r := biprod.fst
        s := biprod.inr
        f_r := by simpa only [T] using (biprod.inl_fst (X := Y) (Y := Z))
        s_g := by simpa only [T] using (biprod.inr_snd (X := Y) (Y := Z))
        id := by
          simpa only [T] using (biprod.total (X := Y) (Y := Z)) }
    exact σ.exact
  exact
    { L₀ := kernel φ
      L₁ := S
      L₂ := T
      L₃ := cokernel φ
      v₀₁ := kernel.ι φ
      v₁₂ := φ
      v₂₃ := cokernel.π φ
      w₀₂ := kernel.condition φ
      w₁₃ := cokernel.condition φ
      h₀ := kernelIsKernel φ
      h₃ := cokernelIsCokernel φ
      L₁_exact := hS
      epi_L₁_g := by dsimp [S]; infer_instance
      L₂_exact := hT
      mono_L₂_f := by dsimp [T]; infer_instance }

end CategoryTheory.Abelian
