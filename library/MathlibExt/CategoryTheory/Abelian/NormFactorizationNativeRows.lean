/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.NormFactorizationBlockKernel
public import MathlibExt.CategoryTheory.Abelian.NormFactorizationBlockCokernel
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Actual native outer-row charts for the composition snake input

The component functors of short complexes preserve kernels and cokernels.
Their existing native comparison isomorphisms identify the outer rows of
the block-factor snake input with the three original kernels and cokernels.
The block charts carry the composite middle terms. The final cokernel chart
uses negative identity, so the resulting six-term maps have the original
positive factor and quotient directions.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.Abelian

variable {C : Type u} [Category.{v} C] [Abelian C]
  {X Y Z : C}

/-- **The first actual native kernel-row chart.**
For abelian \(C\), arbitrary \(f:X\to Y\), \(g:Y\to Z\), and
the native block-factor input \(S_{f,g}\), the component kernel comparison
and identity-source native kernel map give
\(k_0:S_{f,g}.L_0.X_1\cong\ker f\).
Its inclusion is the original first component of the native kernel row.

Source: derived here.
-/
def normFactorizationKernelRowIso₁ (f : X ⟶ Y) (g : Y ⟶ Z) :
    (normFactorizationSnakeInput f g).L₀.X₁ ≅ kernel f := by
  let e : Y ≅ Y :=
    { hom := -𝟙 Y
      inv := -𝟙 Y
      hom_inv_id := by simp
      inv_hom_id := by simp }
  exact PreservesKernel.iso (ShortComplex.π₁ : ShortComplex C ⥤ C)
      (normFactorizationSnakeInput f g).v₁₂ ≪≫
    asIso (kernel.map (-f) f (𝟙 X) e.hom (by
      change (-f) ≫ (-𝟙 Y) = 𝟙 X ≫ f
      simp))

/-- **The actual composite kernel-row chart.**
For abelian \(C\), \(f:X\to Y\), \(g:Y\to Z\), and
the native input \(S_{f,g}\), the component kernel comparison followed by
the constructed block chart gives
\(k_1:S_{f,g}.L_0.X_2\cong\ker(f;g)\), with actual first coordinate \(x\).

Source: derived here.
-/
def normFactorizationKernelRowIso₂ (f : X ⟶ Y) (g : Y ⟶ Z) :
    (normFactorizationSnakeInput f g).L₀.X₂ ≅ kernel (f ≫ g) :=
  PreservesKernel.iso (ShortComplex.π₂ : ShortComplex C ⥤ C)
      (normFactorizationSnakeInput f g).v₁₂ ≪≫
    normFactorizationBlockKernelIso f g

/-- **The last actual native kernel-row chart.**
For abelian \(C\), \(f:X\to Y\), \(g:Y\to Z\), and
the native input \(S_{f,g}\), the third component comparison gives
\(k_2:S_{f,g}.L_0.X_3\cong\ker g\). Its inclusion is the actual third
component of the native kernel row.

Source: derived here.
-/
def normFactorizationKernelRowIso₃ (f : X ⟶ Y) (g : Y ⟶ Z) :
    (normFactorizationSnakeInput f g).L₀.X₃ ≅ kernel g :=
  PreservesKernel.iso (ShortComplex.π₃ : ShortComplex C ⥤ C)
    (normFactorizationSnakeInput f g).v₁₂

/-- **The first actual native cokernel-row chart.**
For abelian \(C\), \(f:X\to Y\), \(g:Y\to Z\), and
the native input \(S_{f,g}\), the component cokernel comparison and
identity-target native cokernel map give
\(q_0:S_{f,g}.L_3.X_1\cong\operatorname{coker} f\).
The original quotient representative has no sign change in this chart.

Source: derived here.
-/
def normFactorizationCokernelRowIso₁ (f : X ⟶ Y) (g : Y ⟶ Z) :
    (normFactorizationSnakeInput f g).L₃.X₁ ≅ cokernel f := by
  let e : X ≅ X :=
    { hom := -𝟙 X
      inv := -𝟙 X
      hom_inv_id := by simp
      inv_hom_id := by simp }
  exact PreservesCokernel.iso (ShortComplex.π₁ : ShortComplex C ⥤ C)
      (normFactorizationSnakeInput f g).v₁₂ ≪≫
    asIso (cokernel.map (-f) f e.hom (𝟙 Y) (by
      change (-f) ≫ 𝟙 Y = (-𝟙 X) ≫ f
      simp))

/-- **The signed actual composite cokernel-row chart.**
For abelian \(C\), \(f:X\to Y\), \(g:Y\to Z\), and
the native input \(S_{f,g}\), the component comparison followed by the
constructed signed block chart gives
\(q_1:S_{f,g}.L_3.X_2\cong\operatorname{coker}(f;g)\).
Its original representative formula is \([y,z]\mapsto[gy-z]\).

Source: derived here.
-/
def normFactorizationCokernelRowIso₂ (f : X ⟶ Y) (g : Y ⟶ Z) :
    (normFactorizationSnakeInput f g).L₃.X₂ ≅ cokernel (f ≫ g) :=
  PreservesCokernel.iso (ShortComplex.π₂ : ShortComplex C ⥤ C)
      (normFactorizationSnakeInput f g).v₁₂ ≪≫
    normFactorizationBlockCokernelIso f g

/-- **The last actual native cokernel-row chart retains the normalization sign.**
For abelian \(C\), \(f:X\to Y\), \(g:Y\to Z\), and
the native input \(S_{f,g}\), the third component comparison followed by
negative identity gives \(q_2:S_{f,g}.L_3.X_3\cong\operatorname{coker} g\).
Its original quotient characteristic is \(-\pi_g\), making the final
transported six-term quotient map the positive original projection.

Source: derived here.
-/
def normFactorizationCokernelRowIso₃ (f : X ⟶ Y) (g : Y ⟶ Z) :
    (normFactorizationSnakeInput f g).L₃.X₃ ≅ cokernel g :=
  PreservesCokernel.iso (ShortComplex.π₃ : ShortComplex C ⥤ C)
      (normFactorizationSnakeInput f g).v₁₂ ≪≫
    { hom := -𝟙 (cokernel g)
      inv := -𝟙 (cokernel g)
      hom_inv_id := by simp
      inv_hom_id := by simp }

/-- **The first native kernel chart retains the original first inclusion.**
For abelian \(C\), arbitrary \(f:X\to Y\), \(g:Y\to Z\), and
\(S_{f,g}\), one has \(k_0;\iota_f=S_{f,g}.v_{01,1}\).

Source: derived here.
-/
@[reassoc]
theorem normFactorizationKernelRowIso₁_inclusion (f : X ⟶ Y) (g : Y ⟶ Z) :
    (normFactorizationKernelRowIso₁ f g).hom ≫ kernel.ι f =
      (normFactorizationSnakeInput f g).v₀₁.τ₁ := by
  simp only [normFactorizationKernelRowIso₁, Iso.trans_hom, Category.assoc,
    kernel.map, kernel.lift_ι, Category.comp_id, PreservesKernel.iso_hom,
    kernelComparison_comp_ι]

/-- **The middle native kernel chart retains the actual first block coordinate.**
For abelian \(C\), \(f:X\to Y\), \(g:Y\to Z\), and \(S_{f,g}\),
\(k_1;\iota_{f;g}=S_{f,g}.v_{01,2};\pi_X\).

Source: derived here.
-/
@[reassoc]
theorem normFactorizationKernelRowIso₂_inclusion (f : X ⟶ Y) (g : Y ⟶ Z) :
    (normFactorizationKernelRowIso₂ f g).hom ≫ kernel.ι (f ≫ g) =
      (normFactorizationSnakeInput f g).v₀₁.τ₂ ≫ biprod.fst := by
  rw [normFactorizationKernelRowIso₂, Iso.trans_hom, Category.assoc,
    normFactorizationBlockKernelIso_hom_inclusion, ← Category.assoc,
    PreservesKernel.iso_hom, kernelComparison_comp_ι]

/-- **The middle native kernel chart retains its actual second block coordinate.**
For abelian \(C\), \(f:X\to Y\), \(g:Y\to Z\), and \(S_{f,g}\),
\(k_1;\iota_{f;g};f=S_{f,g}.v_{01,2};\pi_Y\).

Source: derived here.
-/
@[reassoc]
theorem normFactorizationKernelRowIso₂_second (f : X ⟶ Y) (g : Y ⟶ Z) :
    (normFactorizationKernelRowIso₂ f g).hom ≫ kernel.ι (f ≫ g) ≫ f =
      (normFactorizationSnakeInput f g).v₀₁.τ₂ ≫ biprod.snd := by
  simp only [normFactorizationKernelRowIso₂, Iso.trans_hom, Category.assoc,
    normFactorizationBlockKernelIso_hom_second, PreservesKernel.iso_hom,
    kernelComparison_comp_ι_assoc]

/-- **The final native kernel chart retains the actual third inclusion.**
For abelian \(C\), \(f:X\to Y\), \(g:Y\to Z\), and \(S_{f,g}\),
\(k_2;\iota_g=S_{f,g}.v_{01,3}\).

Source: derived here.
-/
@[reassoc]
theorem normFactorizationKernelRowIso₃_inclusion (f : X ⟶ Y) (g : Y ⟶ Z) :
    (normFactorizationKernelRowIso₃ f g).hom ≫ kernel.ι g =
      (normFactorizationSnakeInput f g).v₀₁.τ₃ := by
  simp only [normFactorizationKernelRowIso₃, PreservesKernel.iso_hom,
    kernelComparison_comp_ι]

/-- **The first native cokernel chart retains the positive original quotient.**
For abelian \(C\), \(f:X\to Y\), \(g:Y\to Z\), and \(S_{f,g}\),
\(S_{f,g}.v_{23,1};q_0=\pi_f\).

Source: derived here.
-/
@[reassoc]
theorem normFactorizationCokernelRowIso₁_projection (f : X ⟶ Y) (g : Y ⟶ Z) :
    (normFactorizationSnakeInput f g).v₂₃.τ₁ ≫
        (normFactorizationCokernelRowIso₁ f g).hom = cokernel.π f := by
  rw [normFactorizationCokernelRowIso₁, Iso.trans_hom, ← Category.assoc,
    PreservesCokernel.π_iso_hom]
  simp only [cokernel.map, cokernel.π_desc, Category.id_comp]

/-- **The middle native cokernel chart retains the signed original representative.**
For abelian \(C\), \(f:X\to Y\), \(g:Y\to Z\), and \(S_{f,g}\),
\(S_{f,g}.v_{23,2};q_1=[g;\pi_{f;g},-\pi_{f;g}]\).

Source: derived here.
-/
@[reassoc]
theorem normFactorizationCokernelRowIso₂_projection (f : X ⟶ Y) (g : Y ⟶ Z) :
    (normFactorizationSnakeInput f g).v₂₃.τ₂ ≫
        (normFactorizationCokernelRowIso₂ f g).hom =
      biprod.desc (g ≫ cokernel.π (f ≫ g)) (-cokernel.π (f ≫ g)) := by
  rw [normFactorizationCokernelRowIso₂, Iso.trans_hom, ← Category.assoc,
    PreservesCokernel.π_iso_hom, normFactorizationBlockCokernelIso_hom_projection]

/-- **The final native cokernel chart retains the negative quotient normalization.**
For abelian \(C\), \(f:X\to Y\), \(g:Y\to Z\), and \(S_{f,g}\),
\(S_{f,g}.v_{23,3};q_2=-\pi_g\).

Source: derived here.
-/
@[reassoc]
theorem normFactorizationCokernelRowIso₃_projection (f : X ⟶ Y) (g : Y ⟶ Z) :
    (normFactorizationSnakeInput f g).v₂₃.τ₃ ≫
        (normFactorizationCokernelRowIso₃ f g).hom = -cokernel.π g := by
  rw [normFactorizationCokernelRowIso₃, Iso.trans_hom, ← Category.assoc,
    PreservesCokernel.π_iso_hom]
  simp only [Preadditive.comp_neg, Category.comp_id]

end CategoryTheory.Abelian
