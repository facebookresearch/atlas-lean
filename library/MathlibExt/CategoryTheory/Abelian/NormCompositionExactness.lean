/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.NormCompositionMaps

/-!
# Actual six-term composition exactness from the native snake input

The constructed native kernel and cokernel charts identify all four rows
of the block-factor snake sequence with the canonical composition maps.
The original native connecting map becomes \(\iota_g;\pi_f\), proved by
an explicit native primitive. The exact rows therefore require no factor
monicity, epicity or assumed connecting-map square.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.Abelian

variable {C : Type u} [Category.{v} C] [Abelian C]
  {X Y Z : C}

/-- **The actual kernel-row charts retain the first composition map.**
For abelian \(C\), \(f:X\to Y\), \(g:Y\to Z\), and the native input
\(S=S_{f,g}\), one has \(k_0;i_{f,g}=S.L_0.f;k_1\).
The square is earned by the original first kernel-row square.

Source: derived here.
-/
theorem normFactorizationKernelRow_comm₁₂ (f : X ⟶ Y) (g : Y ⟶ Z) :
    (normFactorizationKernelRowIso₁ f g).hom ≫ normCompositeKernelInclusion f g =
      (normFactorizationSnakeInput f g).L₀.f ≫
        (normFactorizationKernelRowIso₂ f g).hom := by
  let S := normFactorizationSnakeInput f g
  apply (cancel_mono (kernel.ι (f ≫ g))).mp
  simp only [Category.assoc, normCompositeKernelInclusion_inclusion,
    normFactorizationKernelRowIso₁_inclusion, normFactorizationKernelRowIso₂_inclusion]
  have h₀ := S.v₀₁.comm₁₂
  change S.v₀₁.τ₁ ≫ (biprod.inl : X ⟶ X ⊞ Y) = S.L₀.f ≫ S.v₀₁.τ₂ at h₀
  have h := congrArg (fun a => a ≫ biprod.fst) h₀
  simpa only [Category.assoc, biprod.inl_fst, Category.comp_id] using h

/-- **The actual kernel-row charts retain the second composition map.**
For abelian \(C\), \(f:X\to Y\), \(g:Y\to Z\), and \(S=S_{f,g}\),
\(k_1;k_{f,g}=S.L_0.g;k_2\), by the original second-coordinate block equation.

Source: derived here.
-/
theorem normFactorizationKernelRow_comm₂₃ (f : X ⟶ Y) (g : Y ⟶ Z) :
    (normFactorizationKernelRowIso₂ f g).hom ≫ normCompositeKernelMap f g =
      (normFactorizationSnakeInput f g).L₀.g ≫
        (normFactorizationKernelRowIso₃ f g).hom := by
  let S := normFactorizationSnakeInput f g
  apply (cancel_mono (kernel.ι g)).mp
  simp only [Category.assoc, normCompositeKernelMap_inclusion,
    normFactorizationKernelRowIso₂_second, normFactorizationKernelRowIso₃_inclusion]
  have h := S.v₀₁.comm₂₃
  change S.v₀₁.τ₂ ≫ (biprod.snd : X ⊞ Y ⟶ Y) = S.L₀.g ≫ S.v₀₁.τ₃ at h
  exact h

/-- **The positive native connecting map is the actual composition obstruction.**
Let \(C\) be abelian, \(f:X\to Y\), \(g:Y\to Z\), and \(S=S_{f,g}\).
The original native snake connecting map satisfies
\(k_2;\partial_{f,g}=S.\delta;q_0\).
The actual primitive uses \(x_2=v_{01,3};\iota_Y\) and \(x_1=v_{01,3}\);
the original kernel condition for \(g\) proves its two native squares.
No connecting-map comparison is an input.

Source: derived here.
-/
theorem normFactorizationNative_boundary (f : X ⟶ Y) (g : Y ⟶ Z) :
    (normFactorizationKernelRowIso₃ f g).hom ≫ normCompositeBoundary f g =
      (normFactorizationSnakeInput f g).δ ≫
        (normFactorizationCokernelRowIso₁ f g).hom := by
  let S := normFactorizationSnakeInput f g
  have hz : S.v₀₁.τ₃ ≫ g = 0 := by
    have h := congrArg (fun a : S.L₀ ⟶ S.L₂ => a.τ₃) S.w₀₂
    change S.v₀₁.τ₃ ≫ g = 0 at h
    exact h
  have h₂ : (S.v₀₁.τ₃ ≫ biprod.inr) ≫ S.L₁.g = 𝟙 S.L₀.X₃ ≫ S.v₀₁.τ₃ := by
    change (S.v₀₁.τ₃ ≫ (biprod.inr : Y ⟶ X ⊞ Y)) ≫ biprod.snd = 𝟙 _ ≫ S.v₀₁.τ₃
    simp only [Category.assoc, biprod.inr_snd, Category.comp_id, Category.id_comp]
  have h₁ : S.v₀₁.τ₃ ≫ S.L₂.f = (S.v₀₁.τ₃ ≫ biprod.inr) ≫ S.v₁₂.τ₂ := by
    change S.v₀₁.τ₃ ≫ (biprod.inl : Y ⟶ Y ⊞ Z) =
      (S.v₀₁.τ₃ ≫ (biprod.inr : Y ⟶ X ⊞ Y)) ≫ normFactorizationBlock f g
    apply biprod.hom_ext
    · simp only [Category.assoc, biprod.inl_fst, normFactorizationBlock_inr_fst,
        Category.comp_id]
    · simp only [Category.assoc, biprod.inl_snd, normFactorizationBlock_inr_snd,
        comp_zero, hz]
  have hδ := S.δ_eq (𝟙 S.L₀.X₃) (S.v₀₁.τ₃ ≫ biprod.inr) S.v₀₁.τ₃ h₂ h₁
  have h := congrArg (fun a => a ≫ (normFactorizationCokernelRowIso₁ f g).hom) hδ
  simpa only [normCompositeBoundary, Category.assoc,
    normFactorizationKernelRowIso₃_inclusion_assoc, Category.id_comp,
    normFactorizationCokernelRowIso₁_projection] using h.symm

/-- **The actual cokernel-row charts retain the positive factor map.**
For abelian \(C\), \(f:X\to Y\), \(g:Y\to Z\), and \(S=S_{f,g}\),
\(q_0;c_{f,g}=S.L_3.f;q_1\). The signed middle chart makes the original
factor \(g\) appear with its positive sign.

Source: derived here.
-/
theorem normFactorizationCokernelRow_comm₁₂ (f : X ⟶ Y) (g : Y ⟶ Z) :
    (normFactorizationCokernelRowIso₁ f g).hom ≫ normCompositeCokernelMap f g =
      (normFactorizationSnakeInput f g).L₃.f ≫
        (normFactorizationCokernelRowIso₂ f g).hom := by
  let S := normFactorizationSnakeInput f g
  apply (cancel_epi S.v₂₃.τ₁).mp
  simp only [Category.assoc, normFactorizationCokernelRowIso₁_projection_assoc,
    normCompositeCokernelMap_projection]
  have h₀ := S.v₂₃.comm₁₂
  change S.v₂₃.τ₁ ≫ S.L₃.f = (biprod.inl : Y ⟶ Y ⊞ Z) ≫ S.v₂₃.τ₂ at h₀
  have h := congrArg (fun a => a ≫ (normFactorizationCokernelRowIso₂ f g).hom) h₀
  simpa only [Category.assoc, normFactorizationCokernelRowIso₂_projection,
    biprod.inl_desc] using h.symm

/-- **The actual final cokernel-row chart retains the positive quotient projection.**
For abelian \(C\), \(f:X\to Y\), \(g:Y\to Z\), and \(S=S_{f,g}\),
\(q_1;p_{f,g}=S.L_3.g;q_2\). The two explicit normalization signs cancel,
leaving the original native projection \(\operatorname{coker}(f;g)\to\operatorname{coker}g\).

Source: derived here.
-/
theorem normFactorizationCokernelRow_comm₂₃ (f : X ⟶ Y) (g : Y ⟶ Z) :
    (normFactorizationCokernelRowIso₂ f g).hom ≫ normCompositeCokernelProjection f g =
      (normFactorizationSnakeInput f g).L₃.g ≫
        (normFactorizationCokernelRowIso₃ f g).hom := by
  let S := normFactorizationSnakeInput f g
  apply (cancel_epi S.v₂₃.τ₂).mp
  have h₀ := S.v₂₃.comm₂₃
  change S.v₂₃.τ₂ ≫ S.L₃.g = (biprod.snd : Y ⊞ Z ⟶ Z) ≫ S.v₂₃.τ₃ at h₀
  have h := congrArg (fun a => a ≫ (normFactorizationCokernelRowIso₃ f g).hom) h₀
  have hR : S.v₂₃.τ₂ ≫ S.L₃.g ≫ (normFactorizationCokernelRowIso₃ f g).hom =
      biprod.snd ≫ (-cokernel.π g) := by
    simpa only [Category.assoc, normFactorizationCokernelRowIso₃_projection] using h
  have hL : S.v₂₃.τ₂ ≫ (normFactorizationCokernelRowIso₂ f g).hom ≫
      normCompositeCokernelProjection f g = biprod.snd ≫ (-cokernel.π g) := by
    rw [← Category.assoc, normFactorizationCokernelRowIso₂_projection]
    apply biprod.hom_ext'
    · simp only [Category.assoc, biprod.inl_desc_assoc,
        normCompositeCokernelProjection_projection, cokernel.condition,
        biprod.inl_snd_assoc, zero_comp]
    · simp only [Category.assoc, biprod.inr_desc_assoc, Preadditive.neg_comp,
        normCompositeCokernelProjection_projection, biprod.inr_snd_assoc,
        Category.id_comp]
  exact hL.trans hR.symm

/-- **The first actual composition row.**
For abelian \(C\), \(f:X\to Y\), \(g:Y\to Z\), this is
\(\ker f\xrightarrow{i_{f,g}}\ker(f;g)\xrightarrow{k_{f,g}}\ker g\).
Its zero composite is the original kernel condition, with no factor hypothesis.

Source: derived here.
-/
def normCompositeKernelRow (f : X ⟶ Y) (g : Y ⟶ Z) : ShortComplex C :=
  ShortComplex.mk (normCompositeKernelInclusion f g) (normCompositeKernelMap f g)
    (normCompositeKernel_comp f g)

/-- **The first actual composition-obstruction row.**
For abelian \(C\), \(f:X\to Y\), \(g:Y\to Z\), this is
\(\ker(f;g)\xrightarrow{k_{f,g}}\ker g\xrightarrow{\partial_{f,g}}\operatorname{coker}f\).
Its zero composite comes from the original quotient projection for \(f\).

Source: derived here.
-/
def normCompositeFirstObstructionRow (f : X ⟶ Y) (g : Y ⟶ Z) : ShortComplex C :=
  ShortComplex.mk (normCompositeKernelMap f g) (normCompositeBoundary f g)
    (normCompositeKernel_boundary f g)

/-- **The second actual composition-obstruction row.**
For abelian \(C\), \(f:X\to Y\), \(g:Y\to Z\), this is
\(\ker g\xrightarrow{\partial_{f,g}}\operatorname{coker}f
\xrightarrow{c_{f,g}}\operatorname{coker}(f;g)\).
Its zero composite is the original kernel condition for \(g\).

Source: derived here.
-/
def normCompositeSecondObstructionRow (f : X ⟶ Y) (g : Y ⟶ Z) : ShortComplex C :=
  ShortComplex.mk (normCompositeBoundary f g) (normCompositeCokernelMap f g)
    (normCompositeBoundary_cokernel f g)

/-- **The final actual composition row.**
For abelian \(C\), \(f:X\to Y\), \(g:Y\to Z\), this is
\(\operatorname{coker}f\xrightarrow{c_{f,g}}\operatorname{coker}(f;g)
\xrightarrow{p_{f,g}}\operatorname{coker}g\), with its original zero composite.

Source: derived here.
-/
def normCompositeCokernelRow (f : X ⟶ Y) (g : Y ⟶ Z) : ShortComplex C :=
  ShortComplex.mk (normCompositeCokernelMap f g) (normCompositeCokernelProjection f g)
    (normCompositeCokernel_comp f g)

/-- **The native first row is the actual composition kernel row.**
For abelian \(C\), \(f:X\to Y\), \(g:Y\to Z\), and \(S=S_{f,g}\),
the constructed charts give \(S.L_0\cong[\ker f\to\ker(f;g)\to\ker g]\).
Both squares are the original kernel-row characteristics.

Source: derived here.
-/
def normFactorizationKernelRowIso (f : X ⟶ Y) (g : Y ⟶ Z) :
    (normFactorizationSnakeInput f g).L₀ ≅ normCompositeKernelRow f g :=
  ShortComplex.isoMk (normFactorizationKernelRowIso₁ f g)
    (normFactorizationKernelRowIso₂ f g) (normFactorizationKernelRowIso₃ f g)
    (normFactorizationKernelRow_comm₁₂ f g) (normFactorizationKernelRow_comm₂₃ f g)

/-- **The first native connecting row is the actual composition-obstruction row.**
For abelian \(C\), \(f:X\to Y\), \(g:Y\to Z\), and \(S=S_{f,g}\),
the actual charts give \(S.L_1'\cong[\ker(f;g)\to\ker g\to\operatorname{coker}f]\).
The second square is earned by the explicit native connecting primitive.

Source: derived here.
-/
def normFactorizationFirstObstructionRowIso (f : X ⟶ Y) (g : Y ⟶ Z) :
    (normFactorizationSnakeInput f g).L₁' ≅ normCompositeFirstObstructionRow f g :=
  ShortComplex.isoMk (normFactorizationKernelRowIso₂ f g)
    (normFactorizationKernelRowIso₃ f g) (normFactorizationCokernelRowIso₁ f g)
    (normFactorizationKernelRow_comm₂₃ f g) (normFactorizationNative_boundary f g)

/-- **The second native connecting row is the actual quotient-obstruction row.**
For abelian \(C\), \(f:X\to Y\), \(g:Y\to Z\), and \(S=S_{f,g}\),
the actual charts give \(S.L_2'\cong[\ker g\to\operatorname{coker}f
\to\operatorname{coker}(f;g)]\), retaining the positive original factor map.

Source: derived here.
-/
def normFactorizationSecondObstructionRowIso (f : X ⟶ Y) (g : Y ⟶ Z) :
    (normFactorizationSnakeInput f g).L₂' ≅ normCompositeSecondObstructionRow f g :=
  ShortComplex.isoMk (normFactorizationKernelRowIso₃ f g)
    (normFactorizationCokernelRowIso₁ f g) (normFactorizationCokernelRowIso₂ f g)
    (normFactorizationNative_boundary f g) (normFactorizationCokernelRow_comm₁₂ f g)

/-- **The native last row is the actual composition cokernel row.**
For abelian \(C\), \(f:X\to Y\), \(g:Y\to Z\), and \(S=S_{f,g}\),
the signed actual charts give \(S.L_3\cong[\operatorname{coker}f
\to\operatorname{coker}(f;g)\to\operatorname{coker}g]\).
The resulting endpoint maps have their original positive signs.

Source: derived here.
-/
def normFactorizationCokernelRowIso (f : X ⟶ Y) (g : Y ⟶ Z) :
    (normFactorizationSnakeInput f g).L₃ ≅ normCompositeCokernelRow f g :=
  ShortComplex.isoMk (normFactorizationCokernelRowIso₁ f g)
    (normFactorizationCokernelRowIso₂ f g) (normFactorizationCokernelRowIso₃ f g)
    (normFactorizationCokernelRow_comm₁₂ f g) (normFactorizationCokernelRow_comm₂₃ f g)

/-- **Exactness at the actual composite kernel.**
For abelian \(C\) and arbitrary \(f:X\to Y\), \(g:Y\to Z\),
\(\ker f\to\ker(f;g)\to\ker g\) is exact, transported from the native first row.

Source: derived here.
-/
theorem normCompositeKernelRow_exact (f : X ⟶ Y) (g : Y ⟶ Z) :
    (normCompositeKernelRow f g).Exact :=
  ShortComplex.exact_of_iso (normFactorizationKernelRowIso f g)
    (normFactorizationSnakeInput f g).L₀_exact

/-- **Exactness at the actual second-factor kernel.**
For abelian \(C\) and arbitrary \(f:X\to Y\), \(g:Y\to Z\),
\(\ker(f;g)\to\ker g\xrightarrow{\iota_g;\pi_f}\operatorname{coker}f\) is exact.
The original native connecting primitive supplies the middle map.

Source: derived here.
-/
theorem normCompositeFirstObstructionRow_exact (f : X ⟶ Y) (g : Y ⟶ Z) :
    (normCompositeFirstObstructionRow f g).Exact :=
  ShortComplex.exact_of_iso (normFactorizationFirstObstructionRowIso f g)
    (normFactorizationSnakeInput f g).L₁'_exact

/-- **Exactness at the actual first-factor cokernel.**
For abelian \(C\) and arbitrary \(f:X\to Y\), \(g:Y\to Z\),
\(\ker g\xrightarrow{\iota_g;\pi_f}\operatorname{coker}f
\to\operatorname{coker}(f;g)\) is exact, with no factor monicity hypothesis.

Source: derived here.
-/
theorem normCompositeSecondObstructionRow_exact (f : X ⟶ Y) (g : Y ⟶ Z) :
    (normCompositeSecondObstructionRow f g).Exact :=
  ShortComplex.exact_of_iso (normFactorizationSecondObstructionRowIso f g)
    (normFactorizationSnakeInput f g).L₂'_exact

/-- **Exactness at the actual composite cokernel.**
For abelian \(C\) and arbitrary \(f:X\to Y\), \(g:Y\to Z\),
\(\operatorname{coker}f\to\operatorname{coker}(f;g)\to\operatorname{coker}g\)
is exact, transported from the signed native last-row chart.

Source: derived here.
-/
theorem normCompositeCokernelRow_exact (f : X ⟶ Y) (g : Y ⟶ Z) :
    (normCompositeCokernelRow f g).Exact :=
  ShortComplex.exact_of_iso (normFactorizationCokernelRowIso f g)
    (normFactorizationSnakeInput f g).L₃_exact

end CategoryTheory.Abelian
