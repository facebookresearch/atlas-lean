/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.CochainShortComplexFlip
public import MathlibExt.Algebra.Homology.ShortComplex.ExactComponents
public import MathlibExt.Algebra.Homology.CochainCoaugmentationExact

/-!
# Coaugmentation of a cochain complex of short complexes

In an abelian category, three coaugmentations of nonnegative cochain
complexes over a short complex, with commuting degree-zero squares,
give a single coaugmentation into the transposed cochain complex of
short complexes. Monomorphic degree-zero components make the degree-zero
diagram map mono, and a quasi-isomorphism in degree zero for each coaugmentation
makes its first row exact. A quasi-isomorphism in degree `n + 1` for each
coaugmentation makes the row through degree `n + 1` exact in the category of short
complexes; full quasi-isomorphisms give all positive rows as a special case.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
universe u v
open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {S : ShortComplex C} {P : ShortComplex (CochainComplex C ℕ)}
variable (ι₁ : (CochainComplex.single₀ C).obj S.X₁ ⟶ P.X₁)
  (ι₂ : (CochainComplex.single₀ C).obj S.X₂ ⟶ P.X₂)
  (ι₃ : (CochainComplex.single₀ C).obj S.X₃ ⟶ P.X₃)
  (hf : ι₁.f 0 ≫ P.f.f 0 = S.f ≫ ι₂.f 0)
  (hg : ι₂.f 0 ≫ P.g.f 0 = S.g ≫ ι₃.f 0)

/-- In an abelian category `C`, let `S : X₁ → X₂ → X₃` be a
short complex and `P₁ → P₂ → P₃` a short complex of nonnegative
cochain complexes. Choose coaugmentations `ι_k : X_k[0] → P_k`
whose degree-zero squares commute with both sequence maps. The three degree-zero components give a
morphism from `S`
to the degree-zero row of the transposed cochain complex of
short complexes. -/
def cochainFlipCoaugmentationZero : S ⟶ P.flip.X 0 :=
  ShortComplex.homMk (ι₁.f 0) (ι₂.f 0) (ι₃.f 0) hf hg

/-- In an abelian category `C`, let `S : X₁ → X₂ → X₃` be a
short complex and `P₁ → P₂ → P₃` a short complex of nonnegative
cochain complexes. Choose coaugmentations `ι_k : X_k[0] → P_k`
whose degree-zero squares commute with both sequence maps. The three closed coaugmentation maps
combine into a
cochain map `S[0] → P.flip` in the category of short complexes. -/
def cochainFlipCoaugmentation :
    (CochainComplex.single₀ (ShortComplex C)).obj S ⟶ P.flip :=
  (CochainComplex.fromSingle₀Equiv P.flip S).symm
    ⟨cochainFlipCoaugmentationZero ι₁ ι₂ ι₃ hf hg, by
      apply ShortComplex.hom_ext
      · exact (CochainComplex.fromSingle₀Equiv P.X₁ S.X₁ ι₁).property
      · exact (CochainComplex.fromSingle₀Equiv P.X₂ S.X₂ ι₂).property
      · exact (CochainComplex.fromSingle₀Equiv P.X₃ S.X₃ ι₃).property⟩

/-- In an abelian category `C`, let `S : X₁ → X₂ → X₃` be a
short complex and `P₁ → P₂ → P₃` a short complex of nonnegative
cochain complexes. Choose coaugmentations `ι_k : X_k[0] → P_k`
whose degree-zero squares commute with both sequence maps. The degree-zero component of the
combined coaugmentation
is the diagram map with components `ι₁⁰,ι₂⁰,ι₃⁰`. -/
theorem cochainFlipCoaugmentation_f_zero :
    (cochainFlipCoaugmentation ι₁ ι₂ ι₃ hf hg).f 0 =
      cochainFlipCoaugmentationZero ι₁ ι₂ ι₃ hf hg :=
  CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

/-- In an abelian category `C`, let `S : X₁ → X₂ → X₃` be a
short complex and `P₁ → P₂ → P₃` a short complex of nonnegative
cochain complexes. Choose coaugmentations `ι_k : X_k[0] → P_k`
whose degree-zero squares commute with both sequence maps. If every degree-zero
component `ι_k⁰` is mono, the degree-zero
coaugmentation `S → P.flip⁰` is mono in `ShortComplex C`. This holds in particular when
every `ι_k` is a quasi-isomorphism in degree zero. -/
theorem cochainFlipCoaugmentation_mono [Mono (ι₁.f 0)] [Mono (ι₂.f 0)] [Mono (ι₃.f 0)] :
    Mono ((cochainFlipCoaugmentation ι₁ ι₂ ι₃ hf hg).f 0) := by
  rw [cochainFlipCoaugmentation_f_zero]
  exact @mono_of_components C _ _ S (P.flip.X 0)
    (cochainFlipCoaugmentationZero ι₁ ι₂ ι₃ hf hg) ‹_› ‹_› ‹_›

/-- In an abelian category `C`, let `S : X₁ → X₂ → X₃` be a
short complex and `P₁ → P₂ → P₃` a short complex of nonnegative
cochain complexes. Choose coaugmentations `ι_k : X_k[0] → P_k`
whose degree-zero squares commute with both sequence maps. If every `ι_k` is a
quasi-isomorphism in degree zero, the first row
`S → P.flip⁰ → P.flip¹` is exact in `ShortComplex C`. -/
theorem cochainFlipCoaugmentation_exact [_root_.QuasiIsoAt ι₁ 0] [_root_.QuasiIsoAt ι₂ 0]
    [_root_.QuasiIsoAt ι₃ 0] :
    (ShortComplex.mk ((cochainFlipCoaugmentation ι₁ ι₂ ι₃ hf hg).f 0)
      (P.flip.d 0 1)
      (by rw [HomologicalComplex.Hom.comm, HomologicalComplex.single_obj_d, zero_comp])).Exact := by
  simp only [cochainFlipCoaugmentation_f_zero]
  exact exact_of_components _
    (CochainComplex.coaugmentation_exact_and_mono ι₁).1
    (CochainComplex.coaugmentation_exact_and_mono ι₂).1
    (CochainComplex.coaugmentation_exact_and_mono ι₃).1

omit hf hg in
/-- In an abelian category `C`, let `S : X₁ → X₂ → X₃` be a
short complex and `P₁ → P₂ → P₃` a short complex of nonnegative
cochain complexes. Choose coaugmentations `ι_k : X_k[0] → P_k` and `n : ℕ`. If every
`ι_k` is a quasi-isomorphism in degree `n + 1`, the row
`P.flipⁿ → P.flip^(n+1) → P.flip^(n+2)` is exact at its middle
object in `ShortComplex C`. If every `ι_k` is a quasi-isomorphism, this holds for every `n`
as a special case. -/
theorem cochainFlip_exact_succ (n : ℕ) [_root_.QuasiIsoAt ι₁ (n + 1)]
    [_root_.QuasiIsoAt ι₂ (n + 1)] [_root_.QuasiIsoAt ι₃ (n + 1)] :
    (ShortComplex.mk (P.flip.d n (n + 1)) (P.flip.d (n + 1) (n + 2))
      (P.flip.d_comp_d n (n + 1) (n + 2))).Exact := by
  have hrow : ∀ {X : C} {I : CochainComplex C ℕ} (ι : (CochainComplex.single₀ C).obj X ⟶ I)
      [_root_.QuasiIsoAt ι (n + 1)],
      (ShortComplex.mk (I.d n (n + 1)) (I.d (n + 1) (n + 2))
        (I.d_comp_d n (n + 1) (n + 2))).Exact := by
    intro X I ι _
    have hI : I.ExactAt (n + 1) :=
      (_root_.exactAt_iff_of_quasiIsoAt ι (n + 1)).mp
        (CochainComplex.exactAt_succ_single_obj X n)
    exact (HomologicalComplex.exactAt_iff' I n (n + 1) (n + 2) (by simp) (by simp)).mp hI
  exact exact_of_components _ (hrow ι₁) (hrow ι₂) (hrow ι₃)

end CategoryTheory.ShortComplex
