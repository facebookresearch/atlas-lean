/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.DiagramLemmas.KernelCokernelCompExactness
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# Integral cokernel composition retains multiplication order

The original two-coordinate maps are `f(x,y)=(2x,y)` and `g(x,y)=(x+y,2y)`.
Their ordered composite has a genuine quotient readout to `ZMod 4`. Its cokernel
is not killed by two, while reversing the original maps gives a cokernel killed
by two. The native cokernel-composition row is short exact with a nonzero first
map; no cokernel model or comparison is an input.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace CokernelCompositionIntegralOrder

open CategoryTheory CategoryTheory.Limits

abbrev C := ModuleCat ℤ
abbrev M : C := ModuleCat.of ℤ (ℤ × ℤ)
abbrev Two : C := ModuleCat.of ℤ (ZMod 2)
abbrev Four : C := ModuleCat.of ℤ (ZMod 4)

/-- The original first integer map scales the first coordinate by two. -/
def fLinear : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) where
  toFun x := (2 * x.1, x.2)
  map_add' x y := by apply Prod.ext <;> dsimp <;> ring
  map_smul' n x := by apply Prod.ext <;> dsimp <;> ring

/-- The original second integer map shears the first coordinate and doubles the second. -/
def gLinear : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) where
  toFun x := (x.1 + x.2, 2 * x.2)
  map_add' x y := by apply Prod.ext <;> dsimp <;> ring
  map_smul' n x := by apply Prod.ext <;> dsimp <;> ring

/-- The actual native first module morphism. -/
def f : M ⟶ M := ModuleCat.ofHom fLinear

/-- The actual native second module morphism. -/
def g : M ⟶ M := ModuleCat.ofHom gLinear

/-- The second integer map is monomorphic on the original two-coordinate module. -/
instance g_mono : Mono g := by
  apply (ModuleCat.mono_iff_injective g).2
  rintro ⟨x, y⟩ ⟨x', y'⟩ h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  change x + y = x' + y' at h₁
  change 2 * y = 2 * y' at h₂
  apply Prod.ext <;> omega

/-- The original ordered composites differ at the actual second basis vector. -/
theorem original_composites_ne : f ≫ g ≠ g ≫ f := by
  intro h
  have he := congrArg (fun a : M ⟶ M => (a.hom (0, 1)).1) h
  change (1 : ℤ) = 2 at he
  norm_num at he

/-- The original composite has the actual integer quotient readout `2x+y` modulo four. -/
def fourReadLinear : (ℤ × ℤ) →ₗ[ℤ] ZMod 4 where
  toFun x := x.1 • (2 : ZMod 4) + x.2 • (1 : ZMod 4)
  map_add' x y := by
    change (x.1 + y.1) • (2 : ZMod 4) + (x.2 + y.2) • (1 : ZMod 4) = _
    simp only [add_smul]
    abel
  map_smul' n x := by
    change (n * x.1) • (2 : ZMod 4) + (n * x.2) • (1 : ZMod 4) =
      n • (x.1 • (2 : ZMod 4) + x.2 • (1 : ZMod 4))
    simp only [smul_add, mul_smul]

/-- The actual modulo-four readout of the original integer middle module. -/
def fourRead : M ⟶ Four := ModuleCat.ofHom fourReadLinear

/-- The modulo-four readout kills the original ordered composite. -/
lemma composite_fourRead_zero : (f ≫ g) ≫ fourRead = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  rintro ⟨x, y⟩
  change (2 * x + y) • (2 : ZMod 4) + (2 * y) • (1 : ZMod 4) = 0
  have h₂ : (2 : ZMod 4) = (2 : ℤ) • (1 : ZMod 4) := by norm_num
  rw [h₂]
  calc
    _ = ((2 * x + y) * 2 + 2 * y) • (1 : ZMod 4) := by
      rw [smul_smul, ← add_smul]
    _ = (4 * (x + y)) • (1 : ZMod 4) := by congr 1 <;> ring
    _ = (x + y) • ((4 : ℤ) • (1 : ZMod 4)) := by
      rw [smul_smul]
      congr 1 <;> ring
    _ = 0 := by
      have h4 : (4 : ℤ) • (1 : ZMod 4) = 0 := by decide
      rw [h4, smul_zero]

/-- The native cokernel carries the actual earned modulo-four readout. -/
def compositeFourRead : cokernel (f ≫ g) ⟶ Four :=
  cokernel.desc (f ≫ g) fourRead composite_fourRead_zero

/-- The native quotient projection has the original modulo-four readout. -/
@[reassoc]
lemma compositeFourRead_projection :
    cokernel.π (f ≫ g) ≫ compositeFourRead = fourRead :=
  cokernel.π_desc _ _ _

/-- The original composite cokernel has a nonzero sum of two identity maps. -/
theorem composite_double_identity_ne_zero :
    (𝟙 (cokernel (f ≫ g)) + 𝟙 (cokernel (f ≫ g))) ≠ 0 := by
  intro h
  have hz : cokernel.π (f ≫ g) ≫
      ((𝟙 (cokernel (f ≫ g)) + 𝟙 (cokernel (f ≫ g))) ≫ compositeFourRead) = 0 := by
    rw [h, zero_comp, comp_zero]
  have hr : fourRead + fourRead = 0 := by
    simpa only [Preadditive.add_comp, Category.id_comp, Preadditive.comp_add,
      compositeFourRead_projection] using hz
  have he := congrArg (fun a : M ⟶ Four => a.hom (0, 1)) hr
  change
    ((0 : ℤ) • (2 : ZMod 4) + (1 : ℤ) • (1 : ZMod 4)) +
      ((0 : ℤ) • (2 : ZMod 4) + (1 : ℤ) • (1 : ZMod 4)) = 0 at he
  simp only [zero_smul, one_smul, zero_add] at he
  exact (by decide : (1 : ZMod 4) + (1 : ZMod 4) ≠ 0) he

/-- The integer precomposition that factors twice the identity through the reversed composite. -/
def reverseFactorLinear : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) where
  toFun x := (x.1 - x.2, x.2)
  map_add' x y := by apply Prod.ext <;> dsimp <;> ring
  map_smul' n x := by apply Prod.ext <;> dsimp <;> ring

/-- The actual native precomposition factor for the reversed original maps. -/
def reverseFactor : M ⟶ M := ModuleCat.ofHom reverseFactorLinear

/-- Twice the identity factors through the reversed original composite. -/
lemma reverseFactor_composite : reverseFactor ≫ (g ≫ f) = 𝟙 M + 𝟙 M := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  rintro ⟨x, y⟩
  change (2 * ((x - y) + y), 2 * y) = (x + x, y + y)
  apply Prod.ext <;> ring

/-- Reversing the original maps gives a native cokernel killed by two. -/
theorem reversed_double_identity_zero :
    (𝟙 (cokernel (g ≫ f)) + 𝟙 (cokernel (g ≫ f))) = 0 := by
  have hz : (𝟙 M + 𝟙 M) ≫ cokernel.π (g ≫ f) = 0 := by
    rw [← reverseFactor_composite, Category.assoc, cokernel.condition, comp_zero]
  apply (cancel_epi (cokernel.π (g ≫ f))).mp
  simpa only [Preadditive.comp_add, Preadditive.add_comp, Category.id_comp,
    Category.comp_id, comp_zero] using hz

/-- The two actual cokernel objects cannot be isomorphic after reversing the multiplication order. -/
theorem ordered_cokernels_not_iso :
    ¬ Nonempty (cokernel (f ≫ g) ≅ cokernel (g ≫ f)) := by
  rintro ⟨e⟩
  have hz : e.hom ≫ (𝟙 (cokernel (g ≫ f)) + 𝟙 (cokernel (g ≫ f))) = 0 := by
    rw [reversed_double_identity_zero, comp_zero]
  have hd : (𝟙 (cokernel (f ≫ g)) + 𝟙 (cokernel (f ≫ g))) = 0 := by
    apply (cancel_mono e.hom).mp
    simpa only [Preadditive.comp_add, Preadditive.add_comp, Category.id_comp,
      Category.comp_id, zero_comp] using hz
  exact composite_double_identity_ne_zero hd

/-- The original first cokernel has its actual first-coordinate modulo-two readout. -/
def firstReadLinear : (ℤ × ℤ) →ₗ[ℤ] ZMod 2 where
  toFun x := x.1 • (1 : ZMod 2)
  map_add' x y := by change (x.1 + y.1) • (1 : ZMod 2) = _; simp only [add_smul]
  map_smul' n x := by
    change (n * x.1) • (1 : ZMod 2) = n • (x.1 • (1 : ZMod 2))
    exact mul_smul n x.1 (1 : ZMod 2)

/-- The actual first-coordinate modulo-two module map. -/
def firstRead : M ⟶ Two := ModuleCat.ofHom firstReadLinear

/-- The first-coordinate readout kills the original first map. -/
lemma f_firstRead_zero : f ≫ firstRead = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  rintro ⟨x, y⟩
  change (2 * x) • (1 : ZMod 2) = 0
  calc
    _ = x • ((2 : ℤ) • (1 : ZMod 2)) := by rw [smul_smul]; congr 1 <;> ring
    _ = 0 := by
      have h2 : (2 : ℤ) • (1 : ZMod 2) = 0 := by decide
      rw [h2, smul_zero]

/-- The first native cokernel retains the original modulo-two readout. -/
def firstCokernelRead : cokernel f ⟶ Two := cokernel.desc f firstRead f_firstRead_zero

/-- The original first native cokernel has a nonzero identity. -/
theorem first_cokernel_identity_ne_zero : (𝟙 (cokernel f) : cokernel f ⟶ cokernel f) ≠ 0 := by
  intro h
  have hz : cokernel.π f ≫ (𝟙 (cokernel f) ≫ firstCokernelRead) = 0 := by
    rw [h, zero_comp, comp_zero]
  have hr : firstRead = 0 := by
    simpa only [Category.id_comp, firstCokernelRead, cokernel.π_desc] using hz
  have he := congrArg (fun a : M ⟶ Two => a.hom (1, 0)) hr
  change (1 : ℤ) • (1 : ZMod 2) = 0 at he
  rw [one_smul] at he
  exact (one_ne_zero : (1 : ZMod 2) ≠ 0) he

/-- The actual ordered cokernel-composition row is short exact. -/
theorem original_row_shortExact : (cokernelCompShortComplex f g).ShortExact :=
  cokernelCompShortComplex_shortExact f g

/-- The actual short-exact row has a nonzero original first map. -/
theorem original_row_first_map_ne_zero : (cokernelCompShortComplex f g).f ≠ 0 := by
  intro h
  haveI : Mono (cokernelCompShortComplex f g).f := original_row_shortExact.mono_f
  have hi : (𝟙 (cokernel f) : cokernel f ⟶ cokernel f) = 0 := by
    apply (cancel_mono (cokernelCompShortComplex f g).f).mp
    rw [Category.id_comp, zero_comp]
    exact h
  exact first_cokernel_identity_ne_zero hi

end CokernelCompositionIntegralOrder
