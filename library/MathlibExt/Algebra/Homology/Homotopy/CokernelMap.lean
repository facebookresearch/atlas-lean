/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Homotopies between maps of cokernel complexes

Let `a : K₀ ⟶ K₁` and `b : L₀ ⟶ L₁` be maps of complexes of the same arbitrary shape.
A homotopy between maps `K₁ ⟶ L₁` descends to the native maps `cokernel a ⟶ cokernel b`
when its components, followed by the original projection of `b`, annihilate `a`.

The components are constructed with `cokernel.desc` and the native evaluation comparison.
Their projection equation determines the descended homotopy. Compatible homotopies on the
two pairs of complexes give the annihilation condition. Only preadditivity and finite
colimits are required; the category, morphism and index universes are independent.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace Homotopy

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteColimits C]
variable {I : Type w} {c : ComplexShape I}
variable {K₀ K₁ L₀ L₁ : HomologicalComplex C c}

/-- A graded homotopy component descends through the source cokernel when its composite
with the original target projection annihilates the source map. -/
def cokernelMapComponent (a : K₀ ⟶ K₁) (b : L₀ ⟶ L₁)
    (h : ∀ i j, K₁.X i ⟶ L₁.X j)
    (hzero : ∀ i j, a.f i ≫ h i j ≫ (cokernel.π b).f j = 0)
    (i j : I) : (cokernel a).X i ⟶ (cokernel b).X j :=
  (PreservesCokernel.iso (HomologicalComplex.eval C c i) a).hom ≫
    cokernel.desc ((HomologicalComplex.eval C c i).map a)
      (h i j ≫ (cokernel.π b).f j)
      (by simpa only [HomologicalComplex.eval_map] using hzero i j)

/-- The constructed component retains the original cokernel projections in both degrees. -/
@[reassoc]
theorem cokernelMapComponent_π (a : K₀ ⟶ K₁) (b : L₀ ⟶ L₁)
    (h : ∀ i j, K₁.X i ⟶ L₁.X j)
    (hzero : ∀ i j, a.f i ≫ h i j ≫ (cokernel.π b).f j = 0) (i j : I) :
    (cokernel.π a).f i ≫ cokernelMapComponent a b h hzero i j =
      h i j ≫ (cokernel.π b).f j := by
  change (HomologicalComplex.eval C c i).map (cokernel.π a) ≫
    cokernelMapComponent a b h hzero i j = _
  unfold cokernelMapComponent
  rw [← Category.assoc, PreservesCokernel.π_iso_hom, cokernel.π_desc]

/-- A homotopy descends to the actual native maps between two cokernels. The endpoint maps
are induced by the given commuting squares, rather than supplied on the quotient. -/
def cokernelMapHomotopy (a : K₀ ⟶ K₁) (b : L₀ ⟶ L₁)
    {f₀ g₀ : K₀ ⟶ L₀} {f g : K₁ ⟶ L₁}
    (hf : a ≫ f = f₀ ≫ b) (hg : a ≫ g = g₀ ≫ b) (H : Homotopy f g)
    (hzero : ∀ i j, a.f i ≫ H.hom i j ≫ (cokernel.π b).f j = 0) :
    Homotopy (cokernel.map a b f₀ f hf) (cokernel.map a b g₀ g hg) := by
  let h := cokernelMapComponent a b H.hom hzero
  have hπ : (fun i j => (cokernel.π a).f i ≫ h i j) =
      (fun i j => H.hom i j ≫ (cokernel.π b).f j) := by
    funext i j
    exact cokernelMapComponent_π a b H.hom hzero i j
  refine { hom := h, zero := ?_, comm := ?_ }
  · intro i j hij
    apply (cancel_epi ((cokernel.π a).f i)).mp
    rw [cokernelMapComponent_π, H.zero i j hij, zero_comp, comp_zero]
  · intro i
    have hfπ : cokernel.π a ≫ cokernel.map a b f₀ f hf = f ≫ cokernel.π b :=
      cokernel.π_desc _ _ _
    have hgπ : cokernel.π a ≫ cokernel.map a b g₀ g hg = g ≫ cokernel.π b :=
      cokernel.π_desc _ _ _
    have hfi : (cokernel.π a).f i ≫ (cokernel.map a b f₀ f hf).f i =
        f.f i ≫ (cokernel.π b).f i := by
      simpa only [HomologicalComplex.comp_f] using congrArg (fun t => t.f i) hfπ
    have hgi : (cokernel.π a).f i ≫ (cokernel.map a b g₀ g hg).f i =
        g.f i ≫ (cokernel.π b).f i := by
      simpa only [HomologicalComplex.comp_f] using congrArg (fun t => t.f i) hgπ
    have hd := congrArg (dNext i) hπ
    rw [dNext_comp_left, dNext_comp_right] at hd
    have hp := congrArg (prevD i) hπ
    rw [prevD_comp_left, prevD_comp_right] at hp
    apply (cancel_epi ((cokernel.π a).f i)).mp
    simp only [Preadditive.comp_add, hfi, hgi, hd, hp]
    simpa only [Preadditive.add_comp] using
      congrArg (fun t => t ≫ (cokernel.π b).f i) (H.comm i)

/-- The descended homotopy is characterized degree by degree by the original projections. -/
@[reassoc]
theorem cokernelMapHomotopy_π (a : K₀ ⟶ K₁) (b : L₀ ⟶ L₁)
    {f₀ g₀ : K₀ ⟶ L₀} {f g : K₁ ⟶ L₁}
    (hf : a ≫ f = f₀ ≫ b) (hg : a ≫ g = g₀ ≫ b) (H : Homotopy f g)
    (hzero : ∀ i j, a.f i ≫ H.hom i j ≫ (cokernel.π b).f j = 0) (i j : I) :
    (cokernel.π a).f i ≫ (cokernelMapHomotopy a b hf hg H hzero).hom i j =
      H.hom i j ≫ (cokernel.π b).f j :=
  cokernelMapComponent_π a b H.hom hzero i j

/-- Compatible homotopies on the source and target pairs induce a homotopy between the
native cokernel maps. Compatibility earns the required annihilation of the source map. -/
def cokernelMapHomotopyOfCompatible (a : K₀ ⟶ K₁) (b : L₀ ⟶ L₁)
    {f₀ g₀ : K₀ ⟶ L₀} {f g : K₁ ⟶ L₁}
    (hf : a ≫ f = f₀ ≫ b) (hg : a ≫ g = g₀ ≫ b)
    (H : Homotopy f g) (H₀ : Homotopy f₀ g₀)
    (hcompat : ∀ i j, a.f i ≫ H.hom i j = H₀.hom i j ≫ b.f j) :
    Homotopy (cokernel.map a b f₀ f hf) (cokernel.map a b g₀ g hg) :=
  cokernelMapHomotopy a b hf hg H (by
    intro i j
    have hb : b.f j ≫ (cokernel.π b).f j = 0 := by
      simpa only [HomologicalComplex.comp_f, HomologicalComplex.zero_f] using
        congrArg (fun t => t.f j) (cokernel.condition b)
    rw [← Category.assoc, hcompat i j, Category.assoc, hb, comp_zero])

end Homotopy
