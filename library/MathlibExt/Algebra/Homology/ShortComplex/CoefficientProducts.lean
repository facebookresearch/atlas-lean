/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels

/-!
# Actual products of coefficient short exact sequences

The product sequence has the original component maps. Products preserve its
kernel assertion in any abelian category with the required products. Surjectivity
of the product quotient is obtained from exact products, expressed by
HasExactLimitsOfShape (Discrete I). A supplied splitting at every component
instead gives an actual product splitting without the exact-product hypothesis.

Neither exactness of a derived outcome nor a splitting of a nonsplit sequence
is assumed. The index and category universes remain independent.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace CategoryTheory.ShortComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
    {I : Type w} [HasProducts.{w} C]

/-- The actual product coefficient sequence, with componentwise original maps. -/
def coefficientPi (S : I → ShortComplex C) : ShortComplex C := by
  let f : (∏ᶜ fun i => (S i).X₁) ⟶ (∏ᶜ fun i => (S i).X₂) :=
    Limits.Pi.map (fun i : I => (S i).f)
  let g : (∏ᶜ fun i => (S i).X₂) ⟶ (∏ᶜ fun i => (S i).X₃) :=
    Limits.Pi.map (fun i : I => (S i).g)
  have hfg : f ≫ g = 0 := by
    change Limits.Pi.map (fun i : I => (S i).f) ≫ Limits.Pi.map (fun i : I => (S i).g) = 0
    rw [Limits.Pi.map_comp_map]
    apply Limits.Pi.hom_ext
    intro i
    simp only [Limits.Pi.map_π, (S i).zero, comp_zero, zero_comp]
  exact ShortComplex.mk f g hfg

/-- The first map of the product sequence, followed by the projection to coordinate `i`, is that
projection followed by the first map of `S i`. -/
@[reassoc]
theorem coefficientPi_f_π (S : I → ShortComplex C) (i : I) :
    (coefficientPi S).f ≫ Limits.Pi.π (fun j => (S j).X₂) i =
      Limits.Pi.π (fun j => (S j).X₁) i ≫ (S i).f := by
  change Limits.Pi.map (fun j : I => (S j).f) ≫ Limits.Pi.π (fun j => (S j).X₂) i = _
  exact Limits.Pi.map_π (fun j : I => (S j).f) i

/-- The second map of the product sequence, followed by the projection to coordinate `i`, is that
projection followed by the second map of `S i`. -/
@[reassoc]
theorem coefficientPi_g_π (S : I → ShortComplex C) (i : I) :
    (coefficientPi S).g ≫ Limits.Pi.π (fun j => (S j).X₃) i =
      Limits.Pi.π (fun j => (S j).X₂) i ≫ (S i).g := by
  change Limits.Pi.map (fun j : I => (S j).g) ≫ Limits.Pi.π (fun j => (S j).X₃) i = _
  exact Limits.Pi.map_π (fun j : I => (S j).g) i

/-- The product injection is the kernel of the original product quotient. -/
def coefficientPiKernel (S : I → ShortComplex C) (hS : ∀ i, (S i).ShortExact) :
    IsLimit (KernelFork.ofι (coefficientPi S).f (coefficientPi S).zero) := by
  letI : ∀ i : I, Mono (S i).f := fun i => (hS i).mono_f
  letI : Mono (coefficientPi S).f := by
    change Mono (Limits.Pi.map (fun i : I => (S i).f))
    exact Limits.Pi.map_mono (fun i : I => (S i).f)
  refine KernelFork.IsLimit.ofι' _ _ ?_
  intro A a ha
  let b : A ⟶ ∏ᶜ fun j => (S j).X₂ := a
  have hb : b ≫ Limits.Pi.map (fun j : I => (S j).g) = 0 := ha
  have hc (i : I) : (b ≫ Limits.Pi.π (fun j => (S j).X₂) i) ≫ (S i).g = 0 := by
    rw [Category.assoc, ← Limits.Pi.map_π (fun j : I => (S j).g) i,
      ← Category.assoc, hb, zero_comp]
  let x (i : I) : A ⟶ (S i).X₁ :=
    (hS i).exact.lift (b ≫ Limits.Pi.π (fun j => (S j).X₂) i) (hc i)
  have hLift : (Limits.Pi.lift x : A ⟶ ∏ᶜ fun j => (S j).X₁) ≫
      Limits.Pi.map (fun j : I => (S j).f) = b := by
    apply Limits.Pi.hom_ext
    intro i
    rw [Category.assoc, Limits.Pi.map_π (fun j : I => (S j).f) i,
      ← Category.assoc, Limits.Pi.lift_comp_π x i]
    exact (hS i).exact.lift_f _ (hc i)
  exact ⟨Limits.Pi.lift x, hLift⟩

/-- Exact products carry the original component epimorphisms to an epimorphism. -/
theorem coefficientPi_epi (S : I → ShortComplex C) (hS : ∀ i, (S i).ShortExact)
    [HasExactLimitsOfShape (Discrete I) C] : Epi (coefficientPi S).g := by
  let X₂ : Discrete I ⥤ C := Discrete.functor (fun i => (S i).X₂)
  let X₃ : Discrete I ⥤ C := Discrete.functor (fun i => (S i).X₃)
  let g : X₂ ⟶ X₃ := Discrete.natTrans (fun i => (S i.as).g)
  letI : Epi g := (NatTrans.epi_iff_epi_app g).2 fun i => by
    change Epi (S i.as).g
    exact (hS i.as).epi_g
  let K : ShortComplex (Discrete I ⥤ C) :=
    ShortComplex.mk (kernel.ι g) g (kernel.condition g)
  have hK : K.ShortExact :=
    { exact := ShortComplex.exact_kernel g
      mono_f := by
        change Mono (kernel.ι g)
        infer_instance
      epi_g := by
        change Epi g
        infer_instance }
  let L := lim (J := Discrete I) (C := C)
  have hImage : Epi (L.map g) := (hK.map_of_exact L).epi_g
  change Epi (Limits.limMap g) at hImage
  change Epi (Limits.Pi.map (fun i : I => (S i).g))
  exact hImage

/-- Exact products and actual component short exactness give the product short exact sequence. -/
theorem coefficientPi_shortExact (S : I → ShortComplex C) (hS : ∀ i, (S i).ShortExact)
    [HasExactLimitsOfShape (Discrete I) C] : (coefficientPi S).ShortExact where
  exact := (coefficientPi S).exact_of_f_is_kernel (coefficientPiKernel S hS)
  mono_f := by
    letI : ∀ i : I, Mono (S i).f := fun i => (hS i).mono_f
    change Mono (Limits.Pi.map (fun i : I => (S i).f))
    exact Limits.Pi.map_mono (fun i : I => (S i).f)
  epi_g := coefficientPi_epi S hS

/-- AB4Star supplies exactly the product-shape exactness required by this coefficient sequence. -/
theorem coefficientPi_shortExact_of_AB4Star (S : I → ShortComplex C)
    (hS : ∀ i, (S i).ShortExact) [AB4StarOfSize.{w} C] : (coefficientPi S).ShortExact :=
  coefficientPi_shortExact S hS

/-- Original component splittings give an explicit product splitting, with no AB4Star input. -/
def coefficientPiSplitting (S : I → ShortComplex C) (s : ∀ i, (S i).Splitting) :
    (coefficientPi S).Splitting where
  r := Limits.Pi.map (fun i => (s i).r)
  s := Limits.Pi.map (fun i => (s i).s)
  f_r := by
    change Limits.Pi.map (fun i : I => (S i).f) ≫ Limits.Pi.map (fun i : I => (s i).r) =
      𝟙 (∏ᶜ fun i => (S i).X₁)
    rw [Limits.Pi.map_comp_map]
    have h : (fun i => (S i).f ≫ (s i).r) = (fun i => 𝟙 (S i).X₁) :=
      funext fun i => (s i).f_r
    rw [h, Limits.Pi.map_id]
  s_g := by
    change Limits.Pi.map (fun i : I => (s i).s) ≫ Limits.Pi.map (fun i : I => (S i).g) =
      𝟙 (∏ᶜ fun i => (S i).X₃)
    rw [Limits.Pi.map_comp_map]
    have h : (fun i => (s i).s ≫ (S i).g) = (fun i => 𝟙 (S i).X₃) :=
      funext fun i => (s i).s_g
    rw [h, Limits.Pi.map_id]
  id := by
    change
      (Limits.Pi.map (fun i : I => (s i).r) ≫ Limits.Pi.map (fun i : I => (S i).f)) +
        (Limits.Pi.map (fun i : I => (S i).g) ≫ Limits.Pi.map (fun i : I => (s i).s)) =
          𝟙 (∏ᶜ fun i => (S i).X₂)
    rw [Limits.Pi.map_comp_map, Limits.Pi.map_comp_map]
    apply Limits.Pi.hom_ext
    intro i
    rw [Preadditive.add_comp, Limits.Pi.map_π, Limits.Pi.map_π,
      ← Preadditive.comp_add, (s i).id, Category.comp_id, Category.id_comp]

/-- The split alternative proves product short exactness without an exact-products hypothesis. -/
theorem coefficientPi_shortExact_of_splitting (S : I → ShortComplex C)
    (s : ∀ i, (S i).Splitting) : (coefficientPi S).ShortExact :=
  (coefficientPiSplitting S s).shortExact

/-- An actual family of coefficient-sequence maps acts by its three original product maps. -/
def coefficientPiMap {S T : I → ShortComplex C} (φ : ∀ i, S i ⟶ T i) :
    coefficientPi S ⟶ coefficientPi T where
  τ₁ := Limits.Pi.map (fun i => (φ i).τ₁)
  τ₂ := Limits.Pi.map (fun i => (φ i).τ₂)
  τ₃ := Limits.Pi.map (fun i => (φ i).τ₃)
  comm₁₂ := by
    change Limits.Pi.map (fun i : I => (φ i).τ₁) ≫ Limits.Pi.map (fun i : I => (T i).f) =
      Limits.Pi.map (fun i : I => (S i).f) ≫ Limits.Pi.map (fun i : I => (φ i).τ₂)
    rw [Limits.Pi.map_comp_map, Limits.Pi.map_comp_map]
    exact congrArg (fun p : ∀ i : I, (S i).X₁ ⟶ (T i).X₂ => Limits.Pi.map p)
      (funext fun i => (φ i).comm₁₂)
  comm₂₃ := by
    change Limits.Pi.map (fun i : I => (φ i).τ₂) ≫ Limits.Pi.map (fun i : I => (T i).g) =
      Limits.Pi.map (fun i : I => (S i).g) ≫ Limits.Pi.map (fun i : I => (φ i).τ₃)
    rw [Limits.Pi.map_comp_map, Limits.Pi.map_comp_map]
    exact congrArg (fun p : ∀ i : I, (S i).X₂ ⟶ (T i).X₃ => Limits.Pi.map p)
      (funext fun i => (φ i).comm₂₃)

/-- On first terms, `coefficientPiMap φ` followed by the projection to coordinate `i` is that
projection followed by the first component of `φ i`. -/
@[reassoc]
theorem coefficientPiMap_τ₁_π {S T : I → ShortComplex C} (φ : ∀ i, S i ⟶ T i) (i : I) :
    (coefficientPiMap φ).τ₁ ≫ Limits.Pi.π (fun j => (T j).X₁) i =
      Limits.Pi.π (fun j => (S j).X₁) i ≫ (φ i).τ₁ := by
  change Limits.Pi.map (fun j : I => (φ j).τ₁) ≫ Limits.Pi.π (fun j => (T j).X₁) i = _
  exact Limits.Pi.map_π (fun j : I => (φ j).τ₁) i

/-- On third terms, `coefficientPiMap φ` followed by the projection to coordinate `i` is that
projection followed by the third component of `φ i`. -/
@[reassoc]
theorem coefficientPiMap_τ₃_π {S T : I → ShortComplex C} (φ : ∀ i, S i ⟶ T i) (i : I) :
    (coefficientPiMap φ).τ₃ ≫ Limits.Pi.π (fun j => (T j).X₃) i =
      Limits.Pi.π (fun j => (S j).X₃) i ≫ (φ i).τ₃ := by
  change Limits.Pi.map (fun j : I => (φ j).τ₃) ≫ Limits.Pi.π (fun j => (T j).X₃) i = _
  exact Limits.Pi.map_π (fun j : I => (φ j).τ₃) i

/-- A family of identity maps induces the identity of the product sequence. -/
@[simp]
theorem coefficientPiMap_id (S : I → ShortComplex C) :
    coefficientPiMap (fun i => 𝟙 (S i)) = 𝟙 (coefficientPi S) := by
  apply ShortComplex.hom_ext
  · exact Limits.Pi.map_id (f := fun i : I => (S i).X₁)
  · exact Limits.Pi.map_id (f := fun i : I => (S i).X₂)
  · exact Limits.Pi.map_id (f := fun i : I => (S i).X₃)

/-- The maps induced on product sequences by `φ` and `ψ` compose to the map induced by the family of
composites. -/
theorem coefficientPiMap_comp {S T U : I → ShortComplex C}
    (φ : ∀ i, S i ⟶ T i) (ψ : ∀ i, T i ⟶ U i) :
    coefficientPiMap φ ≫ coefficientPiMap ψ = coefficientPiMap (fun i => φ i ≫ ψ i) := by
  apply ShortComplex.hom_ext
  · exact Limits.Pi.map_comp_map (fun i : I => (φ i).τ₁) (fun i => (ψ i).τ₁)
  · exact Limits.Pi.map_comp_map (fun i : I => (φ i).τ₂) (fun i => (ψ i).τ₂)
  · exact Limits.Pi.map_comp_map (fun i : I => (φ i).τ₃) (fun i => (ψ i).τ₃)

end CategoryTheory.ShortComplex
