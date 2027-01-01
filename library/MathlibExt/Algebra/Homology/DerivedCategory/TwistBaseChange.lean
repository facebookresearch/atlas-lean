/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.TwistTriangle
public import MathlibExt.Algebra.Homology.DerivedCategory.ExtHomComparison
public import MathlibExt.CategoryTheory.Triangulated.TwistDecomposition
public import MathlibExt.CategoryTheory.Triangulated.SphericalTwist

/-!
# The twist data of an exact kernel functor

The twist functor of an epimorphism of exact functors, together with its evaluation triangle, gives
the data of `MathlibExt.CategoryTheory.Triangulated.SphericalTwist.TwistData` (`mkTwistData`) when
the maps from the shifts of one object satisfy the conditions of a spherical object and every value
of the functor `P` decomposes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory

namespace MathlibExt.TwistTriangle

open KernelFunctor DerivedAdjunction ExtHomComparison
  MathlibExt.CategoryTheory.Triangulated.HomComparison
  MathlibExt.CategoryTheory.Triangulated.SphericalTwist

universe w v u v' u'

noncomputable section

attribute [local instance] HasDerivedCategory.standard

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜]
  {ℬ : Type u'} [Category.{v'} ℬ] [Abelian ℬ] [IsGrothendieckAbelian.{w} ℬ]
  {P₁ P₂ D₀ : 𝒜 ⥤ ℬ} [P₁.Additive] [P₂.Additive] [D₀.Additive]
  [PreservesFiniteLimits P₁] [PreservesFiniteColimits P₁]
  [PreservesFiniteLimits P₂] [PreservesFiniteColimits P₂]
  [PreservesFiniteLimits D₀] [PreservesFiniteColimits D₀]
  {F : ℬ ⥤ 𝒜} [F.Additive] (adj : P₂ ⊣ F)
  {RF : DerivedCategory ℬ ⥤ DerivedCategory 𝒜} [RF.Additive]
  (β : F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q ⟶ DerivedCategory.Q ⋙ RF)
  [hβ : RF.IsRightDerivedFunctor β (HomologicalComplex.quasiIso ℬ (ComplexShape.up ℤ))]
  (O : 𝒜) (l : P₂.obj O ⟶ P₁.obj O)

-- The test map in degree `i`.
abbrev testMap {z₀ : 𝒜} (s : z₀ ⟶ O) (i : ℤ) : ((singleFunctor 𝒜 0).obj z₀)⟦i⟧ ⟶ EE O i :=
  ((singleFunctor 𝒜 0).map s)⟦i⟧'

section
variable {Z₀ z₀ : 𝒜} {Z' : ℬ} {B : Type*} (τ : B → (Z' ⟶ P₁.obj Z₀)) (s : B → (z₀ ⟶ O))
  (α₀ : Z₀ ≅ O) (β₀ : P₂.obj z₀ ≅ Z')
  (hstar : ∀ b, β₀.hom ≫ τ b ≫ P₁.map α₀.hom = P₂.map (s b) ≫ l)

omit [IsGrothendieckAbelian.{w} ℬ] in
include hstar in
lemma test_change (i : ℤ) (b : B) :
    ((P₂.mapDerivedCategory.commShiftIso i).app ((singleFunctor 𝒜 0).obj z₀) ≪≫
      (shiftFunctor _ i).mapIso ((P₂.mapDerivedCategorySingleFunctor 0).app z₀ ≪≫
        (singleFunctor ℬ 0).mapIso β₀)).hom ≫ shiftT P₁.mapDerivedCategory (tauD P₁ τ) i b ≫
          P₁.mapDerivedCategory.map (((shiftFunctor _ i).mapIso
            ((singleFunctor 𝒜 0).mapIso α₀)).hom) =
      P₂.mapDerivedCategory.map (testMap O (s b) i) ≫ lam O l i := by
  have h1 := (P₁.mapDerivedCategory.commShiftIso i).inv.naturality
    ((singleFunctor 𝒜 0).map α₀.hom)
  have h2 := (P₁.mapDerivedCategorySingleFunctor 0).inv.naturality α₀.hom
  have h3 := (P₂.mapDerivedCategory.commShiftIso i).hom.naturality ((singleFunctor 𝒜 0).map (s b))
  have h4 := (P₂.mapDerivedCategorySingleFunctor 0).hom.naturality (s b)
  dsimp at h1 h2 h3 h4 ⊢
  rw [shiftT, lam, reassoc_of% h3, tauD, lam₀]
  simp only [Category.assoc]
  rw [← h1]
  simp only [← Functor.map_comp_assoc, Category.assoc]
  congr 2
  rw [← h2, reassoc_of% h4]
  simp only [← Functor.map_comp_assoc, Category.assoc, hstar]

include hstar in
-- Base change in terms of the scalar maps.
theorem bijective_phi {M : DerivedCategory 𝒜}
    (hM : goodD P₁.mapDerivedCategory (tauD P₁ τ) M) (i : ℤ) :
    Function.Bijective (fun x : B →₀ (EE O i ⟶ M) => x.sum fun b y =>
      testMap O (s b) i ≫ uu adj β O l i ≫ RF.map (P₁.mapDerivedCategory.map y)) := by
  have h1 := bijective_cmp_shift_of_goodD _ _ hM i
  have h2 := bijective_cmp_change P₁.mapDerivedCategory _ _ _
    (test_change O l τ s α₀ β₀ hstar i) h1
  let θ := (adjD adj β).homEquiv (((singleFunctor 𝒜 0).obj z₀)⟦i⟧) (P₁.mapDerivedCategory.obj M)
  have h3 := θ.bijective.comp h2
  convert h3 using 1
  funext x
  change _ = θ (x.sum fun b y => (P₂.mapDerivedCategory.map (testMap O (s b) i) ≫ lam O l i) ≫
    P₁.mapDerivedCategory.map y)
  have hθ : ∀ f g, θ (f + g) = θ f + θ g := fun f g => by
    simp only [θ, Adjunction.homEquiv_unit, Functor.map_add, Preadditive.comp_add]
  rw [Finsupp.sum, Finsupp.sum]
  refine Eq.trans ?_ (map_sum (AddMonoidHom.mk' θ hθ) _ _).symm
  refine Finset.sum_congr rfl fun b _ => ?_
  change _ = θ _
  simp only [θ, uu]
  rw [Category.assoc, Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]

end

section Data

variable (r₁ : P₁ ⟶ D₀) [hr : ∀ M, Epi (r₁.app M)] (r₂ : P₂ ⟶ D₀)
  (J : ObjectProperty (DerivedCategory 𝒜)) (hζ : ∀ N, J N → IsIso ((ζ adj r₂ β).app N))
  [RF.CommShift ℤ] [RF.IsTriangulated]
  {k : Type*} [Field k] [Linear k 𝒜] [Linear k ℬ] [P₁.Linear k] [P₂.Linear k]

-- The scalar maps into the values of `P`.
def phi (m : ℤ) (M : DerivedCategory 𝒜) :
    (EE O m ⟶ M) →ₗ[k] (EE O m ⟶ RF.obj (P₁.mapDerivedCategory.obj M)) where
  toFun e := uu adj β O l m ≫ RF.map (P₁.mapDerivedCategory.map e)
  map_add' e e' := by rw [Functor.map_add, Functor.map_add, Preadditive.comp_add]
  map_smul' c e := by
    rw [Functor.map_smul, linear_of_adj (adjD adj β), Linear.comp_smul]
    rfl

-- The twist data.
def mkTwistData (hl : l ≫ r₁.app O = r₂.app O) (d : ℤ) (hd : d ≠ 0) (hJ : ∀ m, J (EE O m))
    (scalar : ∀ m (f : EE O m ⟶ EE O m), ∃ c : k, f = c • 𝟙 _)
    (ε : ∀ m, EE O m ⟶ EE O (m + d)) (ε_ne : ∀ m, ε m ≠ 0)
    (top : ∀ m (f : EE O m ⟶ EE O (m + d)), ∃ c : k, f = c • ε m)
    (other : ∀ m n (f : EE O m ⟶ EE O n), n ≠ m → n ≠ m + d → f = 0)
    (finite : ∀ M, J M → ∀ m, Module.Finite k (EE O m ⟶ M))
    (left_nondeg : ∀ M, J M → ∀ m (g : M ⟶ EE O (m + d)), (∀ e : EE O m ⟶ M, e ≫ g = 0) → g = 0)
    (right_nondeg : ∀ M, J M → ∀ m (e : EE O m ⟶ M), (∀ g : M ⟶ EE O (m + d), e ≫ g = 0) → e = 0)
    (decomp : ∀ M, J M → ∃ (A : Type) (_ : Fintype A) (n : A → ℤ)
      (e : ∀ a, EE O (n a) ⟶ M) (p : ∀ a, RF.obj (P₁.mapDerivedCategory.obj M) ⟶ EE O (n a)),
      (∑ a, p a ≫ phi (k := k) adj β O l (n a) M (e a) = 𝟙 _) ∧
      (∀ a m (e' : EE O m ⟶ M), m ≠ n a → phi (k := k) adj β O l m M e' ≫ p a = 0) ∧
      (∀ a, phi (k := k) adj β O l (n a) M (e a) ≫ p a = 𝟙 _) ∧
      (∀ a b, a ≠ b → phi (k := k) adj β O l (n a) M (e a) ≫ p b = 0))
    (hcone : ∀ {N Q : DerivedCategory 𝒜} (_ : J N) (_ : J Q) (x : N ⟶ Q),
      ∃ (M : DerivedCategory 𝒜) (_ : J M) (i : M ⟶ N) (h : Q ⟶ M⟦(1 : ℤ)⟧),
        Triangle.mk i x h ∈ distTriang (DerivedCategory 𝒜)) : TwistData k J d where
  E := EE O
  memE := hJ
  shiftE m := ⟨(shiftFunctorAdd' _ m 1 (m + 1) rfl).symm.app _⟩
  d_ne := hd
  scalar := scalar
  ε := ε
  ε_ne := ε_ne
  top := top
  other := other
  finite M := finite M.obj M.property
  left_nondeg M := left_nondeg M.obj M.property
  right_nondeg M := right_nondeg M.obj M.property
  P := PP (P₁ := P₁) (RF := RF) J
  T := TT r₁ (RF := RF) J
  T_add f g := by
    change (TT₀ r₁ (RF := RF)).map (f.hom + g.hom) = _
    rw [Functor.map_add]
    rfl
  c := cc adj r₁ r₂ β J hζ
  η := ηη adj r₁ r₂ β J
  δ := δδ r₁ (RF := RF) J
  dist := dist_twist adj r₁ r₂ β J hζ
  u := uu adj β O l
  u_c m := uu_cc adj r₁ r₂ β J hζ O l hl m (hJ m)
  φ_add m M e e' := (phi (k := k) adj β O l m M.obj).map_add e e'
  φ_smul m M r e := (phi (k := k) adj β O l m M.obj).map_smul r e
  decomp M := by
    obtain ⟨A, hA, n, e, p, h1, h2, h3, h4⟩ := decomp M.obj M.property
    refine ⟨A, hA, n, e, p, h1, fun a m e' hm => ?_, fun a => ?_, fun a b hab => ?_⟩
    · exact (Category.assoc _ _ _).symm.trans (h2 a m e' hm)
    · exact (Category.assoc _ _ _).symm.trans (h3 a)
    · exact (Category.assoc _ _ _).symm.trans (h4 a b hab)
  exact {N Q} x := by
    obtain ⟨M, hM, i, h, hT⟩ := hcone N.property Q.property x.hom
    obtain ⟨h', hT'⟩ := exists_triangle_TT r₁ (RF := RF) hT
    exact ⟨⟨M, hM⟩, ObjectProperty.homMk i, h', hT'⟩

end Data

end

end MathlibExt.TwistTriangle
