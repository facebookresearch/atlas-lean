/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Authors: @toskua, Avocado
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Monoidal.Comon_
public import MathlibExt.Algebra.Homology.GradedPairing
public import MathlibExt.Algebra.Homology.LinearHomCochainComplex
public import MathlibExt.Algebra.Homology.TensorDifferentialDownNat
public import MathlibExt.Algebra.Homology.LinearYonedaCochainPairing
public import MathlibExt.Algebra.Homology.LinearYonedaCochainPairingAssociativity

/-!
# Core pairings of module Hom cochains

Let R be a commutative ring, K₁, K₂, K₃ nonnegative chain complexes of
R-modules, and M, N, P coefficient modules, all with carriers in universe u.
A chain map Δ : K₃ → K₁ ⊗ K₂ and an R-linear map μ : M ⊗[R] N → P induce
Hom_R(K₁; M)^p ⊗[R] Hom_R(K₂; N)^q → Hom_R(K₃; P)^(p+q).

For cochains φ and ψ, the resulting map is Δ_(p+q) followed by the tensor
descriptor which equals μ ∘ (φ ⊗ ψ) on the (p, q) summand and is zero on
the other summands. The cochain differential is φ ↦ φ ∘ d_K, and the
pairing satisfies d(φ ∪ ψ) = dφ ∪ ψ + (-1)^p φ ∪ dψ.
The indicated total tensor product K₁ ⊗ K₂ is assumed to exist.
-/

open CategoryTheory MonoidalCategory Opposite

noncomputable section

universe u

namespace HomologicalComplex

variable (R : Type u) [CommRing R]
variable {K₁ K₂ K₃ : ChainComplex (ModuleCat.{u} R) ℕ}
variable {M N P : ModuleCat.{u} R}
variable [HasTensor K₁ K₂]

@[simp]
private lemma moduleHom_comp_apply {A B C : ModuleCat.{u} R}
    (f : A ⟶ B) (g : B ⟶ C) (x : A) :
    (f ≫ g).hom x = g.hom (f.hom x) := rfl

@[simp]
private lemma moduleHom_add_apply {A B : ModuleCat.{u} R}
    (f g : A ⟶ B) (x : A) :
    (f + g).hom x = f.hom x + g.hom x := rfl

@[simp]
private lemma moduleHom_zsmul_apply {A B : ModuleCat.{u} R}
    (n : ℤ) (f : A ⟶ B) (x : A) :
    (n • f).hom x = n • f.hom x := rfl

@[simp]
private lemma moduleTensorHom_tmul {A B C D : ModuleCat.{u} R}
    (f : A ⟶ B) (g : C ⟶ D) (x : A) (y : C) :
    (f ⊗ₘ g).hom (x ⊗ₜ[R] y) = f.hom x ⊗ₜ[R] g.hom y := rfl

@[simp]
private lemma moduleLeftComp_apply {A B : ModuleCat.{u} R}
    (G : ModuleCat.{u} R) (f : A ⟶ B) (φ : B ⟶ G) :
    (ModuleCat.ofHom (Linear.leftComp R G f)).hom φ = f ≫ φ := rfl

@[expose]
public noncomputable def linearHomPairingDesc
    (μ : M ⊗ N ⟶ P) (p q : ℕ)
    (φ : K₁.X p ⟶ M) (ψ : K₂.X q ⟶ N) :
    (tensorObj K₁ K₂).X (p + q) ⟶ P :=
  linearYonedaPairingDesc (ModuleCat.{u} R) μ p q φ ψ

/-- Let R be a commutative ring, K₁, K₂, K₃ nonnegative chain complexes of
R-modules with K₁ ⊗ K₂ defined, Δ : K₃ → K₁ ⊗ K₂ a chain map, and
μ : M ⊗[R] N → P an R-linear coefficient pairing. For p, q ∈ ℕ, this is
the R-linear map Hom_R(K₁,p, M) ⊗[R] Hom_R(K₂,q, N) →
Hom_R(K₃,p+q, P). It sends φ ⊗ ψ to Δ_(p+q) followed by the descriptor
μ ∘ (φ ⊗ ψ) on the (p, q) summand and zero on every other summand. -/
@[expose]
public noncomputable def linearHomCochainPair
    (Δ : K₃ ⟶ tensorObj K₁ K₂) (μ : M ⊗ N ⟶ P) (p q : ℕ) :
    ModuleCat.of R (K₁.X p ⟶ M) ⊗ ModuleCat.of R (K₂.X q ⟶ N) ⟶
      ModuleCat.of R (K₃.X (p + q) ⟶ P) :=
  linearYonedaCochainPair R (ModuleCat.{u} R) Δ μ p q

@[simp]
public lemma linearHomCochainPair_tmul
    (Δ : K₃ ⟶ tensorObj K₁ K₂) (μ : M ⊗ N ⟶ P) (p q : ℕ)
    (φ : K₁.X p ⟶ M) (ψ : K₂.X q ⟶ N) :
    (linearHomCochainPair R Δ μ p q).hom (φ ⊗ₜ[R] ψ) =
      Δ.f (p + q) ≫ linearHomPairingDesc R μ p q φ ψ := by
  rw [linearHomCochainPair]
  rfl

@[simp]
lemma linearHomCochainComplex_d_apply
    (K : ChainComplex (ModuleCat.{u} R) ℕ) (G : ModuleCat.{u} R) (n : ℕ)
    (φ : K.X n ⟶ G) :
    (((linearHomCochainComplexFunctor R (ModuleCat.{u} R) G).obj (op K)).d n (n + 1)).hom φ =
      K.d (n + 1) n ≫ φ := rfl

@[simp]
lemma linearHomCochainComplex_d
    (K : ChainComplex (ModuleCat.{u} R) ℕ) (G : ModuleCat.{u} R) (n : ℕ) :
    ((linearHomCochainComplexFunctor R (ModuleCat.{u} R) G).obj (op K)).d n (n + 1) =
      ModuleCat.ofHom (Linear.leftComp R G (K.d (n + 1) n)) := rfl

lemma linearHomCochainComplex_XIsoOfEq_hom_apply
    (K : ChainComplex (ModuleCat.{u} R) ℕ) (G : ModuleCat.{u} R)
    {a b : ℕ} (h : a = b) (φ : K.X a ⟶ G) :
    (((linearHomCochainComplexFunctor R (ModuleCat.{u} R) G).obj (op K)).XIsoOfEq h).hom.hom φ =
      (K.XIsoOfEq h.symm).hom ≫ φ := by
  exact linearYonedaCochainComplex_XIsoOfEq_hom_apply R (ModuleCat.{u} R) K G h φ

@[simp]
lemma linearHomCochainComplex_XIsoOfEq_hom
    (K : ChainComplex (ModuleCat.{u} R) ℕ) (G : ModuleCat.{u} R)
    {a b : ℕ} (h : a = b) :
    (((linearHomCochainComplexFunctor R (ModuleCat.{u} R) G).obj (op K)).XIsoOfEq h).hom =
      ModuleCat.ofHom (Linear.leftComp R G (K.XIsoOfEq h.symm).hom) := by
  subst b
  rfl

@[expose]
public noncomputable def linearHomCochainGradedPairing
    (Δ : K₃ ⟶ tensorObj K₁ K₂) (μ : M ⊗ N ⟶ P) :
    CochainGradedPairing
      ((linearHomCochainComplexFunctor R (ModuleCat.{u} R) M).obj (op K₁))
      ((linearHomCochainComplexFunctor R (ModuleCat.{u} R) N).obj (op K₂))
      ((linearHomCochainComplexFunctor R (ModuleCat.{u} R) P).obj (op K₃)) :=
  linearYonedaCochainGradedPairing R (ModuleCat.{u} R) Δ μ

@[simp]
public lemma linearHomCochainGradedPairing_pair
    (Δ : K₃ ⟶ tensorObj K₁ K₂) (μ : M ⊗ N ⟶ P) (p q : ℕ) :
    (linearHomCochainGradedPairing R Δ μ).pair p q =
      linearHomCochainPair R Δ μ p q := by
  rfl

public theorem linearHomCochainPair_comp
    {L₃ : ChainComplex (ModuleCat.{u} R) ℕ}
    (Δ : K₃ ⟶ tensorObj K₁ K₂) (f₃ : L₃ ⟶ K₃)
    (μ : M ⊗ N ⟶ P) (p q : ℕ) :
    linearHomCochainPair R Δ μ p q ≫
        ((linearHomCochainComplexFunctor R (ModuleCat.{u} R) P).map f₃.op).f (p + q) =
      linearHomCochainPair R (f₃ ≫ Δ) μ p q := by
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro φ ψ
  rfl

public theorem linearHomCochainGradedPairing_pair_comp
    {L₃ : ChainComplex (ModuleCat.{u} R) ℕ}
    (Δ : K₃ ⟶ tensorObj K₁ K₂) (f₃ : L₃ ⟶ K₃)
    (μ : M ⊗ N ⟶ P) (p q : ℕ) :
    (linearHomCochainGradedPairing R Δ μ).pair p q ≫
        ((linearHomCochainComplexFunctor R (ModuleCat.{u} R) P).map f₃.op).f (p + q) =
      (linearHomCochainGradedPairing R (f₃ ≫ Δ) μ).pair p q := by
  rw [linearHomCochainGradedPairing_pair,
    linearHomCochainGradedPairing_pair]
  exact linearHomCochainPair_comp R Δ f₃ μ p q
private lemma monoidalTensorHom_f
    {L₁ L₂ : ChainComplex (ModuleCat.{u} R) ℕ}
    [HasTensor L₁ L₂]
    (f₁ : L₁ ⟶ K₁) (f₂ : L₂ ⟶ K₂) (n : ℕ) :
    (f₁ ⊗ₘ f₂).f n = (tensorHom f₁ f₂).f n := rfl

public lemma linearHomCochainPair_naturality
    {L₁ L₂ L₃ : ChainComplex (ModuleCat.{u} R) ℕ}
    [HasTensor L₁ L₂]
    (ΔK : K₃ ⟶ tensorObj K₁ K₂)
    (ΔL : L₃ ⟶ tensorObj L₁ L₂)
    (f₁ : L₁ ⟶ K₁) (f₂ : L₂ ⟶ K₂) (f₃ : L₃ ⟶ K₃)
    (hΔ : f₃ ≫ ΔK = ΔL ≫ (f₁ ⊗ₘ f₂))
    (μ : M ⊗ N ⟶ P) (p q : ℕ) :
    linearHomCochainPair R ΔK μ p q ≫
        ((linearHomCochainComplexFunctor R (ModuleCat.{u} R) P).map f₃.op).f (p + q) =
      (((linearHomCochainComplexFunctor R (ModuleCat.{u} R) M).map f₁.op).f p ⊗ₘ
          ((linearHomCochainComplexFunctor R (ModuleCat.{u} R) N).map f₂.op).f q) ≫
        linearHomCochainPair R ΔL μ p q := by
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro φ ψ
  change f₃.f (p + q) ≫ ΔK.f (p + q) ≫
      linearHomPairingDesc R μ p q φ ψ =
    ΔL.f (p + q) ≫
      linearHomPairingDesc R μ p q (f₁.f p ≫ φ) (f₂.f q ≫ ψ)
  have hΔn : f₃.f (p + q) ≫ ΔK.f (p + q) =
      ΔL.f (p + q) ≫ (f₁ ⊗ₘ f₂).f (p + q) := by
    simpa only [HomologicalComplex.comp_f] using
      congrArg (fun f => f.f (p + q)) hΔ
  dsimp only [linearHomPairingDesc]
  rw [← Category.assoc, hΔn, monoidalTensorHom_f, Category.assoc,
    linearYonedaPairingDesc_naturality (ModuleCat.{u} R)]

public lemma linearHomCochainGradedPairing_naturality
    {L₁ L₂ L₃ : ChainComplex (ModuleCat.{u} R) ℕ}
    [HasTensor L₁ L₂]
    (ΔK : K₃ ⟶ tensorObj K₁ K₂)
    (ΔL : L₃ ⟶ tensorObj L₁ L₂)
    (f₁ : L₁ ⟶ K₁) (f₂ : L₂ ⟶ K₂) (f₃ : L₃ ⟶ K₃)
    (hΔ : f₃ ≫ ΔK = ΔL ≫ (f₁ ⊗ₘ f₂))
    (μ : M ⊗ N ⟶ P) (p q : ℕ) :
    (linearHomCochainGradedPairing R ΔK μ).pair p q ≫
        ((linearHomCochainComplexFunctor R (ModuleCat.{u} R) P).map f₃.op).f (p + q) =
      (((linearHomCochainComplexFunctor R (ModuleCat.{u} R) M).map f₁.op).f p ⊗ₘ
          ((linearHomCochainComplexFunctor R (ModuleCat.{u} R) N).map f₂.op).f q) ≫
        (linearHomCochainGradedPairing R ΔL μ).pair p q := by
  rw [linearHomCochainGradedPairing_pair,
    linearHomCochainGradedPairing_pair]
  exact linearHomCochainPair_naturality R ΔK ΔL f₁ f₂ f₃ hΔ μ p q

public lemma linearHomCochainPair_coefficient_naturality
    {M' N' P' : ModuleCat.{u} R}
    (Δ : K₃ ⟶ tensorObj K₁ K₂)
    (fM : M ⟶ M') (fN : N ⟶ N') (fP : P ⟶ P')
    (μ : M ⊗ N ⟶ P) (μ' : M' ⊗ N' ⟶ P')
    (hμ : (fM ⊗ₘ fN) ≫ μ' = μ ≫ fP)
    (p q : ℕ) :
    linearHomCochainPair R Δ μ p q ≫
        (((linearHomCochainComplexBifunctor R (ModuleCat.{u} R)).map fP).app
          (op K₃)).f (p + q) =
      ((((linearHomCochainComplexBifunctor R (ModuleCat.{u} R)).map fM).app
          (op K₁)).f p ⊗ₘ
        (((linearHomCochainComplexBifunctor R (ModuleCat.{u} R)).map fN).app
          (op K₂)).f q) ≫
        linearHomCochainPair R Δ μ' p q := by
  exact linearYonedaCochainPair_coefficient_naturality R (ModuleCat.{u} R)
    Δ fM fN fP μ μ' hμ p q

public lemma linearHomCochainGradedPairing_coefficient_naturality
    {M' N' P' : ModuleCat.{u} R}
    (Δ : K₃ ⟶ tensorObj K₁ K₂)
    (fM : M ⟶ M') (fN : N ⟶ N') (fP : P ⟶ P')
    (μ : M ⊗ N ⟶ P) (μ' : M' ⊗ N' ⟶ P')
    (hμ : (fM ⊗ₘ fN) ≫ μ' = μ ≫ fP)
    (p q : ℕ) :
    (linearHomCochainGradedPairing R Δ μ).pair p q ≫
        (((linearHomCochainComplexBifunctor R (ModuleCat.{u} R)).map fP).app
          (op K₃)).f (p + q) =
      ((((linearHomCochainComplexBifunctor R (ModuleCat.{u} R)).map fM).app
          (op K₁)).f p ⊗ₘ
        (((linearHomCochainComplexBifunctor R (ModuleCat.{u} R)).map fN).app
          (op K₂)).f q) ≫
        (linearHomCochainGradedPairing R Δ μ').pair p q := by
  rw [linearHomCochainGradedPairing_pair,
    linearHomCochainGradedPairing_pair]
  exact linearHomCochainPair_coefficient_naturality R Δ fM fN fP μ μ' hμ p q

/-- For nonnegative chain complexes K₁, K₂ of modules over a commutative
ring R with a total tensor product, let φ : K₁,p → M, ψ : K₂,q → N and
μ : M ⊗[R] N → P be R-linear maps. On a summand K₁,i ⊗[R] K₂,j with
i + j = p + q, the pairing descriptor is μ ∘ (φ ⊗ ψ) when i = p
(and hence j = q), using the degree identifications, and is zero otherwise. -/
@[reassoc]
public lemma ιTensorObj_comp_linearHomPairingDesc
    {K₁ K₂ : ChainComplex (ModuleCat.{u} R) ℕ} [HasTensor K₁ K₂]
    {M N P : ModuleCat.{u} R}
    (μ : M ⊗ N ⟶ P) (p q i j : ℕ) (hij : i + j = p + q)
    (φ : K₁.X p ⟶ M) (ψ : K₂.X q ⟶ N) :
    ιTensorObj K₁ K₂ i j (p + q) hij ≫
        linearHomPairingDesc R μ p q φ ψ =
      if hi : i = p then
        by
          subst i
          have hj : j = q := Nat.add_left_cancel hij
          subst j
          exact (φ ⊗ₘ ψ) ≫ μ
      else 0 := by
  unfold linearHomPairingDesc linearYonedaPairingDesc
  rw [ιTensorObj_comp_linearYonedaPairingDescOfEq]
  by_cases hi : i = p
  · subst i
    have hj : j = q := Nat.add_left_cancel hij
    subst j
    simp
  · simp [hi]

/-- Let R be a commutative ring, K₁, K₂ nonnegative chain complexes with
a total tensor product, φ : K₁,p → R and f : K₂,q → N R-linear maps.
The descriptor formed from φ and the identity of K₂,q using the left
tensor unitor, followed by f, equals the descriptor formed from φ and f
using the left unitor of N. This equality expresses postcomposition
naturality of scalar multiplication on the selected (p, q) summand. -/
public theorem linearHomPairingDesc_leftUnitor_comp
    {K₁ K₂ : ChainComplex (ModuleCat.{u} R) ℕ}
    {N : ModuleCat.{u} R} [K₁.HasTensor K₂]
    (p q : ℕ) (φ : K₁.X p ⟶ 𝟙_ (ModuleCat.{u} R))
    (f : K₂.X q ⟶ N) :
    linearHomPairingDesc R (λ_ (K₂.X q)).hom p q φ (𝟙 _) ≫ f =
      linearHomPairingDesc R (λ_ N).hom p q φ f := by
  apply mapBifunctor.hom_ext
  intro i j h
  rw [ιTensorObj_comp_linearHomPairingDesc_assoc,
    ιTensorObj_comp_linearHomPairingDesc]
  by_cases hi : i = p
  · subst i
    have hj : j = q := Nat.add_left_cancel h
    subst j
    simp only [dite_eq_left]
    rw [Category.assoc, ← MonoidalCategory.leftUnitor_naturality]
    change (((φ ⊗ₘ 𝟙 _) ≫ (𝟙 _ ⊗ₘ f)) ≫ (λ_ N).hom) = _
    rw [MonoidalCategory.tensorHom_comp_tensorHom]
    simp
  · simp [hi]

end HomologicalComplex
