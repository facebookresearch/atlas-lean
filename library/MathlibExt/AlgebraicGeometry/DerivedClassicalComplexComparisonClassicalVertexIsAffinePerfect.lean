/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DerivedOrdinaryComplexModels
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
import MathlibExt.Algebra.Category.FGProjectiveCat.Basic

/-!
# Classical vertices are affine perfect

Let `A` be a commutative `k`-algebra and let `E` be a vertex of the underived moduli space over `A`
of the `k`-linear scalar category. The object of the small étale derived category of `Spec A` given
by the ordinary complex of `A`-modules of `E` is isomorphic to the one associated to a bounded
complex of finitely generated projective `A`-modules.

References for the objects compared: Toën--Vaquié math/0503269v5 §3.1 pp36--37 (not read;
unverified); Stacks 0DLD/0DLE (not read; unverified). Source: derived here.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite AlgebraicGeometry
open DerivedCategory
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.PerfectDGModuleModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.CosimplicialDGMappingModels
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.AlgebraicGeometry.DerivedQCohModuleFamilies
open MathlibExt.AlgebraicGeometry.DerivedDGModuli
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.DerivedOrdinaryComplexModels
open scoped Simplicial

universe v u

attribute [local instance] HasDerivedCategory.standard

namespace MathlibExt.AlgebraicGeometry.ClassicalVertexIsAffinePerfect

/-! ### Retracts of bounded complexes of projective objects -/

section Retract

variable {C : Type u} [Category.{v} C] [Abelian C] {F : ObjectProperty C}

/-- The terms of `K` satisfy `F` and vanish outside `[a, b]`. -/
private structure BoundedIn (F : ObjectProperty C) (K : CochainComplex C ℤ) (a b : ℤ) : Prop where
  prop : ∀ n, F (K.X n)
  isZero : ∀ n, n < a ∨ b < n → IsZero (K.X n)

namespace BoundedIn

variable {K : CochainComplex C ℤ} {a b : ℤ}

private theorem mono (hK : BoundedIn F K a b) {a' b' : ℤ} (h₁ : a' ≤ a) (h₂ : b ≤ b') :
    BoundedIn F K a' b' where
  prop := hK.prop
  isZero n hn := hK.isZero n (by omega)

private theorem shift (hK : BoundedIn F K a b) (m : ℤ) : BoundedIn F (K⟦m⟧) (a - m) (b - m) where
  prop n := hK.prop (n + m)
  isZero n hn := hK.isZero (n + m) (by omega)

private theorem isKProjective (hK : BoundedIn F K a b) (hF : ∀ X, F X → Projective X) :
    K.IsKProjective := by
  have : K.IsStrictlyLE b := (K.isStrictlyLE_iff b).2 fun i hi => hK.isZero i (.inr hi)
  have (n : ℤ) : Projective (K.X n) := hF _ (hK.prop n)
  exact CochainComplex.isKProjective_of_projective K b

private theorem single [F.IsStableUnderRetracts] {Z : C} (hZ : F Z) (b : ℤ) :
    BoundedIn F ((HomologicalComplex.single C (.up ℤ) b).obj Z) b b where
  prop n := by
    by_cases h : n = b
    · subst h
      exact F.prop_of_iso (HomologicalComplex.singleObjXSelf (.up ℤ) n Z).symm hZ
    · exact F.prop_of_retract
        ⟨0, 0, (HomologicalComplex.isZero_single_obj_X _ b Z n h).eq_of_src _ _⟩ hZ
  isZero n hn := HomologicalComplex.isZero_single_obj_X _ b Z n (by omega)

private theorem mappingCone [F.IsStableUnderRetracts] [F.IsClosedUnderBinaryProducts]
    {L : CochainComplex C ℤ} (hK : BoundedIn F K (a + 1) (b + 1)) (hL : BoundedIn F L a b)
    (f : K ⟶ L) : BoundedIn F (CochainComplex.mappingCone f) a b where
  prop n := F.prop_of_iso ((HomologicalComplex.homotopyCofiber.XIsoBiprod f n (n + 1) rfl ≪≫
    biprod.isoProd _ _).symm) (F.prop_prod _ _ (hK.prop _) (hL.prop _))
  isZero n hn := (CochainComplex.mappingCone.isZero_X_iff f n).2
    ⟨hK.isZero _ (by omega), hL.isZero _ hn⟩

end BoundedIn

section TopTerm

variable (K : CochainComplex C ℤ) (b : ℤ) (h : IsZero (K.X (b + 1)))

/-- The inclusion of the term in degree `b` when the next term vanishes. -/
private noncomputable def topTerm : (HomologicalComplex.single C (.up ℤ) b).obj (K.X b) ⟶ K :=
  HomologicalComplex.mkHomFromSingle (𝟙 _) fun k hk => by
    obtain rfl : b + 1 = k := hk
    exact h.eq_of_tgt _ _

private theorem isIso_topTerm_f : IsIso ((topTerm K b h).f b) := by
  rw [topTerm, HomologicalComplex.mkHomFromSingle_f]
  infer_instance

private theorem topTerm_f_eq_zero {n : ℤ} (hn : n ≠ b) : (topTerm K b h).f n = 0 :=
  (HomologicalComplex.isZero_single_obj_X _ b _ n hn).eq_of_src _ _

private theorem mono_topTerm : Mono (topTerm K b h) := by
  refine HomologicalComplex.mono_of_mono_f _ fun n => ?_
  by_cases hn : n = b
  · subst hn
    have := isIso_topTerm_f K n h
    infer_instance
  · exact ⟨fun _ _ _ => (HomologicalComplex.isZero_single_obj_X _ b _ n hn).eq_of_tgt _ _⟩

variable {K b} in
/-- Dividing out the term in the top degree lowers the upper bound by one. -/
private theorem BoundedIn.cokernel_topTerm [F.IsStableUnderRetracts] {a : ℤ}
    (hK : BoundedIn F K a b) : BoundedIn F (cokernel (topTerm K b h)) a (b - 1) := by
  have h₁ (n : ℤ) (hn : n ≠ b) : Nonempty ((cokernel (topTerm K b h)).X n ≅ K.X n) :=
    ⟨PreservesCokernel.iso (HomologicalComplex.eval C (.up ℤ) n) (topTerm K b h) ≪≫
      cokernelIsoOfEq (topTerm_f_eq_zero K b h hn) ≪≫ cokernelZeroIsoTarget⟩
  have h₂ : IsZero ((cokernel (topTerm K b h)).X b) := by
    have : IsIso ((HomologicalComplex.eval C (.up ℤ) b).map (topTerm K b h)) :=
      isIso_topTerm_f K b h
    exact (isZero_cokernel_of_epi _).of_iso
      (PreservesCokernel.iso (HomologicalComplex.eval C (.up ℤ) b) (topTerm K b h))
  constructor
  · intro n
    by_cases hn : n = b
    · subst hn
      exact F.prop_of_retract ⟨0, 0, h₂.eq_of_src _ _⟩ (hK.prop n)
    · exact F.prop_of_iso (h₁ n hn).some.symm (hK.prop n)
  · intro n hn
    by_cases hn' : n = b
    · subst hn'
      exact h₂
    · exact (hK.isZero n (by omega)).of_iso (h₁ n hn').some

end TopTerm

/-- A morphism in the derived category out of a K-projective complex comes from a chain map. -/
private theorem exists_Q_map_eq {K L : CochainComplex C ℤ} [K.IsKProjective]
    (φ : Q.obj K ⟶ Q.obj L) : ∃ f : K ⟶ L, Q.map f = φ := by
  let e := quotientCompQhIso C
  obtain ⟨g, hg⟩ := (CochainComplex.IsKProjective.Qh_map_bijective K _).2
    (e.hom.app K ≫ φ ≫ e.inv.app L)
  obtain ⟨f, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective g
  exact ⟨f, by rw [← NatIso.naturality_1 e f, Functor.comp_map, hg]; simp⟩

private theorem exists_cone_triangle {K L : CochainComplex C ℤ} (f : K ⟶ L) :
    ∃ δ : Q.obj (CochainComplex.mappingCone f) ⟶ (Q.obj K)⟦(1 : ℤ)⟧,
      Triangle.mk (Q.map f) (Q.map (CochainComplex.mappingCone.inr f)) δ ∈
        distTriang (DerivedCategory C) :=
  ⟨_, mappingCone_triangle_distinguished f⟩

private theorem isLE_of_retract {X Y : DerivedCategory C} (r : Retract X Y) (n : ℤ) [Y.IsLE n] :
    X.IsLE n :=
  (TStructure.t.isLE_iff_orthogonal n (n + 1) rfl X).2 fun Z f _ => by
    rw [← Category.id_comp f, ← r.retract, Category.assoc,
      TStructure.t.zero (r.r ≫ f) n (n + 1), comp_zero]

private theorem isGE_of_retract {X Y : DerivedCategory C} (r : Retract X Y) (n : ℤ) [Y.IsGE n] :
    X.IsGE n :=
  (TStructure.t.isGE_iff_orthogonal (n - 1) n (by omega) X).2 fun Z f _ => by
    rw [← Category.comp_id f, ← r.retract, ← Category.assoc,
      TStructure.t.zero (f ≫ r.i) (n - 1) n, zero_comp]

/-- An endomorphism of the third object of a distinguished triangle which is compatible with
the two adjacent morphisms is an isomorphism. -/
private theorem isIso_of_distTriang {X Y Z : DerivedCategory C} {φ : X ⟶ Y} {g : Y ⟶ Z}
    {δ : Z ⟶ X⟦(1 : ℤ)⟧} (hT : Triangle.mk φ g δ ∈ distTriang _) {γ : Z ⟶ Z} (h₁ : g ≫ γ = g)
    (h₂ : γ ≫ δ = δ) : IsIso γ := by
  let ψ : Triangle.mk φ g δ ⟶ Triangle.mk φ g δ :=
    { hom₁ := 𝟙 _
      hom₂ := 𝟙 _
      hom₃ := γ
      comm₂ := by simpa using h₁
      comm₃ := by simpa using h₂.symm }
  exact isIso₃_of_isIso₁₂ ψ hT hT (inferInstanceAs (IsIso (𝟙 X))) (inferInstanceAs (IsIso (𝟙 Y)))

/-- If `X` is a retract of `K` in the derived category, the cofiber of the map to `X` from the term
of `K` in its top degree `b` has no cohomology in degrees at least `b`. -/
private theorem isLE_cofiber {K : CochainComplex C ℤ} {b : ℤ} (h : IsZero (K.X (b + 1)))
    (hL : CochainComplex.IsStrictlyLE (cokernel (topTerm K b h)) (b - 1))
    {X X' : DerivedCategory C} (r : Retract X (Q.obj K)) {g : X ⟶ X'}
    {δ : X' ⟶ (Q.obj ((HomologicalComplex.single C (.up ℤ) b).obj (K.X b)))⟦(1 : ℤ)⟧}
    (hT : Triangle.mk (Q.map (topTerm K b h) ≫ r.r) g δ ∈ distTriang _) : X'.IsLE (b - 1) := by
  let S : ShortComplex (CochainComplex C ℤ) :=
    ShortComplex.mk (topTerm K b h) (cokernel.π _) (cokernel.condition _)
  have hS : S.ShortExact :=
    { exact := S.exact_of_g_is_cokernel (cokernelIsCokernel _)
      mono_f := mono_topTerm K b h
      epi_g := inferInstanceAs (Epi (cokernel.π _)) }
  refine (TStructure.t.isLE_iff_orthogonal (b - 1) b (by omega) X').2 fun Y f _ => ?_
  have h₁ : (Q.map (topTerm K b h) ≫ r.r) ≫ g = 0 := comp_distTriang_mor_zero₁₂ _ hT
  obtain ⟨f', hf'⟩ : ∃ f' : Q.obj (cokernel (topTerm K b h)) ⟶ Y,
      r.r ≫ g ≫ f = Q.map (cokernel.π _) ≫ f' :=
    Triangle.yoneda_exact₂ _ (triangleOfSES_distinguished hS) (r.r ≫ g ≫ f) (by
      change Q.map (topTerm K b h) ≫ r.r ≫ g ≫ f = 0
      rw [← Category.assoc, ← Category.assoc, h₁, zero_comp])
  have : (Q.obj (cokernel (topTerm K b h))).IsLE (b - 1) := inferInstance
  have h₂ : g ≫ f = 0 := by
    rw [← Category.id_comp (g ≫ f), ← r.retract, Category.assoc, hf',
      TStructure.t.zero f' (b - 1) b, comp_zero, comp_zero]
  obtain ⟨f'', hf''⟩ : ∃ f'' : (Q.obj ((HomologicalComplex.single C (.up ℤ) b).obj
      (K.X b)))⟦(1 : ℤ)⟧ ⟶ Y, f = δ ≫ f'' := Triangle.yoneda_exact₃ _ hT f h₂
  have : TStructure.t.IsLE ((Q.obj ((HomologicalComplex.single C (.up ℤ) b).obj
      (K.X b)))⟦(1 : ℤ)⟧) (b - 1) :=
    TStructure.t.isLE_shift _ b 1 (b - 1) (by omega)
  rw [hf'', TStructure.t.zero f'' (b - 1) b, comp_zero]

/-- The object `X` of the derived category is represented by a bounded complex with terms
satisfying `F`. -/
private def HasBoundedModel (F : ObjectProperty C) (X : DerivedCategory C) : Prop :=
  ∃ (N : CochainComplex C ℤ) (a b : ℤ), BoundedIn F N a b ∧ Nonempty (X ≅ Q.obj N)

/-- The middle object of a distinguished triangle has a bounded model when the outer ones do. -/
private theorem hasBoundedModel_of_distTriang [F.IsStableUnderRetracts]
    [F.IsClosedUnderBinaryProducts] (hF : ∀ X, F X → Projective X) {S : CochainComplex C ℤ}
    {a b : ℤ} (hS : BoundedIn F S a b) {X X' : DerivedCategory C} (hX' : HasBoundedModel F X')
    {φ : Q.obj S ⟶ X} {g : X ⟶ X'} {δ : X' ⟶ (Q.obj S)⟦(1 : ℤ)⟧}
    (hT : Triangle.mk φ g δ ∈ distTriang _) : HasBoundedModel F X := by
  obtain ⟨N, a', b', hN, ⟨e⟩⟩ := hX'
  have hN' := hN.shift (-1)
  have := hN'.isKProjective hF
  obtain ⟨ψ, ε, hT'⟩ : ∃ (ψ : X'⟦(-1 : ℤ)⟧ ⟶ Q.obj S) (ε : X ⟶ X'⟦(-1 : ℤ)⟧⟦(1 : ℤ)⟧),
      Triangle.mk ψ φ ε ∈ distTriang _ := ⟨_, _, inv_rot_of_distTriang _ hT⟩
  let e₁ : X'⟦(-1 : ℤ)⟧ ≅ Q.obj (N⟦(-1 : ℤ)⟧) :=
    (shiftFunctor (DerivedCategory C) (-1 : ℤ)).mapIso e ≪≫ (Q.commShiftIso (-1 : ℤ)).symm.app N
  obtain ⟨f, hf⟩ := exists_Q_map_eq (L := S) (e₁.inv ≫ ψ)
  obtain ⟨ε', hf'⟩ := exists_cone_triangle f
  exact ⟨CochainComplex.mappingCone f, min a' a, max b' b,
    (hN'.mono (by omega) (by omega)).mappingCone (hS.mono (by omega) (by omega)) f,
    ⟨Triangle.π₃.mapIso (isoTriangleOfIso₁₂ _ _ hT' hf' e₁ (Iso.refl _) (by simp [hf]))⟩⟩

/-- A retract in the derived category of a bounded complex, with terms in a class of projective
objects closed under retracts and binary products, is isomorphic to such a complex. -/
private theorem hasBoundedModel_of_retract [F.IsStableUnderRetracts]
    [F.IsClosedUnderBinaryProducts] (hF : ∀ X, F X → Projective X) (a : ℤ) (n : ℕ) :
    ∀ (K : CochainComplex C ℤ), BoundedIn F K a (a + n) → ∀ X : DerivedCategory C,
      Retract X (Q.obj K) → HasBoundedModel F X := by
  induction n with
  | zero =>
    intro K hK X r
    have : K.IsStrictlyGE a := (K.isStrictlyGE_iff a).2 fun i hi => hK.isZero i (.inl hi)
    have : K.IsStrictlyLE a :=
      (K.isStrictlyLE_iff a).2 fun i hi => hK.isZero i (.inr (by simpa using hi))
    have := isLE_of_retract r a
    have := isGE_of_retract r a
    obtain ⟨Y, ⟨e⟩⟩ := X.exists_iso_singleFunctor_obj_of_isGE_of_isLE a
    obtain ⟨Z, ⟨e'⟩⟩ := CochainComplex.exists_iso_single K a
    have hZ : F Z := F.prop_of_iso ((HomologicalComplex.eval C _ a).mapIso e' ≪≫
      HomologicalComplex.singleObjXSelf (.up ℤ) a Z) (hK.prop a)
    have r' : Retract ((singleFunctor C a).obj Y) ((singleFunctor C a).obj Z) :=
      ((Retract.ofIso e.symm).trans r).trans (Retract.ofIso (Q.mapIso e'))
    have hY : F Y := F.prop_of_retract ⟨(singleFunctor C a).preimage r'.i,
      (singleFunctor C a).preimage r'.r, (singleFunctor C a).map_injective (by simp)⟩ hZ
    exact ⟨_, a, a, .single hY a, ⟨e⟩⟩
  | succ n ih =>
    intro K hK X r
    obtain ⟨b, hb⟩ : ∃ b : ℤ, b = a + (n + 1 : ℕ) := ⟨_, rfl⟩
    rw [← hb] at hK
    push_cast at hb
    have h := hK.isZero (b + 1) (by omega)
    have hS := BoundedIn.single (hK.prop b) b
    have := hS.isKProjective hF
    obtain ⟨X', g, δ, hT⟩ := distinguished_cocone_triangle (Q.map (topTerm K b h) ≫ r.r)
    refine hasBoundedModel_of_distTriang hF hS ?_ hT
    -- The cofiber `X'` is a retract of a mapping cone with the bounds of `K`.
    obtain ⟨f, hf⟩ := exists_Q_map_eq ((Q.map (topTerm K b h) ≫ r.r) ≫ r.i)
    have hK' : BoundedIn F (CochainComplex.mappingCone f) a b :=
      (hS.mono (by omega) (by omega)).mappingCone hK f
    have := hK'.isKProjective hF
    obtain ⟨ε, hT'⟩ := exists_cone_triangle f
    obtain ⟨α, hα, hα'⟩ : ∃ α : X' ⟶ Q.obj (CochainComplex.mappingCone f),
        g ≫ α = r.i ≫ Q.map (CochainComplex.mappingCone.inr f) ∧ δ ≫ (𝟙 _)⟦(1 : ℤ)⟧' = α ≫ ε :=
      complete_distinguished_triangle_morphism _ _ hT hT' (𝟙 _) r.i (by simp [hf])
    obtain ⟨β, hβ, hβ'⟩ : ∃ β : Q.obj (CochainComplex.mappingCone f) ⟶ X',
        Q.map (CochainComplex.mappingCone.inr f) ≫ β = r.r ≫ g ∧ ε ≫ (𝟙 _)⟦(1 : ℤ)⟧' = β ≫ δ :=
      complete_distinguished_triangle_morphism _ _ hT' hT (𝟙 _) r.r (by simp [hf])
    have hαβ : IsIso (α ≫ β) := by
      simp only [CategoryTheory.Functor.map_id, Category.comp_id] at hα' hβ'
      refine isIso_of_distTriang hT ?_ (by rw [Category.assoc, ← hβ', ← hα'])
      rw [← Category.assoc, hα, Category.assoc, hβ, r.retract_assoc]
    -- As `X'` has no cohomology in degree `b`, the retraction factors through the quotient of
    -- the cone by its term in degree `b`.
    have hX' : X'.IsLE (b - 1) := isLE_cofiber h ((CochainComplex.isStrictlyLE_iff _ _).2
      fun i hi => (hK.cokernel_topTerm h).isZero i (.inr hi)) r hT
    obtain ⟨M, hM, ⟨e⟩⟩ := X'.exists_iso_Q_obj_of_isLE (b - 1)
    obtain ⟨s, hs⟩ := exists_Q_map_eq (β ≫ inv (α ≫ β) ≫ e.hom)
    have h' := hK'.isZero (b + 1) (by omega)
    have hs' : topTerm _ b h' ≫ s = 0 :=
      HomologicalComplex.from_single_hom_ext ((M.isZero_of_isStrictlyLE (b - 1) b).eq_of_tgt _ _)
    refine ih _ ((hK'.cokernel_topTerm h').mono le_rfl (by omega)) X'
      ⟨α ≫ Q.map (cokernel.π _), Q.map (cokernel.desc _ s hs') ≫ e.inv, ?_⟩
    rw [Category.assoc, ← Q.map_comp_assoc, cokernel.π_desc, hs, Category.assoc, Category.assoc,
      Iso.hom_inv_id, Category.comp_id, ← Category.assoc, IsIso.hom_inv_id]

end Retract

set_option backward.isDefEq.respectTransparency false

/-! ### Entries of a finite cell -/

section Cells

variable {k : Type u} [CommRing k] {B : DGCat k}

/-- The sum with the single term `x`, in shift zero. -/
private abbrev sumCell (x : B) : DGAdditiveClosure (DGShiftClosure B) := ⟨PUnit, fun _ => ⟨x, 0⟩⟩

/-- The finite cell with the single summand `x`, in shift zero. -/
private noncomputable abbrev rawCell (x : B) : TwistedCells B :=
  DGTwistedObject.ofObj k (sumCell x)

/-- The entry, at the summand `j` of `T`, of a morphism from the cell of `x` to `T`. -/
private noncomputable def entry (T : TwistedCells B) (x : B) (n : ℤ) (j : T.obj.ι) :
    DGHom k n (rawCell x) T →ₗ[k] DGHom k (n + ((T.obj.X j).shift - 0)) x (T.obj.X j).obj where
  toFun v := DGShiftClosure.dgHomEquiv k ⟨x, 0⟩ (T.obj.X j) n (DGAdditiveClosure.dgHomEquiv k
    (sumCell x) T.obj n (DGTwistedObject.dgHomEquiv k (rawCell x) T n v) PUnit.unit j)
  map_add' v w := by rw [map_add, map_add, Pi.add_apply, Pi.add_apply, map_add]
  map_smul' c v := by rw [map_smul, map_smul, Pi.smul_apply, Pi.smul_apply, map_smul]; rfl

private theorem entry_apply (T : TwistedCells B) (x : B) (n : ℤ) (j : T.obj.ι)
    (v : DGHom k n (rawCell x) T) :
    entry T x n j v = DGShiftClosure.dgHomEquiv k ⟨x, 0⟩ (T.obj.X j) n
      (DGAdditiveClosure.dgHomEquiv k (sumCell x) T.obj n
        (DGTwistedObject.dgHomEquiv k (rawCell x) T n v) PUnit.unit j) :=
  rfl

variable {T : TwistedCells B} {x : B} {n : ℤ}

private theorem entry_ext {v w : DGHom k n (rawCell x) T}
    (h : ∀ j, entry T x n j v = entry T x n j w) : v = w := by
  apply (DGTwistedObject.dgHomEquiv k (rawCell x) T n).injective
  refine DGAdditiveClosure.dgHom_ext k fun i j => ?_
  exact (DGShiftClosure.dgHomEquiv k ⟨x, 0⟩ (T.obj.X j) n).injective (h j)

private theorem exists_entry_eq
    (e : ∀ j, DGHom k (n + ((T.obj.X j).shift - 0)) x (T.obj.X j).obj) :
    ∃ v, ∀ j, entry T x n j v = e j := by
  obtain ⟨m, hm⟩ := (DGAdditiveClosure.dgHomEquiv k (sumCell x) T.obj n).surjective
    fun _ j => (DGShiftClosure.dgHomEquiv k ⟨x, 0⟩ (T.obj.X j) n).symm (e j)
  obtain ⟨v, hv⟩ := (DGTwistedObject.dgHomEquiv k (rawCell x) T n).surjective m
  refine ⟨v, fun j => ?_⟩
  rw [entry_apply, hv, hm, LinearEquiv.apply_symm_apply]

/-- A degree-zero endomorphism of `x`, as an endomorphism of the cell of `x`. -/
private noncomputable abbrev rawMap (d : DGHom k 0 x x) : DGHom k 0 (rawCell x) (rawCell x) :=
  (rawCellEmbedding B).dgMap 0 d

private theorem entry_rawMap (d : DGHom k 0 x x) (i : PUnit) :
    entry (rawCell x) x 0 i (rawMap d) = castDeg k (by rw [sub_self, add_zero]) d := by
  have h : rawMap d = DGTwistedObject.embeddingHomEquiv k _ _ 0
      (DGAdditiveClosure.embeddingHomEquiv k _ _ 0 (DGShiftClosure.ιHomEquiv k x x 0 d)) := by
    refine (EnrichedFunctor.comp_dgMap _ _ d).trans ?_
    rw [EnrichedFunctor.comp_dgMap, DGTwistedObject.dgMap_embedding,
      DGAdditiveClosure.dgMap_embedding, DGShiftClosure.dgMap_ι]
    rfl
  rw [entry_apply, h, DGTwistedObject.dgHomEquiv_embeddingHomEquiv,
    DGAdditiveClosure.dgHomEquiv_embeddingHomEquiv, DGShiftClosure.dgHomEquiv_ιHomEquiv,
    castDeg_def]

/-- Precomposition with a degree-zero endomorphism of `x` acts on each entry. -/
private theorem entry_dgComp (d : DGHom k 0 x x) (v : DGHom k n (rawCell x) T) (j : T.obj.ι) :
    entry T x n j (dgComp k (rawMap d) v (zero_add n)) =
      dgComp k d (entry T x n j v) (zero_add _) := by
  rw [entry_apply, DGTwistedObject.dgHomEquiv_dgComp, DGAdditiveClosure.dgHomEquiv_dgComp,
    Fintype.sum_unique, DGShiftClosure.dgHomEquiv_dgComp]
  have h := entry_rawMap d default
  rw [entry_apply] at h
  rw [h]
  have hs : (((T.obj.X j).shift - ((rawCell x).obj.X default).shift) *
      (0 + (((rawCell x).obj.X default).shift - (⟨x, 0⟩ : DGShiftClosure B).shift))).negOnePow
        = 1 := by
    change (((T.obj.X j).shift - 0) * (0 + (0 - 0 : ℤ))).negOnePow = 1
    simp
  rw [hs, one_smul]
  exact (castDeg_dgComp k _ rfl d _ _).trans (castDeg_self k rfl _)

/-- The action on a finite cell module is precomposition. -/
private theorem cochainEval_cellModule (P : FiniteCellDG B) (d : DGHom k 0 x x)
    (v : ((cellModule P).toEnrichedFunctor.obj (op x)).X n) :
    cochainEval k v 0 n (add_zero n)
      ((cellModule P).toEnrichedFunctor.dgMap 0 (X := op x) (Y := op x) d) =
        dgComp k (rawMap d) (v : DGHom k n (rawCell x) P.obj) (zero_add n) := by
  have h : (cellModule P).toEnrichedFunctor.dgMap 0 (X := op x) (Y := op x) d =
      dgPrecomp k P 0 ((cellEmbedding B).dgMap 0 d) := by
    refine (EnrichedFunctor.comp_dgMap _ _ _).trans ?_
    rw [EnrichedFunctor.op_dgMap]
    exact dgRepresentable_dgMap k P _
  have h' : (cellEmbedding B).dgMap 0 d = rawMap d :=
    (EnrichedFunctor.dgMap_apply _ _).trans
      ((rawCellEmbedding B).dgMap_apply (X := x) (Y := x) d).symm
  rw [h, cochainEval_apply]
  refine (dgPrecomp_v k P _ n n _ _).trans ?_
  rw [DGFullSubcategory.dgComp_eq, h']

end Cells

/-! ### Ordinary complexes of coefficient modules -/

section Realization

variable {k : Type u} [CommRing k] {N : ShuffleAlgebraFunctor k} {A : CommAlgCat.{u} k}
  {C : OrdinaryCoefficientSource N A} (V : OrdinaryModuleSource C)

/-- The ordinary complex functor sends weak equivalences to quasi-isomorphisms. -/
private theorem isInvertedBy_realization :
    (moduleWeakEquivalences (k := k) (C := coefficientCategory N (ordinaryAlgebras.obj A))
      (fun y => canonicalEvaluation y)).IsInvertedBy (V.functor ⋙ Q) := by
  intro M M' f hf
  let ev := moduleEvaluationFunctor (k := k) (C := coefficientCategory N (ordinaryAlgebras.obj A))
    (op PUnit.unit)
  have h₁ : QuasiIso (ev.map f) := hf (op PUnit.unit)
  have h₂ : (V.functor ⋙ (ModuleCat.restrictScalars (algebraMap k A)).mapHomologicalComplex
      (.up ℤ)).map f = V.underlyingIso.hom.app M ≫ ev.map f ≫ V.underlyingIso.inv.app M' := by
    rw [← Category.assoc, ← V.underlyingIso.hom.naturality, Category.assoc,
      Iso.hom_inv_id_app, Category.comp_id]
  have h₃ : QuasiIso (((ModuleCat.restrictScalars (algebraMap k A)).mapHomologicalComplex
      (.up ℤ)).map (V.functor.map f)) := by
    change QuasiIso ((V.functor ⋙ (ModuleCat.restrictScalars
      (algebraMap k A)).mapHomologicalComplex (.up ℤ)).map f)
    rw [h₂]
    infer_instance
  have h₄ : QuasiIso (V.functor.map f) :=
    (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ _).1 h₃
  change IsIso (Q.map (V.functor.map f))
  infer_instance

/-- The ordinary complex of a perfect module is a retract, in the derived category, of the
ordinary complex of a finite cell module. -/
private theorem exists_retract_cellModule
    {M : RightModule k (coefficientCategory N (ordinaryAlgebras.obj A))}
    (hM : IsPerfectModule _ M) :
    ∃ P : FiniteCellDG (coefficientCategory N (ordinaryAlgebras.obj A)),
      Nonempty (Retract (Q.obj (V.functor.obj M)) (Q.obj (V.functor.obj (cellModule P)))) := by
  obtain ⟨P, i, r, h⟩ := hM
  let G := Localization.Construction.lift _ (isInvertedBy_realization V)
  exact ⟨P, ⟨(⟨i, r, h⟩ : Retract _ _).map G⟩⟩

variable (P : FiniteCellDG (coefficientCategory N (ordinaryAlgebras.obj A)))

/-- The unique object of the coefficient category. -/
private abbrev pt (N : ShuffleAlgebraFunctor k) (A : CommAlgCat.{u} k) :
    coefficientCategory N (ordinaryAlgebras.obj A) := PUnit.unit

/-- The entry, at the summand `j` of `P`, of an element of the ordinary complex of its module. -/
private noncomputable def ordinaryEntry (n : ℤ) (j : P.obj.obj.ι) :
    (V.functor.obj (cellModule P)).X n →+
      DGHom k (n + ((P.obj.obj.X j).shift - 0)) (pt N A) (P.obj.obj.X j).obj :=
  (entry P.obj (pt N A) n j).toAddMonoidHom.comp
    ((V.underlyingIso.hom.app (cellModule P)).f n).hom.toAddMonoidHom

private theorem ordinaryEntry_smul (n : ℤ) (j : P.obj.obj.ι) (a : A)
    (v : (V.functor.obj (cellModule P)).X n) :
    ordinaryEntry V P n j (a • v) =
      dgComp k (X := pt N A) (Y := pt N A) (C.degreeZero.symm a) (ordinaryEntry V P n j v)
        (zero_add _) :=
  (congrArg (entry P.obj (pt N A) n j) ((V.action (cellModule P) n a v).trans
    (cochainEval_cellModule P (x := pt N A) _ _))).trans (entry_dgComp _ _ j)

private theorem ordinaryEntry_ext {n : ℤ} {v w : (V.functor.obj (cellModule P)).X n}
    (h : ∀ j, ordinaryEntry V P n j v = ordinaryEntry V P n j w) : v = w := by
  have h' : ((V.underlyingIso.hom.app (cellModule P)).f n).hom v =
      ((V.underlyingIso.hom.app (cellModule P)).f n).hom w := entry_ext h
  exact (ConcreteCategory.bijective_of_isIso
    ((V.underlyingIso.hom.app (cellModule P)).f n)).1 h'

private theorem exists_ordinaryEntry_eq {n : ℤ}
    (e : ∀ j : P.obj.obj.ι, DGHom k (n + ((P.obj.obj.X j).shift - 0)) (pt N A)
      (P.obj.obj.X j).obj) : ∃ v, ∀ j, ordinaryEntry V P n j v = e j := by
  obtain ⟨w, hw⟩ := exists_entry_eq (T := P.obj) (x := pt N A) (n := n) e
  obtain ⟨v, rfl⟩ := (ConcreteCategory.bijective_of_isIso
    ((V.underlyingIso.hom.app (cellModule P)).f n)).2 w
  exact ⟨v, hw⟩

private theorem subsingleton_dgHom (C : OrdinaryCoefficientSource N A) {m : ℤ} (hm : m ≠ 0)
    (x y : coefficientCategory N (ordinaryAlgebras.obj A)) : Subsingleton (DGHom k m x y) :=
  ModuleCat.subsingleton_of_isZero (C.otherDegrees m hm)

/-- The terms of the ordinary complex of a finite cell module are finite and projective. -/
private theorem isFGProjective_cellModule (n : ℤ) :
    ModuleCat.isFGProjective A ((V.functor.obj (cellModule P)).X n) := by
  classical
  let J := {j : P.obj.obj.ι // 0 = n + ((P.obj.obj.X j).shift - 0)}
  -- A summand with shift `-n` contributes the element whose only entry is the identity.
  have hε (j : J) : ∃ v, ∀ i, ordinaryEntry V P n i v =
      Pi.single (M := fun i => DGHom k (n + ((P.obj.obj.X i).shift - 0)) (pt N A)
        (P.obj.obj.X i).obj) j.1 (castDeg k (X := pt N A) (Y := pt N A) j.2 (dgId k (pt N A))) i :=
    exists_ordinaryEntry_eq V P _
  choose ε hε using hε
  have h₁ (a : J → A) (i : J) : ordinaryEntry V P n i.1 (Fintype.linearCombination A ε a) =
      castDeg k (X := pt N A) (Y := pt N A) i.2 (C.degreeZero.symm (a i)) := by
    rw [Fintype.linearCombination_apply, map_sum, Finset.sum_eq_single i]
    · rw [ordinaryEntry_smul, hε, Pi.single_eq_same]
      exact dgComp_castDeg_dgId k (X := pt N A) (Y := pt N A) i.2 _ (zero_add _)
    · intro j _ hj
      rw [ordinaryEntry_smul, hε, Pi.single_eq_of_ne fun h => hj (Subtype.ext h.symm), dgComp_zero]
    · simp
  have h₂ {p q : ℤ} (h : p = q) (d : DGHom k p (pt N A) (pt N A)) :
      castDeg k h.symm (castDeg k h d) = d := by rw [castDeg_castDeg, castDeg_self]
  have h₃ : Function.Bijective (Fintype.linearCombination A ε) := by
    constructor
    · intro a b hab
      funext i
      have h : castDeg k (X := pt N A) (Y := pt N A) i.2 (C.degreeZero.symm (a i)) =
          castDeg k i.2 (C.degreeZero.symm (b i)) := by rw [← h₁, ← h₁, hab]
      exact C.degreeZero.symm.injective (by
        simpa only [h₂] using congrArg (castDeg k (X := pt N A) (Y := pt N A) i.2.symm) h)
    · intro v
      refine ⟨fun i => C.degreeZero (castDeg k (X := pt N A) (Y := pt N A) i.2.symm
        (ordinaryEntry V P n i.1 v)), ordinaryEntry_ext V P fun j => ?_⟩
      by_cases hj : 0 = n + ((P.obj.obj.X j).shift - 0)
      · refine (h₁ _ ⟨j, hj⟩).trans ?_
        rw [LinearEquiv.symm_apply_apply]
        exact h₂ hj.symm _
      · exact (subsingleton_dgHom C (Ne.symm hj) _ _).elim _ _
  exact ⟨Module.Finite.equiv (LinearEquiv.ofBijective _ h₃),
    Module.Projective.of_equiv (LinearEquiv.ofBijective _ h₃)⟩

/-- The ordinary complex of a finite cell module is a bounded complex of finite projective
modules. -/
private theorem exists_boundedIn_cellModule :
    ∃ (a : ℤ) (n : ℕ), BoundedIn (ModuleCat.isFGProjective A) (V.functor.obj (cellModule P))
      a (a + n) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ j, (P.obj.obj.X j).shift.natAbs ≤ m :=
    ⟨Finset.univ.sup fun j => (P.obj.obj.X j).shift.natAbs, fun j =>
      Finset.le_sup (f := fun j => (P.obj.obj.X j).shift.natAbs) (Finset.mem_univ j)⟩
  refine ⟨-m, 2 * m, isFGProjective_cellModule V P, fun n hn => ?_⟩
  refine ModuleCat.isZero_of_iff_subsingleton.2 ⟨fun v w => ordinaryEntry_ext V P fun j => ?_⟩
  have := hm j
  exact (subsingleton_dgHom C (by omega) _ _).elim _ _

end Realization

private theorem projective_of_isFGProjective {R : Type u} [Ring R] (X : ModuleCat.{u} R)
    (hX : ModuleCat.isFGProjective R X) : Projective X :=
  have := hX.2
  X.projective_of_categoryTheory_projective

end MathlibExt.AlgebraicGeometry.ClassicalVertexIsAffinePerfect

open MathlibExt.AlgebraicGeometry.ClassicalVertexIsAffinePerfect

/-- A native coefficient-perfect vertex yields an actual bounded projective affine presentation. -/
public theorem classical_vertex_is_affine_perfect (k : Type u) [CommRing k]
    (N : ShuffleAlgebraFunctor k) (S : AffineScalarSystem N)
    (R : DGFrame k (oppositeCategory (scalarCategory k))) (r : ScalarFramePoint R)
    (P : StrictPerfectSystem N S) (A : CommAlgCat.{u} k)
    (C : OrdinaryCoefficientSource N A) (V : OrdinaryModuleSource C)
    (O : ∀ X : Scheme.{u}, EtaleStructureSource X)
    (J : AffineEtaleModuleSource O (ordinaryRing A))
    (E : ((underivedModuliFunctor R P).obj A) _⦋0⦌) :
  IsAffinePerfect J (vertexEtaleDerived r P A V J E) := by
  obtain ⟨T, ⟨ρ⟩⟩ := exists_retract_cellModule V
    ((P.realization (ordinaryAlgebras.obj A)).obj (E.obj r.point)).property.2
  obtain ⟨a, n, hT⟩ := exists_boundedIn_cellModule V T
  obtain ⟨K, a', b', hK, ⟨e⟩⟩ := hasBoundedModel_of_retract
    projective_of_isFGProjective a n _ hT _ ρ
  exact ⟨⟨K, a', b', hK.isZero, fun n => (hK.prop n).1, fun n => (hK.prop n).2⟩,
    ⟨J.functor.mapDerivedCategoryFactors.symm.app _ ≪≫ J.functor.mapDerivedCategory.mapIso e ≪≫
      J.functor.mapDerivedCategoryFactors.app _⟩⟩
