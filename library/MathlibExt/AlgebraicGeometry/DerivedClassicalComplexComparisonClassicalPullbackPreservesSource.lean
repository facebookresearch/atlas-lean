/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ClassicalComplexCoefficientMaps
import Mathlib.Algebra.Category.ModuleCat.Presheaf.ColimitFunctor
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.Algebra.Homology.Embedding.StupidTrunc
import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Sites.Point.Skyscraper
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Classical pullback preserves the source conditions

For a map `f : A ⟶ B` of commutative rings, the derived inverse image of small étale module
complexes along `Spec f` preserves the two conditions that cut out the classical complexes fibre:
an isomorphism with the associated sheaf complex of a bounded complex of finite projective modules,
and the vanishing of negative self-Ext after every field-valued base change.

References for the two conditions: Toën--Vaquié math/0503269v5 §3.1 pp36--37 (not read;
unverified); Stacks 0DLD/0DLE (not read; unverified). Source: derived here.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite AlgebraicGeometry
open CochainComplex CochainComplex.HomComplex
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.EtaleComplexesPullbackCoherence
open MathlibExt.AlgebraicGeometry.ClassicalComplexCoefficientMaps
open scoped TensorProduct ZeroObject

universe u v₁ u₁ v₂ u₂

namespace MathlibExt.AlgebraicGeometry.ClassicalPullbackPreservesSource

section

/-! ### Left derived functors on retracts of deformations -/

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]

/-- A left derived functor agrees with the original functor at an object `X` that is, up to
morphisms made invertible, a retract of `θ.obj X` for an endofunctor `θ` over the identity which
turns weak equivalences into morphisms inverted by the localization and by the functor. -/
private theorem isIso_counit_of_section (Q : C ⥤ D) (W : MorphismProperty C) [Q.IsLocalization W]
    (F : C ⥤ E) (T : D ⥤ E) (ε : Q ⋙ T ⟶ F) [T.IsLeftDerivedFunctor ε W]
    (θ : C ⥤ C) (α : θ ⟶ 𝟭 C) (hθ : W.IsInvertedBy (θ ⋙ Q)) (hF : W.IsInvertedBy (θ ⋙ F))
    (X : C) (s : X ⟶ θ.obj X) (h₁ : Q.map (s ≫ α.app X) = 𝟙 _) (h₂ : F.map (s ≫ α.app X) = 𝟙 _) :
    IsIso (ε.app X) := by
  let H : D ⥤ E := Localization.lift (θ ⋙ F) hF Q
  let eH : Q ⋙ H ≅ θ ⋙ F := Localization.fac (θ ⋙ F) hF Q
  let Θ : D ⥤ D := Localization.lift (θ ⋙ Q) hθ Q
  let eΘ : Q ⋙ Θ ≅ θ ⋙ Q := Localization.fac (θ ⋙ Q) hθ Q
  let b : H ⟶ T := T.leftDerivedLift ε W H (eH.hom ≫ Functor.whiskerRight α F ≫ F.leftUnitor.hom)
  have hb (M : C) : b.app (Q.obj M) ≫ ε.app M = eH.hom.app M ≫ F.map (α.app M) := by
    simp [b]
  let : Localization.Lifting Q W (θ ⋙ Q) Θ := ⟨eΘ⟩
  let : Localization.Lifting Q W (θ ⋙ F) H := ⟨eH⟩
  let : Localization.Lifting Q W (θ ⋙ Q ⋙ T) (Θ ⋙ T) :=
    ⟨(Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight eΘ T ≪≫
      Functor.associator _ _ _⟩
  let : Localization.Lifting Q W (Q ⋙ T) T := ⟨Iso.refl _⟩
  have hi (M : C) : (Localization.Lifting.iso Q W (θ ⋙ Q ⋙ T) (Θ ⋙ T)).hom.app M =
      T.map (eΘ.hom.app M) := by
    change 𝟙 _ ≫ T.map (eΘ.hom.app M) ≫ 𝟙 _ = _
    simp
  let a : Θ ⋙ T ⟶ H :=
    Localization.liftNatTrans Q W (θ ⋙ Q ⋙ T) (θ ⋙ F) _ _ (Functor.whiskerLeft θ ε)
  have ha (M : C) : a.app (Q.obj M) = T.map (eΘ.hom.app M) ≫ ε.app (θ.obj M) ≫ eH.inv.app M := by
    simp only [a, Localization.liftNatTrans_app, hi]
    rfl
  let c : Θ ⋙ T ⟶ T :=
    Localization.liftNatTrans Q W (θ ⋙ Q ⋙ T) (Q ⋙ T) _ _
      (Functor.whiskerRight α (Q ⋙ T) ≫ (Q ⋙ T).leftUnitor.hom)
  have hc (M : C) : c.app (Q.obj M) = T.map (eΘ.hom.app M) ≫ T.map (Q.map (α.app M)) := by
    simp only [c, Localization.liftNatTrans_app, hi]
    change T.map (eΘ.hom.app M) ≫ (T.map (Q.map (α.app M)) ≫ 𝟙 _) ≫ 𝟙 _ = _
    simp
  have hab : a ≫ b = c := by
    apply T.leftDerived_ext ε W
    ext M
    have hn := ε.naturality (α.app M)
    dsimp at hn
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Category.assoc, hb, ha, hc,
      Iso.inv_hom_id_app_assoc]
    rw [← hn]
  have hab' : a.app (Q.obj X) ≫ b.app (Q.obj X) = c.app (Q.obj X) := by
    rw [← hab, NatTrans.comp_app]
  rw [ha, hc] at hab'
  have key : ε.app (θ.obj X) ≫ eH.inv.app X ≫ b.app (Q.obj X) = T.map (Q.map (α.app X)) := by
    rw [← cancel_epi (T.map (eΘ.hom.app X))]
    simpa using hab'
  refine ⟨F.map s ≫ eH.inv.app X ≫ b.app (Q.obj X), ?_, ?_⟩
  · have hn := ε.naturality s
    dsimp at hn
    rw [← reassoc_of% hn, key, ← T.map_comp, ← Q.map_comp, h₁, T.map_id]
    rfl
  · rw [Category.assoc, Category.assoc, hb, Iso.inv_hom_id_app_assoc, ← F.map_comp, h₂]

end

section

/-! ### Contraction by functorial cones -/

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  (G : A ⥤ B) [G.Additive]

/-- `X` is contracted by a homotopical functor `E` whose comparison cones are inverted by `G`. -/
private def ConeContractible (X : CochainComplex A ℤ) : Prop :=
  ∃ (E : CochainComplex A ℤ ⥤ CochainComplex A ℤ) (ι : 𝟭 _ ⟶ E),
    (∀ ⦃M M' : CochainComplex A ℤ⦄ (u : M ⟶ M'), QuasiIso u → QuasiIso (E.map u)) ∧
    (∀ ⦃M M' : CochainComplex A ℤ⦄ (u : M ⟶ M'), QuasiIso u →
      QuasiIso ((G.mapHomologicalComplex (.up ℤ)).map
        (mappingCone.map (ι.app M) (ι.app M') u (E.map u) (ι.naturality u).symm))) ∧
    Nonempty (Homotopy (ι.app X) 0)

section triangles

attribute [local instance] HasDerivedCategory.standard

/-- Quasi-isomorphisms after applying `G` are detected on the homotopy category. -/
private theorem quasiIso_map_iff {M M' : CochainComplex A ℤ} (v : M ⟶ M') :
    QuasiIso ((G.mapHomologicalComplex (.up ℤ)).map v) ↔
      IsIso ((G.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh).map
        ((HomotopyCategory.quotient A (.up ℤ)).map v)) := by
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
  exact (NatIso.isIso_map_iff (DerivedCategory.quotientCompQhIso B)
    ((G.mapHomologicalComplex (.up ℤ)).map v)).symm

/-- The middle component of a morphism of distinguished triangles is inverted if the outer two
are. -/
private theorem quasiIso_map_of_triangle {T T' : Triangle (HomotopyCategory A (.up ℤ))}
    (hT : T ∈ distTriang _) (hT' : T' ∈ distTriang _) (f : T ⟶ T')
    (h₁ : IsIso ((G.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh).map f.hom₁))
    (h₃ : IsIso ((G.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh).map f.hom₃)) :
    IsIso ((G.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh).map f.hom₂) := by
  let Ψ := G.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh
  exact isIso₂_of_isIso₁₃ (Ψ.mapTriangle.map f) (Ψ.map_distinguished T hT)
    (Ψ.map_distinguished T' hT') h₁ h₃

end triangles

/-- Commutative squares of commutative squares induce commutative squares of cones. -/
private theorem cone_square {K₁ L₁ K₂ L₂ K₂' L₂' K₃ L₃ : CochainComplex A ℤ} {φ₁ : K₁ ⟶ L₁}
    {φ₂ : K₂ ⟶ L₂} {φ₂' : K₂' ⟶ L₂'} {φ₃ : K₃ ⟶ L₃} {a : K₁ ⟶ K₂} {b : L₁ ⟶ L₂}
    (w : φ₁ ≫ b = a ≫ φ₂) {a' : K₂ ⟶ K₃} {b' : L₂ ⟶ L₃} (w' : φ₂ ≫ b' = a' ≫ φ₃)
    {c : K₁ ⟶ K₂'} {d : L₁ ⟶ L₂'} (v : φ₁ ≫ d = c ≫ φ₂') {c' : K₂' ⟶ K₃} {d' : L₂' ⟶ L₃}
    (v' : φ₂' ≫ d' = c' ≫ φ₃) (h₁ : a ≫ a' = c ≫ c') (h₂ : b ≫ b' = d ≫ d') :
    mappingCone.map φ₁ φ₂ a b w ≫ mappingCone.map φ₂ φ₃ a' b' w' =
      mappingCone.map φ₁ φ₂' c d v ≫ mappingCone.map φ₂' φ₃ c' d' v' := by
  rw [← mappingCone.map_comp, ← mappingCone.map_comp]
  congr 1

/-- The map of composition triangles of cones induced by a commutative ladder. -/
private noncomputable def compTriangleMap {X₁ X₂ X₃ Y₁ Y₂ Y₃ : CochainComplex A ℤ} (f : X₁ ⟶ X₂)
    (g : X₂ ⟶ X₃) (f' : Y₁ ⟶ Y₂) (g' : Y₂ ⟶ Y₃) (a : X₁ ⟶ Y₁) (b : X₂ ⟶ Y₂) (c : X₃ ⟶ Y₃)
    (w₁ : f ≫ b = a ≫ f') (w₂ : g ≫ c = b ≫ g') :
    mappingConeCompTriangle f g ⟶ mappingConeCompTriangle f' g' where
  hom₁ := mappingCone.map f f' a b w₁
  hom₂ := mappingCone.map (f ≫ g) (f' ≫ g') a c (by rw [Category.assoc, w₂, reassoc_of% w₁])
  hom₃ := mappingCone.map g g' b c w₂
  comm₁ := cone_square (by simp) (by rw [Category.assoc, w₂, reassoc_of% w₁]) w₁ (by simp)
    (by simp) w₂
  comm₂ := cone_square (by simp) w₂ (by rw [Category.assoc, w₂, reassoc_of% w₁]) (by simp)
    w₁ (by simp)
  comm₃ := by
    have h₁ : (mappingCone.triangle g).mor₃ ≫ b⟦(1 : ℤ)⟧' =
      mappingCone.map g g' b c w₂ ≫ (mappingCone.triangle g').mor₃ :=
      (mappingCone.triangleMap g g' b c w₂).comm₃
    have h₂ : mappingCone.inr f ≫ mappingCone.map f f' a b w₁ = b ≫ mappingCone.inr f' :=
      (mappingCone.triangleMap f f' a b w₁).comm₂
    dsimp [mappingConeCompTriangle]
    rw [Category.assoc, ← Functor.map_comp, h₂, Functor.map_comp, reassoc_of% h₁]

/-- The map of cones of two composites is a quasi-isomorphism after applying `G` if the maps of
cones of the factors are. -/
private theorem quasiIso_map_cone_comp {X₁ X₂ X₃ Y₁ Y₂ Y₃ : CochainComplex A ℤ} (f : X₁ ⟶ X₂)
    (g : X₂ ⟶ X₃) (f' : Y₁ ⟶ Y₂) (g' : Y₂ ⟶ Y₃) (a : X₁ ⟶ Y₁) (b : X₂ ⟶ Y₂) (c : X₃ ⟶ Y₃)
    (w₁ : f ≫ b = a ≫ f') (w₂ : g ≫ c = b ≫ g') (w : (f ≫ g) ≫ c = a ≫ f' ≫ g')
    (h₁ : QuasiIso ((G.mapHomologicalComplex (.up ℤ)).map (mappingCone.map f f' a b w₁)))
    (h₃ : QuasiIso ((G.mapHomologicalComplex (.up ℤ)).map (mappingCone.map g g' b c w₂))) :
    QuasiIso ((G.mapHomologicalComplex (.up ℤ)).map (mappingCone.map (f ≫ g) (f' ≫ g') a c w)) := by
  rw [quasiIso_map_iff] at h₁ h₃ ⊢
  exact quasiIso_map_of_triangle G
    (HomotopyCategory.mappingConeCompTriangleh_distinguished f g)
    (HomotopyCategory.mappingConeCompTriangleh_distinguished f' g')
    ((HomotopyCategory.quotient A (.up ℤ)).mapTriangle.map
      (compTriangleMap f g f' g' a b c w₁ w₂)) h₁ h₃

/-- Contracted complexes are stable under extensions in the homotopy category. -/
private theorem ConeContractible.of_distinguished {X' X X'' : CochainComplex A ℤ} (i : X' ⟶ X)
    (p : X ⟶ X'')
    (δ : (HomotopyCategory.quotient A (.up ℤ)).obj X'' ⟶
      ((HomotopyCategory.quotient A (.up ℤ)).obj X')⟦(1 : ℤ)⟧)
    (hT : Triangle.mk ((HomotopyCategory.quotient A (.up ℤ)).map i)
      ((HomotopyCategory.quotient A (.up ℤ)).map p) δ ∈ distTriang _)
    (h' : ConeContractible G X') (h'' : ConeContractible G X'') : ConeContractible G X := by
  obtain ⟨E', ι', hE', hG', ⟨H'⟩⟩ := h'
  obtain ⟨E'', ι'', hE'', hG'', ⟨H''⟩⟩ := h''
  refine ⟨E' ⋙ E'', ι' ≫ Functor.whiskerLeft E' ι'', fun M M' u hu ↦ hE'' _ (hE' _ hu),
    fun M M' u hu ↦ ?_, ?_⟩
  · exact quasiIso_map_cone_comp G (ι'.app M) (ι''.app (E'.obj M)) (ι'.app M')
      (ι''.app (E'.obj M')) u (E'.map u) (E''.map (E'.map u)) (ι'.naturality u).symm
      (ι''.naturality (E'.map u)).symm _ (hG' u hu) (hG'' _ (hE' _ hu))
  · have h₀ : (HomotopyCategory.quotient A (.up ℤ)).map i ≫
        (HomotopyCategory.quotient A (.up ℤ)).map (ι'.app X) = 0 := by
      have hn : i ≫ ι'.app X = ι'.app X' ≫ E'.map i := ι'.naturality i
      rw [← Functor.map_comp, hn, Functor.map_comp, HomotopyCategory.eq_of_homotopy _ _ H']
      simp
    obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _ hT _ h₀
    obtain ⟨φ, rfl⟩ := (HomotopyCategory.quotient A (.up ℤ)).map_surjective g
    refine ⟨HomotopyCategory.homotopyOfEq _ _ ?_⟩
    have hn : φ ≫ ι''.app (E'.obj X) = ι''.app X'' ≫ E''.map φ := ι''.naturality φ
    dsimp at hg ⊢
    rw [Functor.map_comp, hg, Category.assoc, ← Functor.map_comp, hn, Functor.map_comp,
      HomotopyCategory.eq_of_homotopy _ _ H'']
    simp

/-- The map of cones induced by two quasi-isomorphisms is a quasi-isomorphism. -/
private theorem quasiIso_cone_map {K₁ L₁ K₂ L₂ : CochainComplex A ℤ} (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂)
    (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂) (w : φ₁ ≫ b = a ≫ φ₂) (ha : QuasiIso a) (hb : QuasiIso b) :
    QuasiIso (mappingCone.map φ₁ φ₂ a b w) := by
  let := HasDerivedCategory.standard A
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso] at ha hb ⊢
  exact isIso₃_of_isIso₁₂ (DerivedCategory.Q.mapTriangle.map (mappingCone.triangleMap φ₁ φ₂ a b w))
    (DerivedCategory.mappingCone_triangle_distinguished φ₁)
    (DerivedCategory.mappingCone_triangle_distinguished φ₂) ha hb

/-- Shifts preserve quasi-isomorphisms after applying `G`. -/
private theorem quasiIso_map_shift {K L : CochainComplex A ℤ} (φ : K ⟶ L) (n : ℤ)
    (h : QuasiIso ((G.mapHomologicalComplex (.up ℤ)).map φ)) :
    QuasiIso ((G.mapHomologicalComplex (.up ℤ)).map (φ⟦n⟧')) := by
  rw [← CochainComplex.quasiIso_shift_iff _ n] at h
  refine (quasiIso_iff_of_arrow_mk_iso _ _ ?_).1 h
  exact Arrow.isoMk (((G.mapHomologicalComplex (.up ℤ)).commShiftIso n).symm.app K)
    (((G.mapHomologicalComplex (.up ℤ)).commShiftIso n).symm.app L)
    (((G.mapHomologicalComplex (.up ℤ)).commShiftIso n).inv.naturality φ).symm

/-- The homotopy equivalence between the cone of the inclusion into a cone and the shifted source
is natural. -/
private theorem rotate_inv_naturality {K₁ L₁ K₂ L₂ : CochainComplex A ℤ} (φ₁ : K₁ ⟶ L₁)
    (φ₂ : K₂ ⟶ L₂) (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂) (w : φ₁ ≫ b = a ≫ φ₂)
    (w' : mappingCone.inr φ₁ ≫ mappingCone.map φ₁ φ₂ a b w = b ≫ mappingCone.inr φ₂) :
    mappingCone.map (mappingCone.inr φ₁) (mappingCone.inr φ₂) b (mappingCone.map φ₁ φ₂ a b w) w' ≫
        (mappingCone.rotateHomotopyEquiv φ₂).inv =
      (mappingCone.rotateHomotopyEquiv φ₁).inv ≫ a⟦(1 : ℤ)⟧' := by
  have h : mappingCone.map φ₁ φ₂ a b w ≫ (mappingCone.triangle φ₂).mor₃ =
    (mappingCone.triangle φ₁).mor₃ ≫ a⟦(1 : ℤ)⟧' :=
    (mappingCone.triangleMap φ₁ φ₂ a b w).comm₃.symm
  generalize mappingCone.map φ₁ φ₂ a b w = m at *
  ext n
  have hn := HomologicalComplex.congr_hom h n
  simp only [HomologicalComplex.comp_f] at hn
  simp [mappingCone.ext_from_iff _ (n + 1) n rfl, mappingCone.rotateHomotopyEquiv,
    mappingCone.map, hn]

/-- The functorial mapping cone of a natural transformation between endofunctors of complexes. -/
private noncomputable def coneFunctor {C : Type*} [Category* C] {E₁ E₂ : C ⥤ CochainComplex A ℤ}
    (τ : E₁ ⟶ E₂) : C ⥤ CochainComplex A ℤ where
  obj M := mappingCone (τ.app M)
  map u := mappingCone.map _ _ (E₁.map u) (E₂.map u) (τ.naturality u).symm
  map_id M := by
    rw [← mappingCone.map_id]
    congr 1 <;> exact CategoryTheory.Functor.map_id _ _
  map_comp u v := by
    rw [← mappingCone.map_comp]
    congr 1 <;> exact Functor.map_comp _ _ _

/-- The projection of a mapping cocone to its source is natural. -/
private theorem fst_naturality {K₁ L₁ K₂ L₂ : CochainComplex A ℤ} (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂)
    (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂) (w : φ₁ ≫ b = a ≫ φ₂) :
    (mappingCone.map φ₁ φ₂ a b w)⟦(-1 : ℤ)⟧' ≫ mappingCocone.fst φ₂ = mappingCocone.fst φ₁ ≫ a := by
  ext n
  have h : ∀ {X : A} (f g : (mappingCone φ₁).X (n + -1) ⟶ X),
      (mappingCone.inl φ₁).v n (n + -1) rfl ≫ f = (mappingCone.inl φ₁).v n (n + -1) rfl ≫ g →
      (mappingCone.inr φ₁).f (n + -1) ≫ f = (mappingCone.inr φ₁).f (n + -1) ≫ g → f = g :=
    fun f g h₁ h₂ ↦ mappingCone.ext_from φ₁ n (n + -1) (by lia) h₁ h₂
  have hf {K L : CochainComplex A ℤ} (φ : K ⟶ L) :
      (mappingCocone.fst φ).f n =
        (mappingCone.fst φ : Cochain (mappingCone φ) K 1).v (n + -1) n (by lia) := by
    simp [mappingCocone.fst,
      Cochain.leftShift_v (n := 1) _ (-1) 0 _ n n (add_zero n) (n + -1) (by lia)]
    rfl
  change (mappingCone.map φ₁ φ₂ a b w).f (n + -1) ≫ (mappingCocone.fst φ₂).f n =
    (mappingCocone.fst φ₁).f n ≫ a.f n
  rw [hf, hf]
  refine h _ _ ?_ ?_
  · refine Eq.trans ?_ (mappingCone.inl_v_fst_v_assoc φ₁ n (n + -1) (by lia) _).symm
    simp [mappingCone.map]
  · refine Eq.trans ?_ (mappingCone.inr_f_fst_v_assoc φ₁ (n + -1) n (by lia) _).symm
    simp [mappingCone.map]

/-- The map of cones of the inclusions into two cones is a quasi-isomorphism after applying `G`
if the map of sources is. -/
private theorem quasiIso_map_rotate {K₁ L₁ K₂ L₂ : CochainComplex A ℤ} (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂)
    (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂) (w : φ₁ ≫ b = a ≫ φ₂)
    (w' : mappingCone.inr φ₁ ≫ mappingCone.map φ₁ φ₂ a b w = b ≫ mappingCone.inr φ₂)
    (ha : QuasiIso ((G.mapHomologicalComplex (.up ℤ)).map a)) :
    QuasiIso ((G.mapHomologicalComplex (.up ℤ)).map (mappingCone.map (mappingCone.inr φ₁)
      (mappingCone.inr φ₂) b (mappingCone.map φ₁ φ₂ a b w) w')) := by
  have hr {K L : CochainComplex A ℤ} (φ : K ⟶ L) : QuasiIso
      ((G.mapHomologicalComplex (.up ℤ)).map (mappingCone.rotateHomotopyEquiv φ).inv) :=
    (G.mapHomotopyEquiv (mappingCone.rotateHomotopyEquiv φ).symm).quasiIso_hom
  have := hr φ₁
  have := hr φ₂
  have := quasiIso_map_shift G _ 1 ha
  rw [← quasiIso_iff_comp_right _ ((G.mapHomologicalComplex (.up ℤ)).map
    (mappingCone.rotateHomotopyEquiv φ₂).inv), ← Functor.map_comp, rotate_inv_naturality,
    Functor.map_comp]
  infer_instance

/-- A section of a homotopical endofunctor over the identity contracts its complex. -/
private theorem ConeContractible.of_section (θ : CochainComplex A ℤ ⥤ CochainComplex A ℤ)
    (α : θ ⟶ 𝟭 _)
    (hθ : ∀ ⦃M M' : CochainComplex A ℤ⦄ (u : M ⟶ M'), QuasiIso u → QuasiIso (θ.map u))
    (hG : ∀ ⦃M M' : CochainComplex A ℤ⦄ (u : M ⟶ M'), QuasiIso u →
      QuasiIso ((G.mapHomologicalComplex (.up ℤ)).map (θ.map u)))
    (X : CochainComplex A ℤ) (s : X ⟶ θ.obj X) (hs : s ≫ α.app X = 𝟙 X) :
    ConeContractible G X := by
  let E := coneFunctor α
  let ι : 𝟭 _ ⟶ E :=
    { app M := mappingCone.inr (α.app M)
      naturality M M' u := by simp [E, coneFunctor, mappingCone.map] }
  refine ⟨E, ι, fun M M' u hu ↦ ?_, fun M M' u hu ↦ ?_, ?_⟩
  · exact quasiIso_cone_map _ _ _ _ (α.naturality u).symm (hθ u hu) hu
  · exact quasiIso_map_rotate G (α.app M) (α.app M') (θ.map u) u (α.naturality u).symm _ (hG u hu)
  · have h : mappingCone.inr (α.app X) = s ≫ α.app X ≫ mappingCone.inr (α.app X) := by
      rw [reassoc_of% hs]
    refine ⟨(Homotopy.ofEq h).trans ?_⟩
    exact ((HomologicalComplex.homotopyCofiber.inrCompHomotopy (α.app X)
      (fun j ↦ ⟨j - 1, by simp⟩)).compLeft s).trans (Homotopy.ofEq comp_zero)

/-- A contracted complex has a section of a homotopical endofunctor over the identity. -/
private theorem ConeContractible.exists_section {X : CochainComplex A ℤ}
    (h : ConeContractible G X) :
    ∃ (θ : CochainComplex A ℤ ⥤ CochainComplex A ℤ) (α : θ ⟶ 𝟭 _),
      (∀ ⦃M M' : CochainComplex A ℤ⦄ (u : M ⟶ M'), QuasiIso u → QuasiIso (θ.map u)) ∧
      (∀ ⦃M M' : CochainComplex A ℤ⦄ (u : M ⟶ M'), QuasiIso u →
        QuasiIso ((G.mapHomologicalComplex (.up ℤ)).map (θ.map u))) ∧
      ∃ s : X ⟶ θ.obj X, s ≫ α.app X = 𝟙 X := by
  obtain ⟨E, ι, hE, hG, ⟨H⟩⟩ := h
  let θ : CochainComplex A ℤ ⥤ CochainComplex A ℤ :=
    coneFunctor ι ⋙ CategoryTheory.shiftFunctor _ (-1 : ℤ)
  let α : θ ⟶ 𝟭 _ :=
    { app M := mappingCocone.fst (ι.app M)
      naturality M M' u := fst_naturality _ _ _ _ (ι.naturality u).symm }
  refine ⟨θ, α, fun M M' u hu ↦ ?_, fun M M' u hu ↦ ?_, ?_⟩
  · exact (CochainComplex.quasiIso_shift_iff _ (-1)).2
      (quasiIso_cone_map (ι.app M) (ι.app M') u (E.map u) (ι.naturality u).symm hu (hE u hu))
  · exact quasiIso_map_shift G _ _ (hG u hu)
  · obtain ⟨z, hz⟩ := Cochain.equivHomotopy _ _ H
    exact ⟨mappingCocone.lift (ι.app X) (𝟙 X) (-z) (by
      have hz' : Cochain.ofHom (ι.app X) = δ (-1) 0 z := by simpa using! hz
      rw [δ_neg, Category.id_comp, hz', neg_add_cancel]), mappingCocone.lift_fst ..⟩

end

section

/-! ### Bounded complexes -/

variable {A : Type*} [Category* A] [Abelian A]

/-- A property of complexes that is stable under isomorphisms and extensions in the homotopy
category holds for a bounded complex as soon as it holds for its terms, placed in their degrees. -/
private theorem bounded_induction (P : CochainComplex A ℤ → Prop)
    (hiso : ∀ ⦃K L : CochainComplex A ℤ⦄, (K ≅ L) → P K → P L)
    (hext : ∀ ⦃X' X X'' : CochainComplex A ℤ⦄ (i : X' ⟶ X) (p : X ⟶ X'')
      (δ : (HomotopyCategory.quotient A (.up ℤ)).obj X'' ⟶
        ((HomotopyCategory.quotient A (.up ℤ)).obj X')⟦(1 : ℤ)⟧),
      Triangle.mk ((HomotopyCategory.quotient A (.up ℤ)).map i)
        ((HomotopyCategory.quotient A (.up ℤ)).map p) δ ∈ distTriang _ → P X' → P X'' → P X)
    (m : ℕ) (a : ℤ) (K : CochainComplex A ℤ) (hK : ∀ n : ℤ, n < a ∨ a + m ≤ n → IsZero (K.X n))
    (hP : ∀ n : ℤ, P ((HomologicalComplex.single A (.up ℤ) n).obj (K.X n))) : P K := by
  have hs (K : CochainComplex A ℤ) (b : ℤ) (hb : ∀ n : ℤ, n ≠ b → IsZero (K.X n)) :
      Nonempty ((HomologicalComplex.single A (.up ℤ) b).obj (K.X b) ≅ K) := by
    let φ : K ⟶ (HomologicalComplex.single A (.up ℤ) b).obj (K.X b) :=
      HomologicalComplex.mkHomToSingle (𝟙 _) (fun i hi ↦ (hb i (by
        simp only [ComplexShape.up_Rel] at hi; lia)).eq_of_src _ _)
    have hφ (n : ℤ) : IsIso (φ.f n) := by
      by_cases hn : n = b
      · subst hn
        simp only [φ, HomologicalComplex.mkHomToSingle_f]
        infer_instance
      · exact ⟨0, (hb n hn).eq_of_src _ _,
          (HomologicalComplex.isZero_single_obj_X _ _ _ _ hn).eq_of_src _ _⟩
    have := HomologicalComplex.Hom.isIso_of_components φ
    exact ⟨(asIso φ).symm⟩
  induction m generalizing K with
  | zero =>
    obtain ⟨e⟩ := hs K 0 (fun n _ ↦ hK n (by lia))
    exact hiso e (hP 0)
  | succ m ih =>
    let e₁ := ComplexShape.embeddingUpIntGE (a + m)
    let e₂ := ComplexShape.embeddingUpIntLE (a + m - 1)
    have z₁ (n : ℤ) (hn : n < a + m) : IsZero ((K.stupidTrunc e₁).X n) :=
      K.isZero_stupidTrunc_X e₁ n
        ((ComplexShape.notMem_range_embeddingUpIntGE_iff (a + m) n).2 hn)
    have z₂ (n : ℤ) (hn : a + m - 1 < n) : IsZero ((K.stupidTrunc e₂).X n) :=
      K.isZero_stupidTrunc_X e₂ n
        ((ComplexShape.notMem_range_embeddingUpIntLE_iff (a + m - 1) n).2 hn)
    have i₁ (n : ℤ) (hn : a + m ≤ n) : IsIso ((K.ιStupidTrunc e₁).f n) := by
      by_contra h
      have := (ComplexShape.notMem_range_embeddingUpIntGE_iff (a + m) n).1
        (fun i hi ↦ h (K.isIso_ιStupidTrunc_f e₁ hi))
      lia
    have i₂ (n : ℤ) (hn : n ≤ a + m - 1) : IsIso ((K.πStupidTrunc e₂).f n) := by
      by_contra h
      have := (ComplexShape.notMem_range_embeddingUpIntLE_iff (a + m - 1) n).1
        (fun i hi ↦ h (K.isIso_πStupidTrunc_f e₂ hi))
      lia
    let S : ShortComplex (CochainComplex A ℤ) :=
      ShortComplex.mk (K.ιStupidTrunc e₁) (K.πStupidTrunc e₂) (by
        ext n
        by_cases hn : n < a + m
        · exact (z₁ n hn).eq_of_src _ _
        · exact (z₂ n (by lia)).eq_of_tgt _ _)
    have σ (n : ℤ) : Nonempty (S.map (HomologicalComplex.eval _ _ n)).Splitting := by
      by_cases hn : n < a + m
      · have := i₂ n (by lia)
        exact ⟨{
          r := 0
          s := inv ((K.πStupidTrunc e₂).f n)
          f_r := (z₁ n hn).eq_of_src _ _
          s_g := IsIso.inv_hom_id ((K.πStupidTrunc e₂).f n)
          id := by simp [S] }⟩
      · have := i₁ n (by lia)
        exact ⟨{
          r := inv ((K.ιStupidTrunc e₁).f n)
          s := 0
          f_r := IsIso.hom_inv_id ((K.ιStupidTrunc e₁).f n)
          s_g := (z₂ n (by lia)).eq_of_src _ _
          id := by simp [S] }⟩
    have σ' (n : ℤ) := (σ n).some
    refine hext S.f S.g _ (CochainComplex.trianglehOfDegreewiseSplit_distinguished S σ') ?_ ?_
    · obtain ⟨e⟩ := hs (K.stupidTrunc e₁) (a + m) (fun n hn ↦ by
        by_cases h : n < a + m
        · exact z₁ n h
        · have := i₁ n (by lia)
          exact (hK n (by lia)).of_iso (asIso ((K.ιStupidTrunc e₁).f n)))
      have := i₁ (a + m) le_rfl
      exact hiso (((HomologicalComplex.single A (.up ℤ) (a + m)).mapIso
        (asIso ((K.ιStupidTrunc e₁).f (a + m)))).symm ≪≫ e) (hP _)
    · refine ih (K.stupidTrunc e₂) (fun n hn ↦ ?_) (fun n ↦ ?_)
      · by_cases h : a + m - 1 < n
        · exact z₂ n h
        · have := i₂ n (by lia)
          exact (hK n (by lia)).of_iso (asIso ((K.πStupidTrunc e₂).f n)).symm
      · by_cases h : a + m - 1 < n
        · refine hiso ?_ (hP (a + (m + 1)))
          refine IsZero.iso ?_ ?_
          · exact Functor.map_isZero _ (hK _ (by lia))
          · exact Functor.map_isZero _ (z₂ n h)
        · have := i₂ n (by lia)
          exact hiso ((HomologicalComplex.single A (.up ℤ) n).mapIso
            (asIso ((K.πStupidTrunc e₂).f n))) (hP n)

end

section

/-! ### Skyscraper modules and stalks -/

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
  (Φ : GrothendieckTopology.Point.{u} J)

section Sky

variable (R : Cᵒᵖ ⥤ RingCat.{u}) (S : RingCat.{u})
  (g : ∀ (X : C) (_ : Φ.fiber.obj X), R.obj (op X) ⟶ S) (D : Type) [AddCommGroup D]

/-- The sections over `X` of the coinduced skyscraper module. -/
private def SkyObj (X : C) : Type u := Φ.fiber.obj X → (S →+ D)

private instance instSkyObjAddCommGroup (X : C) : AddCommGroup (SkyObj Φ S D X) :=
  inferInstanceAs (AddCommGroup (Φ.fiber.obj X → (S →+ D)))

variable {R S} in
/-- The module structure on sections of the coinduced skyscraper module. -/
@[implicit_reducible]
private def skyModule (X : C) : Module (R.obj (op X)) (SkyObj Φ S D X) where
  smul r φ := fun x ↦ (φ x).comp (AddMonoidHom.mulRight ((g X x).hom r))
  one_smul φ := by
    funext x; ext s
    change φ x (s * (g X x).hom 1) = φ x s
    simp
  mul_smul a b φ := by
    funext x; ext s
    change φ x (s * (g X x).hom (a * b)) = φ x (s * (g X x).hom a * (g X x).hom b)
    simp [mul_assoc]
  smul_zero a := by
    funext x; ext s
    rfl
  smul_add a φ ψ := by
    funext x; ext s
    rfl
  add_smul a b φ := by
    funext x; ext s
    change φ x (s * (g X x).hom (a + b)) = φ x (s * (g X x).hom a) + φ x (s * (g X x).hom b)
    simp [mul_add]
  zero_smul φ := by
    funext x; ext s
    change φ x (s * (g X x).hom 0) = 0
    simp

end Sky

section Fun

/-- The presheaf of functions on the fibers of a point with values in an abelian group. -/
private def funPresheaf (E : AddCommGrpCat.{u}) : Cᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj X := AddCommGrpCat.of (Φ.fiber.obj X.unop → E)
  map f := AddCommGrpCat.ofHom
    { toFun φ := fun x ↦ φ (Φ.fiber.map f.unop x)
      map_zero' := rfl
      map_add' _ _ := rfl }
  map_id X := by ext φ x; simp
  map_comp f g := by ext φ x; simp

/-- Evaluation of functions on a fiber. -/
private def funEval (E : AddCommGrpCat.{u}) (X : Cᵒᵖ) (x : Φ.fiber.obj X.unop) :
    (funPresheaf Φ E).obj X ⟶ E :=
  AddCommGrpCat.ofHom
    { toFun φ := (φ : Φ.fiber.obj X.unop → E) x
      map_zero' := rfl
      map_add' _ _ := rfl }

/-- Homomorphisms to functions on a fiber are determined by their values. -/
private theorem funPresheaf_ext {E T : AddCommGrpCat.{u}} {X : Cᵒᵖ}
    {f g : T ⟶ (funPresheaf Φ E).obj X} (h : ∀ x, f ≫ funEval Φ E X x = g ≫ funEval Φ E X x) :
    f = g := by
  ext t
  funext x
  exact ConcreteCategory.congr_hom (h x) t

/-- Restriction of functions on fibers, on values. -/
@[reassoc]
private theorem funPresheaf_map_eval (E : AddCommGrpCat.{u}) {X Y : Cᵒᵖ} (f : X ⟶ Y)
    (x : Φ.fiber.obj Y.unop) :
    (funPresheaf Φ E).map f ≫ funEval Φ E Y x = funEval Φ E X (Φ.fiber.map f.unop x) := rfl

/-- Constructor for homomorphisms to functions on a fiber. -/
private def funLift {E T : AddCommGrpCat.{u}} {X : Cᵒᵖ} (h : Φ.fiber.obj X.unop → (T ⟶ E)) :
    T ⟶ (funPresheaf Φ E).obj X :=
  AddCommGrpCat.ofHom
    { toFun t := fun x ↦ h x t
      map_zero' := by funext x; exact map_zero (h x).hom
      map_add' a b := by funext x; exact map_add (h x).hom a b }

/-- The values of a homomorphism to functions on a fiber. -/
@[reassoc (attr := simp)]
private theorem funLift_eval {E T : AddCommGrpCat.{u}} {X : Cᵒᵖ} (h : Φ.fiber.obj X.unop → (T ⟶ E))
    (x : Φ.fiber.obj X.unop) : funLift Φ h ≫ funEval Φ E X x = h x := rfl

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- Functions on the fibers of a point form a sheaf. -/
private theorem isSheaf_funPresheaf (E : AddCommGrpCat.{u}) :
    Presheaf.IsSheaf J (funPresheaf Φ E) := by
  let e : funPresheaf Φ E ≅ Φ.skyscraperPresheaf E :=
    NatIso.ofComponents
      (fun X ↦
        { hom := Pi.lift (fun x ↦ funEval Φ E X x)
          inv := funLift Φ (fun x ↦ Pi.π (fun _ : Φ.fiber.obj X.unop ↦ E) x)
          hom_inv_id := funPresheaf_ext Φ (fun x ↦ by simp)
          inv_hom_id := by
            refine Pi.hom_ext _ _ (fun x ↦ ?_)
            simp })
      (fun {X Y} f ↦ by
        refine Pi.hom_ext _ _ (fun x ↦ ?_)
        simp [funPresheaf_map_eval])
  exact (Presheaf.isSheaf_of_iso_iff e).2 (Φ.isSheaf_skyscraperPresheaf E)

/-- Maps to the presheaf of functions on fibers are maps out of the fiber. -/
private noncomputable def funEquiv (P : Cᵒᵖ ⥤ AddCommGrpCat.{u}) (E : AddCommGrpCat.{u}) :
    (Φ.presheafFiber.obj P ⟶ E) ≃ (P ⟶ funPresheaf Φ E) where
  toFun h :=
    { app X := funLift Φ (fun x ↦ Φ.toPresheafFiber X.unop x P ≫ h)
      naturality X Y f := by
        refine funPresheaf_ext Φ (fun x ↦ ?_)
        have := Φ.toPresheafFiber_w f.unop x P
        simp only [Category.assoc, funLift_eval, funPresheaf_map_eval]
        rw [← this]
        simp }
  invFun k := Φ.presheafFiberDesc (fun X x ↦ k.app (op X) ≫ funEval Φ E (op X) x)
    (fun X Y f x ↦ by
      rw [k.naturality_assoc, funPresheaf_map_eval]
      rfl)
  left_inv h := by
    refine Φ.presheafFiber_hom_ext (fun X x ↦ ?_)
    simp
  right_inv k := by
    ext X : 2
    exact funPresheaf_ext Φ (fun x ↦ by simp)

/-- `funEquiv` is natural in the presheaf. -/
private theorem funEquiv_naturality {P Q : Cᵒᵖ ⥤ AddCommGrpCat.{u}} (f : P ⟶ Q)
    {E : AddCommGrpCat.{u}} (h : Φ.presheafFiber.obj Q ⟶ E) :
    funEquiv Φ P E (Φ.presheafFiber.map f ≫ h) = f ≫ funEquiv Φ Q E h := by
  ext X : 2
  refine funPresheaf_ext Φ (fun x ↦ ?_)
  simp [funEquiv]

end Fun

section SkyModule

variable [LocallySmall.{u} C] (O : Sheaf J RingCat.{u}) (D : Type) [AddCommGroup D]

/-- The stalk ring of a sheaf of rings at a point. -/
private noncomputable abbrev stalkRing : RingCat.{u} := Φ.presheafFiber.obj O.obj

/-- The coinduced module of a stalk ring. -/
private noncomputable abbrev coind : AddCommGrpCat.{u} := AddCommGrpCat.of (stalkRing Φ O →+ D)

/-- The skyscraper sheaf of modules with coinduced value. -/
private noncomputable def sky : SheafOfModules.{u} O where
  val :=
    letI (X : Cᵒᵖ) : Module (O.obj.obj X) ((funPresheaf Φ (coind Φ O D)).obj X) :=
      skyModule Φ (fun X x ↦ Φ.toPresheafFiber X x O.obj) D X.unop
    PresheafOfModules.ofPresheaf (funPresheaf Φ (coind Φ O D)) (by
      intro X Y f r φ
      funext x
      ext s
      have h := Φ.toPresheafFiber_w_apply f.unop x O.obj r
      exact congrArg (fun t ↦ (φ : Φ.fiber.obj X.unop → (stalkRing Φ O →+ D))
        (Φ.fiber.map f.unop x) (s * t)) h.symm)
  isSheaf := isSheaf_funPresheaf Φ _

omit [LocallySmall.{u} C] in
/-- The action on sections of a skyscraper module. -/
private theorem sky_smul_apply {X : C} (r : O.obj.obj (op X)) (φ : (sky Φ O D).val.obj (op X))
    (x : Φ.fiber.obj X) (s : stalkRing Φ O) :
    ((r • φ : (sky Φ O D).val.obj (op X)) : Φ.fiber.obj X → (stalkRing Φ O →+ D)) x s =
      (φ : Φ.fiber.obj X → (stalkRing Φ O →+ D)) x (s * Φ.toPresheafFiber X x O.obj r) := rfl

/-- The stalk of a sheaf of modules at a point, as an abelian group. -/
private noncomputable abbrev stalk (M : SheafOfModules.{u} O) : AddCommGrpCat.{u} :=
  Φ.presheafFiber.obj M.val.presheaf

/-- The restriction of a sheaf of modules to the category of neighborhoods of a point. -/
private noncomputable abbrev nbhdModule (M : SheafOfModules.{u} O) :
    PresheafOfModules.{u} ((Functor.Elements.π Φ.fiber).op ⋙ O.obj) :=
  (PresheafOfModules.pushforward₀ (Functor.Elements.π Φ.fiber) O.obj).obj M.val

/-- The stalk as a cocone. -/
private noncomputable def stalkCocone (M : SheafOfModules.{u} O) :
    Cocone (nbhdModule Φ O M).presheaf :=
  Φ.presheafFiberCocone M.val.presheaf

/-- The stalk is a colimit. -/
private noncomputable def isColimitStalkCocone (M : SheafOfModules.{u} O) :
    IsColimit (stalkCocone Φ O M) :=
  Φ.isColimitPresheafFiberCocone M.val.presheaf

/-- The stalk of a sheaf of modules at a point, with its module structure. -/
private abbrev moduleStalk (M : SheafOfModules.{u} O) : Type u :=
  PresheafOfModules.ModuleColimit (Φ.isColimitPresheafFiberCocone O.obj)
    (isColimitStalkCocone Φ O M)

private noncomputable instance instModuleStalkModule (M : SheafOfModules.{u} O) :
    Module (stalkRing Φ O) (moduleStalk Φ O M) :=
  inferInstanceAs (Module (Φ.presheafFiberCocone O.obj).pt (PresheafOfModules.ModuleColimit
    (Φ.isColimitPresheafFiberCocone O.obj) (isColimitStalkCocone Φ O M)))

/-- The germ map to the module stalk. -/
private noncomputable def germ (M : SheafOfModules.{u} O) (X : C) (x : Φ.fiber.obj X) :
    M.val.obj (op X) →+ moduleStalk Φ O M :=
  (Φ.toPresheafFiber X x M.val.presheaf).hom

/-- The action of the stalk ring on germs. -/
private theorem smul_germ (M : SheafOfModules.{u} O) (X : C) (x : Φ.fiber.obj X)
    (r : O.obj.obj (op X)) (m : M.val.obj (op X)) :
    (Φ.toPresheafFiber X x O.obj r : stalkRing Φ O) • germ Φ O M X x m =
      germ Φ O M X x (r • m) :=
  PresheafOfModules.ModuleColimit.smul_eq (Φ.isColimitPresheafFiberCocone O.obj)
    (isColimitStalkCocone Φ O M) (U := op (Φ.fiber.elementsMk X x)) r m

/-- An element of the stalk ring and an element of the stalk have germs on one neighborhood. -/
private theorem jointly_surjective_smul (M : SheafOfModules.{u} O) (r : stalkRing Φ O)
    (m : moduleStalk Φ O M) : ∃ (X : C) (x : Φ.fiber.obj X) (a : O.obj.obj (op X))
      (n : M.val.obj (op X)), Φ.toPresheafFiber X x O.obj a = r ∧ germ Φ O M X x n = m := by
  obtain ⟨U, a, n, h₁, h₂⟩ := PresheafOfModules.ModuleColimit.jointly_surjective₂
    (hcR := Φ.isColimitPresheafFiberCocone O.obj) (hcM := isColimitStalkCocone Φ O M) r m
  exact ⟨_, U.unop.2, a, n, h₁, h₂⟩

end SkyModule

section Test

variable [LocallySmall.{u} C] {O : Sheaf J RingCat.{u}} {D : Type} [AddCommGroup D]

/-- The map of module stalks induced by a morphism. -/
private noncomputable def stalkMap {M N : SheafOfModules.{u} O} (a : M ⟶ N) :
    moduleStalk Φ O M →+ moduleStalk Φ O N :=
  (Φ.presheafFiber.map ((PresheafOfModules.toPresheaf _).map a.val)).hom

omit [LocallySmall.{u} C] in
/-- The map of stalks on germs. -/
private theorem stalkMap_germ {M N : SheafOfModules.{u} O} (a : M ⟶ N) (X : C) (x : Φ.fiber.obj X)
    (m : M.val.obj (op X)) :
    stalkMap Φ a (germ Φ O M X x m) = germ Φ O N X x (a.val.app (op X) m) :=
  Φ.toPresheafFiber_naturality_apply ((PresheafOfModules.toPresheaf _).map a.val) X x m

/-- The map to the coinduced module of an additive map on a stalk. -/
private noncomputable def toCoind (M : SheafOfModules.{u} O) (φ : moduleStalk Φ O M →+ D) :
    stalk Φ O M ⟶ coind Φ O D :=
  AddCommGrpCat.ofHom (X := moduleStalk Φ O M) (Y := stalkRing Φ O →+ D)
    { toFun m := φ.comp ((smulAddHom (stalkRing Φ O) (moduleStalk Φ O M)).flip m)
      map_zero' := by ext s; simp
      map_add' a b := by ext s; simp }

/-- The morphism to the skyscraper module given by an additive map on a stalk. -/
private noncomputable def toSky (M : SheafOfModules.{u} O) (φ : moduleStalk Φ O M →+ D) :
    M ⟶ sky Φ O D where
  val := PresheafOfModules.homMk (funEquiv Φ M.val.presheaf (coind Φ O D) (toCoind Φ M φ)) (by
    intro X r m
    funext x
    ext s
    change φ (s • germ Φ O M X.unop x (r • m)) =
      φ ((s * Φ.toPresheafFiber X.unop x O.obj r) • germ Φ O M X.unop x m)
    rw [mul_smul, smul_germ])

/-- The values of the morphism to a skyscraper module given by a map on the stalk. -/
private theorem toSky_apply (M : SheafOfModules.{u} O) (φ : moduleStalk Φ O M →+ D) (X : C)
    (x : Φ.fiber.obj X) (m : M.val.obj (op X)) (s : stalkRing Φ O) :
    (((toSky Φ M φ).val.app (op X) m : (sky Φ O D).val.obj (op X)) :
      Φ.fiber.obj X → (stalkRing Φ O →+ D)) x s = φ (s • germ Φ O M X x m) := rfl

/-- Evaluation at one of a morphism to a skyscraper module. -/
private noncomputable def evOne (M : SheafOfModules.{u} O) (f : M ⟶ sky Φ O D) :
    moduleStalk Φ O M →+ D :=
  (AddMonoidHom.eval (1 : stalkRing Φ O)).comp
    ((funEquiv Φ M.val.presheaf (coind Φ O D)).symm
      ((PresheafOfModules.toPresheaf _).map f.val)).hom

omit [LocallySmall.{u} C] in
/-- The inverse of `funEquiv` on neighborhoods. -/
private theorem toPresheafFiber_funEquiv_symm (P : Cᵒᵖ ⥤ AddCommGrpCat.{u}) (E : AddCommGrpCat.{u})
    (k : P ⟶ funPresheaf Φ E) (X : C) (x : Φ.fiber.obj X) :
    Φ.toPresheafFiber X x P ≫ (funEquiv Φ P E).symm k = k.app (op X) ≫ funEval Φ E (op X) x := by
  dsimp only [funEquiv, Equiv.coe_fn_symm_mk]
  exact Φ.toPresheafFiber_presheafFiberDesc _ _ _ _

omit [LocallySmall.{u} C] in
/-- The inverse of `funEquiv` on germs. -/
private theorem funEquiv_symm_germ (P : Cᵒᵖ ⥤ AddCommGrpCat.{u}) (E : AddCommGrpCat.{u})
    (k : P ⟶ funPresheaf Φ E) (X : C) (x : Φ.fiber.obj X) (m : P.obj (op X)) :
    (funEquiv Φ P E).symm k (Φ.toPresheafFiber X x P m) =
      (k.app (op X) m : Φ.fiber.obj X → E) x :=
  ConcreteCategory.congr_hom (toPresheafFiber_funEquiv_symm Φ P E k X x) m

omit [LocallySmall.{u} C] in
/-- The evaluation at one on germs. -/
private theorem evOne_germ (M : SheafOfModules.{u} O) (f : M ⟶ sky Φ O D) (X : C)
    (x : Φ.fiber.obj X) (m : M.val.obj (op X)) :
    evOne Φ M f (germ Φ O M X x m) =
      ((f.val.app (op X) m : (sky Φ O D).val.obj (op X)) :
        Φ.fiber.obj X → (stalkRing Φ O →+ D)) x 1 :=
  congrArg (fun ψ : stalkRing Φ O →+ D ↦ ψ 1) (funEquiv_symm_germ Φ M.val.presheaf
    (coind Φ O D) ((PresheafOfModules.toPresheaf _).map f.val) X x m)

/-- Every element of the stalk is a germ. -/
private theorem exists_germ (M : SheafOfModules.{u} O) (z : moduleStalk Φ O M) :
    ∃ (X : C) (x : Φ.fiber.obj X) (m : M.val.obj (op X)), germ Φ O M X x m = z := by
  obtain ⟨X, x, _, m, _, h⟩ := jointly_surjective_smul Φ O M 0 z
  exact ⟨X, x, m, h⟩

/-- `toSky` is a section of the evaluation at one. -/
private theorem evOne_toSky (M : SheafOfModules.{u} O) (φ : moduleStalk Φ O M →+ D) :
    evOne Φ M (toSky Φ M φ) = φ := by
  ext z
  obtain ⟨X, x, m, rfl⟩ := exists_germ Φ M z
  rw [evOne_germ, toSky_apply, one_smul]

/-- The evaluation at one is natural. -/
private theorem evOne_comp {M N : SheafOfModules.{u} O} (a : M ⟶ N) (f : N ⟶ sky Φ O D) :
    evOne Φ M (a ≫ f) = (evOne Φ N f).comp (stalkMap Φ a) := by
  ext z
  obtain ⟨X, x, m, rfl⟩ := exists_germ Φ M z
  rw [evOne_germ, AddMonoidHom.comp_apply, stalkMap_germ, evOne_germ]
  rfl

/-- A morphism to a skyscraper module vanishes if its evaluation at one does. -/
private theorem eq_zero_of_evOne {M : SheafOfModules.{u} O} (f : M ⟶ sky Φ O D)
    (hf : evOne Φ M f = 0) : f = 0 := by
  ext X m
  funext x
  ext s
  let F := (funEquiv Φ M.val.presheaf (coind Φ O D)).symm
    ((PresheafOfModules.toPresheaf _).map f.val)
  obtain ⟨Y, y, a, n, rfl, hn⟩ := jointly_surjective_smul Φ O M s (germ Φ O M X.unop x m)
  have h₁ : (F (germ Φ O M X.unop x m) : stalkRing Φ O →+ D) =
      ((f.val.app X m : (sky Φ O D).val.obj X) : Φ.fiber.obj X.unop → (stalkRing Φ O →+ D)) x :=
    funEquiv_symm_germ Φ M.val.presheaf (coind Φ O D)
      ((PresheafOfModules.toPresheaf _).map f.val) X.unop x m
  have h₂ : (F (germ Φ O M Y y n) : stalkRing Φ O →+ D) =
      ((f.val.app (op Y) n : (sky Φ O D).val.obj (op Y)) :
        Φ.fiber.obj Y → (stalkRing Φ O →+ D)) y :=
    funEquiv_symm_germ Φ M.val.presheaf (coind Φ O D)
      ((PresheafOfModules.toPresheaf _).map f.val) Y y n
  have h₃ := evOne_germ Φ M f Y y (a • n)
  have h₄ : ((f.val.app (op Y) (a • n) : (sky Φ O D).val.obj (op Y)) :
        Φ.fiber.obj Y → (stalkRing Φ O →+ D)) y 1 =
      ((f.val.app (op Y) n : (sky Φ O D).val.obj (op Y)) :
        Φ.fiber.obj Y → (stalkRing Φ O →+ D)) y (Φ.toPresheafFiber Y y O.obj a) :=
    (congrArg (fun ψ : Φ.fiber.obj Y → (stalkRing Φ O →+ D) ↦ ψ y 1)
      ((f.val.app (op Y)).hom.map_smul a n)).trans (by rw [sky_smul_apply, one_mul])
  rw [hf, h₄, ← h₂, hn, h₁] at h₃
  exact h₃.symm

/-- Exactness of stalks can be tested on maps to the coinduced skyscraper module. -/
private theorem stalk_exact_of_sky {L₁ L₂ L₃ : SheafOfModules.{u} O} (a : L₁ ⟶ L₂) (b : L₂ ⟶ L₃)
    (h : ∀ f : L₂ ⟶ sky Φ O (AddCircle (1 : ℚ)), a ≫ f = 0 → ∃ g, b ≫ g = f)
    (z : moduleStalk Φ O L₂) (hz : stalkMap Φ b z = 0) : z ∈ (stalkMap Φ a).range := by
  by_contra hz'
  have hne : (QuotientAddGroup.mk z : moduleStalk Φ O L₂ ⧸ (stalkMap Φ a).range) ≠ 0 := by
    rwa [Ne, QuotientAddGroup.eq_zero_iff]
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero hne
  let φ : moduleStalk Φ O L₂ →+ AddCircle (1 : ℚ) := c.comp (QuotientAddGroup.mk' _)
  have hφ : a ≫ toSky Φ L₂ φ = 0 := by
    apply eq_zero_of_evOne Φ
    rw [evOne_comp, evOne_toSky]
    ext y
    have : (QuotientAddGroup.mk (stalkMap Φ a y) : moduleStalk Φ O L₂ ⧸ (stalkMap Φ a).range) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).2 ⟨y, rfl⟩
    change c (QuotientAddGroup.mk (stalkMap Φ a y)) = 0
    rw [this, map_zero]
  obtain ⟨g, hg⟩ := h _ hφ
  apply hc
  change φ z = 0
  rw [← evOne_toSky Φ L₂ φ, ← hg, evOne_comp, AddMonoidHom.comp_apply, hz, map_zero]

end Test

end

section

/-! ### Extension of maps to coinduced character groups -/

/-- Homomorphisms into a group of characters extend along an exact sequence of abelian groups
whose last term is torsion-free. -/
private theorem exists_extension {V₀ V₁ V₂ V₃ S : Type*} [AddCommGroup V₀] [AddCommGroup V₁]
    [AddCommGroup V₂] [AddCommGroup V₃] [AddCommGroup S] [Module.IsTorsionFree ℤ V₃]
    (d₀ : V₀ →+ V₁) (d₁ : V₁ →+ V₂) (d₂ : V₂ →+ V₃) (h₁ : ∀ v, d₁ v = 0 → v ∈ d₀.range)
    (h₂ : ∀ v, d₂ v = 0 → v ∈ d₁.range)
    (h₂₁ : ∀ v, d₂ (d₁ v) = 0)
    (F : V₁ →+ (S →+ AddCircle (1 : ℚ))) (hF : ∀ v, F (d₀ v) = 0) :
    ∃ G : V₂ →+ (S →+ AddCircle (1 : ℚ)), ∀ v, G (d₁ v) = F v := by
  let B : Submodule ℤ V₂ := LinearMap.range d₁.toIntLinearMap
  have hinj : Function.Injective (B.subtype.rTensor S) := by
    have := LinearMap.lTensor_injective_of_exact_of_flat d₂.toIntLinearMap.rangeRestrict
      (LinearMap.surjective_rangeRestrict _) B.subtype B.subtype_injective (fun v ↦ by
        constructor
        · intro hv
          obtain ⟨w, rfl⟩ := h₂ v (congrArg Subtype.val hv)
          exact ⟨⟨d₁ w, ⟨w, rfl⟩⟩, rfl⟩
        · rintro ⟨⟨_, ⟨w, rfl⟩⟩, rfl⟩
          exact Subtype.ext (h₂₁ w)) S
    rwa [← LinearMap.lTensor_inj_iff_rTensor_inj]
  rw [rTensor_injective_iff_lcomp_surjective] at hinj
  have e : (CharacterModule.instModule ℤ S : Module ℤ (CharacterModule S)) =
      AddCommGroup.toIntModule _ := Subsingleton.elim _ _
  rw [e] at hinj
  let F' : V₁ →ₗ[ℤ] CharacterModule S := F.toIntLinearMap
  have hker : LinearMap.ker d₁.toIntLinearMap ≤ LinearMap.ker F' := by
    intro v hv
    obtain ⟨w, rfl⟩ := h₁ v hv
    exact hF w
  obtain ⟨G, hG⟩ := hinj (((LinearMap.ker d₁.toIntLinearMap).liftQ F' hker).comp
    d₁.toIntLinearMap.quotKerEquivRange.symm.toLinearMap)
  refine ⟨G.toAddMonoidHom, fun v ↦ ?_⟩
  have := LinearMap.congr_fun hG (d₁.toIntLinearMap.quotKerEquivRange (Submodule.Quotient.mk v))
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at this
  exact this

end

section

/-! ### Exactness on stalks -/

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} [LocallySmall.{u} C]
  [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  (Φ : GrothendieckTopology.Point.{u} J) (O : Sheaf J RingCat.{u})

/-- The stalk functor on sheaves of modules, with values in abelian groups. -/
private noncomputable def stalkFunctor : SheafOfModules.{u} O ⥤ AddCommGrpCat.{u} :=
  SheafOfModules.toSheaf O ⋙ Φ.sheafFiber

private instance instStalkFunctorAdditive : (stalkFunctor Φ O).Additive where
  map_add {M N f g} := by
    apply AddCommGrpCat.hom_ext
    refine AddMonoidHom.ext (fun z ↦ ?_)
    obtain ⟨X, x, m, rfl⟩ := exists_germ Φ M z
    change stalkMap Φ (f + g) (germ Φ O M X x m) =
      stalkMap Φ f (germ Φ O M X x m) + stalkMap Φ g (germ Φ O M X x m)
    rw [stalkMap_germ, stalkMap_germ, stalkMap_germ, ← map_add]
    rfl

private instance instStalkFunctorFiniteLimits : PreservesFiniteLimits (stalkFunctor Φ O) := by
  unfold stalkFunctor
  infer_instance

private instance instStalkFunctorEpi : (stalkFunctor Φ O).PreservesEpimorphisms where
  preserves {M N} a _ := by
    rw [AddCommGrpCat.epi_iff_surjective]
    intro z
    exact stalk_exact_of_sky Φ a (0 : N ⟶ N) (fun f hf ↦ ⟨0, by
      rw [← cancel_epi a, hf]; simp⟩) z (by
        obtain ⟨X, x, m, rfl⟩ := exists_germ Φ N z
        rw [stalkMap_germ]
        exact map_zero _)

private instance instStalkFunctorFiniteColimits : PreservesFiniteColimits (stalkFunctor Φ O) :=
  (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi _).2 (fun S hS ↦ by
    have := hS.epi_g
    exact ⟨(((Functor.preservesFiniteLimits_tfae (stalkFunctor Φ O)).out 4 1 :).1 inferInstance
      S hS).1, inferInstance⟩)

/-- Exactness of sheaves of modules is detected on the stalks of a conservative family of points. -/
private theorem exact_of_stalks {ι : Type*} (Ψ : ι → GrothendieckTopology.Point.{u} J)
    (hΨ : (ObjectProperty.ofObj Ψ).IsConservativeFamilyOfPoints)
    (S : ShortComplex (SheafOfModules.{u} O)) (hS : ∀ i, (S.map (stalkFunctor (Ψ i) O)).Exact) :
    S.Exact := by
  have hc := hΨ.jointlyReflectIsomorphisms AddCommGrpCat.{u}
  rw [ShortComplex.exact_iff_isZero_homology]
  have h0 (i : ι) : IsZero ((stalkFunctor (Ψ i) O).obj S.homology) :=
    ((ShortComplex.exact_iff_isZero_homology _).1 (hS i)).of_iso
      (S.mapHomologyIso (stalkFunctor (Ψ i) O)).symm
  have : IsIso (0 : S.homology ⟶ 0) := by
    rw [← isIso_iff_of_reflects_iso _ (SheafOfModules.toSheaf O), hc.isIso_iff]
    rintro ⟨_, ⟨i⟩⟩
    have hz : IsZero ((stalkFunctor (Ψ i) O).obj (0 : SheafOfModules.{u} O)) :=
      (stalkFunctor (Ψ i) O).map_isZero (isZero_zero _)
    exact ⟨0, (h0 i).eq_of_src _ _, hz.eq_of_src _ _⟩
  exact (isZero_zero _).of_iso (asIso (0 : S.homology ⟶ 0))

end

section

/-! ### Acyclicity after a left adjoint -/

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} [LocallySmall.{u} C]
  [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  {O : Sheaf J RingCat.{u}}
  {C' : Type u₂} [Category.{v₂} C'] {J' : GrothendieckTopology C'}

/-- The fiber functor sends zero morphisms to zero. -/
private theorem fiber_map_zero (Ψ : GrothendieckTopology.Point.{u} J')
    (P Q : C'ᵒᵖ ⥤ AddCommGrpCat.{u}) : Ψ.presheafFiber.map (0 : P ⟶ Q) = 0 := by
  refine Ψ.presheafFiber_hom_ext (fun X x ↦ ?_)
  rw [Ψ.toPresheafFiber_naturality]
  simp

/-- Stalkwise acyclicity of a complex of abelian presheaves, expressed on elements. -/
private def FiberAcyclic (Ψ : GrothendieckTopology.Point.{u} J')
    (N : CochainComplex (C'ᵒᵖ ⥤ AddCommGrpCat.{u}) ℤ) : Prop :=
  ∀ (i j k : ℤ) (_ : i + 1 = j) (_ : j + 1 = k)
    (v : (Ψ.presheafFiber.obj (N.X j) : AddCommGrpCat.{u})),
    Ψ.presheafFiber.map (N.d j k) v = 0 → ∃ w, Ψ.presheafFiber.map (N.d i j) w = v

/-- `funEquiv` sends zero to zero. -/
private theorem funEquiv_zero (Ψ : GrothendieckTopology.Point.{u} J')
    (P : C'ᵒᵖ ⥤ AddCommGrpCat.{u}) (E : AddCommGrpCat.{u}) : funEquiv Ψ P E 0 = 0 := by
  ext X : 2
  refine funPresheaf_ext Ψ (fun x ↦ ?_)
  simp [funEquiv]

omit [LocallySmall.{u} C] in
/-- A morphism to a skyscraper module which kills the image of a differential factors through the
next differential, for a stalkwise acyclic complex with torsion-free stalks. -/
private theorem exists_factor {H : (C'ᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤ SheafOfModules.{u} O}
    {R : SheafOfModules.{u} O ⥤ (C'ᵒᵖ ⥤ AddCommGrpCat.{u})} (adj : H ⊣ R)
    (Φ : GrothendieckTopology.Point.{u} J) (Ψ : GrothendieckTopology.Point.{u} J')
    (e : R.obj (sky Φ O (AddCircle (1 : ℚ))) ≅ funPresheaf Ψ (coind Φ O (AddCircle (1 : ℚ))))
    (N : CochainComplex (C'ᵒᵖ ⥤ AddCommGrpCat.{u}) ℤ)
    (htf : ∀ n, Module.IsTorsionFree ℤ (Ψ.presheafFiber.obj (N.X n) : AddCommGrpCat.{u}))
    (hN : FiberAcyclic Ψ N)
    (i j k : ℤ) (hij : i + 1 = j) (hjk : j + 1 = k)
    (f : H.obj (N.X j) ⟶ sky Φ O (AddCircle (1 : ℚ))) (hf : H.map (N.d i j) ≫ f = 0) :
    ∃ g, H.map (N.d j k) ≫ g = f := by
  have : R.IsRightAdjoint := adj.isRightAdjoint
  let E := coind Φ O (AddCircle (1 : ℚ))
  let F : Ψ.presheafFiber.obj (N.X j) ⟶ E := (funEquiv Ψ _ E).symm (adj.homEquiv _ _ f ≫ e.hom)
  have hF : Ψ.presheafFiber.map (N.d i j) ≫ F = 0 := by
    apply (funEquiv Ψ _ E).injective
    rw [funEquiv_naturality, Equiv.apply_symm_apply, ← Category.assoc,
      ← adj.homEquiv_naturality_left, hf, adj.homEquiv_unit, Functor.map_zero, comp_zero,
      zero_comp, funEquiv_zero]
  obtain ⟨G, hG⟩ := exists_extension (S := stalkRing Φ O)
    (Ψ.presheafFiber.map (N.d i j)).hom (Ψ.presheafFiber.map (N.d j k)).hom
    (Ψ.presheafFiber.map (N.d k (k + 1))).hom (hN i j k hij hjk) (hN j k (k + 1) hjk rfl)
    (fun v ↦ by
      have h := ConcreteCategory.congr_hom (fiber_map_zero Ψ (N.X j) (N.X (k + 1))) v
      rw [← N.d_comp_d j k (k + 1), Functor.map_comp] at h
      exact h) F.hom (fun v ↦ ConcreteCategory.congr_hom hF v)
  let G' : Ψ.presheafFiber.obj (N.X k) ⟶ E := AddCommGrpCat.ofHom G
  have hG' : Ψ.presheafFiber.map (N.d j k) ≫ G' = F := by
    ext v : 2
    exact hG v
  refine ⟨(adj.homEquiv _ _).symm (funEquiv Ψ _ E G' ≫ e.inv), ?_⟩
  rw [← adj.homEquiv_naturality_left_symm, Equiv.symm_apply_eq, ← Category.assoc,
    Iso.comp_inv_eq, ← funEquiv_naturality, hG', Equiv.apply_symm_apply]

/-- A left adjoint sends a stalkwise acyclic complex with torsion-free stalks to an acyclic
complex, if its right adjoint sends skyscraper modules to presheaves of functions on fibers. -/
private theorem acyclic_map {ι : Type*} {H : (C'ᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤ SheafOfModules.{u} O}
    [H.Additive] {R : SheafOfModules.{u} O ⥤ (C'ᵒᵖ ⥤ AddCommGrpCat.{u})} (adj : H ⊣ R)
    (Φ : ι → GrothendieckTopology.Point.{u} J)
    (hΦ : (ObjectProperty.ofObj Φ).IsConservativeFamilyOfPoints)
    (Ψ : ι → GrothendieckTopology.Point.{u} J')
    (e : ∀ i, R.obj (sky (Φ i) O (AddCircle (1 : ℚ))) ≅
      funPresheaf (Ψ i) (coind (Φ i) O (AddCircle (1 : ℚ))))
    (N : CochainComplex (C'ᵒᵖ ⥤ AddCommGrpCat.{u}) ℤ)
    (htf : ∀ i n, Module.IsTorsionFree ℤ ((Ψ i).presheafFiber.obj (N.X n) : AddCommGrpCat.{u}))
    (hN : ∀ i, FiberAcyclic (Ψ i) N) :
    ((H.mapHomologicalComplex (.up ℤ)).obj N).Acyclic := by
  intro n
  rw [HomologicalComplex.exactAt_iff' _ (n - 1) n (n + 1) (by simp) (by simp)]
  refine exact_of_stalks O Φ hΦ _ (fun i ↦ ?_)
  rw [ShortComplex.ab_exact_iff]
  intro v hv
  exact stalk_exact_of_sky (Φ i) (H.map (N.d (n - 1) n)) (H.map (N.d n (n + 1)))
    (exists_factor adj (Φ i) (Ψ i) (e i) N (htf i) (hN i) (n - 1) n (n + 1) (by lia) rfl) v hv

end

section

/-! ### Augmentation ideals -/

section TorsionFreeObj

variable {A B : Type*} [Category* A] [Category* B] [Preadditive A] [Preadditive B]

/-- Multiplication by a nonzero integer is a monomorphism. -/
private def TorsionFreeObj (X : A) : Prop := ∀ n : ℤ, n ≠ 0 → Mono (n • 𝟙 X)

/-- Torsion-free objects are stable under isomorphisms. -/
private theorem TorsionFreeObj.of_iso {X Y : A} (e : X ≅ Y) (h : TorsionFreeObj X) :
    TorsionFreeObj Y := fun n hn ↦ by
  have := h n hn
  have he : n • 𝟙 Y = e.inv ≫ (n • 𝟙 X) ≫ e.hom := by simp
  rw [he]
  infer_instance

/-- Torsion-free objects are stable under binary biproducts. -/
private theorem TorsionFreeObj.biprod {X Y : A} [HasBinaryBiproduct X Y] (h : TorsionFreeObj X)
    (h' : TorsionFreeObj Y) : TorsionFreeObj (X ⊞ Y) :=
  fun n hn ↦ by
    have := h n hn
    have := h' n hn
    refine Preadditive.mono_of_cancel_zero _ (fun f hf ↦ ?_)
    have hf' : n • f = 0 := by simpa using hf
    refine biprod.hom_ext _ _ ?_ ?_
    · rw [← cancel_mono (n • 𝟙 X)]
      simp [← Preadditive.zsmul_comp, hf']
    · rw [← cancel_mono (n • 𝟙 Y)]
      simp [← Preadditive.zsmul_comp, hf']

/-- Additive functors which preserve monomorphisms preserve torsion-free objects. -/
private theorem TorsionFreeObj.map {X : A} (h : TorsionFreeObj X) (F : A ⥤ B) [F.Additive]
    [F.PreservesMonomorphisms] : TorsionFreeObj (F.obj X) := fun n hn ↦ by
  have := h n hn
  have : F.map (n • 𝟙 X) = n • 𝟙 (F.obj X) := by rw [F.map_zsmul, F.map_id]
  rw [← this]
  infer_instance

/-- A torsion-free object of abelian groups is a torsion-free module over the integers. -/
private theorem TorsionFreeObj.isTorsionFree {X : AddCommGrpCat.{u}} (h : TorsionFreeObj X) :
    Module.IsTorsionFree ℤ X := by
  refine .of_smul_eq_zero (fun n x hx ↦ ?_)
  by_cases hn : n = 0
  · exact Or.inl hn
  · refine Or.inr ?_
    have := h n hn
    rw [AddCommGrpCat.mono_iff_injective] at this
    apply this
    rw [map_zero]
    exact hx

/-- Subobjects of torsion-free objects are torsion-free. -/
private theorem TorsionFreeObj.of_mono {X Y : A} (i : X ⟶ Y) [Mono i] (h : TorsionFreeObj Y) :
    TorsionFreeObj X := fun n hn ↦ by
  have := h n hn
  have h' : (n • 𝟙 X) ≫ i = i ≫ (n • 𝟙 Y) := by simp
  have : Mono ((n • 𝟙 X) ≫ i) := by
    rw [h']
    infer_instance
  exact mono_of_mono _ i

end TorsionFreeObj

/-- The formal integral sums of elements with coefficients adding up to zero. For an abelian group
this is the augmentation ideal of its group ring, as an abelian group. -/
private noncomputable def augIdeal (M : Type u) : AddSubgroup (M →₀ ℤ) :=
  (Finsupp.liftAddHom (fun _ : M ↦ AddMonoidHom.id ℤ)).ker

/-- Maps of sets preserve augmentation ideals. -/
private theorem mapDomain_mem_augIdeal {M N : Type u} (φ : M → N) (f : M →₀ ℤ)
    (hf : f ∈ augIdeal M) : Finsupp.mapDomain φ f ∈ augIdeal N := by
  rw [augIdeal, AddMonoidHom.mem_ker, Finsupp.liftAddHom_apply] at hf ⊢
  rw [Finsupp.sum_mapDomain_index (by simp) (by simp)]
  exact hf

/-- The functor sending an abelian group to the augmentation ideal of its group ring. -/
private noncomputable def aug : AddCommGrpCat.{u} ⥤ AddCommGrpCat.{u} where
  obj M := AddCommGrpCat.of (augIdeal M)
  map {M N} φ := AddCommGrpCat.ofHom
    (((Finsupp.mapDomain.addMonoidHom φ).comp (augIdeal M).subtype).codRestrict (augIdeal N)
      (fun f ↦ mapDomain_mem_augIdeal φ f.1 f.2))
  map_id _ := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun _ ↦ Subtype.ext Finsupp.mapDomain_id)
  map_comp φ ψ :=
    AddCommGrpCat.hom_ext (AddMonoidHom.ext fun f ↦ Subtype.ext
      (Finsupp.mapDomain_comp (v := (f : augIdeal _).1) (f := φ) (g := ψ)))

private instance instAugZero : aug.{u}.PreservesZeroMorphisms where
  map_zero M N := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun f ↦ Subtype.ext (by
    have hf : (f : augIdeal M).1.sum (fun _ n ↦ n) = 0 := (f : augIdeal M).2
    change Finsupp.sum (f : augIdeal M).1 (fun _ n ↦ Finsupp.singleAddHom (0 : N) n) = 0
    rw [← map_finsuppSum, hf, map_zero]))

/-- The canonical map from the augmentation ideal to the group. -/
private noncomputable def augπ : aug.{u} ⟶ 𝟭 _ where
  app M := AddCommGrpCat.ofHom
    ((Finsupp.liftAddHom (fun m : M ↦ (zmultiplesHom M) m)).comp (augIdeal M).subtype)
  naturality M N φ := by
    ext f
    change Finsupp.sum (Finsupp.mapDomain φ (f : augIdeal M).1) (fun m n ↦ n • m) =
      φ (Finsupp.sum (f : augIdeal M).1 (fun m n ↦ n • m))
    rw [Finsupp.sum_mapDomain_index (by simp) (by intros; rw [add_smul]), map_finsuppSum]
    simp

/-- Differences of group elements lie in the augmentation ideal. -/
private theorem single_sub_mem {M : Type u} (a b : M) :
    Finsupp.single a 1 - Finsupp.single b 1 ∈ augIdeal M := by
  rw [augIdeal, AddMonoidHom.mem_ker, map_sub, Finsupp.liftAddHom_apply_single,
    Finsupp.liftAddHom_apply_single, sub_self]

/-- The canonical map sends the difference of `m` and zero to `m`. -/
private theorem augπ_single (M : AddCommGrpCat.{u}) (m : M) :
    augπ.app M (⟨Finsupp.single m 1 - Finsupp.single 0 1, single_sub_mem m 0⟩ : augIdeal M) =
      m := by
  change Finsupp.liftAddHom (fun m : M ↦ (zmultiplesHom M) m)
    (Finsupp.single m 1 - Finsupp.single 0 1) = m
  rw [map_sub, Finsupp.liftAddHom_apply_single, Finsupp.liftAddHom_apply_single]
  simp

private instance instAugπEpi (M : AddCommGrpCat.{u}) : Epi (augπ.app M) := by
  rw [AddCommGrpCat.epi_iff_surjective]
  exact fun m ↦ ⟨_, augπ_single M m⟩

/-- Augmentation ideals are torsion-free. -/
private theorem torsionFreeObj_aug (M : AddCommGrpCat.{u}) :
    TorsionFreeObj (aug.obj M) := fun n hn ↦ by
  rw [AddCommGrpCat.mono_iff_injective, injective_iff_map_eq_zero]
  intro f hf
  apply Subtype.ext
  have hf' : n • (f : augIdeal M).1 = 0 := congrArg Subtype.val hf
  exact (smul_eq_zero.1 hf').resolve_left hn

end

section

/-! ### Torsion-free replacements -/

variable {C : Type u₁} [Category.{v₁} C]

/-- Sectionwise augmentation ideals. -/
private noncomputable def augPre : (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤ (Cᵒᵖ ⥤ AddCommGrpCat.{u}) :=
  (Functor.whiskeringRight _ _ _).obj aug

private instance instAugPreZero : (augPre (C := C)).PreservesZeroMorphisms where
  map_zero P Q := by
    ext V : 2
    exact aug.map_zero _ _

/-- The sectionwise canonical map from the augmentation ideal. -/
private noncomputable def augPreπ (P : Cᵒᵖ ⥤ AddCommGrpCat.{u}) : augPre.obj P ⟶ P where
  app V := augπ.app (P.obj V)
  naturality _ _ f := augπ.naturality (P.map f)

/-- The canonical map from sectionwise augmentation ideals is natural. -/
private theorem augPreπ_naturality {P Q : Cᵒᵖ ⥤ AddCommGrpCat.{u}} (f : P ⟶ Q) :
    augPre.map f ≫ augPreπ Q = augPreπ P ≫ f := by
  ext V : 2
  exact augπ.naturality (f.app V)

private instance instAugPreπEpi (P : Cᵒᵖ ⥤ AddCommGrpCat.{u}) : Epi (augPreπ P) := by
  have (V : Cᵒᵖ) : Epi ((augPreπ P).app V) := inferInstanceAs (Epi (augπ.app (P.obj V)))
  exact NatTrans.epi_of_epi_app _

/-- Termwise sectionwise augmentation ideals of a complex. -/
private noncomputable def augCx : CochainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℤ ⥤
    CochainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℤ :=
  augPre.mapHomologicalComplex (.up ℤ)

/-- The canonical map from the termwise augmentation ideals. -/
private noncomputable def augCxπ : augCx ⟶ 𝟭 (CochainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℤ) where
  app M :=
    { f i := augPreπ (M.X i)
      comm' i j _ := by
        ext V : 2
        exact (augπ.naturality ((M.d i j).app V)).symm }
  naturality M N φ := by
    ext i V : 3
    exact augπ.naturality ((φ.f i).app V)

private instance instAugCxπEpi (M : CochainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℤ) :
    Epi (augCxπ.app M) := by
  have (i : ℤ) : Epi ((augCxπ.app M).f i) := inferInstanceAs (Epi (augPreπ (M.X i)))
  exact HomologicalComplex.epi_of_epi_f _ this

/-- The kernel of the termwise augmentation map. -/
private noncomputable def augKer : CochainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℤ ⥤
    CochainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℤ :=
  kernel (augCxπ : _ ⟶ 𝟭 (CochainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℤ))

/-- The inclusion of the kernel of the termwise augmentation map. -/
private noncomputable def augKerι :
    (augKer : CochainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℤ ⥤ _) ⟶ augCx :=
  kernel.ι (augCxπ : _ ⟶ 𝟭 (CochainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℤ))

/-- The kernel is killed by the augmentation map. -/
private theorem augKerι_comp : (augKerι : _ ⟶ augCx) ≫ augCxπ =
    (0 : augKer ⟶ 𝟭 (CochainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℤ)) :=
  kernel.condition _

private instance instAugKerιMono :
    Mono (augKerι : (augKer : CochainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℤ ⥤ _) ⟶ augCx) :=
  inferInstanceAs (Mono (kernel.ι
    (augCxπ : _ ⟶ 𝟭 (CochainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℤ))))

/-- The short exact sequence defining the torsion-free replacement. -/
private noncomputable def flatSeq (M : CochainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℤ) :
    ShortComplex (CochainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℤ) :=
  ShortComplex.mk (augKerι.app M) (augCxπ.app M) (by
    rw [← NatTrans.comp_app, augKerι_comp, NatTrans.app_zero])

/-- The sequence defining the torsion-free replacement is short exact. -/
private theorem flatSeq_shortExact (M : CochainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℤ) :
    (flatSeq M).ShortExact where
  exact := by
    let S : ShortComplex (CochainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℤ ⥤
        CochainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℤ) :=
      ShortComplex.mk augKerι augCxπ augKerι_comp
    have hS : S.Exact := S.exact_of_f_is_kernel (kernelIsKernel _)
    exact hS.map ((evaluation _ _).obj M)
  mono_f := inferInstanceAs (Mono (augKerι.app M))
  epi_g := inferInstanceAs (Epi (augCxπ.app M))

/-- A functorial replacement of complexes of abelian presheaves by torsion-free ones. -/
private noncomputable def flatRepl : CochainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℤ ⥤
    CochainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℤ :=
  coneFunctor augKerι

/-- The comparison map of the torsion-free replacement. -/
private noncomputable def flatReplπ :
    flatRepl ⟶ 𝟭 (CochainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℤ) where
  app M := mappingCone.descShortComplex (flatSeq M)
  naturality M M' u :=
    mappingCone.map_descShortComplex (flatSeq M) (flatSeq M')
      { τ₁ := augKer.map u
        τ₂ := augCx.map u
        τ₃ := u
        comm₁₂ := (augKerι.naturality u)
        comm₂₃ := (augCxπ.naturality u) }

private instance instFlatReplπQuasiIso (M : CochainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℤ) :
    QuasiIso (flatReplπ.app M) :=
  mappingCone.quasiIso_descShortComplex (flatSeq_shortExact M)

/-- The terms of a cone of torsion-free complexes are torsion-free. -/
private theorem torsionFreeObj_cone {A : Type*} [Category* A] [Abelian A]
    {K L : CochainComplex A ℤ} (φ : K ⟶ L) (hK : ∀ n, TorsionFreeObj (K.X n))
    (hL : ∀ n, TorsionFreeObj (L.X n)) (n : ℤ) : TorsionFreeObj ((mappingCone φ).X n) :=
  .of_iso (HomologicalComplex.homotopyCofiber.XIsoBiprod φ n (n + 1) rfl).symm
    (.biprod (hK _) (hL _))

/-- The terms of the torsion-free replacement are torsion-free. -/
private theorem torsionFreeObj_flatRepl (M : CochainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℤ) (n : ℤ) :
    TorsionFreeObj ((flatRepl.obj M).X n) := by
  have h₂ (n : ℤ) : TorsionFreeObj ((augCx.obj M).X n) := fun k hk ↦ by
    have (V : Cᵒᵖ) : Mono ((k • 𝟙 ((augCx.obj M).X n)).app V) := by
      have := torsionFreeObj_aug ((M.X n).obj V) k hk
      exact this
    exact NatTrans.mono_of_mono_app _
  have h₁ (n : ℤ) : TorsionFreeObj ((augKer.obj M).X n) := by
    have := (flatSeq_shortExact M).mono_f
    have : Mono ((augKerι.app M).f n) := inferInstanceAs (Mono ((flatSeq M).f.f n))
    exact .of_mono ((augKerι.app M).f n) (h₂ n)
  exact torsionFreeObj_cone _ h₁ h₂ n

end

section

/-! ### Torsion-free replacements after a left adjoint -/

/-- A morphism is a quasi-isomorphism if and only if its cone is acyclic. -/
private theorem quasiIso_iff_acyclic_cone {A : Type*} [Category* A] [Abelian A]
    {K L : CochainComplex A ℤ} (φ : K ⟶ L) : QuasiIso φ ↔ (mappingCone φ).Acyclic := by
  rw [← HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic,
    ← HomologicalComplex.mem_quasiIso_iff, ← HomotopyCategory.quotient_map_mem_quasiIso_iff,
    HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic]
  exact ObjectProperty.trW_iff_of_distinguished _ _
    (HomotopyCategory.mappingCone_triangleh_distinguished φ)

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} [LocallySmall.{u} C]
  [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  {O : Sheaf J RingCat.{u}}
  {C' : Type u₂} [Category.{v₂} C'] {J' : GrothendieckTopology C'} [LocallySmall.{u} C']

private instance instFiberAdditive (Ψ : GrothendieckTopology.Point.{u} J') :
    (Ψ.presheafFiber (A := AddCommGrpCat.{u})).Additive where
  map_add {P Q f g} := by
    refine Ψ.presheafFiber_hom_ext (fun X x ↦ ?_)
    simp [Preadditive.comp_add]

omit [LocallySmall.{u} C'] in
/-- The cone of a stalkwise quasi-isomorphism is stalkwise acyclic. -/
private theorem fiberAcyclic_cone (Ψ : GrothendieckTopology.Point.{u} J')
    {M M' : CochainComplex (C'ᵒᵖ ⥤ AddCommGrpCat.{u}) ℤ} (v : M ⟶ M')
    (hv : QuasiIso ((Ψ.presheafFiber.mapHomologicalComplex (.up ℤ)).map v)) :
    FiberAcyclic Ψ (mappingCone v) := by
  rw [quasiIso_iff_acyclic_cone] at hv
  have hv' : ((Ψ.presheafFiber.mapHomologicalComplex (.up ℤ)).obj (mappingCone v)).Acyclic :=
    fun i ↦ (hv i).of_iso (mappingCone.mapHomologicalComplexIso v Ψ.presheafFiber).symm
  intro i j k hij hjk w hw
  have h := hv' j
  rw [HomologicalComplex.exactAt_iff' _ i j k (by simp; lia) (by simp; lia),
    ShortComplex.ab_exact_iff] at h
  exact h w hw

/-- A left adjoint sends torsion-free replacements of stalkwise quasi-isomorphisms to
quasi-isomorphisms, if its right adjoint sends skyscraper modules to presheaves of functions on
fibers. -/
private theorem quasiIso_map_flatRepl {ι : Type*}
    {H : (C'ᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤ SheafOfModules.{u} O} [H.Additive]
    {R : SheafOfModules.{u} O ⥤ (C'ᵒᵖ ⥤ AddCommGrpCat.{u})} (adj : H ⊣ R)
    (Φ : ι → GrothendieckTopology.Point.{u} J)
    (hΦ : (ObjectProperty.ofObj Φ).IsConservativeFamilyOfPoints)
    (Ψ : ι → GrothendieckTopology.Point.{u} J')
    (e : ∀ i, R.obj (sky (Φ i) O (AddCircle (1 : ℚ))) ≅
      funPresheaf (Ψ i) (coind (Φ i) O (AddCircle (1 : ℚ))))
    {M M' : CochainComplex (C'ᵒᵖ ⥤ AddCommGrpCat.{u}) ℤ} (v : M ⟶ M')
    (hv : ∀ i, QuasiIso (((Ψ i).presheafFiber.mapHomologicalComplex (.up ℤ)).map v)) :
    QuasiIso ((H.mapHomologicalComplex (.up ℤ)).map (flatRepl.map v)) := by
  rw [quasiIso_iff_acyclic_cone]
  intro n
  refine HomologicalComplex.ExactAt.of_iso ?_
    (mappingCone.mapHomologicalComplexIso (flatRepl.map v) H)
  revert n
  refine acyclic_map adj Φ hΦ Ψ e _ (fun i n ↦ ?_) (fun i ↦ fiberAcyclic_cone _ _ ?_)
  · exact ((torsionFreeObj_cone _ (torsionFreeObj_flatRepl M) (torsionFreeObj_flatRepl M') n).map
      (Ψ i).presheafFiber).isTorsionFree
  · have := hv i
    have h := congrArg ((Ψ i).presheafFiber.mapHomologicalComplex (.up ℤ)).map
      (flatReplπ.naturality v)
    rw [Functor.map_comp, Functor.map_comp] at h
    rw [← quasiIso_iff_comp_right _
      (((Ψ i).presheafFiber.mapHomologicalComplex (.up ℤ)).map (flatReplπ.app M')), h]
    dsimp
    infer_instance

end

section

/-! ### Extension of scalars from the integers -/

variable {C : Type u₁} [Category.{v₁} C] (R : Cᵒᵖ ⥤ RingCat.{u})

/-- The additive map on tensor products over the integers. -/
private noncomputable def tensorMap {A A' B B' : Type u} [AddCommGroup A] [AddCommGroup A']
    [AddCommGroup B] [AddCommGroup B'] (f : A →+ A') (g : B →+ B') : A ⊗[ℤ] B →+ A' ⊗[ℤ] B' :=
  (TensorProduct.map f.toIntLinearMap g.toIntLinearMap).toAddMonoidHom

/-- Additive maps out of a tensor product are determined on pure tensors. -/
private theorem tensor_addHom_ext {A B D : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup D]
    {f g : A ⊗[ℤ] B →+ D} (h : ∀ a b, f (a ⊗ₜ b) = g (a ⊗ₜ b)) : f = g := by
  refine AddMonoidHom.ext fun t ↦ ?_
  induction t with
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | tmul a b => exact h a b

/-- The presheaf of abelian groups underlying an extension of scalars from the integers. -/
private noncomputable def extIntAb (P : Cᵒᵖ ⥤ AddCommGrpCat.{u}) : Cᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj V := AddCommGrpCat.of (R.obj V ⊗[ℤ] P.obj V)
  map f := AddCommGrpCat.ofHom (tensorMap (R.map f).hom.toAddMonoidHom (P.map f).hom)
  map_id V := AddCommGrpCat.hom_ext (tensor_addHom_ext fun r p ↦ by
    change (R.map (𝟙 V)).hom r ⊗ₜ[ℤ] (P.map (𝟙 V)).hom p = r ⊗ₜ p
    simp)
  map_comp f g := AddCommGrpCat.hom_ext (tensor_addHom_ext fun r p ↦ by
    change (R.map (f ≫ g)).hom r ⊗ₜ[ℤ] (P.map (f ≫ g)).hom p =
      (R.map g).hom ((R.map f).hom r) ⊗ₜ[ℤ] (P.map g).hom ((P.map f).hom p)
    simp)

private noncomputable instance instExtIntAbModule (P : Cᵒᵖ ⥤ AddCommGrpCat.{u}) (V : Cᵒᵖ) :
    Module (R.obj V) ((extIntAb R P).obj V) :=
  inferInstanceAs (Module (R.obj V) (R.obj V ⊗[ℤ] P.obj V))

/-- The extension of scalars from the integers of a presheaf of abelian groups. -/
private noncomputable def extInt (P : Cᵒᵖ ⥤ AddCommGrpCat.{u}) : PresheafOfModules.{u} R :=
  PresheafOfModules.ofPresheaf (extIntAb R P) (by
    intro V W f r t
    let F : (extIntAb R P).obj V →+ (extIntAb R P).obj W := ((extIntAb R P).map f).hom
    have h : F.comp (DistribSMul.toAddMonoidHom _ r) =
        (DistribSMul.toAddMonoidHom ((extIntAb R P).obj W) (R.map f r)).comp F := by
      refine tensor_addHom_ext fun s p ↦ ?_
      change (R.map f).hom (r * s) ⊗ₜ[ℤ] (P.map f).hom p =
        ((R.map f).hom r * (R.map f).hom s) ⊗ₜ[ℤ] (P.map f).hom p
      rw [map_mul]
    exact DFunLike.congr_fun h t)

variable {R}

/-- The additive map out of a tensor product with a module given by an additive map. -/
private noncomputable def actLift {S A B : Type u} [Ring S] [AddCommGroup A] [AddCommGroup B]
    [Module S B] (k : A →+ B) : S ⊗[ℤ] A →+ B :=
  TensorProduct.liftAddHom
    { toFun r := (DistribSMul.toAddMonoidHom B r).comp k
      map_zero' := by ext a; exact zero_smul S (k a)
      map_add' r s := by ext a; exact add_smul r s (k a) }
    (fun n r a ↦ by
      change (n • r) • k a = r • k (n • a)
      rw [map_zsmul, smul_assoc, smul_comm])

/-- The morphism from an extension of scalars given by a morphism of abelian presheaves. -/
private noncomputable def extIntLift {P : Cᵒᵖ ⥤ AddCommGrpCat.{u}} {M : PresheafOfModules.{u} R}
    (k : P ⟶ M.presheaf) : extInt R P ⟶ M :=
  PresheafOfModules.homMk
    { app V := AddCommGrpCat.ofHom (X := R.obj V ⊗[ℤ] P.obj V) (Y := M.obj V)
        (actLift (S := R.obj V) (k.app V).hom)
      naturality V W g := AddCommGrpCat.hom_ext (tensor_addHom_ext fun r p ↦ by
        have h := ConcreteCategory.congr_hom (k.naturality g) p
        change (R.map g).hom r • k.app W (P.map g p) = M.presheaf.map g (r • k.app V p)
        refine Eq.trans ?_ (M.map_smul g r (k.app V p)).symm
        exact congrArg (fun t : M.obj W ↦ (R.map g).hom r • t) h) }
    (fun V r t ↦ by
      let F : (extIntAb R P).obj V →+ M.obj V := actLift (S := R.obj V) (k.app V).hom
      have h : F.comp (DistribSMul.toAddMonoidHom _ r) =
          (DistribSMul.toAddMonoidHom (M.obj V) r).comp F := by
        refine tensor_addHom_ext fun s p ↦ ?_
        exact mul_smul r s (k.app V p)
      exact DFunLike.congr_fun h t)

/-- The universal property of the extension of scalars from the integers. -/
private noncomputable def extIntEquiv (P : Cᵒᵖ ⥤ AddCommGrpCat.{u}) (M : PresheafOfModules.{u} R) :
    (extInt R P ⟶ M) ≃ (P ⟶ M.presheaf) where
  toFun f :=
    { app V := AddCommGrpCat.ofHom (X := P.obj V) (Y := M.obj V)
        { toFun p := f.app V ((1 : R.obj V) ⊗ₜ[ℤ] p)
          map_zero' := by
            rw [TensorProduct.tmul_zero]
            exact map_zero _
          map_add' p q := by
            rw [TensorProduct.tmul_add]
            exact map_add _ _ _ }
      naturality V W g := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun p ↦ by
        have h := PresheafOfModules.naturality_apply f g ((1 : R.obj V) ⊗ₜ[ℤ] p)
        change f.app W ((1 : R.obj W) ⊗ₜ[ℤ] P.map g p) =
          M.map g (f.app V ((1 : R.obj V) ⊗ₜ[ℤ] p))
        rw [← h]
        change _ = f.app W ((R.map g).hom 1 ⊗ₜ[ℤ] P.map g p)
        rw [map_one]) }
  invFun k := extIntLift k
  left_inv f := by
    ext V : 1
    refine ModuleCat.hom_ext (LinearMap.toAddMonoidHom_injective (tensor_addHom_ext fun r p ↦ ?_))
    change r • f.app V ((1 : R.obj V) ⊗ₜ[ℤ] p) = f.app V (r ⊗ₜ[ℤ] p)
    have h := (f.app V).hom.map_smul r ((1 : R.obj V) ⊗ₜ[ℤ] p)
    refine h.symm.trans ?_
    exact congrArg (f.app V).hom (congrArg (· ⊗ₜ[ℤ] p) (mul_one r))
  right_inv k := by
    ext V p
    exact one_smul (R.obj V) (k.app V p)

/-- The universal property of the extension of scalars is natural in the target. -/
private theorem extIntEquiv_naturality {P : Cᵒᵖ ⥤ AddCommGrpCat.{u}} {M N : PresheafOfModules.{u} R}
    (f : extInt R P ⟶ M) (g : M ⟶ N) :
    extIntEquiv P N (f ≫ g) = extIntEquiv P M f ≫ (PresheafOfModules.toPresheaf R).map g := rfl

private instance instToPresheafIsRightAdjoint :
    (PresheafOfModules.toPresheaf.{u} R).IsRightAdjoint :=
  (Adjunction.adjunctionOfEquivLeft (fun P M ↦ extIntEquiv P M)
    (fun _ _ _ g f ↦ extIntEquiv_naturality f g)).isRightAdjoint

end

section

/-! ### The free module comonad -/

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} [LocallySmall.{u} C]
  [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  (O : Sheaf J RingCat.{u})

/-- The abelian presheaf underlying a sheaf of modules. -/
private noncomputable def under : SheafOfModules.{u} O ⥤ (Cᵒᵖ ⥤ AddCommGrpCat.{u}) :=
  SheafOfModules.forget O ⋙ PresheafOfModules.toPresheaf O.obj

private instance instUnderAdditive : (under O).Additive := by
  unfold under
  exact Functor.instAdditiveComp ..

private instance instUnderIsRightAdjoint : (under O).IsRightAdjoint := by
  have : (SheafOfModules.forget.{u} O ⋙
      PresheafOfModules.restrictScalars (𝟙 O.obj)).IsRightAdjoint :=
    (PresheafOfModules.sheafificationAdjunction (𝟙 O.obj)).isRightAdjoint
  exact Functor.isRightAdjoint_of_iso (F := (SheafOfModules.forget.{u} O ⋙
      PresheafOfModules.restrictScalars (𝟙 O.obj)) ⋙ PresheafOfModules.toPresheaf O.obj)
    (Iso.refl _)

/-- The free sheaf of modules on an abelian presheaf. -/
private noncomputable def freeMod : (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤ SheafOfModules.{u} O :=
  (under O).leftAdjoint

/-- The adjunction between the free sheaf of modules and the underlying abelian presheaf. -/
private noncomputable def freeAdj : freeMod O ⊣ under O := Adjunction.ofIsRightAdjoint _

private instance instFreeModAdditive : (freeMod O).Additive := (freeAdj O).left_adjoint_additive

/-- The torsion-free comonad on complexes of sheaves of modules. -/
private noncomputable def freeRepl : CochainComplex (SheafOfModules.{u} O) ℤ ⥤
    CochainComplex (SheafOfModules.{u} O) ℤ :=
  (under O).mapHomologicalComplex (.up ℤ) ⋙ flatRepl ⋙ (freeMod O).mapHomologicalComplex (.up ℤ)

/-- The counit of the free sheaf of modules on complexes. -/
private noncomputable def freeCounit : (under O).mapHomologicalComplex (.up ℤ) ⋙
    (freeMod O).mapHomologicalComplex (.up ℤ) ⟶ 𝟭 _ where
  app M := { f i := (freeAdj O).counit.app (M.X i) }

/-- The augmentation of the torsion-free comonad. -/
private noncomputable def freeReplπ : freeRepl O ⟶ 𝟭 _ where
  app M := ((freeMod O).mapHomologicalComplex (.up ℤ)).map
    (flatReplπ.app (((under O).mapHomologicalComplex (.up ℤ)).obj M)) ≫ (freeCounit O).app M
  naturality M N u := by
    have h₁ := flatReplπ.naturality (((under O).mapHomologicalComplex (.up ℤ)).map u)
    have h₂ := (freeCounit O).naturality u
    dsimp only [freeRepl, Functor.comp_map, Functor.id_map] at h₁ h₂ ⊢
    rw [← Functor.map_comp_assoc, h₁, Functor.map_comp_assoc, h₂, Category.assoc]

end

section

/-! ### Sections of the free module comonad -/

section Lift

variable {C : Type u₁} [Category.{v₁} C]

/-- The constant presheaf of integers. -/
private noncomputable def constInt : Cᵒᵖ ⥤ AddCommGrpCat.{u} :=
  (Functor.const _).obj (AddCommGrpCat.of (ULift.{u} ℤ))

/-- A section of the augmentation map of the integers. -/
private noncomputable def constIntLift :
    (constInt : Cᵒᵖ ⥤ AddCommGrpCat.{u}) ⟶ augPre.obj constInt where
  app V := AddCommGrpCat.ofHom (X := ULift.{u} ℤ) (Y := augIdeal (ULift.{u} ℤ))
    ((zmultiplesHom (augIdeal (ULift.{u} ℤ)) ⟨_, single_sub_mem (ULift.up 1) 0⟩).comp
      AddEquiv.ulift.toAddMonoidHom)
  naturality V W f := by
    refine (Category.id_comp _).trans (Eq.trans ?_ (congrArg (_ ≫ ·) (aug.map_id _)).symm)
    exact (Category.comp_id _).symm

/-- `constIntLift` is a section of the augmentation map. -/
private theorem constIntLift_π :
    constIntLift ≫ augPreπ (constInt : Cᵒᵖ ⥤ AddCommGrpCat.{u}) = 𝟙 _ := by
  ext V : 2
  refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun k ↦ ?_)
  let g : augIdeal (ULift.{u} ℤ) := ⟨_, single_sub_mem (ULift.up 1) 0⟩
  change augπ.app (AddCommGrpCat.of (ULift.{u} ℤ)) (k.down • g) = k
  refine (map_zsmul (augπ.app (AddCommGrpCat.of (ULift.{u} ℤ))).hom k.down g).trans ?_
  refine (congrArg (k.down • ·)
    (augπ_single (AddCommGrpCat.of (ULift.{u} ℤ)) (ULift.up 1))).trans ?_
  refine ULift.ext ?_
  simp

/-- The torsion-free replacement of the constant presheaf of integers, in one degree, has a
section. -/
private theorem exists_flat_section (n : ℤ) :
    ∃ t : (HomologicalComplex.single _ (.up ℤ) n).obj (constInt : Cᵒᵖ ⥤ AddCommGrpCat.{u}) ⟶
      flatRepl.obj ((HomologicalComplex.single _ (.up ℤ) n).obj constInt),
      t ≫ flatReplπ.app _ = 𝟙 _ := by
  let K := (HomologicalComplex.single _ (.up ℤ) n).obj (constInt : Cᵒᵖ ⥤ AddCommGrpCat.{u})
  let e : K.X n ≅ constInt := HomologicalComplex.singleObjXSelf (.up ℤ) n constInt
  let b : constInt ⟶ (augCx.obj K).X n := constIntLift ≫ augPre.map e.inv
  have hd (k : ℤ) : (augCx.obj K).d n k = 0 := by
    change augPre.map (K.d n k) = 0
    rw [show K.d n k = 0 from HomologicalComplex.single_obj_d _ _ _ _ _, Functor.map_zero]
  refine ⟨HomologicalComplex.mkHomFromSingle (b ≫ (mappingCone.inr (augKerι.app K)).f n) ?_, ?_⟩
  · intro k _
    change (b ≫ (mappingCone.inr (augKerι.app K)).f n) ≫ (mappingCone (augKerι.app K)).d n k = 0
    rw [Category.assoc, (mappingCone.inr (augKerι.app K)).comm, hd, zero_comp, comp_zero]
  · refine HomologicalComplex.from_single_hom_ext ?_
    rw [HomologicalComplex.comp_f, HomologicalComplex.mkHomFromSingle_f]
    let β : mappingCone (augKerι.app K) ⟶ K := mappingCone.descShortComplex (flatSeq K)
    have h₁ : (mappingCone.inr (augKerι.app K)).f n ≫ β.f n = augPreπ (K.X n) :=
      mappingCone.inr_f_descShortComplex_f (flatSeq K) n
    change (e.hom ≫ b ≫ (mappingCone.inr (augKerι.app K)).f n) ≫ β.f n = 𝟙 _
    rw [Category.assoc, Category.assoc, h₁]
    change e.hom ≫ (constIntLift ≫ augPre.map e.inv) ≫ augPreπ (K.X n) = 𝟙 _
    rw [Category.assoc, augPreπ_naturality, reassoc_of% constIntLift_π]
    exact e.hom_inv_id

end Lift

section Section

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} [LocallySmall.{u} C]
  [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  (O : Sheaf J RingCat.{u})

/-- A complex of sheaves of modules on which the torsion-free comonad has a section. -/
private def HasFreeSection (X : CochainComplex (SheafOfModules.{u} O) ℤ) : Prop :=
  ∃ s : X ⟶ (freeRepl O).obj X, s ≫ (freeReplπ O).app X = 𝟙 X

omit [LocallySmall.{u} C] in
/-- Sections pass to complexes on which the identity is a sum of maps through a complex with a
section. -/
private theorem HasFreeSection.of_sum {X Z : CochainComplex (SheafOfModules.{u} O) ℤ}
    (h : HasFreeSection O Z) {ι : Type*} (S : Finset ι) (v : ι → (X ⟶ Z)) (w : ι → (Z ⟶ X))
    (hvw : ∑ i ∈ S, v i ≫ w i = 𝟙 X) : HasFreeSection O X := by
  obtain ⟨s, hs⟩ := h
  refine ⟨∑ i ∈ S, v i ≫ s ≫ (freeRepl O).map (w i), ?_⟩
  rw [Preadditive.sum_comp, ← hvw]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  have h := (freeReplπ O).naturality (w i)
  dsimp only [Functor.id_map] at h
  rw [Category.assoc, Category.assoc, h, reassoc_of% hs]

omit [LocallySmall.{u} C] in
/-- The free module of rank one, in one degree, has a section. -/
private theorem hasFreeSection_free (n : ℤ) :
    HasFreeSection O (((freeMod O).mapHomologicalComplex (.up ℤ)).obj
      ((HomologicalComplex.single _ (.up ℤ) n).obj constInt)) := by
  obtain ⟨t, ht⟩ := exists_flat_section.{u} (C := C) n
  let K := (HomologicalComplex.single _ (.up ℤ) n).obj (constInt : Cᵒᵖ ⥤ AddCommGrpCat.{u})
  let ηK : K ⟶ ((under O).mapHomologicalComplex (.up ℤ)).obj
      (((freeMod O).mapHomologicalComplex (.up ℤ)).obj K) :=
    { f i := (freeAdj O).unit.app (K.X i)
      comm' i j _ := ((freeAdj O).unit.naturality (K.d i j)).symm }
  refine ⟨((freeMod O).mapHomologicalComplex (.up ℤ)).map (t ≫ flatRepl.map ηK), ?_⟩
  have h₁ : (t ≫ flatRepl.map ηK) ≫ flatReplπ.app _ = ηK := by
    have := flatReplπ.naturality ηK
    dsimp only [Functor.id_map] at this
    rw [Category.assoc, this, reassoc_of% ht]
  have h₂ : ((freeMod O).mapHomologicalComplex (.up ℤ)).map (t ≫ flatRepl.map ηK) ≫
      ((freeMod O).mapHomologicalComplex (.up ℤ)).map (flatReplπ.app
        (((under O).mapHomologicalComplex (.up ℤ)).obj
          (((freeMod O).mapHomologicalComplex (.up ℤ)).obj K))) ≫
      (freeCounit O).app (((freeMod O).mapHomologicalComplex (.up ℤ)).obj K) =
      ((freeMod O).mapHomologicalComplex (.up ℤ)).map ηK ≫
        (freeCounit O).app (((freeMod O).mapHomologicalComplex (.up ℤ)).obj K) := by
    rw [← Functor.map_comp_assoc, h₁]
  refine h₂.trans ?_
  ext i : 1
  exact (freeAdj O).left_triangle_components (K.X i)

omit [LocallySmall.{u} C] in
/-- A module on which the identity is a sum of maps through the free module of rank one has a
section in every degree. -/
private theorem hasFreeSection_single (n : ℤ) {G : SheafOfModules.{u} O} {ι : Type*} (S : Finset ι)
    (v : ι → (G ⟶ (freeMod O).obj constInt)) (w : ι → ((freeMod O).obj constInt ⟶ G))
    (hvw : ∑ i ∈ S, v i ≫ w i = 𝟙 G) :
    HasFreeSection O ((HomologicalComplex.single _ (.up ℤ) n).obj G) := by
  let e := (HomologicalComplex.singleMapHomologicalComplex (freeMod O) (.up ℤ) n).app
    (constInt : Cᵒᵖ ⥤ AddCommGrpCat.{u})
  refine (hasFreeSection_free O n).of_sum O S
    (fun i ↦ (HomologicalComplex.single _ _ n).map (v i) ≫ e.inv)
    (fun i ↦ e.hom ≫ (HomologicalComplex.single _ _ n).map (w i)) ?_
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp]
  rw [← Functor.map_sum, hvw, CategoryTheory.Functor.map_id]

end Section

end

section

/-! ### Left derived functors on bounded complexes -/

/-- Contracted complexes are stable under isomorphisms. -/
private theorem ConeContractible.of_iso {A B : Type*} [Category* A] [Category* B] [Abelian A]
    [Abelian B] (G : A ⥤ B) [G.Additive] {X Y : CochainComplex A ℤ} (e : X ≅ Y)
    (h : ConeContractible G X) : ConeContractible G Y := by
  obtain ⟨E, ι, h₁, h₂, ⟨H⟩⟩ := h
  refine ⟨E, ι, h₁, h₂, ⟨?_⟩⟩
  have hn : ι.app Y = e.inv ≫ ι.app X ≫ E.map e.hom := by
    have := ι.naturality e.hom
    dsimp only [Functor.id_map] at this
    rw [← this, e.inv_hom_id_assoc]
  exact (Homotopy.ofEq hn).trans (((H.compRight _).compLeft _).trans
    (Homotopy.ofEq (by rw [zero_comp, comp_zero])))

section

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} [LocallySmall.{u} C]
  [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  {O : Sheaf J RingCat.{u}}
  {C' : Type u₂} [Category.{v₂} C'] {J' : GrothendieckTopology C'} [LocallySmall.{u} C']
  [HasSheafify J' AddCommGrpCat.{u}] [J'.WEqualsLocallyBijective AddCommGrpCat.{u}]
  {O' : Sheaf J' RingCat.{u}}

/-- The torsion-free comonad preserves quasi-isomorphisms. -/
private theorem quasiIso_freeRepl {ι : Type*} (Φ : ι → GrothendieckTopology.Point.{u} J)
    (hΦ : (ObjectProperty.ofObj Φ).IsConservativeFamilyOfPoints)
    {M M' : CochainComplex (SheafOfModules.{u} O) ℤ} (v : M ⟶ M') [QuasiIso v] :
    QuasiIso ((freeRepl O).map v) :=
  quasiIso_map_flatRepl (freeAdj O) Φ hΦ Φ (fun _ ↦ Iso.refl _)
    (((under O).mapHomologicalComplex (.up ℤ)).map v)
    (fun i ↦ HomologicalComplex.quasiIso_map_of_preservesHomology v (stalkFunctor (Φ i) O))

/-- A left adjoint preserves quasi-isomorphisms after the torsion-free comonad, if its right
adjoint sends skyscraper modules to presheaves of functions on fibers. -/
private theorem quasiIso_map_freeRepl {G : SheafOfModules.{u} O ⥤ SheafOfModules.{u} O'}
    [G.Additive] {R : SheafOfModules.{u} O' ⥤ SheafOfModules.{u} O} (adj : G ⊣ R) {ι : Type*}
    (Φ : ι → GrothendieckTopology.Point.{u} J')
    (hΦ : (ObjectProperty.ofObj Φ).IsConservativeFamilyOfPoints)
    (Ψ : ι → GrothendieckTopology.Point.{u} J)
    (e : ∀ i, (under O).obj (R.obj (sky (Φ i) O' (AddCircle (1 : ℚ)))) ≅
      funPresheaf (Ψ i) (coind (Φ i) O' (AddCircle (1 : ℚ))))
    {M M' : CochainComplex (SheafOfModules.{u} O) ℤ} (v : M ⟶ M') [QuasiIso v] :
    QuasiIso ((G.mapHomologicalComplex (.up ℤ)).map ((freeRepl O).map v)) :=
  quasiIso_map_flatRepl (H := freeMod O ⋙ G) (R := R ⋙ under O) ((freeAdj O).comp adj) Φ hΦ Ψ e
    (((under O).mapHomologicalComplex (.up ℤ)).map v)
    (fun i ↦ HomologicalComplex.quasiIso_map_of_preservesHomology v (stalkFunctor (Ψ i) O))

/-- A left derived functor of a left adjoint between sheaves of modules is computed termwise on
bounded complexes whose terms are sum-retracts of the free module of rank one. -/
private theorem isIso_counit_of_bounded [HasDerivedCategory (SheafOfModules.{u} O)]
    [HasDerivedCategory (SheafOfModules.{u} O')] {G : SheafOfModules.{u} O ⥤ SheafOfModules.{u} O'}
    [G.Additive] {R : SheafOfModules.{u} O' ⥤ SheafOfModules.{u} O} (adj : G ⊣ R) {ι ι' : Type*}
    (Φ₀ : ι' → GrothendieckTopology.Point.{u} J)
    (hΦ₀ : (ObjectProperty.ofObj Φ₀).IsConservativeFamilyOfPoints)
    (Φ : ι → GrothendieckTopology.Point.{u} J')
    (hΦ : (ObjectProperty.ofObj Φ).IsConservativeFamilyOfPoints)
    (Ψ : ι → GrothendieckTopology.Point.{u} J)
    (e : ∀ i, (under O).obj (R.obj (sky (Φ i) O' (AddCircle (1 : ℚ)))) ≅
      funPresheaf (Ψ i) (coind (Φ i) O' (AddCircle (1 : ℚ))))
    (T : DerivedCategory (SheafOfModules.{u} O) ⥤ DerivedCategory (SheafOfModules.{u} O'))
    (ε : DerivedCategory.Q ⋙ T ⟶ G.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)
    [T.IsLeftDerivedFunctor ε (HomologicalComplex.quasiIso (SheafOfModules.{u} O) (.up ℤ))]
    (K : CochainComplex (SheafOfModules.{u} O) ℤ) (m : ℕ) (a : ℤ)
    (hK : ∀ n : ℤ, n < a ∨ a + m ≤ n → IsZero (K.X n))
    (hK' : ∀ n : ℤ, ∃ (r : ℕ) (v : Fin r → (K.X n ⟶ (freeMod O).obj constInt))
      (w : Fin r → ((freeMod O).obj constInt ⟶ K.X n)), ∑ i, v i ≫ w i = 𝟙 (K.X n)) :
    IsIso (ε.app K) := by
  have hG : ConeContractible G K := by
    refine bounded_induction (ConeContractible G) (fun _ _ e h ↦ h.of_iso G e)
      (fun _ _ _ i p δ hT h' h'' ↦ ConeContractible.of_distinguished G i p δ hT h' h'') m a K hK
      (fun n ↦ ?_)
    obtain ⟨r, v, w, hw⟩ := hK' n
    obtain ⟨s, hs⟩ := hasFreeSection_single O n Finset.univ v w hw
    exact ConeContractible.of_section G (freeRepl O) (freeReplπ O)
      (fun _ _ u _ ↦ quasiIso_freeRepl Φ₀ hΦ₀ u)
      (fun _ _ u _ ↦ quasiIso_map_freeRepl adj Φ hΦ Ψ e u) _ s hs
  obtain ⟨θ, α, h₁, h₂, s, hs⟩ := hG.exists_section
  refine isIso_counit_of_section DerivedCategory.Q
    (HomologicalComplex.quasiIso (SheafOfModules.{u} O) (.up ℤ)) _ T ε θ α ?_ ?_ K s
    (by rw [hs, CategoryTheory.Functor.map_id]) (by rw [hs, CategoryTheory.Functor.map_id])
  · intro M M' u hu
    exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 (h₁ u hu)
  · intro M M' u hu
    exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 (h₂ u hu)

end

end

section

/-! ### Geometric points and the étale inverse image -/

set_option backward.isDefEq.respectTransparency false

section Points

variable {X Y : Scheme.{u}} (f : X ⟶ Y) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (s : Spec (.of Ω) ⟶ X)

/-- A geometric point of a base change, as a morphism over the base. -/
private def fiberHom {V : Y.Etale}
    (g : (Scheme.pointSmallEtale s).fiber.obj ((etaleBaseChange f).obj V)) :
    Over.mk s ⟶ (Scheme.Etale.forget X).obj ((etaleBaseChange f).obj V) := g

/-- A geometric point of a base change lies over the given point. -/
private theorem fiberHom_w {V : Y.Etale}
    (g : (Scheme.pointSmallEtale s).fiber.obj ((etaleBaseChange f).obj V)) :
    (fiberHom f s g).left ≫ pullback.snd V.hom f = s :=
  Over.w (fiberHom f s g)

/-- Geometric points of a base change are geometric points of the original scheme. -/
private noncomputable def fiberEquiv (V : Y.Etale) :
    (Scheme.pointSmallEtale s).fiber.obj ((etaleBaseChange f).obj V) ≃
      (Scheme.pointSmallEtale (s ≫ f)).fiber.obj V where
  toFun g := Over.homMk (U := Over.mk (s ≫ f)) (V := (Scheme.Etale.forget Y).obj V)
    ((fiberHom f s g).left ≫ pullback.fst V.hom f) (by
      change ((fiberHom f s g).left ≫ pullback.fst V.hom f) ≫ V.hom = s ≫ f
      rw [Category.assoc, pullback.condition, ← Category.assoc, fiberHom_w])
  invFun g := Over.homMk (U := Over.mk s)
    (V := (Scheme.Etale.forget X).obj ((etaleBaseChange f).obj V))
    (pullback.lift (show Over.mk (s ≫ f) ⟶ (Scheme.Etale.forget Y).obj V from g).left s
      (Over.w (show Over.mk (s ≫ f) ⟶ (Scheme.Etale.forget Y).obj V from g)))
    (pullback.lift_snd _ _ _)
  left_inv g := by
    refine Over.OverMorphism.ext (pullback.hom_ext ?_ ?_)
    · exact pullback.lift_fst _ _ _
    · exact (pullback.lift_snd _ _ _).trans (fiberHom_w f s g).symm
  right_inv g := by
    refine Over.OverMorphism.ext ?_
    exact pullback.lift_fst _ _ _

/-- The identification of geometric points of a base change is natural. -/
private theorem fiberEquiv_naturality {V W : Y.Etale} (h : V ⟶ W)
    (g : (Scheme.pointSmallEtale s).fiber.obj ((etaleBaseChange f).obj V)) :
    fiberEquiv f s W ((Scheme.pointSmallEtale s).fiber.map ((etaleBaseChange f).map h) g) =
      (Scheme.pointSmallEtale (s ≫ f)).fiber.map h (fiberEquiv f s V g) := by
  refine Over.OverMorphism.ext ?_
  change ((fiberHom f s g).left ≫ ((etaleBaseChange f).map h).left) ≫ pullback.fst W.hom f =
    ((fiberHom f s g).left ≫ pullback.fst V.hom f) ≫ h.left
  rw [Category.assoc, Category.assoc]
  congr 1
  exact pullback.lift_fst _ _ _

/-- The direct image of functions on a geometric point is functions on the image point. -/
private noncomputable def funPushIso (E : AddCommGrpCat.{u}) :
    (etaleBaseChange f).op ⋙ funPresheaf (Scheme.pointSmallEtale s) E ≅
      funPresheaf (Scheme.pointSmallEtale (s ≫ f)) E :=
  NatIso.ofComponents
    (fun V ↦
      { hom := funLift _ (fun x ↦ funEval (Scheme.pointSmallEtale s) E
          (op ((etaleBaseChange f).obj V.unop)) ((fiberEquiv f s V.unop).symm x))
        inv := funLift (X := op ((etaleBaseChange f).obj V.unop)) _
          (fun x ↦ funEval (Scheme.pointSmallEtale (s ≫ f)) E V
          (fiberEquiv f s V.unop x))
        hom_inv_id := by
          refine funPresheaf_ext (X := op ((etaleBaseChange f).obj V.unop)) _ (fun x ↦ ?_)
          rw [Category.assoc, funLift_eval, funLift_eval, Equiv.symm_apply_apply, Category.id_comp]
        inv_hom_id := by
          refine funPresheaf_ext _ (fun x ↦ ?_)
          rw [Category.assoc, funLift_eval, funLift_eval, Equiv.apply_symm_apply,
            Category.id_comp] })
    (fun {V W} h ↦ by
      refine funPresheaf_ext _ (fun x ↦ ?_)
      obtain ⟨y, rfl⟩ := (fiberEquiv f s W.unop).surjective x
      rw [Category.assoc, Category.assoc, funLift_eval, funPresheaf_map_eval,
        ← fiberEquiv_naturality, funLift_eval, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      rfl)

end Points

section Counit

attribute [local instance] HasDerivedCategory.standard

variable {O : ∀ X : Scheme.{u}, EtaleStructureSource X} {X Y : Scheme.{u}} {f : X ⟶ Y}

/-- The geometric points of a scheme used to test exactness. -/
private noncomputable abbrev geomPt (X : Scheme.{u}) (x : X) :
    Spec (.of (SeparableClosure (X.residueField x))) ⟶ X :=
  (Scheme.SpecToEquivOfField (SeparableClosure (X.residueField x)) _).2
    ⟨x, CommRingCat.ofHom (algebraMap (X.residueField x) _)⟩

/-- The derived étale inverse image is computed termwise on bounded complexes whose terms are
sum-retracts of the free module of rank one. -/
private theorem isIso_etale_counit (D : EtaleRingedMapSource O f) (L : EtaleDerivedPullbackSource D)
    (K : CochainComplex (EtaleModules O Y) ℤ) (m : ℕ) (a : ℤ)
    (hK : ∀ n : ℤ, n < a ∨ a + m ≤ n → IsZero (K.X n))
    (hK' : ∀ n : ℤ, ∃ (r : ℕ)
      (v : Fin r → (K.X n ⟶ (freeMod (etaleStructureRing O Y)).obj constInt))
      (w : Fin r → ((freeMod (etaleStructureRing O Y)).obj constInt ⟶ K.X n)),
      ∑ i, v i ≫ w i = 𝟙 (K.X n)) :
    IsIso ((etaleDerivedPullbackCounit L).app K) :=
  isIso_counit_of_bounded (etalePullPushAdjunction D)
    (fun y : Y ↦ Scheme.pointSmallEtale (geomPt Y y))
    (Scheme.isConservativeFamilyOfPoints_pointSmallEtale' Y)
    (fun x : X ↦ Scheme.pointSmallEtale (geomPt X x))
    (Scheme.isConservativeFamilyOfPoints_pointSmallEtale' X)
    (fun x : X ↦ Scheme.pointSmallEtale (geomPt X x ≫ f))
    (fun x ↦ funPushIso f (geomPt X x) _)
    (etaleDerivedPullback L) (etaleDerivedPullbackCounit L) K m a hK hK'

end Counit

end

section

/-! ### Additive functors on finite projective modules -/

variable {A : CommRingCat.{u}} {B : Type*} [Category* B] [Preadditive B]

/-- Dual bases in the category of modules. -/
private theorem exists_dual_basis (M : ModuleCat.{u} A) [Module.Finite A M]
    [Module.Projective A M] :
    ∃ (n : ℕ) (v : Fin n → (M ⟶ ModuleCat.of A A)) (w : Fin n → (ModuleCat.of A A ⟶ M)),
      ∑ i, v i ≫ w i = 𝟙 M := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' A M
  obtain ⟨g, hg⟩ := Module.projective_lifting_property f LinearMap.id hf
  refine ⟨n, fun i ↦ ModuleCat.ofHom ((LinearMap.proj i).comp g),
    fun i ↦ ModuleCat.ofHom (f.comp (LinearMap.single A (fun _ : Fin n ↦ A) i)), ?_⟩
  ext m
  have h := LinearMap.congr_fun hg m
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at h
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]
  change ∑ i, f (Pi.single i (g m i)) = m
  rw [← map_sum, Finset.univ_sum_single, h]

section Compare

variable (G₁ G₂ : ModuleCat.{u} A ⥤ B) [G₁.Additive] [G₂.Additive]
  (φ : G₁.obj (ModuleCat.of A A) ⟶ G₂.obj (ModuleCat.of A A))
  (hφ : ∀ h : ModuleCat.of A A ⟶ ModuleCat.of A A, G₁.map h ≫ φ = φ ≫ G₂.map h)

include hφ in
/-- The comparison map given by dual bases is natural. -/
private theorem compare_naturality {M N : ModuleCat.{u} A} {n m : ℕ}
    (v : Fin n → (M ⟶ ModuleCat.of A A)) (w : Fin n → (ModuleCat.of A A ⟶ M))
    (hvw : ∑ i, v i ≫ w i = 𝟙 M) (v' : Fin m → (N ⟶ ModuleCat.of A A))
    (w' : Fin m → (ModuleCat.of A A ⟶ N)) (hvw' : ∑ i, v' i ≫ w' i = 𝟙 N) (g : M ⟶ N) :
    G₁.map g ≫ ∑ j, G₁.map (v' j) ≫ φ ≫ G₂.map (w' j) =
      (∑ i, G₁.map (v i) ≫ φ ≫ G₂.map (w i)) ≫ G₂.map g := by
  have h₁ : G₁.map g ≫ ∑ j, G₁.map (v' j) ≫ φ ≫ G₂.map (w' j) =
      ∑ j, ∑ i, G₁.map (v i) ≫ φ ≫ G₂.map (w i ≫ g ≫ v' j ≫ w' j) := by
    rw [Preadditive.comp_sum]
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    have : g ≫ v' j = ∑ i, v i ≫ (w i ≫ g ≫ v' j) := by
      simp only [← Category.assoc]
      rw [← Preadditive.sum_comp, ← Preadditive.sum_comp, hvw, Category.id_comp]
    rw [← Category.assoc, ← G₁.map_comp, this, G₁.map_sum, Preadditive.sum_comp]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    rw [G₁.map_comp, Category.assoc, ← Category.assoc _ φ, hφ, Category.assoc, ← G₂.map_comp]
    simp only [Category.assoc]
  rw [h₁, Finset.sum_comm, Preadditive.sum_comp]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  rw [← Preadditive.comp_sum, ← Preadditive.comp_sum, ← G₂.map_sum, ← Preadditive.comp_sum,
    ← Preadditive.comp_sum, hvw', Category.comp_id, G₂.map_comp, Category.assoc, Category.assoc]

include hφ in
/-- The comparison maps given by one dual basis and mutually inverse maps on the ring are mutually
inverse. -/
private theorem compare_comp {M : ModuleCat.{u} A} {n : ℕ}
    (v : Fin n → (M ⟶ ModuleCat.of A A)) (w : Fin n → (ModuleCat.of A A ⟶ M))
    (hvw : ∑ i, v i ≫ w i = 𝟙 M) (ψ : G₂.obj (ModuleCat.of A A) ⟶ G₁.obj (ModuleCat.of A A))
    (hψ : φ ≫ ψ = 𝟙 _) :
    (∑ i, G₁.map (v i) ≫ φ ≫ G₂.map (w i)) ≫ ∑ i, G₂.map (v i) ≫ ψ ≫ G₁.map (w i) = 𝟙 _ := by
  have h (g : M ⟶ ModuleCat.of A A) :
      (∑ i, G₁.map (v i) ≫ φ ≫ G₂.map (w i)) ≫ G₂.map g = G₁.map g ≫ φ := by
    have := compare_naturality G₁ G₂ φ hφ v w hvw (fun _ : Fin 1 ↦ 𝟙 (ModuleCat.of A A))
      (fun _ ↦ 𝟙 _) (by simp) g
    rw [← this]
    simp
  rw [Preadditive.comp_sum]
  have h' (i : Fin n) : (∑ i, G₁.map (v i) ≫ φ ≫ G₂.map (w i)) ≫ G₂.map (v i) ≫ ψ ≫
      G₁.map (w i) = G₁.map (v i ≫ w i) := by
    rw [reassoc_of% (h (v i)), reassoc_of% hψ, G₁.map_comp]
  rw [Finset.sum_congr rfl (fun i _ ↦ h' i), ← G₁.map_sum, hvw, G₁.map_id]

end Compare

/-- Two additive functors which agree on the ring agree on complexes of finite projective
modules. -/
private theorem nonempty_complex_iso (G₁ G₂ : ModuleCat.{u} A ⥤ B) [G₁.Additive] [G₂.Additive]
    (φ : G₁.obj (ModuleCat.of A A) ≅ G₂.obj (ModuleCat.of A A))
    (hφ : ∀ h : ModuleCat.of A A ⟶ ModuleCat.of A A, G₁.map h ≫ φ.hom = φ.hom ≫ G₂.map h)
    (P : CochainComplex (ModuleCat.{u} A) ℤ) (h₁ : ∀ n, Module.Finite A (P.X n))
    (h₂ : ∀ n, Module.Projective A (P.X n)) :
    Nonempty ((G₁.mapHomologicalComplex (.up ℤ)).obj P ≅
      (G₂.mapHomologicalComplex (.up ℤ)).obj P) := by
  choose n v w hvw using fun i ↦ exists_dual_basis (P.X i)
  have hφ' (h : ModuleCat.of A A ⟶ ModuleCat.of A A) :
      G₂.map h ≫ φ.inv = φ.inv ≫ G₁.map h := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← hφ, Category.assoc, φ.hom_inv_id, Category.comp_id]
  let κ (i : ℤ) : G₁.obj (P.X i) ⟶ G₂.obj (P.X i) :=
    ∑ j, G₁.map (v i j) ≫ φ.hom ≫ G₂.map (w i j)
  let κ' (i : ℤ) : G₂.obj (P.X i) ⟶ G₁.obj (P.X i) :=
    ∑ j, G₂.map (v i j) ≫ φ.inv ≫ G₁.map (w i j)
  have hκ (i : ℤ) : κ i ≫ κ' i = 𝟙 _ :=
    compare_comp G₁ G₂ φ.hom hφ (v i) (w i) (hvw i) φ.inv φ.hom_inv_id
  have hκ' (i : ℤ) : κ' i ≫ κ i = 𝟙 _ :=
    compare_comp G₂ G₁ φ.inv hφ' (v i) (w i) (hvw i) φ.hom φ.inv_hom_id
  exact ⟨HomologicalComplex.Hom.isoOfComponents (fun i ↦ ⟨κ i, κ' i, hκ i, hκ' i⟩)
    (fun i j _ ↦ (compare_naturality G₁ G₂ φ.hom hφ (v i) (w i) (hvw i) (v j) (w j) (hvw j)
      (P.d i j)).symm)⟩

end

section

/-! ### Structure sheaves on small étale sites -/

set_option backward.isDefEq.respectTransparency false

variable {O : ∀ X : Scheme.{u}, EtaleStructureSource X} {X Y : Scheme.{u}} {f : X ⟶ Y}

variable (O) in
/-- The structure sheaf of the small étale site as a module over itself. -/
private noncomputable abbrev etaleUnit (X : Scheme.{u}) : EtaleModules O X :=
  SheafOfModules.unit (etaleStructureRing O X)

/-- The global section of an étale scheme given by a global section of the base. -/
private noncomputable def pullSec (X : Scheme.{u}) (c : Γ(X, ⊤)) (U : X.Etale) : Γ(U.left, ⊤) :=
  (Scheme.Γ.map U.hom.op).hom c

/-- Pulled back global sections are compatible with restriction. -/
private theorem pullSec_map (c : Γ(X, ⊤)) {U V : X.Etale} (h : U ⟶ V) :
    (Scheme.Γ.map h.left.op).hom (pullSec X c V) = pullSec X c U := by
  have hw : h.left ≫ V.hom = U.hom := by cat_disch
  have : Scheme.Γ.map V.hom.op ≫ Scheme.Γ.map h.left.op = Scheme.Γ.map U.hom.op := by
    rw [← Functor.map_comp, ← op_comp, hw]
  exact ConcreteCategory.congr_hom this c

variable (O) in
/-- Multiplication by a global section on the structure sheaf. -/
private noncomputable def mulEnd (c : Γ(X, ⊤)) : etaleUnit O X ⟶ etaleUnit O X :=
  (SheafOfModules.unitHomEquiv _).symm (PresheafOfModules.sectionsMk
    (fun U ↦ (pullSec X c U.unop : Γ(U.unop.left, ⊤)))
    (fun _ _ h ↦ pullSec_map c h.unop))

/-- Multiplication by a global section sends one to that section. -/
private theorem mulEnd_one (c : Γ(X, ⊤)) (U : (X.Etale)ᵒᵖ) :
    (mulEnd O c).val.app U (1 : (etaleStructureRing O X).obj.obj U) = pullSec X c U.unop := by
  rw [← SheafOfModules.unitHomEquiv_apply_coe, mulEnd, Equiv.apply_symm_apply]
  rfl

/-- Morphisms out of the structure sheaf are determined by the images of one. -/
private theorem unit_hom_ext {M : EtaleModules O X} {e e' : etaleUnit O X ⟶ M}
    (h : ∀ U, e.val.app U (1 : (etaleStructureRing O X).obj.obj U) =
      e'.val.app U (1 : (etaleStructureRing O X).obj.obj U)) : e = e' := by
  apply (SheafOfModules.unitHomEquiv M).injective
  exact PresheafOfModules.sections_ext _ _ h

/-- The base scheme as an object of its small étale site. -/
private noncomputable def etaleTop (X : Scheme.{u}) : X.Etale :=
  MorphismProperty.Over.mk ⊤ (𝟙 X) (MorphismProperty.id_mem _ X)

/-- The base scheme is terminal in its small étale site. -/
private noncomputable def isTerminalTop (X : Scheme.{u}) : IsTerminal (etaleTop X) :=
  IsTerminal.ofUniqueHom (fun U ↦ MorphismProperty.Over.homMk U.hom (Category.comp_id _))
    (fun U m ↦ by
      apply MorphismProperty.Over.Hom.ext
      have := Over.w m.hom
      exact (Category.comp_id _).symm.trans this)

/-- Base change preserves the terminal object. -/
private noncomputable def isTerminalBase (f : X ⟶ Y) :
    IsTerminal ((etaleBaseChange f).obj (etaleTop Y)) :=
  IsTerminal.ofUniqueHom
    (fun U ↦ MorphismProperty.Over.homMk (B := (etaleBaseChange f).obj (etaleTop Y))
      (pullback.lift (U.hom ≫ f) U.hom (Category.comp_id _)) (pullback.lift_snd _ _ _))
    (fun U m ↦ by
      apply MorphismProperty.Over.Hom.ext
      have h : m.left ≫ pullback.snd (𝟙 Y) f = U.hom := Over.w m.hom
      refine pullback.hom_ext ?_ ?_
      · refine Eq.trans ?_ (pullback.lift_fst _ _ _).symm
        rw [← h, Category.assoc, ← pullback.condition, Category.comp_id]
        rfl
      · exact h.trans (pullback.lift_snd _ _ _).symm)

private instance instEtaleBaseChangeFinal (f : X ⟶ Y) : (etaleBaseChange f).Final where
  out d := by
    have : HasTerminal (StructuredArrow d (etaleBaseChange f)) :=
      IsTerminal.hasTerminal (X := StructuredArrow.mk ((isTerminalBase f).from d))
        (IsTerminal.ofUniqueHom
          (fun Z ↦ StructuredArrow.homMk ((isTerminalTop Y).from Z.right)
            ((isTerminalBase f).hom_ext _ _))
          (fun Z m ↦ StructuredArrow.hom_ext _ _ ((isTerminalTop Y).hom_ext _ _)))
    exact isConnected_of_hasTerminal _

/-- The inverse image of the structure sheaf. -/
private noncomputable def pullUnitIso (D : EtaleRingedMapSource O f) :
    (etaleModulePullback D).obj (etaleUnit O Y) ≅ etaleUnit O X := by
  letI := D.continuous
  letI := D.rightAdjoint
  exact asIso (SheafOfModules.pullbackObjUnitToUnit D.ringMap)

/-- The inverse image of multiplication by a global section is multiplication by its pullback. -/
private theorem pull_mulEnd (D : EtaleRingedMapSource O f) (c : Γ(Y, ⊤)) :
    (etaleModulePullback D).map (mulEnd O c) ≫ (pullUnitIso D).hom =
      (pullUnitIso D).hom ≫ mulEnd O ((Scheme.Γ.map f.op).hom c) := by
  let := D.continuous
  let := D.rightAdjoint
  let adj := SheafOfModules.pullbackPushforwardAdjunction D.ringMap
  have hπ : adj.homEquiv _ _ (SheafOfModules.pullbackObjUnitToUnit D.ringMap) =
      SheafOfModules.unitToPushforwardObjUnit D.ringMap :=
    SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit D.ringMap
  apply (adj.homEquiv _ _).injective
  refine (adj.homEquiv_naturality_left (mulEnd O c)
    (SheafOfModules.pullbackObjUnitToUnit D.ringMap)).trans (Eq.trans ?_
      (adj.homEquiv_naturality_right (SheafOfModules.pullbackObjUnitToUnit D.ringMap) _).symm)
  rw [hπ]
  apply unit_hom_ext
  intro V
  have h₁ : D.ringMap.hom.app V (pullSec Y c V.unop : Γ(V.unop.left, ⊤)) =
      pullSec X ((Scheme.Γ.map f.op).hom c) ((etaleBaseChange f).obj V.unop) := by
    have hm := D.ringMap_eq V.unop
    have hc : Scheme.Γ.map V.unop.hom.op ≫ Scheme.Γ.map (op (pullback.fst V.unop.hom f)) =
        Scheme.Γ.map f.op ≫ Scheme.Γ.map ((etaleBaseChange f).obj V.unop).hom.op := by
      rw [← Functor.map_comp, ← Functor.map_comp]
      congr 1
      exact congrArg Quiver.Hom.op (pullback.condition (f := V.unop.hom) (g := f))
    refine (ConcreteCategory.congr_hom hm _).trans ?_
    exact ConcreteCategory.congr_hom hc c
  have h₂ : D.ringMap.hom.app V (1 : (etaleStructureRing O Y).obj.obj V) =
      (1 : (etaleStructureRing O X).obj.obj (op ((etaleBaseChange f).obj V.unop))) :=
    map_one _
  have h₃ := mulEnd_one (O := O) c V
  have h₄ := mulEnd_one (O := O) ((Scheme.Γ.map f.op).hom c) (op ((etaleBaseChange f).obj V.unop))
  refine (congrArg (fun t ↦ D.ringMap.hom.app V t) h₃).trans (h₁.trans ?_)
  refine h₄.symm.trans ?_
  exact congrArg (fun t ↦ (mulEnd O ((Scheme.Γ.map f.op).hom c)).val.app
    (op ((etaleBaseChange f).obj V.unop)) t) h₂.symm

end

section

/-! ### Functors of rank one -/

set_option backward.isDefEq.respectTransparency false

variable {O : ∀ X : Scheme.{u}, EtaleStructureSource X} {X Y : Scheme.{u}} {f : X ⟶ Y}

variable (O) in
/-- The structure sheaf is a retract of the free module of rank one. -/
private theorem unit_retract (X : Scheme.{u}) :
    ∃ (a : etaleUnit O X ⟶ (freeMod (etaleStructureRing O X)).obj constInt)
      (b : (freeMod (etaleStructureRing O X)).obj constInt ⟶ etaleUnit O X), a ≫ b = 𝟙 _ := by
  let R := etaleStructureRing O X
  let F := (freeMod R).obj constInt
  let k : constInt ⟶ (under R).obj (etaleUnit O X) :=
    { app V := AddCommGrpCat.ofHom (X := ULift.{u} ℤ) (Y := R.obj.obj V)
        ((zmultiplesHom (R.obj.obj V) 1).comp AddEquiv.ulift.toAddMonoidHom)
      naturality V W g := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun z ↦ by
        change z.down • (1 : R.obj.obj W) = R.obj.map g (z.down • (1 : R.obj.obj V))
        rw [map_zsmul, map_one]) }
  let b : F ⟶ etaleUnit O X := ((freeAdj R).homEquiv _ _).symm k
  let η : constInt ⟶ (under R).obj F := (freeAdj R).unit.app constInt
  let a : etaleUnit O X ⟶ F := (SheafOfModules.unitHomEquiv F).symm
    (PresheafOfModules.sectionsMk (fun V ↦ η.app V (ULift.up 1)) (fun V W g ↦ by
      exact (ConcreteCategory.congr_hom (η.naturality g) (ULift.up 1)).symm))
  refine ⟨a, b, unit_hom_ext (fun V ↦ ?_)⟩
  have h₁ : a.val.app V (1 : R.obj.obj V) = η.app V (ULift.up 1) := by
    rw [← SheafOfModules.unitHomEquiv_apply_coe, Equiv.apply_symm_apply]
    rfl
  have h₂ : η ≫ (under R).map b = k := by
    rw [← (freeAdj R).homEquiv_unit, Equiv.apply_symm_apply]
  refine (congrArg (fun t ↦ b.val.app V t) h₁).trans ?_
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app h₂ V) (ULift.up 1)).trans ?_
  exact one_smul ℤ (1 : R.obj.obj V)

/-- A functor to étale modules whose value on the ring is the structure sheaf, with prescribed
scalars. -/
private def RankOne {A : CommRingCat.{u}} (G : ModuleCat.{u} A ⥤ EtaleModules O X)
    (c : A → Γ(X, ⊤)) : Prop :=
  ∃ φ : G.obj (ModuleCat.of A A) ≅ etaleUnit O X, ∀ h : ModuleCat.of A A ⟶ ModuleCat.of A A,
    G.map h ≫ φ.hom = φ.hom ≫ mulEnd O (c (h.hom (1 : A)))

/-- Inverse images of functors of rank one are of rank one. -/
private theorem RankOne.pullback {A : CommRingCat.{u}} {G : ModuleCat.{u} A ⥤ EtaleModules O Y}
    {c : A → Γ(Y, ⊤)} (h : RankOne G c) (D : EtaleRingedMapSource O f) :
    RankOne (G ⋙ etaleModulePullback D) (fun a ↦ (Scheme.Γ.map f.op).hom (c a)) := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨(etaleModulePullback D).mapIso φ ≪≫ pullUnitIso D, fun h ↦ ?_⟩
  rw [Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom, ← Functor.map_comp_assoc, hφ,
    Functor.map_comp_assoc, pull_mulEnd, Category.assoc]

/-- The extension of scalars of the ring is the ring, compatibly with multiplications. -/
private theorem exists_extend_iso {A B : CommRingCat.{u}} (g : A ⟶ B) :
    ∃ e : (ModuleCat.extendScalars g.hom).obj (ModuleCat.of A A) ≅ ModuleCat.of B B,
      ∀ h : ModuleCat.of A A ⟶ ModuleCat.of A A, (ModuleCat.extendScalars g.hom).map h ≫ e.hom =
        e.hom ≫ ModuleCat.ofHom (LinearMap.toSpanSingleton B B (g.hom (h.hom (1 : A)))) := by
  let adj := ModuleCat.extendRestrictScalarsAdj g.hom
  let A₁ := ModuleCat.of A A
  let B₁ := ModuleCat.of B B
  have hext {N : ModuleCat.{u} B} {p q : (ModuleCat.extendScalars g.hom).obj A₁ ⟶ N}
      (hpq : p.hom ((adj.unit.app A₁).hom (1 : A)) = q.hom ((adj.unit.app A₁).hom (1 : A))) :
      p = q := by
    apply (adj.homEquiv _ _).injective
    refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    rw [adj.homEquiv_unit, adj.homEquiv_unit]
    exact hpq
  let one' : (ModuleCat.restrictScalars g.hom).obj B₁ := (1 : B)
  let j : A₁ ⟶ (ModuleCat.restrictScalars g.hom).obj B₁ :=
    ModuleCat.ofHom (Y := (ModuleCat.restrictScalars g.hom).obj B₁)
      (LinearMap.toSpanSingleton A ((ModuleCat.restrictScalars g.hom).obj B₁) one')
  let p : (ModuleCat.extendScalars g.hom).obj A₁ ⟶ B₁ := (adj.homEquiv _ _).symm j
  let q : B₁ ⟶ (ModuleCat.extendScalars g.hom).obj A₁ :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton B _ ((adj.unit.app A₁).hom (1 : A)))
  have hp : p.hom ((adj.unit.app A₁).hom (1 : A)) = (1 : B) := by
    have h₁ : adj.unit.app A₁ ≫ (ModuleCat.restrictScalars g.hom).map p = j := by
      have := (adj.homEquiv A₁ B₁).apply_symm_apply j
      rwa [adj.homEquiv_unit] at this
    exact (ConcreteCategory.congr_hom h₁ (1 : A)).trans (one_smul A one')
  have hq : q.hom (1 : B) = (adj.unit.app A₁).hom (1 : A) := one_smul B _
  let e : (ModuleCat.extendScalars g.hom).obj A₁ ≅ B₁ :=
    { hom := p
      inv := q
      hom_inv_id := hext (by
        change q.hom (p.hom ((adj.unit.app A₁).hom (1 : A))) = _
        rw [hp, hq]
        rfl)
      inv_hom_id := ModuleCat.hom_ext (LinearMap.ext_ring (by
        change p.hom (q.hom (1 : B)) = (1 : B)
        rw [hq, hp])) }
  have he (h : A₁ ⟶ A₁) : (ModuleCat.extendScalars g.hom).map h ≫ e.hom = e.hom ≫
      ModuleCat.ofHom (LinearMap.toSpanSingleton B B (g.hom (h.hom (1 : A)))) := by
    apply hext
    have h₁ := ConcreteCategory.congr_hom (adj.unit.naturality h) (1 : A)
    have h₂ : (adj.unit.app A₁).hom (h.hom (1 : A)) =
        h.hom (1 : A) • (adj.unit.app A₁).hom (1 : A) := by
      refine Eq.trans ?_ ((adj.unit.app A₁).hom.map_smul (h.hom (1 : A)) (1 : A))
      exact congrArg _ (mul_one _).symm
    change p.hom (((ModuleCat.extendScalars g.hom).map h).hom ((adj.unit.app A₁).hom (1 : A))) =
      p.hom ((adj.unit.app A₁).hom (1 : A)) • g.hom (h.hom (1 : A))
    let u₁ : (ModuleCat.extendScalars g.hom).obj A₁ := (adj.unit.app A₁).hom (1 : A)
    have h₃ : ((ModuleCat.extendScalars g.hom).map h).hom u₁ = g.hom (h.hom (1 : A)) • u₁ :=
      h₁.symm.trans h₂
    refine (congrArg p.hom h₃).trans ((p.hom.map_smul _ u₁).trans ?_)
    refine (congrArg (g.hom (h.hom (1 : A)) • ·) hp).trans ?_
    refine Eq.trans ?_ (congrArg (fun t : B ↦ t • g.hom (h.hom (1 : A))) hp).symm
    exact mul_comm (show B from g.hom (h.hom (1 : A))) (1 : B)
  exact ⟨e, he⟩

/-- Functors of rank one composed with an extension of scalars are of rank one. -/
private theorem RankOne.extend {A B : CommRingCat.{u}} (g : A ⟶ B)
    {G : ModuleCat.{u} B ⥤ EtaleModules O X} {c : B → Γ(X, ⊤)} (h : RankOne G c) :
    RankOne (ModuleCat.extendScalars g.hom ⋙ G) (fun a ↦ c (g.hom a)) := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨e, he⟩ := exists_extend_iso g
  refine ⟨G.mapIso e ≪≫ φ, fun h ↦ ?_⟩
  rw [Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom, ← Functor.map_comp_assoc, he,
    Functor.map_comp_assoc, hφ, Category.assoc]
  congr 4
  exact one_smul B (g.hom (h.hom (1 : A)))

/-- Two additive functors of rank one with the same scalars agree on complexes of finite
projective modules. -/
private theorem RankOne.complex_iso {A : CommRingCat.{u}}
    {G G' : ModuleCat.{u} A ⥤ EtaleModules O X} [G.Additive] [G'.Additive] {c : A → Γ(X, ⊤)}
    (h : RankOne G c) (h' : RankOne G' c) (P : CochainComplex (ModuleCat.{u} A) ℤ)
    (h₁ : ∀ n, Module.Finite A (P.X n)) (h₂ : ∀ n, Module.Projective A (P.X n)) :
    Nonempty ((G.mapHomologicalComplex (.up ℤ)).obj P ≅
      (G'.mapHomologicalComplex (.up ℤ)).obj P) := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨φ', hφ'⟩ := h'
  refine nonempty_complex_iso G G' (φ ≪≫ φ'.symm) (fun h ↦ ?_) P h₁ h₂
  rw [Iso.trans_hom, Iso.symm_hom, reassoc_of% (hφ h), Category.assoc]
  congr 1
  rw [Iso.eq_inv_comp, ← Category.assoc, ← hφ', Category.assoc, φ'.hom_inv_id, Category.comp_id]

end

section

/-! ### Generators of sheaves of modules on schemes -/

set_option backward.isDefEq.respectTransparency false

section Zariski

variable {X Y : Scheme.{u}} (a : X ⟶ Y)

/-- The structure sheaf of a scheme as a sheaf of modules. -/
private noncomputable abbrev schemeUnit (X : Scheme.{u}) : X.Modules :=
  SheafOfModules.unit X.ringCatSheaf

/-- Pullback of global sections is natural in the module. -/
private theorem globalPullbackUnit_naturality {N N' : Y.Modules} (e : N ⟶ N') (x : Γ(N, ⊤)) :
    ((Scheme.Modules.pullback a).map e).app ⊤ (globalPullbackUnit a N x) =
      globalPullbackUnit a N' (e.app ⊤ x) := by
  have h := (Scheme.Modules.pullbackPushforwardAdjunction a).unit.naturality e
  have h' := congrArg (fun φ ↦ Scheme.Modules.Hom.app φ ⊤) h
  exact (ConcreteCategory.congr_hom h' x).symm

/-- Pullback of global sections is semilinear. -/
private theorem globalPullbackUnit_smul (N : Y.Modules) (c : Γ(Y, ⊤)) (x : Γ(N, ⊤)) :
    globalPullbackUnit a N (c • x) =
      (show Γ(X, ⊤) from (Scheme.Γ.map a.op).hom c) • globalPullbackUnit a N x := by
  exact ((Scheme.Modules.pullbackPushforwardAdjunction a).unit.app N).app_smul c x

/-- The pullback of the structure sheaf is the structure sheaf, and one pulls back to one. -/
private theorem exists_pullback_unit :
    ∃ θ : (Scheme.Modules.pullback a).obj (schemeUnit Y) ≅ schemeUnit X,
      θ.hom.app ⊤ (globalPullbackUnit a (schemeUnit Y) (1 : Γ(Y, ⊤))) = (1 : Γ(X, ⊤)) := by
  have : (TopologicalSpace.Opens.map a.base).Final := by infer_instance
  let π := SheafOfModules.pullbackObjUnitToUnit a.toRingCatSheafHom
  have hπ : IsIso π := inferInstance
  refine ⟨@asIso _ _ _ _ π hπ, ?_⟩
  have h₁ := SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
    a.toRingCatSheafHom
  rw [Adjunction.homEquiv_unit] at h₁
  have h₂ := congrArg (fun φ ↦ φ.val.app (op (⊤ : Y.Opens))) h₁
  exact (ConcreteCategory.congr_hom h₂ (1 : Γ(Y, ⊤))).trans (map_one (Scheme.Γ.map a.op).hom)

/-- A generator of a sheaf of modules on a scheme. -/
private def IsGen (N : X.Modules) (x : Γ(N, ⊤)) : Prop :=
  ∃ θ : N ≅ schemeUnit X, θ.hom.app ⊤ x = (1 : Γ(X, ⊤))

/-- Generators pull back to generators. -/
private theorem IsGen.pullback {N : Y.Modules} {x : Γ(N, ⊤)} (h : IsGen N x) :
    IsGen ((Scheme.Modules.pullback a).obj N) (globalPullbackUnit a N x) := by
  obtain ⟨θ, hθ⟩ := h
  obtain ⟨θ', hθ'⟩ := exists_pullback_unit a
  refine ⟨(Scheme.Modules.pullback a).mapIso θ ≪≫ θ', ?_⟩
  change θ'.hom.app ⊤ (((Scheme.Modules.pullback a).map θ.hom).app ⊤ (globalPullbackUnit a N x)) = _
  rw [globalPullbackUnit_naturality, hθ, hθ']

/-- Generators are preserved by isomorphisms. -/
private theorem IsGen.of_iso {N N' : X.Modules} (e : N ≅ N') {x : Γ(N, ⊤)} (h : IsGen N x) :
    IsGen N' (e.hom.app ⊤ x) := by
  obtain ⟨θ, hθ⟩ := h
  refine ⟨e.symm ≪≫ θ, ?_⟩
  have h : (e.hom ≫ e.inv).app ⊤ x = x := by rw [e.hom_inv_id]; rfl
  exact (congrArg (θ.hom.app ⊤) h).trans hθ

/-- Global sections are the multiples of a generator. -/
private theorem IsGen.bijective {N : X.Modules} {x : Γ(N, ⊤)} (h : IsGen N x) :
    Function.Bijective (fun r : Γ(X, ⊤) ↦ r • x) := by
  obtain ⟨θ, hθ⟩ := h
  have hr (r : Γ(X, ⊤)) : θ.hom.app ⊤ (r • x) = r :=
    (θ.hom.app_smul r x).trans ((congrArg (r • ·) hθ).trans (mul_one r))
  have hθ' (y : Γ(N, ⊤)) : θ.inv.app ⊤ (θ.hom.app ⊤ y) = y := by
    have h : (θ.hom ≫ θ.inv).app ⊤ y = y := by rw [θ.hom_inv_id]; rfl
    exact h
  refine ⟨fun r s h ↦ ?_, fun y ↦ ⟨θ.hom.app ⊤ y, ?_⟩⟩
  · rw [← hr r, ← hr s]
    exact congrArg (θ.hom.app ⊤) h
  · change (show Γ(X, ⊤) from θ.hom.app ⊤ y) • x = y
    rw [← hθ' ((show Γ(X, ⊤) from θ.hom.app ⊤ y) • x), hr]
    exact hθ' y

end Zariski

end

section

/-! ### The associated sheaf of a ring at étale tests -/

set_option backward.isDefEq.respectTransparency false

variable {O : ∀ X : Scheme.{u}, EtaleStructureSource X} {A : CommRingCat.{u}}

/-- The global function on an affine scheme given by a ring element. -/
private noncomputable def specSec (A : CommRingCat.{u}) (a : A) : Γ(Spec A, ⊤) :=
  (Scheme.ΓSpecIso A).inv.hom a

/-- The unit section of the associated sheaf of the ring. -/
private noncomputable def tildeSec (A : CommRingCat.{u}) :
    Γ((tilde.functor A).obj (ModuleCat.of A A), ⊤) := (1 : Γ(Spec A, ⊤))

/-- The unit section generates the associated sheaf of the ring. -/
private theorem isGen_tildeSec (A : CommRingCat.{u}) :
    IsGen ((tilde.functor A).obj (ModuleCat.of A A)) (tildeSec A) :=
  ⟨tildeSelf (R := A), rfl⟩

/-- The associated map of an endomorphism of the ring multiplies the unit section. -/
private theorem tilde_map_one (h : ModuleCat.of A A ⟶ ModuleCat.of A A) :
    ((tilde.functor A).map h).app ⊤ (tildeSec A) = specSec A (h.hom (1 : A)) • tildeSec A := by
  have h₁ := ConcreteCategory.congr_hom (tilde.toOpen_map_app h ⊤) (1 : A)
  have h₂ : tilde.toOpen (ModuleCat.of A A) ⊤ (1 : A) = tildeSec A :=
    map_one (Scheme.ΓSpecIso A).inv.hom
  have h₃ (a : A) : tilde.toOpen (ModuleCat.of A A) ⊤ a = specSec A a • tildeSec A :=
    (mul_one (specSec A a)).symm
  exact (congrArg (((tilde.functor A).map h).app ⊤) h₂).symm.trans (h₁.trans (h₃ _))

/-- The unit section of the pulled back associated sheaf at the terminal test. -/
private noncomputable def testSec (A : CommRingCat.{u}) :
    (zarAtEtaleTest A (etaleTop (Spec A))).obj (ModuleCat.of A A) :=
  globalPullbackUnit (etaleTop (Spec A)).hom ((tilde.functor A).obj (ModuleCat.of A A)) (tildeSec A)

/-- The associated map of an endomorphism of the ring multiplies the unit section at the terminal
test. -/
private theorem testSec_map (h : ModuleCat.of A A ⟶ ModuleCat.of A A) :
    ((zarAtEtaleTest A (etaleTop (Spec A))).map h).hom (testSec A) =
      (show Γ((etaleTop (Spec A)).left, ⊤) from
        pullSec (Spec A) (specSec A (h.hom (1 : A))) (etaleTop (Spec A))) • testSec A := by
  refine (globalPullbackUnit_naturality (etaleTop (Spec A)).hom ((tilde.functor A).map h)
    (tildeSec A)).trans ?_
  rw [tilde_map_one]
  exact globalPullbackUnit_smul _ _ _ _

/-- The restriction of the unit section to an étale test is a generator. -/
private theorem isGen_restriction (U : (Spec A).Etale) (h : U ⟶ etaleTop (Spec A)) :
    IsGen ((Scheme.Modules.pullback U.hom).obj ((tilde.functor A).obj (ModuleCat.of A A)))
      (zarEtaleRestriction A (ModuleCat.of A A) h (testSec A)) := by
  have h₁ := ((isGen_tildeSec A).pullback (etaleTop (Spec A)).hom).pullback h.left
  exact h₁.of_iso ((Scheme.Modules.pullbackComp h.left (etaleTop (Spec A)).hom ≪≫
    Scheme.Modules.pullbackCongr (show h.left ≫ (etaleTop (Spec A)).hom = U.hom by cat_disch)).app
      ((tilde.functor A).obj (ModuleCat.of A A)))

end

section

/-! ### The étale module source on a ring -/

set_option backward.isDefEq.respectTransparency false

variable {O : ∀ X : Scheme.{u}, EtaleStructureSource X} {A : CommRingCat.{u}}
  (J : AffineEtaleModuleSource O A)

/-- The value of the module source on the ring. -/
private noncomputable abbrev sourceRing : EtaleModules O (Spec A) :=
  J.functor.obj (ModuleCat.of A A)

/-- The unit section of the module source at the terminal test. -/
private noncomputable def sourceSec : (sourceRing J).val.obj (op (etaleTop (Spec A))) :=
  ((J.testIso (etaleTop (Spec A))).inv.app (ModuleCat.of A A)).hom (testSec A)

/-- The restriction of the unit section to a test. -/
private noncomputable def sourceRes (U : (Spec A).Etaleᵒᵖ) : (sourceRing J).val.obj U :=
  (sourceRing J).val.presheaf.map ((isTerminalTop (Spec A)).from U.unop).op (sourceSec J)

/-- The map from the structure sheaf to the value of the module source on the ring. -/
private noncomputable def sourceMap : etaleUnit O (Spec A) ⟶ sourceRing J :=
  (SheafOfModules.unitHomEquiv _).symm (PresheafOfModules.sectionsMk (sourceRes J)
    (fun U V g ↦ by
      have h : ((isTerminalTop (Spec A)).from U.unop).op ≫ g =
          ((isTerminalTop (Spec A)).from V.unop).op :=
        Quiver.Hom.unop_inj ((isTerminalTop (Spec A)).hom_ext _ _)
      have h' := (sourceRing J).val.presheaf.map_comp ((isTerminalTop (Spec A)).from U.unop).op g
      rw [h] at h'
      exact (ConcreteCategory.congr_hom h' (sourceSec J)).symm))

/-- The map from the structure sheaf sends one to the unit section. -/
private theorem sourceMap_one (U : (Spec A).Etaleᵒᵖ) :
    (sourceMap J).val.app U (1 : (etaleStructureRing O (Spec A)).obj.obj U) = sourceRes J U := by
  rw [← SheafOfModules.unitHomEquiv_apply_coe, sourceMap, Equiv.apply_symm_apply]
  rfl

/-- The unit section corresponds to the restricted unit section of the associated sheaf. -/
private theorem testIso_sourceRes (U : (Spec A).Etaleᵒᵖ) :
    ((J.testIso U.unop).hom.app (ModuleCat.of A A)).hom (sourceRes J U) =
      zarEtaleRestriction A (ModuleCat.of A A) ((isTerminalTop (Spec A)).from U.unop)
        (testSec A) := by
  have h := J.testRestriction (ModuleCat.of A A) ((isTerminalTop (Spec A)).from U.unop)
  have h₁ := ConcreteCategory.congr_hom h (sourceSec J)
  have h₂ : ((J.testIso (etaleTop (Spec A))).hom.app (ModuleCat.of A A)).hom (sourceSec J) =
      testSec A :=
    ConcreteCategory.congr_hom ((J.testIso (etaleTop (Spec A))).inv_hom_id_app (ModuleCat.of A A))
      (testSec A)
  exact h₁.trans (congrArg (zarEtaleRestriction A (ModuleCat.of A A)
    ((isTerminalTop (Spec A)).from U.unop)) h₂)

/-- The map from the structure sheaf is multiplication on the unit section. -/
private theorem sourceMap_apply (U : (Spec A).Etaleᵒᵖ)
    (r : (etaleStructureRing O (Spec A)).obj.obj U) :
    (sourceMap J).val.app U r = r • sourceRes J U := by
  have h := ((sourceMap J).val.app U).hom.map_smul r
    (1 : (etaleStructureRing O (Spec A)).obj.obj U)
  refine Eq.trans ?_ (h.trans (congrArg (r • ·) (sourceMap_one J U)))
  exact congrArg ((sourceMap J).val.app U).hom (mul_one r).symm

/-- The map from the structure sheaf is bijective on every étale test. -/
private theorem sourceMap_bijective (U : (Spec A).Etaleᵒᵖ) :
    Function.Bijective ((sourceMap J).val.app U) := by
  let e := (J.testIso U.unop).app (ModuleCat.of A A)
  have he : Function.Bijective e.hom.hom := (ConcreteCategory.bijective_of_isIso e.hom)
  rw [← Function.Bijective.of_comp_iff' he]
  have hg := (isGen_restriction U.unop ((isTerminalTop (Spec A)).from U.unop)).bijective
  let gU : (zarAtEtaleTest A U.unop).obj (ModuleCat.of A A) :=
    zarEtaleRestriction A (ModuleCat.of A A) ((isTerminalTop (Spec A)).from U.unop) (testSec A)
  have hfun (r : (etaleStructureRing O (Spec A)).obj.obj U) :
      e.hom.hom ((sourceMap J).val.app U r) =
        (show (etaleStructurePresheaf (Spec A)).obj (op U.unop) from r) • gU := by
    refine (congrArg e.hom.hom (sourceMap_apply J U r)).trans ((e.hom.hom.map_smul _ _).trans ?_)
    exact congrArg (fun t : (zarAtEtaleTest A U.unop).obj (ModuleCat.of A A) ↦
      (show (etaleStructurePresheaf (Spec A)).obj (op U.unop) from r) • t) (testIso_sourceRes J U)
  exact (funext hfun : e.hom.hom ∘ (sourceMap J).val.app U = _) ▸ hg

/-- The value of the module source on the ring is the structure sheaf. -/
private theorem sourceMap_isIso : IsIso (sourceMap J) := by
  have (U : (Spec A).Etaleᵒᵖ) :
      IsIso (((PresheafOfModules.toPresheaf _).map (sourceMap J).val).app U) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (sourceMap_bijective J U)
  have : IsIso ((PresheafOfModules.toPresheaf _).map
      ((SheafOfModules.forget _).map (sourceMap J))) :=
    NatIso.isIso_of_isIso_app ((PresheafOfModules.toPresheaf _).map (sourceMap J).val)
  have : IsIso ((SheafOfModules.forget _).map (sourceMap J)) :=
    isIso_of_reflects_iso _ (PresheafOfModules.toPresheaf _)
  exact isIso_of_reflects_iso _ (SheafOfModules.forget _)

/-- The module source sends an endomorphism of the ring to a multiplication on the unit section. -/
private theorem source_map_sourceSec (h : ModuleCat.of A A ⟶ ModuleCat.of A A) :
    (J.functor.map h).val.app (op (etaleTop (Spec A))) (sourceSec J) =
      (show (etaleStructureRing O (Spec A)).obj.obj (op (etaleTop (Spec A))) from
        pullSec (Spec A) (specSec A (h.hom (1 : A))) (etaleTop (Spec A))) • sourceSec J := by
  have h₁ := ConcreteCategory.congr_hom ((J.testIso (etaleTop (Spec A))).inv.naturality h)
    (testSec A)
  refine h₁.symm.trans ?_
  refine (congrArg ((J.testIso (etaleTop (Spec A))).inv.app (ModuleCat.of A A)).hom
    (testSec_map h)).trans ?_
  exact ((J.testIso (etaleTop (Spec A))).inv.app (ModuleCat.of A A)).hom.map_smul _ _

/-- The module source is of rank one, with the global functions given by ring elements. -/
private theorem rankOne_source : RankOne J.functor (specSec A) := by
  have := sourceMap_isIso J
  refine ⟨(asIso (sourceMap J)).symm, fun h ↦ ?_⟩
  rw [Iso.symm_hom, asIso_inv, IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
  apply unit_hom_ext
  intro U
  let g := ((isTerminalTop (Spec A)).from U.unop).op
  have h₁ : (J.functor.map h).val.app U (sourceRes J U) =
      (sourceRing J).val.presheaf.map g
        ((J.functor.map h).val.app (op (etaleTop (Spec A))) (sourceSec J)) :=
    PresheafOfModules.naturality_apply (J.functor.map h).val g (sourceSec J)
  have h₂ := (sourceRing J).val.map_smul g (show (etaleStructureRing O (Spec A)).obj.obj
    (op (etaleTop (Spec A))) from pullSec (Spec A) (specSec A (h.hom (1 : A))) (etaleTop (Spec A)))
    (sourceSec J)
  have h₃ : (etaleStructureRing O (Spec A)).obj.map g
      (show (etaleStructureRing O (Spec A)).obj.obj (op (etaleTop (Spec A))) from
        pullSec (Spec A) (specSec A (h.hom (1 : A))) (etaleTop (Spec A))) =
      pullSec (Spec A) (specSec A (h.hom (1 : A))) U.unop := pullSec_map _ g.unop
  have h₄ : (sourceMap J).val.app U ((mulEnd O (specSec A (h.hom (1 : A)))).val.app U
      (1 : (etaleStructureRing O (Spec A)).obj.obj U)) =
      (show (etaleStructureRing O (Spec A)).obj.obj U from
        pullSec (Spec A) (specSec A (h.hom (1 : A))) U.unop) • sourceRes J U :=
    (congrArg ((sourceMap J).val.app U) (mulEnd_one _ U)).trans (sourceMap_apply J U _)
  refine Eq.trans ?_ h₄.symm
  refine (congrArg ((J.functor.map h).val.app U) (sourceMap_one J U)).trans (h₁.trans ?_)
  rw [source_map_sourceSec]
  exact h₂.trans (congrArg (fun t : (etaleStructureRing O (Spec A)).obj.obj U ↦
    t • sourceRes J U) h₃)

end

section

/-! ### Preservation of the source conditions -/

set_option backward.isDefEq.respectTransparency false

attribute [local instance] HasDerivedCategory.standard

variable {O : ∀ X : Scheme.{u}, EtaleStructureSource X} {A B : CommRingCat.{u}}

/-- Global functions given by ring elements are compatible with ring maps. -/
private theorem specSec_map (f : A ⟶ B) (a : A) :
    (Scheme.Γ.map (Spec.map f).op).hom (specSec A a) = specSec B (f.hom a) :=
  (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality f) a).symm

/-- The derived inverse image of the complex of a strict perfect complex is computed termwise. -/
private theorem isIso_counit_assoc (J : AffineEtaleModuleSource O A) (P : StrictPerfectComplex A)
    {X : Scheme.{u}} {h : X ⟶ Spec A} {D : EtaleRingedMapSource O h}
    (L : EtaleDerivedPullbackSource D) :
    IsIso ((etaleDerivedPullbackCounit L).app (associatedEtaleComplex J P.complex)) := by
  refine isIso_etale_counit D L _ (P.upper + 1 - P.lower).toNat P.lower (fun n hn ↦ ?_)
    (fun n ↦ ?_)
  · exact J.functor.map_isZero (P.outside n (by lia))
  · have := P.finite n
    have := P.projective n
    obtain ⟨r, v, w, hvw⟩ := exists_dual_basis (P.complex.X n)
    obtain ⟨φ, -⟩ := rankOne_source J
    obtain ⟨a, b, hab⟩ := unit_retract O (Spec A)
    refine ⟨r, fun i ↦ J.functor.map (v i) ≫ φ.hom ≫ a,
      fun i ↦ b ≫ φ.inv ≫ J.functor.map (w i), ?_⟩
    simp only [Category.assoc, reassoc_of% hab, Iso.hom_inv_id_assoc, ← Functor.map_comp]
    rw [← Functor.map_sum, hvw, CategoryTheory.Functor.map_id]
    rfl

/-- A module with a finite dual basis is finite and projective. -/
private theorem finite_projective_of_dual_basis {N : ModuleCat.{u} B} {n : ℕ}
    (v : Fin n → (N ⟶ ModuleCat.of B B)) (w : Fin n → (ModuleCat.of B B ⟶ N))
    (hvw : ∑ i, v i ≫ w i = 𝟙 N) : Module.Finite B N ∧ Module.Projective B N := by
  let p : (Fin n → B) →ₗ[B] N := ∑ i, (w i).hom.comp (LinearMap.proj i)
  let q : N →ₗ[B] (Fin n → B) := LinearMap.pi (fun i ↦ (v i).hom)
  have hpq : p.comp q = LinearMap.id := by
    ext x
    have h := congrArg (fun φ ↦ φ.hom x) hvw
    simp only [ModuleCat.hom_sum, LinearMap.sum_apply] at h
    simpa [p, q] using! h
  exact ⟨Module.Finite.of_surjective p (fun x ↦ ⟨q x, LinearMap.congr_fun hpq x⟩),
    Module.Projective.of_split q p hpq⟩

private instance instExtendScalarsAdditive (f : A ⟶ B) :
    (ModuleCat.extendScalars.{u, u, u} f.hom).Additive :=
  (ModuleCat.extendRestrictScalarsAdj.{u, u, u} f.hom).left_adjoint_additive

/-- Extension of scalars preserves finite projective modules. -/
private theorem extend_finite_projective (f : A ⟶ B) (M : ModuleCat.{u} A) [Module.Finite A M]
    [Module.Projective A M] : Module.Finite B ((ModuleCat.extendScalars f.hom).obj M) ∧
      Module.Projective B ((ModuleCat.extendScalars f.hom).obj M) := by
  obtain ⟨r, v, w, hvw⟩ := exists_dual_basis M
  obtain ⟨e, -⟩ := exists_extend_iso f
  refine finite_projective_of_dual_basis (fun i ↦ (ModuleCat.extendScalars f.hom).map (v i) ≫ e.hom)
    (fun i ↦ e.inv ≫ (ModuleCat.extendScalars f.hom).map (w i)) ?_
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp]
  rw [← Functor.map_sum, hvw, CategoryTheory.Functor.map_id]

/-- The base change of a strict perfect complex. -/
private noncomputable def baseChange (f : A ⟶ B) (P : StrictPerfectComplex A) :
    StrictPerfectComplex B where
  complex := ((ModuleCat.extendScalars f.hom).mapHomologicalComplex (.up ℤ)).obj P.complex
  lower := P.lower
  upper := P.upper
  outside n hn := (ModuleCat.extendScalars f.hom).map_isZero (P.outside n hn)
  finite n := by
    have := P.finite n
    have := P.projective n
    exact (extend_finite_projective f (P.complex.X n)).1
  projective n := by
    have := P.finite n
    have := P.projective n
    exact (extend_finite_projective f (P.complex.X n)).2

/-- Vanishing of self-extensions is invariant under isomorphisms. -/
private theorem hom_subsingleton_of_iso {C : Type*} [Category* C] [HasShift C ℤ] {E E' : C}
    (e : E ≅ E') (i : ℤ) (h : Subsingleton (E ⟶ E⟦i⟧)) : Subsingleton (E' ⟶ E'⟦i⟧) :=
  (e.homCongr ((CategoryTheory.shiftFunctor C i).mapIso e)).symm.subsingleton

end

end MathlibExt.AlgebraicGeometry.ClassicalPullbackPreservesSource

open MathlibExt.AlgebraicGeometry.ClassicalPullbackPreservesSource

set_option backward.isDefEq.respectTransparency false

attribute [local instance] HasDerivedCategory.standard

/-- The source field-Ext condition is preserved by this actual derived inverse image. -/
public theorem classical_pullback_preserves_source
    (O : ∀ X : Scheme.{u}, EtaleStructureSource X) (L : EtalePullbackSystem O)
    (A B : CommRingCat.{u}) (f : A ⟶ B)
    (J : AffineEtaleModuleSource O A) (J' : AffineEtaleModuleSource O B) :
  ClassicalPullbackSource L f J J' := by
  refine ⟨fun E ↦ ?_⟩
  rintro ⟨⟨P, ⟨e⟩⟩, hE⟩
  have h₁ := isIso_counit_assoc J P (L.derived (Spec.map f))
  have r₁ : RankOne (J.functor ⋙ etaleModulePullback (L.ringed (Spec.map f)))
      (fun a ↦ specSec B (f.hom a)) := by
    have := (rankOne_source J).pullback (L.ringed (Spec.map f))
    simp only [specSec_map] at this
    exact this
  have r₂ := (rankOne_source J').extend f
  obtain ⟨e₁⟩ := r₁.complex_iso r₂ P.complex P.finite P.projective
  let e₂ : (etaleDerivedPullback (L.derived (Spec.map f))).obj E ≅
      associatedEtaleDerived J' (baseChange f P).complex :=
    (etaleDerivedPullback (L.derived (Spec.map f))).mapIso e ≪≫
      asIso ((etaleDerivedPullbackCounit (L.derived (Spec.map f))).app
        (associatedEtaleComplex J P.complex)) ≪≫ DerivedCategory.Q.mapIso e₁
  refine ⟨⟨baseChange f P, ⟨e₂⟩⟩, ?_⟩
  intro K _ g i hi
  let gK : B ⟶ CommRingCat.of K := CommRingCat.ofHom g
  let k : A ⟶ CommRingCat.of K := CommRingCat.ofHom (g.comp f.hom)
  have h₂ := isIso_counit_assoc J' (baseChange f P) (L.derived (Spec.map gK))
  have h₃ := isIso_counit_assoc J P (L.derived (Spec.map k))
  have r₃ : RankOne (J.functor ⋙ etaleModulePullback (L.ringed (Spec.map k)))
      (fun a ↦ specSec (CommRingCat.of K) (g (f.hom a))) := by
    have := (rankOne_source J).pullback (L.ringed (Spec.map k))
    simp only [specSec_map] at this
    exact this
  have r₄ : RankOne ((ModuleCat.extendScalars f.hom ⋙ J'.functor) ⋙
      etaleModulePullback (L.ringed (Spec.map gK)))
      (fun a ↦ specSec (CommRingCat.of K) (g (f.hom a))) := by
    have := r₂.pullback (L.ringed (Spec.map gK))
    simp only [specSec_map] at this
    exact this
  obtain ⟨e₃⟩ := r₃.complex_iso r₄ P.complex P.finite P.projective
  let e₄ : (etaleDerivedPullback (L.derived (Spec.map k))).obj E ≅
      (etaleDerivedPullback (L.derived (Spec.map gK))).obj
        ((etaleDerivedPullback (L.derived (Spec.map f))).obj E) :=
    (etaleDerivedPullback (L.derived (Spec.map k))).mapIso e ≪≫
      asIso ((etaleDerivedPullbackCounit (L.derived (Spec.map k))).app
        (associatedEtaleComplex J P.complex)) ≪≫ DerivedCategory.Q.mapIso e₃ ≪≫
      (asIso ((etaleDerivedPullbackCounit (L.derived (Spec.map gK))).app
        (associatedEtaleComplex J' (baseChange f P).complex))).symm ≪≫
      (etaleDerivedPullback (L.derived (Spec.map gK))).mapIso e₂.symm
  exact hom_subsingleton_of_iso e₄ i (hE K (g.comp f.hom) i hi)
