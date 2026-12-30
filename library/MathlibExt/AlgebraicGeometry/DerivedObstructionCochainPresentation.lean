/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DerivedTwoTermObstructionModels
import MathlibExt.Algebra.Category.CommAlgCat.Cotangent
import MathlibExt.Algebra.Category.CommAlgCat.Free
import MathlibExt.Algebra.Category.CommAlgCat.RestrictScalars
import MathlibExt.Algebra.Homology.CyclicModuleHomology
import MathlibExt.Algebra.Homology.Embedding.TruncGETransition
import MathlibExt.Algebra.Homology.KInjective.FunctorialResolution
import MathlibExt.AlgebraicGeometry.SchemeModulesEpi
import MathlibExt.AlgebraicTopology.SimplicialObject.LeftDecalageOperators
import MathlibExt.CategoryTheory.Monad.AdjunctionBarResolution
import MathlibExt.HomologicalAlgebra.InjectiveSingleHom
import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
import Mathlib.AlgebraicTopology.DoldKan.Equivalence
import Mathlib.CategoryTheory.Abelian.Projective.Resolution
import Mathlib.RingTheory.SimpleModule.InjectiveProjective

/-!
# Cochain presentations of derived perfect obstruction theories

Let `X` be a scheme over `ℂ` and let `P : DerivedPOT X` be a derived perfect obstruction theory: a
two-term complex of finite locally free sheaves with a morphism in the derived category of
`𝒪_X`-modules to a normalized cotangent complex. The definition
`WantedExt.AlgebraicGeometry.VirtualLocalizationSources.original_derived_pot_presentation` gives a
`CochainPresentation P`. It consists of a K-injective complex of `𝒪_X`-modules which keeps the
chosen polynomial resolutions, a quasi-isomorphism from the cotangent complex to it which is also a
quasi-isomorphism on sections over every affine chart, and a cochain map from the two-term complex
which represents the derived morphism of `P`.

Source: derived here.
-/

set_option autoImplicit false

noncomputable section

namespace MathlibExt.AlgebraicGeometry.DerivedObstructionCochainPresentation

/-! ### Extra degeneracies of acyclic augmented objects -/

section AcyclicAugmentations

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology Simplicial
open CategoryTheory.SimplicialObject

universe v u

section ExtraDegeneracy

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- A chain complex with projective terms whose identity is homotopic to a map vanishing in positive
degrees is a projective object of the category of chain complexes. -/
private theorem projective_of_homotopy (K : ChainComplex A ℕ) [∀ n, Projective (K.X n)]
    (f : K ⟶ K) (hf : ∀ n, f.f (n + 1) = 0) (h : Homotopy (𝟙 K) f) : Projective K where
  factors {E Y} g e he := by
    have he' : ∀ n, Epi (e.f n) := fun n => inferInstance
    let l : ∀ n, K.X n ⟶ E.X n := fun n => Projective.factorThru (g.f n) (e.f n)
    have hl : ∀ n, l n ≫ e.f n = g.f n := fun n => Projective.factorThru_comp _ _
    let F : K ⟶ E :=
      { f := fun n => f.f n ≫ l n
        comm' := by
          rintro i j (rfl : j + 1 = i)
          rw [hf j, zero_comp, zero_comp, ← Category.assoc, ← f.comm, hf j, zero_comp, zero_comp] }
    let H : ∀ i j, K.X i ⟶ E.X j := fun i j => h.hom i j ≫ l j
    refine ⟨Homotopy.nullHomotopicMap H + F, ?_⟩
    rw [Preadditive.add_comp, Homotopy.nullHomotopicMap_comp]
    ext n
    have hn := h.comm n
    have h1 : (Homotopy.nullHomotopicMap fun i j => H i j ≫ e.f j).f n =
        (dNext n h.hom + prevD n h.hom) ≫ g.f n := by
      have : (fun i j => H i j ≫ e.f j) = fun i j => h.hom i j ≫ g.f j := by
        funext i j
        simp only [H, Category.assoc, hl]
      rw [this, ← Homotopy.nullHomotopicMap_comp]
      simp [Homotopy.nullHomotopicMap]
    rw [HomologicalComplex.add_f_apply, h1, HomologicalComplex.comp_f]
    simp only [F, Category.assoc, hl]
    rw [← Preadditive.add_comp, ← hn]
    simp

/-- The projective resolution attached to an augmented simplicial object with projective terms whose
augmentation is a quasi-isomorphism. -/
private def augmentedResolution (X : SimplicialObject.Augmented A)
    [∀ n, Projective (X.left.obj n)]
    (h : QuasiIso (AlternatingFaceMapComplex.ε.app X)) : ProjectiveResolution X.right where
  complex := (alternatingFaceMapComplex A).obj X.left
  projective := fun n => inferInstanceAs (Projective (X.left.obj (op ⦋n⦌)))
  π := AlternatingFaceMapComplex.ε.app X
  quasiIso := h

/-- If the terms and the target of an augmented simplicial object are projective and its
augmentation is a quasi-isomorphism, then its alternating face map complex is projective. -/
private theorem projective_alternating (X : SimplicialObject.Augmented A)
    [∀ n, Projective (X.left.obj n)] [Projective X.right]
    (h : QuasiIso (AlternatingFaceMapComplex.ε.app X)) :
    Projective ((alternatingFaceMapComplex A).obj X.left) := by
  let P := augmentedResolution X h
  let Q := ProjectiveResolution.self X.right
  let e := ProjectiveResolution.homotopyEquiv P Q
  have hP : ∀ n, Projective (((alternatingFaceMapComplex A).obj X.left).X n) := P.projective
  refine projective_of_homotopy P.complex (e.hom ≫ e.inv) (fun n => ?_) e.homotopyHomInvId.symm
  rw [HomologicalComplex.comp_f]
  have : IsZero (Q.complex.X (n + 1)) :=
    HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 X.right (n + 1) (by simp)
  rw [this.eq_of_tgt (e.hom.f (n + 1)) 0, zero_comp]

/-- If the terms and the target of an augmented simplicial object are projective and its
augmentation is a quasi-isomorphism, then it is projective as a simplicial object. -/
private theorem projective_simplicial (X : SimplicialObject.Augmented A)
    [∀ n, Projective (X.left.obj n)] [Projective X.right]
    (h : QuasiIso (AlternatingFaceMapComplex.ε.app X)) : Projective X.left := by
  have h1 := projective_alternating X h
  have h2 : Projective ((normalizedMooreComplex A).obj X.left) :=
    (show Retract ((normalizedMooreComplex A).obj X.left)
      ((alternatingFaceMapComplex A).obj X.left) from
        { i := inclusionOfMooreComplexMap X.left
          r := DoldKan.PInftyToNormalizedMooreComplex X.left
          retract := (DoldKan.splitMonoInclusionOfMooreComplexMap X.left).id }).projective
  exact (Abelian.DoldKan.equivalence (A := A)).map_projective_iff X.left |>.1 h2

/-- If the terms and the target of an augmented simplicial object are projective and its
augmentation is a quasi-isomorphism, then it has an extra degeneracy. -/
private theorem exists_extraDegeneracy (X : SimplicialObject.Augmented A)
    [∀ n, Projective (X.left.obj n)] [Projective X.right]
    (h : QuasiIso (AlternatingFaceMapComplex.ε.app X)) : Nonempty X.ExtraDegeneracy := by
  have hW := projective_simplicial X h
  let W := X.left
  have hsplit : ∀ n : ℕ, W.σ (0 : Fin (n + 1)) ≫ W.δ (0 : Fin (n + 2)) = 𝟙 _ := fun n =>
    W.δ_comp_σ_self' (by simp)
  have happ : ∀ n : ℕ, (LeftDecalage.projection W).app (op ⦋n⦌) = W.δ (0 : Fin (n + 2)) :=
    fun n => by
      change W.map (LeftDecalage.rightBlock.app ⦋n⦌).op = W.map _
      rw [LeftDecalage.rightBlock_delta]
      rfl
  have hepi : Epi (LeftDecalage.projection W) := by
    rw [NatTrans.epi_iff_epi_app]
    intro n
    obtain ⟨n⟩ := n
    induction n using SimplexCategory.rec with
    | _ n =>
      have := happ n
      have hs : IsSplitEpi ((LeftDecalage.projection W).app (op ⦋n⦌)) :=
        IsSplitEpi.mk' ⟨W.σ (0 : Fin (n + 1)), by rw [this]; exact hsplit n⟩
      infer_instance
  let t : W ⟶ LeftDecalage.diagram W := Projective.factorThru (𝟙 W) (LeftDecalage.projection W)
  have ht : t ≫ LeftDecalage.projection W = 𝟙 W := Projective.factorThru_comp _ _
  let s : ∀ n : ℕ, W _⦋n⦌ ⟶ W _⦋n + 1⦌ := fun n => t.app (op ⦋n⦌)
  have hs0 : ∀ n : ℕ, s n ≫ W.δ 0 = 𝟙 _ := fun n => by
    have := congrArg (fun f => f.app (op ⦋n⦌)) ht
    rw [← happ n]
    exact this
  have hsδ : ∀ (n : ℕ) (i : Fin (n + 2)), s (n + 1) ≫ W.δ i.succ = W.δ i ≫ s n := fun n i => by
    have := t.naturality (SimplexCategory.δ i).op
    change W.δ i ≫ s n = s (n + 1) ≫ W.map (LeftDecalage.ordinal.map (SimplexCategory.δ i)).op
      at this
    rw [LeftDecalage.ordinal_delta] at this
    exact this.symm
  have hsσ : ∀ (n : ℕ) (i : Fin (n + 1)), s n ≫ W.σ i.succ = W.σ i ≫ s (n + 1) := fun n i => by
    have := t.naturality (SimplexCategory.σ i).op
    change W.σ i ≫ s (n + 1) = s n ≫ W.map (LeftDecalage.ordinal.map (SimplexCategory.σ i)).op
      at this
    rw [LeftDecalage.ordinal_sigma] at this
    exact this.symm
  let P := augmentedResolution X h
  have hd : P.complex.d 1 0 = W.δ 0 - W.δ 1 := by
    change ((alternatingFaceMapComplex A).obj X.left).d 1 0 = _
    rw [alternatingFaceMapComplex_obj_d, AlternatingFaceMapComplex.objD, Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul]
    exact (sub_eq_add_neg _ _).symm
  have hπ : P.π.f 0 = X.hom.app (op ⦋0⦌) := AlternatingFaceMapComplex.ε_app_f_zero X
  have hk' : (W.δ 0 - W.δ 1) ≫ (s 0 ≫ W.δ 1) = 0 := by
    rw [Preadditive.sub_comp, sub_eq_zero]
    have e0 := hsδ 0 0
    have e1 := hsδ 0 1
    rw [← Category.assoc, ← Category.assoc, ← e0, ← e1, Category.assoc, Category.assoc]
    congr 1
    exact (W.δ_comp_δ (i := (1 : Fin 2)) (j := (1 : Fin 2)) le_rfl).symm
  have hk : P.complex.d 1 0 ≫ (s 0 ≫ W.δ 1) = 0 := by
    rw [hd]
    exact hk'
  let s' : X.right ⟶ W _⦋0⦌ := P.isColimitCokernelCofork.desc (CokernelCofork.ofπ _ hk)
  have hs' : X.hom.app (op ⦋0⦌) ≫ s' = s 0 ≫ W.δ 1 := by
    rw [← hπ]
    exact P.isColimitCokernelCofork.fac (CokernelCofork.ofπ _ hk) WalkingParallelPair.one
  have hεepi : Epi (X.hom.app (op ⦋0⦌)) := by
    rw [← hπ]
    exact inferInstanceAs (Epi (P.π.f 0))
  refine ⟨
    { s' := s'
      s := s
      s'_comp_ε := ?_
      s₀_comp_δ₁ := hs'.symm
      s_comp_δ₀ := hs0
      s_comp_δ := hsδ
      s_comp_σ := hsσ }⟩
  rw [← cancel_epi (X.hom.app (op ⦋0⦌)), ← Category.assoc]
  change (X.hom.app (op ⦋0⦌) ≫ s') ≫ X.hom.app (op ⦋0⦌) = _
  rw [hs', Category.assoc]
  have h1 : W.δ (1 : Fin 2) ≫ X.hom.app (op ⦋0⦌) = X.hom.app (op ⦋1⦌) :=
    (X.hom.naturality (SimplexCategory.δ (1 : Fin 2)).op).trans (Category.comp_id _)
  have h0 : W.δ (0 : Fin 2) ≫ X.hom.app (op ⦋0⦌) = X.hom.app (op ⦋1⦌) :=
    (X.hom.naturality (SimplexCategory.δ (0 : Fin 2)).op).trans (Category.comp_id _)
  rw [h1, ← h0, ← Category.assoc, hs0]
  exact (Category.id_comp _).trans (Category.comp_id _).symm

end ExtraDegeneracy

end AcyclicAugmentations

/-! ### Syzygies of a functor along an adjunction -/

section Syzygies

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology Simplicial
open CategoryTheory.SimplicialObject

universe v₁ v₂ v₃ u₁ u₂ u₃

section FiveLemma

open HomologicalComplex HomologicalComplex.HomologySequence

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] {ι : Type*} {c : ComplexShape ι}
  {S₁ S₂ : ShortComplex (HomologicalComplex A c)} (φ : S₁ ⟶ S₂)

/-- The five lemma for the first terms of a map of short exact sequences of complexes. -/
private theorem isIso_homologyMap_τ₁ (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact) (i j : ι)
    (hij : c.Rel i j) (h₀ : Epi (homologyMap φ.τ₂ i)) (h₁ : IsIso (homologyMap φ.τ₃ i))
    (h₃ : IsIso (homologyMap φ.τ₂ j)) (h₄ : Mono (homologyMap φ.τ₃ j)) :
    IsIso (homologyMap φ.τ₁ j) :=
  Abelian.isIso_of_epi_of_isIso_of_isIso_of_mono
    (composableArrows₅_exact hS₁ i j hij).δ₀
    (composableArrows₅_exact hS₂ i j hij).δ₀
    (ComposableArrows.δ₀Functor.map (mapComposableArrows₅ φ hS₁ hS₂ i j hij)) h₀ h₁ h₃ h₄

end FiveLemma

section Syzygy

variable {C : Type u₁} [Category.{v₁} C] {T : Type u₂} [Category.{v₂} T]
  {A : Type u₃} [Category.{v₃} A] [Abelian A]
  {F : T ⥤ C} {U : C ⥤ T} (adj : F ⊣ U)

/-- The natural map `U ⋙ F ⋙ Z ⟶ Z` given by the counit of `F ⊣ U`. -/
private def counitApp (Z : C ⥤ A) : U ⋙ F ⋙ Z ⟶ Z where
  app S := Z.map (adj.counit.app S)
  naturality S S' f := by
    change Z.map (F.map (U.map f)) ≫ Z.map _ = Z.map _ ≫ Z.map f
    rw [← Z.map_comp, ← Z.map_comp]
    exact congrArg Z.map (adj.counit.naturality f)

/-- The syzygy functor of `Z`: the kernel of the counit map `U ⋙ F ⋙ Z ⟶ Z`. -/
private def syzygy (Z : C ⥤ A) : C ⥤ A where
  obj S := kernel ((counitApp adj Z).app S)
  map f := kernel.map _ _ ((U ⋙ F ⋙ Z).map f) (Z.map f) ((counitApp adj Z).naturality f).symm
  map_id S := by ext; simp
  map_comp f g := by ext; simp

/-- The inclusion of the syzygy functor of `Z` into `U ⋙ F ⋙ Z`. -/
private def syzygyι (Z : C ⥤ A) : syzygy adj Z ⟶ U ⋙ F ⋙ Z where
  app S := kernel.ι _
  naturality S S' f := by simp [syzygy]

private theorem syzygyι_counitApp (Z : C ⥤ A) : syzygyι adj Z ≫ counitApp adj Z = 0 := by
  ext S
  exact kernel.condition ((counitApp adj Z).app S)

/-- The iterated syzygy functors of `Z`, starting with `Z` itself. -/
private def syzygyIter (Z : C ⥤ A) (n : ℕ) : C ⥤ A :=
  Nat.rec (motive := fun _ => C ⥤ A) Z (fun _ Y => syzygy adj Y) n

/-- An object is covered for `Z` if the counit map of every iterated syzygy functor of `Z` is an
epimorphism at this object. -/
private def Covered (Z : C ⥤ A) (S : C) : Prop :=
  ∀ n, Epi ((counitApp adj (syzygyIter adj Z n)).app S)

/-- An object whose counit has a section is covered for every functor. -/
private theorem covered_of_section (Z : C ⥤ A) (S : C) (s : S ⟶ F.obj (U.obj S))
    (hs : s ≫ adj.counit.app S = 𝟙 S) : Covered adj Z S := fun n => by
  have : IsSplitEpi ((counitApp adj (syzygyIter adj Z n)).app S) :=
    IsSplitEpi.mk' ⟨(syzygyIter adj Z n).map s, by
      change (syzygyIter adj Z n).map s ≫ (syzygyIter adj Z n).map _ = _
      rw [← Functor.map_comp, hs]
      exact (syzygyIter adj Z n).map_id _⟩
  infer_instance

/-- The alternating face map complexes of the syzygy functor, of `U ⋙ F ⋙ Z` and of `Z` on a
simplicial object, as a short complex. -/
private def syzygySequence (Z : C ⥤ A) (X : SimplicialObject C) : ShortComplex (ChainComplex A ℕ) :=
  ShortComplex.mk
    ((alternatingFaceMapComplex A).map (Functor.whiskerLeft X (syzygyι adj Z)))
    ((alternatingFaceMapComplex A).map (Functor.whiskerLeft X (counitApp adj Z)))
    (by
      rw [← Functor.map_comp, ← Functor.whiskerLeft_comp, syzygyι_counitApp]
      ext n; simp)

/-- The syzygy sequence of a simplicial object is short exact when the counit map of `Z` is an
epimorphism at its terms. -/
private theorem syzygySequence_shortExact (Z : C ⥤ A) (X : SimplicialObject C)
    (h : ∀ n, Epi ((counitApp adj Z).app (X.obj n))) : (syzygySequence adj Z X).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  have h' := h (op ⦋n⦌)
  have hm : Mono (kernel.ι ((counitApp adj Z).app (X.obj (op ⦋n⦌)))) := inferInstance
  have key : (ShortComplex.mk (kernel.ι ((counitApp adj Z).app (X.obj (op ⦋n⦌))))
      ((counitApp adj Z).app (X.obj (op ⦋n⦌))) (kernel.condition _)).ShortExact :=
    { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _)
      mono_f := hm
      epi_g := h' }
  exact key

/-- The map of syzygy sequences induced by a map of simplicial objects. -/
private def syzygySequenceMap (Z : C ⥤ A) {X Y : SimplicialObject C} (f : X ⟶ Y) :
    syzygySequence adj Z X ⟶ syzygySequence adj Z Y where
  τ₁ := (alternatingFaceMapComplex A).map (Functor.whiskerRight f (syzygy adj Z))
  τ₂ := (alternatingFaceMapComplex A).map (Functor.whiskerRight f (U ⋙ F ⋙ Z))
  τ₃ := (alternatingFaceMapComplex A).map (Functor.whiskerRight f Z)
  comm₁₂ := by
    dsimp only [syzygySequence]
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    ext n
    exact (syzygyι adj Z).naturality _
  comm₂₃ := by
    dsimp only [syzygySequence]
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    ext n
    exact (counitApp adj Z).naturality _

/-- Applying a composite functor to an augmented simplicial object is applying the two functors in
turn. -/
private def whiskeringIso (H : T ⥤ A) (X : SimplicialObject.Augmented C) :
    ((SimplicialObject.Augmented.whiskering T A).obj H).obj
      (((SimplicialObject.Augmented.whiskering C T).obj U).obj X) ≅
    ((SimplicialObject.Augmented.whiskering C A).obj (U ⋙ H)).obj X :=
  Comma.isoMk (Iso.refl _) (Iso.refl _) (by
    ext n
    simp [SimplicialObject.Augmented.whiskering, SimplicialObject.Augmented.whiskeringObj])

/-- If `U` applied to an augmented simplicial object has an extra degeneracy, then the augmentation
of `U ⋙ H` applied to it is a quasi-isomorphism. -/
private theorem quasiIso_of_extraDegeneracy (H : T ⥤ A) (X : SimplicialObject.Augmented C)
    (hX : Nonempty (((SimplicialObject.Augmented.whiskering C T).obj U).obj X).ExtraDegeneracy) :
    QuasiIso (AlternatingFaceMapComplex.ε.app
      (((SimplicialObject.Augmented.whiskering C A).obj (U ⋙ H)).obj X)) :=
  ((hX.some.map H).ofIso (whiskeringIso H X)).homotopyEquiv.quasiIso_hom

/-- If `U` applied to two augmented simplicial objects has extra degeneracies, then a map between
them which is an isomorphism on the targets induces a quasi-isomorphism on the alternating face map
complexes of `U ⋙ H`. -/
private theorem quasiIso_map_of_extraDegeneracy (H : T ⥤ A) {X Y : SimplicialObject.Augmented C}
    (f : X ⟶ Y) [IsIso f.right]
    (hX : Nonempty (((SimplicialObject.Augmented.whiskering C T).obj U).obj X).ExtraDegeneracy)
    (hY : Nonempty (((SimplicialObject.Augmented.whiskering C T).obj U).obj Y).ExtraDegeneracy) :
    QuasiIso ((alternatingFaceMapComplex A).map (Functor.whiskerRight f.left (U ⋙ H))) := by
  have h1 := quasiIso_of_extraDegeneracy H X hX
  have h2 := quasiIso_of_extraDegeneracy H Y hY
  let W := (SimplicialObject.Augmented.whiskering C A).obj (U ⋙ H)
  have hnat := AlternatingFaceMapComplex.ε.naturality (W.map f)
  have h3 : QuasiIso ((ChainComplex.single₀ A).map (W.map f).right) := by
    have : IsIso (W.map f).right := inferInstanceAs (IsIso ((U ⋙ H).map f.right))
    infer_instance
  have h4 : QuasiIso ((alternatingFaceMapComplex A).map (W.map f).left ≫
      AlternatingFaceMapComplex.ε.app (W.obj Y)) := by
    have : QuasiIso (AlternatingFaceMapComplex.ε.app (W.obj X) ≫
        (ChainComplex.single₀ A).map (W.map f).right) := inferInstance
    exact hnat ▸ this
  exact quasiIso_of_comp_right ((alternatingFaceMapComplex A).map (W.map f).left)
    (AlternatingFaceMapComplex.ε.app (W.obj Y))

/-- The statement of `quasiIso_of_covered` for all iterated syzygy functors of `Z`, degree by
degree. -/
private theorem isIso_homologyMap_syzygyIter (Z : C ⥤ A) {X Y : SimplicialObject.Augmented C}
    (f : X ⟶ Y) [IsIso f.right]
    (hX : Nonempty (((SimplicialObject.Augmented.whiskering C T).obj U).obj X).ExtraDegeneracy)
    (hY : Nonempty (((SimplicialObject.Augmented.whiskering C T).obj U).obj Y).ExtraDegeneracy)
    (gX : ∀ n, Covered adj Z (X.left.obj n)) (gY : ∀ n, Covered adj Z (Y.left.obj n)) (n : ℕ) :
    ∀ i, IsIso (HomologicalComplex.homologyMap ((alternatingFaceMapComplex A).map
      (Functor.whiskerRight f.left (syzygyIter adj Z i))) n) := by
  have K : ∀ i, QuasiIso ((alternatingFaceMapComplex A).map
      (Functor.whiskerRight f.left (U ⋙ F ⋙ syzygyIter adj Z i))) := fun i =>
    quasiIso_map_of_extraDegeneracy (F ⋙ syzygyIter adj Z i) f hX hY
  have K' : ∀ i m, IsIso (HomologicalComplex.homologyMap ((alternatingFaceMapComplex A).map
      (Functor.whiskerRight f.left (U ⋙ F ⋙ syzygyIter adj Z i))) m) := fun i m => by
    have := K i
    infer_instance
  have SX : ∀ i, (syzygySequence adj (syzygyIter adj Z i) X.left).ShortExact := fun i =>
    syzygySequence_shortExact adj _ _ fun n => gX n i
  have SY : ∀ i, (syzygySequence adj (syzygyIter adj Z i) Y.left).ShortExact := fun i =>
    syzygySequence_shortExact adj _ _ fun n => gY n i
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hepi : ∀ i, Epi (HomologicalComplex.homologyMap ((alternatingFaceMapComplex A).map
        (Functor.whiskerRight f.left (syzygyIter adj Z i))) n) := fun i => by
      refine HomologicalComplex.HomologySequence.epi_homologyMap_τ₃
        (syzygySequenceMap adj (syzygyIter adj Z i) f.left) (SX i) (SY i) n ?_ ?_ ?_
      · have := K' i n
        exact inferInstanceAs (Epi (HomologicalComplex.homologyMap
          ((alternatingFaceMapComplex A).map
            (Functor.whiskerRight f.left (U ⋙ F ⋙ syzygyIter adj Z i))) n))
      · rintro j (hj : j + 1 = n)
        have := ih j (by omega) (i + 1)
        exact inferInstanceAs (Epi (HomologicalComplex.homologyMap
          ((alternatingFaceMapComplex A).map
            (Functor.whiskerRight f.left (syzygyIter adj Z (i + 1)))) j))
      · rintro j (hj : j + 1 = n)
        have := K' i j
        exact inferInstanceAs (Mono (HomologicalComplex.homologyMap
          ((alternatingFaceMapComplex A).map
            (Functor.whiskerRight f.left (U ⋙ F ⋙ syzygyIter adj Z i))) j))
    intro i
    refine HomologicalComplex.HomologySequence.isIso_homologyMap_τ₃
      (syzygySequenceMap adj (syzygyIter adj Z i) f.left) (SX i) (SY i) n (hepi (i + 1)) (K' i n)
      ?_ ?_
    · rintro j (hj : j + 1 = n)
      exact ih j (by omega) (i + 1)
    · rintro j (hj : j + 1 = n)
      have := K' i j
      exact inferInstanceAs (Mono (HomologicalComplex.homologyMap
        ((alternatingFaceMapComplex A).map
          (Functor.whiskerRight f.left (U ⋙ F ⋙ syzygyIter adj Z i))) j))

/-- Let `f` be a map of augmented simplicial objects which is an isomorphism on the targets. If both
objects have extra degeneracies after applying `U` and all their terms are covered for `Z`, then `f`
induces a quasi-isomorphism on the alternating face map complexes of `Z`. -/
private theorem quasiIso_of_covered (Z : C ⥤ A) {X Y : SimplicialObject.Augmented C}
    (f : X ⟶ Y) [IsIso f.right]
    (hX : Nonempty (((SimplicialObject.Augmented.whiskering C T).obj U).obj X).ExtraDegeneracy)
    (hY : Nonempty (((SimplicialObject.Augmented.whiskering C T).obj U).obj Y).ExtraDegeneracy)
    (gX : ∀ n, Covered adj Z (X.left.obj n)) (gY : ∀ n, Covered adj Z (Y.left.obj n)) :
    QuasiIso ((alternatingFaceMapComplex A).map (Functor.whiskerRight f.left Z)) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact isIso_homologyMap_syzygyIter adj Z f hX hY gX gY n 0

/-- A quasi-isomorphism onto a chain complex with zero differential into degree zero is an
epimorphism in degree zero. -/
private theorem epi_f_zero_of_quasiIso {K L : ChainComplex A ℕ} (g : K ⟶ L) [QuasiIso g]
    (hL : L.d 1 0 = 0) : Epi (g.f 0) := by
  have h1 : IsIso (L.homologyπ 0) := L.isIso_homologyπ 1 0 (by simp) hL
  have h2 : IsIso (L.iCycles 0) := L.isIso_iCycles 0 _ rfl (by simp)
  have h3 : Epi (HomologicalComplex.cyclesMap g 0 ≫ L.homologyπ 0) := by
    rw [← HomologicalComplex.homologyπ_naturality]
    infer_instance
  have h4 : Epi (HomologicalComplex.cyclesMap g 0) :=
    (epi_comp_iff_of_isIso (HomologicalComplex.cyclesMap g 0) (L.homologyπ 0)).1 h3
  have h5 : Epi (HomologicalComplex.cyclesMap g 0 ≫ L.iCycles 0) := inferInstance
  rw [HomologicalComplex.cyclesMap_i] at h5
  exact epi_of_epi (K.iCycles 0) (g.f 0)

/-- The augmentation, as a map to the constant augmented simplicial object on the target. -/
private def toConst (X : SimplicialObject.Augmented C) :
    X ⟶ (SimplicialObject.Augmented.const).obj X.right where
  left := X.hom
  right := 𝟙 _

private instance isIso_toConst_right (X : SimplicialObject.Augmented C) : IsIso (toConst X).right :=
  inferInstanceAs (IsIso (𝟙 _))

/-- The target of an augmented simplicial object with covered terms is covered for `Z` if the object
has an extra degeneracy after applying `U` and `Z` sends its augmentation to a quasi-isomorphism. -/
private theorem covered_of_resolution (Z : C ⥤ A) (X : SimplicialObject.Augmented C)
    (hX : Nonempty (((SimplicialObject.Augmented.whiskering C T).obj U).obj X).ExtraDegeneracy)
    (gX : ∀ n, Covered adj Z (X.left.obj n))
    (h : QuasiIso ((alternatingFaceMapComplex A).map (Functor.whiskerRight X.hom Z))) :
    Covered adj Z X.right := by
  have K : ∀ i, QuasiIso ((alternatingFaceMapComplex A).map
      (Functor.whiskerRight X.hom (U ⋙ F ⋙ syzygyIter adj Z i))) := fun i =>
    quasiIso_map_of_extraDegeneracy (F ⋙ syzygyIter adj Z i) (toConst X) hX
      ⟨(SimplicialObject.Augmented.ExtraDegeneracy.const X.right).map U⟩
  have step : ∀ i, QuasiIso ((alternatingFaceMapComplex A).map
      (Functor.whiskerRight X.hom (syzygyIter adj Z i))) →
      Epi ((counitApp adj (syzygyIter adj Z i)).app X.right) := fun i hi => by
    have h0 : Epi (((alternatingFaceMapComplex A).map
        (Functor.whiskerRight X.hom (syzygyIter adj Z i))).f 0) := by
      apply epi_f_zero_of_quasiIso
      rw [alternatingFaceMapComplex_obj_d, AlternatingFaceMapComplex.objD, Fin.sum_univ_two]
      simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul]
      exact add_neg_cancel ((syzygyIter adj Z i).map (𝟙 X.right))
    have h1 : Epi ((syzygyIter adj Z i).map (X.hom.app (op ⦋0⦌))) := h0
    have h2 := gX (op ⦋0⦌) i
    have h3 : Epi ((counitApp adj (syzygyIter adj Z i)).app (X.left.obj (op ⦋0⦌)) ≫
      (syzygyIter adj Z i).map (X.hom.app (op ⦋0⦌))) := epi_comp _ _
    rw [← (counitApp adj (syzygyIter adj Z i)).naturality] at h3
    exact @epi_of_epi _ _ _ _ _ ((U ⋙ F ⋙ syzygyIter adj Z i).map (X.hom.app (op ⦋0⦌)))
      ((counitApp adj (syzygyIter adj Z i)).app X.right) h3
  have main : ∀ i, QuasiIso ((alternatingFaceMapComplex A).map
      (Functor.whiskerRight X.hom (syzygyIter adj Z i))) := by
    intro i
    induction i with
    | zero => exact h
    | succ i ih =>
      have he := step i ih
      have S1 : (syzygySequence adj (syzygyIter adj Z i) X.left).ShortExact :=
        syzygySequence_shortExact adj _ _ fun n => gX n i
      have S2 : (syzygySequence adj (syzygyIter adj Z i)
          ((SimplicialObject.const C).obj X.right)).ShortExact :=
        syzygySequence_shortExact adj _ _ fun n => he
      rw [quasiIso_iff]
      intro n
      rw [quasiIsoAt_iff_isIso_homologyMap]
      have K' : ∀ m, IsIso (HomologicalComplex.homologyMap ((alternatingFaceMapComplex A).map
          (Functor.whiskerRight X.hom (U ⋙ F ⋙ syzygyIter adj Z i))) m) := fun m => by
        have := K i
        infer_instance
      have L' : ∀ m, IsIso (HomologicalComplex.homologyMap ((alternatingFaceMapComplex A).map
          (Functor.whiskerRight X.hom (syzygyIter adj Z i))) m) := fun m => by
        infer_instance
      exact isIso_homologyMap_τ₁ (syzygySequenceMap adj (syzygyIter adj Z i) X.hom) S1 S2
        (n + 1) n rfl
        (by have := K' (n + 1)
            exact inferInstanceAs (Epi (HomologicalComplex.homologyMap
              ((alternatingFaceMapComplex A).map
                (Functor.whiskerRight X.hom (U ⋙ F ⋙ syzygyIter adj Z i))) (n + 1))))
        (L' (n + 1)) (K' n)
        (by have := L' n
            exact inferInstanceAs (Mono (HomologicalComplex.homologyMap
              ((alternatingFaceMapComplex A).map
                (Functor.whiskerRight X.hom (syzygyIter adj Z i))) n)))
  exact fun n => step n (main n)

end Syzygy

end Syzygies

/-! ### Polynomial algebras over a coefficient algebra -/

section PolynomialAlgebras

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology Simplicial
open CategoryTheory.SimplicialObject

universe v₁ v₂ u₁ u₂ u

section OverExtra

variable {T : Type u₁} [Category.{v₁} T] {T₀ : T}

/-- An extra degeneracy of the underlying augmented simplicial object lifts to an over category. -/
private def overExtra (X : SimplicialObject.Augmented (Over T₀))
    (ed : (((SimplicialObject.Augmented.whiskering _ _).obj (Over.forget T₀)).obj
      X).ExtraDegeneracy) : X.ExtraDegeneracy :=
  let t : X.right.left ⟶ (X.left.obj (op ⦋0⦌)).left := ed.s'
  let s : ∀ n : ℕ, (X.left.obj (op ⦋n⦌)).left ⟶ (X.left.obj (op ⦋n + 1⦌)).left := ed.s
  let a : (X.left.obj (op ⦋0⦌)).left ⟶ X.right.left := (X.hom.app (op ⦋0⦌)).left
  have ht : t ≫ a = 𝟙 X.right.left :=
    (congrArg (fun z => t ≫ z) (Category.comp_id a).symm).trans ed.s'_comp_ε
  have hs0 : ∀ n, s n ≫ (X.left.δ (0 : Fin (n + 2))).left = 𝟙 _ := ed.s_comp_δ₀
  { s' := Over.homMk t (by
      have h1 : a ≫ X.right.hom = (X.left.obj (op ⦋0⦌)).hom := Over.w (X.hom.app (op ⦋0⦌))
      rw [← h1, ← Category.assoc, ht, Category.id_comp])
    s := fun n => Over.homMk (s n) (by
      have h1 : (X.left.δ (0 : Fin (n + 2))).left ≫ (X.left.obj (op ⦋n⦌)).hom =
          (X.left.obj (op ⦋n + 1⦌)).hom := Over.w (X.left.δ (0 : Fin (n + 2)))
      rw [← h1, ← Category.assoc, hs0 n, Category.id_comp])
    s'_comp_ε := by
      ext1
      exact ht
    s₀_comp_δ₁ := by
      ext1
      exact ed.s₀_comp_δ₁.trans (congrArg (fun z => z ≫ t) (Category.comp_id a))
    s_comp_δ₀ := fun n => by
      ext1
      exact hs0 n
    s_comp_δ := fun n i => by
      ext1
      exact ed.s_comp_δ n i
    s_comp_σ := fun n i => by
      ext1
      exact ed.s_comp_σ n i }

variable {C : Type u₂} [Category.{v₂} C] {Y : C} (G : C ⥤ T)

/-- Applying `G` to the underlying objects of an over category is applying `G` in the over
categories and then forgetting the structure maps. -/
private def whiskeringPostIso (X : SimplicialObject.Augmented (Over Y)) :
    ((SimplicialObject.Augmented.whiskering _ _).obj (Over.forget Y ⋙ G)).obj X ≅
    ((SimplicialObject.Augmented.whiskering _ _).obj (Over.forget (G.obj Y))).obj
      (((SimplicialObject.Augmented.whiskering _ _).obj (Over.post (X := Y) G)).obj X) :=
  Comma.isoMk (Iso.refl _) (Iso.refl _) (by
    ext n
    change 𝟙 _ ≫ (G.map (X.hom.app n).left ≫ 𝟙 _) ≫ 𝟙 _ =
      (G.map (X.hom.app n).left ≫ 𝟙 _) ≫ 𝟙 _
    simp only [Category.id_comp])

/-- An extra degeneracy of `G` applied to the underlying objects lifts to the over category of
`G.obj Y`. -/
private def overPostExtra (X : SimplicialObject.Augmented (Over Y))
    (ed : (((SimplicialObject.Augmented.whiskering _ _).obj (Over.forget Y ⋙ G)).obj
      X).ExtraDegeneracy) :
    (((SimplicialObject.Augmented.whiskering _ _).obj (Over.post (X := Y) G)).obj
      X).ExtraDegeneracy :=
  overExtra _ (ed.ofIso (whiskeringPostIso G X))

end OverExtra

section Algebras

variable (K : Type u) [CommRing K] (B : CommAlgCat.{u} K)

/-- The adjunction between polynomial algebras and underlying sets, for algebras over `B`. -/
private def polyAdj :
    Over.post (X := (forget (CommAlgCat.{u} K)).obj B) (CommAlgCat.free.{u, u} K) ⋙
      Over.map ((CommAlgCat.freeForgetAdjunction.{u, u} K).counit.app B) ⊣
      Over.post (X := B) (forget (CommAlgCat.{u} K)) :=
  Over.postAdjunctionRight (CommAlgCat.freeForgetAdjunction.{u, u} K)

/-- The cotangent functor, which sends an algebra `E` over `B` to `B ⊗[E] Ω[E⁄K]`. -/
private abbrev cotFun : Over B ⥤ ModuleCat.{u} B := CommAlgCat.cotangentFunctor.{u, u} K B

/-- Polynomial algebras over `B` are covered for every functor. -/
private theorem covered_polynomial {A : Type u₂} [Category.{v₂} A] [Abelian A] (Z : Over B ⥤ A)
    (S : Over B) (σ : Type u) (e : MvPolynomial σ K ≃ₐ[K] S.left) :
    Covered (polyAdj K B) Z S := by
  let t : S.left ⟶ (CommAlgCat.free.{u, u} K).obj ((forget (CommAlgCat.{u} K)).obj S.left) :=
    CommAlgCat.ofHom ((MvPolynomial.aeval (R := K)
      (fun i : σ => (MvPolynomial.X (e (MvPolynomial.X i)) : MvPolynomial S.left K))).comp
        e.symm.toAlgHom)
  have ht : t ≫ (CommAlgCat.freeForgetAdjunction.{u, u} K).counit.app S.left = 𝟙 S.left := by
    apply CommAlgCat.hom_ext
    have h : ((MvPolynomial.aeval (R := K) (fun a : S.left => a)).comp
        (MvPolynomial.aeval (R := K)
          (fun i : σ => (MvPolynomial.X (e (MvPolynomial.X i)) : MvPolynomial S.left K)))) =
        e.toAlgHom := by
      apply MvPolynomial.algHom_ext
      intro i
      simp
    apply AlgHom.ext
    intro x
    exact (AlgHom.congr_fun h (e.symm x)).trans (e.apply_symm_apply x)
  refine covered_of_section _ Z S (Over.homMk t ?_) ?_
  · change t ≫ ((CommAlgCat.free.{u, u} K).map ((forget (CommAlgCat.{u} K)).map S.hom) ≫
      (CommAlgCat.freeForgetAdjunction.{u, u} K).counit.app B) = S.hom
    have hn := (CommAlgCat.freeForgetAdjunction.{u, u} K).counit.naturality S.hom
    change (CommAlgCat.free.{u, u} K).map ((forget (CommAlgCat.{u} K)).map S.hom) ≫
      (CommAlgCat.freeForgetAdjunction.{u, u} K).counit.app B =
        (CommAlgCat.freeForgetAdjunction.{u, u} K).counit.app S.left ≫ S.hom at hn
    rw [hn, ← Category.assoc, ht, Category.id_comp]
  · ext1
    exact ht

/-- The underlying module of an algebra. -/
private abbrev algToMod : CommAlgCat.{u} K ⥤ ModuleCat.{u} K :=
  forget₂ (CommAlgCat.{u} K) (AlgCat.{u} K) ⋙ forget₂ (AlgCat.{u} K) (ModuleCat.{u} K)

/-- Suppose that the terms and the target of an augmented simplicial algebra over `B` are projective
`K`-modules and that its augmentation is a quasi-isomorphism of modules. Then its underlying
augmented simplicial set over `B` has an extra degeneracy. -/
private theorem exists_setExtra (X : SimplicialObject.Augmented (Over B))
    (h1 : ∀ n, Projective ((algToMod K).obj (X.left.obj n).left))
    (h2 : Projective ((algToMod K).obj X.right.left))
    (h : QuasiIso (AlternatingFaceMapComplex.ε.app
      (((SimplicialObject.Augmented.whiskering _ _).obj (Over.forget B ⋙ algToMod K)).obj X))) :
    Nonempty (((SimplicialObject.Augmented.whiskering _ _).obj
      (Over.post (X := B) (forget (CommAlgCat.{u} K)))).obj X).ExtraDegeneracy := by
  let M := ((SimplicialObject.Augmented.whiskering _ _).obj (Over.forget B ⋙ algToMod K)).obj X
  have h1' : ∀ n, Projective (M.left.obj n) := h1
  have h2' : Projective M.right := h2
  obtain ⟨ed⟩ := exists_extraDegeneracy M h
  refine ⟨overPostExtra _ X ?_⟩
  exact (ed.map (forget (ModuleCat.{u} K))).ofIso (Comma.isoMk (Iso.refl _) (Iso.refl _) (by
    ext n x
    rfl))

end Algebras

end PolynomialAlgebras

/-! ### Set-level contractions of augmented simplicial modules -/

section SetContractions

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology Simplicial
open CategoryTheory.SimplicialObject

universe u v

section SetExtra

variable {R : Type u} [Ring R] (X : SimplicialObject.Augmented (ModuleCat.{v} R))

/-- The differential of the alternating face map complex of a simplicial module, on elements. -/
private theorem altC_d_apply (V : SimplicialObject (ModuleCat.{v} R)) (n : ℕ) (x : V _⦋n + 1⦌) :
    ((alternatingFaceMapComplex (ModuleCat.{v} R)).obj V).d (n + 1) n x =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • V.δ i x := by
  rw [alternatingFaceMapComplex_obj_d, AlternatingFaceMapComplex.objD]
  simp [ModuleCat.hom_sum, LinearMap.sum_apply]

variable (ed : (((SimplicialObject.Augmented.whiskering _ _).obj
  (forget (ModuleCat.{v} R))).obj X).ExtraDegeneracy)

/-- The extra degeneracy as a function on elements. -/
private def contr (n : ℕ) (x : X.left _⦋n⦌) : X.left _⦋n + 1⦌ := (ed.s n) x

/-- The section of the augmentation as a function on elements. -/
private def contr' (x : X.right) : X.left _⦋0⦌ := ed.s' x

private theorem contr_δ₀ (n : ℕ) (x : X.left _⦋n⦌) : X.left.δ 0 (contr X ed n x) = x :=
  ConcreteCategory.congr_hom (ed.s_comp_δ₀ n) x

private theorem contr_δ (n : ℕ) (i : Fin (n + 2)) (x : X.left _⦋n + 1⦌) :
    X.left.δ i.succ (contr X ed (n + 1) x) = contr X ed n (X.left.δ i x) :=
  ConcreteCategory.congr_hom (ed.s_comp_δ n i) x

private theorem contr_δ₁ (x : X.left _⦋0⦌) :
    X.left.δ 1 (contr X ed 0 x) = contr' X ed (X.hom.app (op ⦋0⦌) x) :=
  ConcreteCategory.congr_hom ed.s₀_comp_δ₁ x

private theorem contr'_ε (x : X.right) : X.hom.app (op ⦋0⦌) (contr' X ed x) = x :=
  ConcreteCategory.congr_hom ed.s'_comp_ε x

include ed in
/-- If the underlying set-valued object has an extra degeneracy, every cycle of positive degree is a
boundary. -/
private theorem exact_succ_of_setExtra (n : ℕ) (x : X.left _⦋n + 1⦌)
    (hx : ((alternatingFaceMapComplex (ModuleCat.{v} R)).obj X.left).d (n + 1) n x = 0) :
    ∃ y : X.left _⦋n + 2⦌,
      ((alternatingFaceMapComplex (ModuleCat.{v} R)).obj X.left).d (n + 2) (n + 1) y = x := by
  let KX := (alternatingFaceMapComplex (ModuleCat.{v} R)).obj X.left
  let p : KX ⟶ KX := DoldKan.PInfty
  let h : Homotopy p (𝟙 KX) := DoldKan.homotopyPInftyToId X.left
  let x' : X.left _⦋n + 1⦌ := p.f (n + 1) x
  -- the higher faces of `x'` vanish
  have hv : ∀ j : Fin (n + 1), X.left.δ j.succ x' = 0 := fun j => by
    have h1 := DoldKan.HigherFacesVanish.of_P (X := X.left) (n + 1) n j (by omega)
    rw [← DoldKan.PInfty_f] at h1
    exact ConcreteCategory.congr_hom h1 x
  have hd : KX.d (n + 1) n x' = 0 := by
    have h1 := ConcreteCategory.congr_hom (p.comm (n + 1) n) x
    change KX.d (n + 1) n (p.f (n + 1) x) = p.f n (KX.d (n + 1) n x) at h1
    rw [show KX.d (n + 1) n x = 0 from hx, map_zero] at h1
    exact h1
  have hv0 : X.left.δ 0 x' = 0 := by
    have h1 : KX.d (n + 1) n x' = ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • X.left.δ i x' :=
      altC_d_apply X.left n x'
    rw [hd, Fin.sum_univ_succ] at h1
    simp only [hv, smul_zero, Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero,
      one_smul] at h1
    exact h1.symm
  have hv' : ∀ i : Fin (n + 2), X.left.δ i x' = 0 := fun i => by
    induction i using Fin.cases with
    | zero => exact hv0
    | succ j => exact hv j
  -- the contraction
  let y : X.left _⦋n + 2⦌ := contr X ed (n + 1) x' - contr X ed (n + 1) 0
  have hy : KX.d (n + 2) (n + 1) y = x' := by
    have h1 : KX.d (n + 2) (n + 1) y = ∑ i : Fin (n + 3), (-1 : ℤ) ^ (i : ℕ) • X.left.δ i y :=
      altC_d_apply X.left (n + 1) y
    rw [h1, Fin.sum_univ_succ, Finset.sum_eq_zero, add_zero]
    · simp only [Fin.val_zero, pow_zero, one_smul, y, map_sub, contr_δ₀, sub_zero]
    · intro i _
      have h2 : X.left.δ i.succ y = 0 := by
        simp only [y, map_sub]
        rw [contr_δ, contr_δ, hv' i, map_zero, sub_self]
      rw [h2, smul_zero]
  -- `x` and `x'` are homologous
  have hc := ConcreteCategory.congr_hom (h.comm (n + 1)) x
  rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex] at hc
  let x₁ : KX.X (n + 1) := x
  let x₂ : KX.X (n + 1) := x'
  let y₁ : KX.X (n + 2) := y
  have hc' : x₂ = h.hom n (n + 1) (KX.d (n + 1) n x₁) +
      KX.d (n + 2) (n + 1) (h.hom (n + 1) (n + 2) x₁) + x₁ := hc
  rw [show KX.d (n + 1) n x₁ = 0 from hx, map_zero, zero_add] at hc'
  refine ⟨y₁ - h.hom (n + 1) (n + 2) x₁, ?_⟩
  change KX.d (n + 2) (n + 1) (y₁ - h.hom (n + 1) (n + 2) x₁) = x₁
  rw [map_sub, show KX.d (n + 2) (n + 1) y₁ = x₂ from hy, hc']
  abel

include ed in
/-- If the underlying set-valued object has an extra degeneracy, every element of degree zero killed
by the augmentation is a boundary. -/
private theorem exact_zero_of_setExtra (x : X.left _⦋0⦌) (hx : X.hom.app (op ⦋0⦌) x = 0) :
    ∃ y : X.left _⦋1⦌,
      ((alternatingFaceMapComplex (ModuleCat.{v} R)).obj X.left).d 1 0 y = x := by
  refine ⟨contr X ed 0 x - contr X ed 0 0, ?_⟩
  rw [altC_d_apply, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, map_sub, contr_δ₀]
  have h1 : X.left.δ 1 (contr X ed 0 x) = X.left.δ 1 (contr X ed 0 0) := by
    rw [contr_δ₁, contr_δ₁, hx, map_zero]
  rw [h1]
  simp

/-- If the underlying augmented simplicial set of an augmented simplicial module has an extra
degeneracy, then the augmentation is a quasi-isomorphism. -/
private theorem quasiIso_of_setExtra
    (h : Nonempty (((SimplicialObject.Augmented.whiskering _ _).obj
      (forget (ModuleCat.{v} R))).obj X).ExtraDegeneracy) :
    QuasiIso (AlternatingFaceMapComplex.ε.app X) := by
  obtain ⟨ed⟩ := h
  rw [quasiIso_iff]
  intro n
  cases n with
  | zero =>
    rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
    · constructor
      · rw [ShortComplex.moduleCat_exact_iff]
        intro x hx
        exact exact_zero_of_setExtra X ed x hx
      · rw [ModuleCat.epi_iff_surjective]
        intro m
        exact ⟨contr' X ed m, contr'_ε X ed m⟩
    · exact ((alternatingFaceMapComplex (ModuleCat.{v} R)).obj X.left).shape 0 0 (by simp)
    · rfl
    · rfl
  | succ n =>
    rw [quasiIsoAt_iff_exactAt']
    · rw [HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n
          (ChainComplex.prev ℕ (n + 1)) (ChainComplex.next_nat_succ n),
        ShortComplex.moduleCat_exact_iff]
      intro x hx
      exact exact_succ_of_setExtra X ed n x hx
    · exact ChainComplex.exactAt_succ_single_obj _ _

end SetExtra

end SetContractions

/-! ### Restriction and extension of the base ring -/

section BaseRing

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology Simplicial
open CategoryTheory.SimplicialObject
open scoped TensorProduct

universe v₁ v₂ u₁ u₂ u

section ExactFunctor

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] {A' : Type u₂} [Category.{v₂} A'] [Abelian A']

/-- An additive functor which preserves homology preserves augmentations which are
quasi-isomorphisms. -/
private theorem quasiIso_ε_map (F : A ⥤ A') [F.Additive] [F.PreservesHomology]
    (X : SimplicialObject.Augmented A) (h : QuasiIso (AlternatingFaceMapComplex.ε.app X)) :
    QuasiIso (AlternatingFaceMapComplex.ε.app
      (((SimplicialObject.Augmented.whiskering _ _).obj F).obj X)) := by
  let K₀ : ChainComplex A ℕ := (alternatingFaceMapComplex A).obj X.left
  let g : K₀ ⟶ (ChainComplex.single₀ A).obj X.right := AlternatingFaceMapComplex.ε.app X
  have hg : QuasiIso g := h
  let e1 : (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj K₀ ≅
      (alternatingFaceMapComplex A').obj (X.left ⋙ F) :=
    (alternatingFaceMapComplexCompMapHomologicalComplexIso F).app X.left
  let e2 : (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj
      ((ChainComplex.single₀ A).obj X.right) ≅ (ChainComplex.single₀ A').obj (F.obj X.right) :=
    (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.down ℕ) 0).app X.right
  let g' : (alternatingFaceMapComplex A').obj (X.left ⋙ F) ⟶
      (ChainComplex.single₀ A').obj (F.obj X.right) :=
    AlternatingFaceMapComplex.ε.app (((SimplicialObject.Augmented.whiskering _ _).obj F).obj X)
  have key : g' = e1.inv ≫ (F.mapHomologicalComplex (ComplexShape.down ℕ)).map g ≫ e2.hom := by
    apply HomologicalComplex.to_single_hom_ext
    have h1 : g'.f 0 = F.map (X.hom.app (op ⦋0⦌)) :=
      (AlternatingFaceMapComplex.ε_app_f_zero _).trans (Category.comp_id _)
    have h2 : g.f 0 = X.hom.app (op ⦋0⦌) := AlternatingFaceMapComplex.ε_app_f_zero X
    rw [h1, HomologicalComplex.comp_f, HomologicalComplex.comp_f]
    have h3 : e1.inv.f 0 = 𝟙 (F.obj (X.left.obj (op ⦋0⦌))) := rfl
    have h4 : e2.hom.f 0 = 𝟙 (F.obj X.right) := by
      have := HomologicalComplex.singleMapHomologicalComplex_hom_app_self F
        (ComplexShape.down ℕ) 0 X.right
      refine this.trans ?_
      rw [ChainComplex.single₀ObjXSelf, ChainComplex.single₀ObjXSelf]
      simp
    have h5 : ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map g).f 0 =
        F.map (X.hom.app (op ⦋0⦌)) := congrArg F.map h2
    rw [h3, h4, h5]
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  change QuasiIso g'
  rw [key]
  infer_instance

variable {C : Type*} [Category* C]

/-- The functor `H` sends the augmentation of the augmented simplicial object `X` to a
quasi-isomorphism. -/
private def AugAcyclic (H : C ⥤ A) (X : SimplicialObject.Augmented C) : Prop :=
  QuasiIso (AlternatingFaceMapComplex.ε.app
    (((SimplicialObject.Augmented.whiskering _ _).obj H).obj X))

private theorem quasiIso_ε_of_iso {X Y : SimplicialObject.Augmented A} (e : X ≅ Y)
    (h : QuasiIso (AlternatingFaceMapComplex.ε.app X)) :
    QuasiIso (AlternatingFaceMapComplex.ε.app Y) := by
  refine quasiIso_of_arrow_mk_iso (AlternatingFaceMapComplex.ε.app X) _
    (Arrow.isoMk ((SimplicialObject.Augmented.drop ⋙ alternatingFaceMapComplex A).mapIso e)
      ((SimplicialObject.Augmented.point ⋙ ChainComplex.single₀ A).mapIso e) ?_)
  exact AlternatingFaceMapComplex.ε.naturality e.hom

private theorem AugAcyclic.of_iso {H H' : C ⥤ A} (e : H ≅ H') {X : SimplicialObject.Augmented C}
    (h : AugAcyclic H X) : AugAcyclic H' X :=
  quasiIso_ε_of_iso (((SimplicialObject.Augmented.whiskering _ _).mapIso e).app X) h

private theorem AugAcyclic.whisker {C' : Type*} [Category* C'] {U : C ⥤ C'} {H : C' ⥤ A}
    {X : SimplicialObject.Augmented C} (h : AugAcyclic (U ⋙ H) X) :
    AugAcyclic H (((SimplicialObject.Augmented.whiskering _ _).obj U).obj X) :=
  quasiIso_ε_of_iso (whiskeringIso H X).symm h

private theorem AugAcyclic.whisker' {C' : Type*} [Category* C'] {U : C ⥤ C'} {H : C' ⥤ A}
    {X : SimplicialObject.Augmented C}
    (h : AugAcyclic H (((SimplicialObject.Augmented.whiskering _ _).obj U).obj X)) :
    AugAcyclic (U ⋙ H) X :=
  quasiIso_ε_of_iso (whiskeringIso H X) h

private theorem AugAcyclic.map {H : C ⥤ A} {X : SimplicialObject.Augmented C} (h : AugAcyclic H X)
    (F : A ⥤ A') [F.Additive] [F.PreservesHomology] : AugAcyclic (H ⋙ F) X :=
  AugAcyclic.whisker' (quasiIso_ε_map F _ h)

end ExactFunctor

section Restrict

variable (K S B : Type u) [CommRing K] [CommRing S] [CommRing B]
  [Algebra K S] [Algebra S B] [Algebra K B] [IsScalarTower K S B]

/-- The structure map to `B` of an `S`-algebra over `B`, as a map of `K`-algebras. -/
private def restrictBaseHom (E : Over (CommAlgCat.of S B)) :
    (CommAlgCat.restrictScalars (algebraMap K S)).obj E.left ⟶ CommAlgCat.of K B :=
  letI : Algebra K E.left := CommAlgCat.restrictedAlgebra (algebraMap K S) E.left
  CommAlgCat.ofHom
    { E.hom.hom.toRingHom with
      commutes' := fun r => by
        change E.hom.hom (algebraMap S E.left (algebraMap K S r)) = algebraMap K B r
        rw [E.hom.hom.commutes]
        exact (IsScalarTower.algebraMap_apply K S B r).symm }

/-- Restriction of the base ring from `S` to `K`, for algebras over `B`. -/
private def restrictBase : Over (CommAlgCat.of S B) ⥤ Over (CommAlgCat.of K B) where
  obj E := Over.mk (restrictBaseHom K S B E)
  map {E E'} g := Over.homMk ((CommAlgCat.restrictScalars (algebraMap K S)).map g.left) (by
    apply CommAlgCat.hom_ext
    ext x
    exact congrArg (fun k => k.hom x) (Over.w g))
  map_id E := by
    ext1
    exact (CommAlgCat.restrictScalars (algebraMap K S)).map_id E.left
  map_comp f g := by
    ext1
    exact (CommAlgCat.restrictScalars (algebraMap K S)).map_comp f.left g.left

end Restrict

section BaseChange

variable (S D B : Type u) [CommRing S] [CommRing D] [CommRing B]
  [Algebra S D] [Algebra D B] [Algebra S B] [IsScalarTower S D B]

/-- The structure map `D ⊗[S] E → B` of the base change of an `S`-algebra `E` over `B`. -/
private def extendBaseHom (E : Over (CommAlgCat.of S B)) : D ⊗[S] E.left →ₐ[D] B :=
  Algebra.TensorProduct.lift (Algebra.ofId D B) E.hom.hom (fun _ _ => Commute.all _ _)

private theorem extendBaseHom_one_tmul (E : Over (CommAlgCat.of S B)) (x : E.left) :
    extendBaseHom S D B E ((1 : D) ⊗ₜ[S] x) = E.hom.hom x := by
  simp [extendBaseHom]

/-- Extension of the base ring from `S` to `D`, for algebras over `B`. -/
private def extendBase : Over (CommAlgCat.of S B) ⥤ Over (CommAlgCat.of D B) where
  obj E := Over.mk (Y := CommAlgCat.of D (D ⊗[S] E.left)) (CommAlgCat.ofHom (extendBaseHom S D B E))
  map {E E'} g := Over.homMk (CommAlgCat.ofHom
      (Algebra.TensorProduct.map (AlgHom.id D D) g.left.hom)) (by
    apply CommAlgCat.hom_ext
    apply Algebra.TensorProduct.ext
    · ext
    · ext x
      have h : E'.hom.hom (g.left.hom x) = E.hom.hom x :=
        congrArg (fun k => k.hom x) (Over.w g)
      simpa [extendBaseHom] using h)
  map_id E := by
    ext1
    apply CommAlgCat.hom_ext
    exact Algebra.TensorProduct.map_id
  map_comp f g := by
    ext1
    apply CommAlgCat.hom_ext
    exact Algebra.TensorProduct.map_id_comp g.left.hom f.left.hom

variable (K : Type u) [CommRing K] [Algebra K S] [Algebra K D] [Algebra K B]
  [IsScalarTower K S D] [IsScalarTower K S B] [IsScalarTower K D B]

/-- The map `E → D ⊗[S] E`, as a map of `K`-algebras. -/
private def baseUnitHom (E : Over (CommAlgCat.of S B)) :
    (CommAlgCat.restrictScalars (algebraMap K S)).obj E.left ⟶
      (CommAlgCat.restrictScalars (algebraMap K D)).obj (CommAlgCat.of D (D ⊗[S] E.left)) :=
  letI : Algebra K E.left := CommAlgCat.restrictedAlgebra (algebraMap K S) E.left
  letI : Algebra K (CommAlgCat.of D (D ⊗[S] E.left)) :=
    CommAlgCat.restrictedAlgebra (algebraMap K D) (CommAlgCat.of D (D ⊗[S] E.left))
  CommAlgCat.ofHom
    { (Algebra.TensorProduct.includeRight : E.left →ₐ[S] D ⊗[S] E.left).toRingHom with
      commutes' := fun r => by
        change (1 : D) ⊗ₜ[S] (algebraMap S E.left (algebraMap K S r)) =
          (algebraMap K D r) ⊗ₜ[S] (1 : E.left)
        rw [IsScalarTower.algebraMap_apply K S D, Algebra.algebraMap_eq_smul_one (R := S)
          (A := E.left), Algebra.algebraMap_eq_smul_one (R := S) (A := D),
          TensorProduct.smul_tmul] }

/-- The natural map from an `S`-algebra over `B` to its base change to `D`, as algebras over `K`. -/
private def baseUnit : restrictBase K S B ⟶ extendBase S D B ⋙ restrictBase K D B where
  app E := Over.homMk (baseUnitHom S D B K E) (by
    apply CommAlgCat.hom_ext
    ext x
    exact extendBaseHom_one_tmul S D B E x)
  naturality E E' g := by
    ext1
    apply CommAlgCat.hom_ext
    ext x
    exact (Algebra.TensorProduct.map_tmul (AlgHom.id D D) g.left.hom (1 : D) x).symm

end BaseChange

section SetContraction

/-- The underlying augmented simplicial set of `X`, over the underlying set of `B`, has an extra
degeneracy. -/
private def SetContractible (K : Type u) [CommRing K] (B : CommAlgCat.{u} K)
    (X : SimplicialObject.Augmented (Over B)) : Prop :=
  Nonempty (((SimplicialObject.Augmented.whiskering _ _).obj
      (Over.post (X := B) (forget (CommAlgCat.{u} K)))).obj X).ExtraDegeneracy

/-- The underlying `K`-module of an algebra over `B`. -/
private abbrev underlying (K : Type u) [CommRing K] (B : CommAlgCat.{u} K) :
    Over B ⥤ ModuleCat.{u} K :=
  Over.forget B ⋙ algToMod K

private theorem SetContractible.acyc {K : Type u} [CommRing K] {B : CommAlgCat.{u} K}
    {X : SimplicialObject.Augmented (Over B)} (h : SetContractible K B X) :
    AugAcyclic (underlying K B) X := by
  obtain ⟨ed⟩ := h
  apply quasiIso_of_setExtra
  exact ⟨(ed.map (Over.forget _)).ofIso (Comma.isoMk (Iso.refl _) (Iso.refl _) (by
    ext n x
    rfl))⟩

private theorem SetContractible.of_acyc {K : Type u} [CommRing K] {B : CommAlgCat.{u} K}
    {X : SimplicialObject.Augmented (Over B)} (hK : ∀ M : ModuleCat.{u} K, Projective M)
    (h : AugAcyclic (underlying K B) X) : SetContractible K B X :=
  exists_setExtra K B X (fun _ => hK _) (hK _) h

variable (K S D B : Type u) [CommRing K] [CommRing S] [CommRing D] [CommRing B]
  [Algebra S D] [Algebra D B] [Algebra S B] [IsScalarTower S D B]
  [Algebra K S] [Algebra K D] [Algebra K B]
  [IsScalarTower K S D] [IsScalarTower K S B] [IsScalarTower K D B]

/-- Extension of scalars of modules from `S` to `D`. -/
private def scalarExtension : ModuleCat.{u} S ⥤ ModuleCat.{u} D where
  obj M := ModuleCat.of D (D ⊗[S] M)
  map l := ModuleCat.ofHom (LinearMap.baseChange D l.hom)
  map_id M := by
    ext1
    exact LinearMap.baseChange_id
  map_comp f g := by
    ext1
    exact LinearMap.baseChange_comp _ _

private instance scalarExtension_additive : (scalarExtension S D).Additive where
  map_add {_ _ f g} := by
    ext1
    exact LinearMap.baseChange_add f.hom g.hom

private theorem scalarExtension_preservesHomology [Module.Flat S D] :
    (scalarExtension S D).PreservesHomology := by
  apply Functor.preservesHomology_of_map_exact
  intro T hT
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hT ⊢
  exact Module.Flat.lTensor_exact D hT

/-- The underlying module of a base change is the extension of scalars of the underlying module. -/
private def underlyingExtendBase : (underlying S (CommAlgCat.of S B) ⋙ scalarExtension S D) ⋙
      ModuleCat.restrictScalars (algebraMap K D) ≅
    (extendBase S D B ⋙ restrictBase K D B) ⋙ underlying K (CommAlgCat.of K B) :=
  NatIso.ofComponents (fun E => Iso.refl _) (by
    intro E E' g
    rfl)

omit [Algebra K S] [IsScalarTower K S D] [IsScalarTower K S B] in
/-- If all `K`-modules are projective and `D` is flat over `S`, base change to `D` preserves
set-level contractibility. -/
private theorem SetContractible.baseChange (hK : ∀ M : ModuleCat.{u} K, Projective M)
    [Module.Flat S D]
    {X : SimplicialObject.Augmented (Over (CommAlgCat.of S B))}
    (h : SetContractible S (CommAlgCat.of S B) X) :
    SetContractible K (CommAlgCat.of K B) (((SimplicialObject.Augmented.whiskering _ _).obj
      (extendBase S D B ⋙ restrictBase K D B)).obj X) := by
  have := scalarExtension_preservesHomology S D
  have h2 := h.acyc.map (scalarExtension S D)
  have h3 := h2.map (ModuleCat.restrictScalars (algebraMap K D))
  exact SetContractible.of_acyc hK (AugAcyclic.whisker (h3.of_iso (underlyingExtendBase K S D B)))

end SetContraction

end BaseRing

/-! ### Cotangent modules of formally étale maps -/

section FormallyEtaleMaps

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology Simplicial
open CategoryTheory.SimplicialObject
open scoped TensorProduct

universe u

section Etale

variable (K E T B : Type u) [CommRing K] [CommRing E] [CommRing T] [CommRing B]
  [Algebra K E] [Algebra K T] [Algebra E T] [IsScalarTower K E T] [Algebra.FormallyEtale E T]
  [Algebra T B] [Algebra E B] [IsScalarTower E T B] [Algebra K B] [IsScalarTower K E B]
  [IsScalarTower K T B]

/-- If `T` is formally étale over `E` and maps to `B`, then `B ⊗[E] Ω[E⁄K] → B ⊗[T] Ω[T⁄K]` is
bijective. -/
private theorem coefficientMap_bijective :
    Function.Bijective (KaehlerDifferential.coefficientMap K (A := B)
      (IsScalarTower.toAlgHom K E T) (fun p => IsScalarTower.algebraMap_apply E T B p)) := by
  let e1 : B ⊗[E] KaehlerDifferential K E ≃ₗ[B] B ⊗[T] (T ⊗[E] KaehlerDifferential K E) :=
    (TensorProduct.AlgebraTensorModule.cancelBaseChange E T B B (KaehlerDifferential K E)).symm
  let e2 : B ⊗[T] (T ⊗[E] KaehlerDifferential K E) ≃ₗ[B] B ⊗[T] KaehlerDifferential K T :=
    TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl B B)
      (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K E T)
  have h : KaehlerDifferential.coefficientMap K (A := B)
      (IsScalarTower.toAlgHom K E T) (fun p => IsScalarTower.algebraMap_apply E T B p) =
      (e1.trans e2).toLinearMap := by
    apply KaehlerDifferential.coefficient_hom_ext K E B
    intro p
    have h1 := KaehlerDifferential.coefficientMap_tmul_D K (A := B)
      (IsScalarTower.toAlgHom K E T) (fun p => IsScalarTower.algebraMap_apply E T B p) (1 : B) p
    simpa [e1, e2] using h1
  rw [h]
  exact (e1.trans e2).bijective

end Etale

section EtaleBaseChange

variable (K S D B : Type u) [CommRing K] [CommRing S] [CommRing D] [CommRing B]
  [Algebra S D] [Algebra D B] [Algebra S B] [IsScalarTower S D B]
  [Algebra K S] [Algebra K D] [Algebra K B]
  [IsScalarTower K S D] [IsScalarTower K S B] [IsScalarTower K D B]

/-- The cotangent functor inverts formally étale maps. -/
private theorem isIso_cotFun_map {B : CommAlgCat.{u} K} {P Q : Over B} (f : P ⟶ Q)
    (hf : f.left.hom.toRingHom.FormallyEtale) : IsIso ((cotFun K B).map f) := by
  let a3 : Algebra P.left Q.left := f.left.hom.toRingHom.toAlgebra
  have : IsScalarTower K P.left Q.left := IsScalarTower.of_algHom f.left.hom
  let a4 : Algebra Q.left B := Q.hom.hom.toRingHom.toAlgebra
  let a5 : Algebra P.left B := P.hom.hom.toRingHom.toAlgebra
  have : IsScalarTower P.left Q.left B := IsScalarTower.of_algebraMap_eq
    (fun x => CommAlgCat.cotangent_augmentation_compat K B f x)
  have : IsScalarTower K P.left B := IsScalarTower.of_algHom P.hom.hom
  have : IsScalarTower K Q.left B := IsScalarTower.of_algHom Q.hom.hom
  have : Algebra.FormallyEtale P.left Q.left := hf
  rw [ConcreteCategory.isIso_iff_bijective]
  exact coefficientMap_bijective K P.left Q.left B

/-- If `D` is formally étale over `S`, then `D ⊗[S] E` is formally étale over `E`. -/
private theorem includeRight_formallyEtale [Algebra.FormallyEtale S D] (E : Type u) [CommRing E]
    [Algebra S E] :
    (Algebra.TensorProduct.includeRight : E →ₐ[S] D ⊗[S] E).toRingHom.FormallyEtale := by
  let a3 : Algebra E (D ⊗[S] E) :=
    (Algebra.TensorProduct.includeRight : E →ₐ[S] D ⊗[S] E).toRingHom.toAlgebra
  change Algebra.FormallyEtale E (D ⊗[S] E)
  let e : E ⊗[S] D ≃ₐ[E] D ⊗[S] E :=
    { Algebra.TensorProduct.comm S E D with
      commutes' := fun x => by
        change Algebra.TensorProduct.comm S E D (x ⊗ₜ[S] (1 : D)) = (1 : D) ⊗ₜ[S] x
        simp }
  exact Algebra.FormallyEtale.of_equiv e

/-- The cotangent functor inverts the map from an algebra to its base change along a formally étale
map. -/
private theorem isIso_cotFun_baseUnit [Algebra.FormallyEtale S D] (E : Over (CommAlgCat.of S B)) :
    IsIso ((cotFun K (CommAlgCat.of K B)).map ((baseUnit S D B K).app E)) :=
  isIso_cotFun_map K _ (includeRight_formallyEtale S D E.left)

end EtaleBaseChange

end FormallyEtaleMaps

/-! ### Localizations as augmented algebras -/

section AugmentedLocalizations

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology Simplicial
open CategoryTheory.SimplicialObject
open scoped TensorProduct

universe v₁ v₂ v₃ u₁ u₂ u₃ u

section GoodIso

variable {C : Type u₁} [Category.{v₁} C] {T : Type u₂} [Category.{v₂} T]
  {A : Type u₃} [Category.{v₃} A] [Abelian A]
  {F : T ⥤ C} {U : C ⥤ T} (adj : F ⊣ U)

/-- Being covered is invariant under isomorphisms. -/
private theorem Covered.of_iso {Z : C ⥤ A} {S S' : C} (e : S ≅ S') (h : Covered adj Z S) :
    Covered adj Z S' := by
  intro n
  have h1 := h n
  have h2 := (counitApp adj (syzygyIter adj Z n)).naturality e.hom
  have h3 : Epi ((U ⋙ F ⋙ syzygyIter adj Z n).map e.hom ≫
      (counitApp adj (syzygyIter adj Z n)).app S') := by
    rw [h2]
    exact epi_comp _ _
  exact @epi_of_epi _ _ _ _ _ ((U ⋙ F ⋙ syzygyIter adj Z n).map e.hom)
    ((counitApp adj (syzygyIter adj Z n)).app S') h3

end GoodIso

section Initial

variable (D B : Type u) [CommRing D] [CommRing B] [Algebra D B]

/-- The algebra `D` itself, as a `D`-algebra over `B`. -/
private def initObj : Over (CommAlgCat.of D B) :=
  Over.mk (Y := CommAlgCat.of D D) (CommAlgCat.ofHom (Algebra.ofId D B))

/-- The unique map from `D` to a `D`-algebra over `B`. -/
private def initMap (E : Over (CommAlgCat.of D B)) : initObj D B ⟶ E :=
  Over.homMk (CommAlgCat.ofHom (Algebra.ofId D E.left)) (by
    apply CommAlgCat.hom_ext
    exact Subsingleton.elim (α := D →ₐ[D] B) _ _)

private theorem initMap_unique {E : Over (CommAlgCat.of D B)} (f g : initObj D B ⟶ E) : f = g := by
  ext1
  apply CommAlgCat.hom_ext
  exact Subsingleton.elim (α := D →ₐ[D] E.left) _ _

/-- The unique map from the constant augmented simplicial algebra `D`. -/
private def initAug (X : SimplicialObject.Augmented (Over (CommAlgCat.of D B))) :
    (SimplicialObject.Augmented.const).obj (initObj D B) ⟶ X where
  left :=
    { app := fun n => initMap D B (X.left.obj n)
      naturality := fun _ _ _ => initMap_unique D B _ _ }
  right := initMap D B X.right
  w := by
    ext1 n
    exact initMap_unique D B _ _

private theorem covered_initObj {A : Type u₂} [Category.{v₂} A] [Abelian A]
    (Z : Over (CommAlgCat.of D B) ⥤ A) : Covered (polyAdj D (CommAlgCat.of D B)) Z (initObj D B) :=
  covered_polynomial D _ Z _ PEmpty.{u + 1} (MvPolynomial.isEmptyAlgEquiv D PEmpty)

end Initial

section Transfer

variable (K S B : Type u) [CommRing K] [CommRing S] [CommRing B]
  [Algebra K S] [Algebra S B] [Algebra K B] [IsScalarTower K S B]

/-- Set-level contractibility does not depend on the base ring. -/
private theorem SetContractible.restrict {X : SimplicialObject.Augmented (Over (CommAlgCat.of S B))}
    (h : SetContractible S (CommAlgCat.of S B) X) :
    SetContractible K (CommAlgCat.of K B)
      (((SimplicialObject.Augmented.whiskering _ _).obj (restrictBase K S B)).obj X) := by
  obtain ⟨ed⟩ := h
  exact ⟨ed.ofIso (Comma.isoMk (Iso.refl _) (Iso.refl _) (by
    ext n
    rfl))⟩

end Transfer

section Localized

variable (K S D B : Type u) [CommRing K] [CommRing S] [CommRing D] [CommRing B]
  [Algebra S D] [Algebra D B] [Algebra S B] [IsScalarTower S D B]
  [Algebra K S] [Algebra K D] [Algebra K B]
  [IsScalarTower K S D] [IsScalarTower K S B] [IsScalarTower K D B]

/-- The bar resolution of `D` by polynomial `S`-algebras over `B`. -/
private def barResolution : SimplicialObject.Augmented (Over (CommAlgCat.of S B)) :=
  (polyAdj S (CommAlgCat.of S B)).freeBarAugmented ((restrictBase S D B).obj (initObj D B))

private theorem barResolution_setContractible :
    SetContractible S (CommAlgCat.of S B) (barResolution S D B) :=
  ⟨(polyAdj S (CommAlgCat.of S B)).freeBarExtra _⟩

/-- The terms of the bar resolution are polynomial `S`-algebras. -/
private theorem barResolution_polynomial (n : SimplexCategoryᵒᵖ) :
    ∃ σ : Type u, Nonempty (MvPolynomial σ S ≃ₐ[S] ((barResolution S D B).left.obj n).left) := by
  obtain ⟨n⟩ := n
  induction n using SimplexCategory.rec with
  | _ n => exact ⟨_, ⟨AlgEquiv.refl⟩⟩

/-- The base change of a polynomial algebra is covered for every functor. -/
private theorem covered_extendBase_polynomial {A : Type u₂} [Category.{v₂} A] [Abelian A]
    (Z : Over (CommAlgCat.of D B) ⥤ A) (E : Over (CommAlgCat.of S B)) (σ : Type u)
    (e : MvPolynomial σ S ≃ₐ[S] E.left) :
    Covered (polyAdj D (CommAlgCat.of D B)) Z ((extendBase S D B).obj E) :=
  covered_polynomial D _ Z _ σ
    ((MvPolynomial.algebraTensorAlgEquiv S D).symm.trans
      (Algebra.TensorProduct.congr AlgEquiv.refl e))

/-- Let `S` be a polynomial `K`-algebra and let `D` be a flat and formally étale `S`-algebra over
`B` such that `D → D ⊗[S] D` is an isomorphism. If all `K`-modules are projective, then `D` is
covered for the cotangent functor over `K`. -/
private theorem covered_localized (hK : ∀ M : ModuleCat.{u} K, Projective M)
    [Algebra.FormallyEtale S D] [Module.Flat S D]
    (hepi : IsIso (initMap D B ((extendBase S D B).obj ((restrictBase S D B).obj (initObj D B)))))
    (σ : Type u) (e : MvPolynomial σ K ≃ₐ[K] S) :
    Covered (polyAdj K (CommAlgCat.of K B)) (cotFun K (CommAlgCat.of K B))
      ((restrictBase K S B).obj ((restrictBase S D B).obj (initObj D B))) := by
  let R := barResolution S D B
  have hR := barResolution_setContractible S D B
  let X := ((SimplicialObject.Augmented.whiskering _ _).obj (restrictBase K S B)).obj R
  let WD := ((SimplicialObject.Augmented.whiskering _ _).obj (extendBase S D B)).obj R
  have hW : SetContractible K (CommAlgCat.of K B) (((SimplicialObject.Augmented.whiskering _ _).obj
      (extendBase S D B ⋙ restrictBase K D B)).obj R) :=
    hR.baseChange K S D B hK
  have hWD : SetContractible D (CommAlgCat.of D B) WD := by
    obtain ⟨ed⟩ := hW
    exact ⟨ed.ofIso (Comma.isoMk (Iso.refl _) (Iso.refl _) (by
      ext n
      rfl))⟩
  let Z : Over (CommAlgCat.of D B) ⥤ ModuleCat.{u} B := restrictBase K D B ⋙
      cotFun K (CommAlgCat.of K B)
  have hiso : IsIso (initAug D B WD).right := hepi
  have Q1 : QuasiIso ((alternatingFaceMapComplex (ModuleCat.{u} B)).map
      (Functor.whiskerRight (initAug D B WD).left Z)) := by
    refine quasiIso_of_covered (polyAdj D (CommAlgCat.of D B)) Z (initAug D B WD)
      ⟨(SimplicialObject.Augmented.ExtraDegeneracy.const _).map _⟩ hWD
      (fun n => covered_initObj D B Z) (fun n => ?_)
    obtain ⟨τ, ⟨e'⟩⟩ := barResolution_polynomial S D B n
    exact covered_extendBase_polynomial S D B Z _ τ e'
  have Q2 : QuasiIso ((alternatingFaceMapComplex (ModuleCat.{u} B)).map
      (Functor.whiskerRight WD.hom Z)) := by
    have hc : (initAug D B WD).left ≫ WD.hom =
        (SimplicialObject.const _).map (initMap D B WD.right) := by
      ext1 n
      exact initMap_unique D B _ _
    have hq : QuasiIso ((alternatingFaceMapComplex (ModuleCat.{u} B)).map
        (Functor.whiskerRight (initAug D B WD).left Z) ≫
        (alternatingFaceMapComplex (ModuleCat.{u} B)).map (Functor.whiskerRight WD.hom Z)) := by
      rw [← Functor.map_comp, ← Functor.whiskerRight_comp, hc]
      have hi : IsIso (initMap D B WD.right) := hepi
      have hi2 : IsIso ((SimplicialObject.const (Over (CommAlgCat.of D B))).map
        (initMap D B WD.right)) := inferInstance
      have hi3 : IsIso (Functor.whiskerRight ((SimplicialObject.const
        (Over (CommAlgCat.of D B))).map (initMap D B WD.right)) Z) := inferInstance
      have hi4 : IsIso ((alternatingFaceMapComplex (ModuleCat.{u} B)).map
        (Functor.whiskerRight ((SimplicialObject.const
          (Over (CommAlgCat.of D B))).map (initMap D B WD.right)) Z)) :=
        @Functor.map_isIso _ _ _ _ _ _ (alternatingFaceMapComplex (ModuleCat.{u} B)) _ hi3
      exact @quasiIso_of_isIso _ _ _ _ _ _ _ _ hi4 _ _
    exact quasiIso_of_comp_left ((alternatingFaceMapComplex (ModuleCat.{u} B)).map
        (Functor.whiskerRight (initAug D B WD).left Z))
      ((alternatingFaceMapComplex (ModuleCat.{u} B)).map (Functor.whiskerRight WD.hom Z))
  have Q3 : QuasiIso ((alternatingFaceMapComplex (ModuleCat.{u} B)).map
      (Functor.whiskerRight X.hom (cotFun K (CommAlgCat.of K B)))) := by
    let L := cotFun K (CommAlgCat.of K B)
    let a : X.left ⋙ L ⟶ WD.left ⋙ Z :=
      { app := fun n => L.map ((baseUnit S D B K).app (R.left.obj n))
        naturality := fun m n f => by
          change L.map ((restrictBase K S B).map (R.left.map f)) ≫ L.map _ =
            L.map _ ≫ L.map ((extendBase S D B ⋙ restrictBase K D B).map (R.left.map f))
          rw [← L.map_comp, ← L.map_comp, (baseUnit S D B K).naturality] }
    let b : (SimplicialObject.const (Over (CommAlgCat.of K B))).obj X.right ⋙ L ⟶
        (SimplicialObject.const (Over (CommAlgCat.of D B))).obj WD.right ⋙ Z :=
      { app := fun _ => L.map ((baseUnit S D B K).app R.right)
        naturality := fun m n f => by
          change L.map (𝟙 _) ≫ L.map _ = L.map _ ≫ Z.map (𝟙 _)
          rw [L.map_id, Z.map_id, Category.id_comp]
          exact (Category.comp_id _).symm }
    have ha : IsIso a := by
      have : ∀ n, IsIso (a.app n) := fun n => isIso_cotFun_baseUnit K S D B (R.left.obj n)
      exact NatIso.isIso_of_isIso_app _
    have hb : IsIso b := by
      have : ∀ n, IsIso (b.app n) := fun n => isIso_cotFun_baseUnit K S D B R.right
      exact NatIso.isIso_of_isIso_app _
    have hxy : Functor.whiskerRight X.hom L ≫ b = a ≫ Functor.whiskerRight WD.hom Z := by
      ext1 n
      change L.map ((restrictBase K S B).map (R.hom.app n) ≫ 𝟙 _) ≫ L.map _ =
        L.map _ ≫ L.map ((restrictBase K D B).map ((extendBase S D B).map (R.hom.app n) ≫ 𝟙 _))
      rw [Category.comp_id, Category.comp_id, ← L.map_comp, ← L.map_comp]
      exact congrArg L.map ((baseUnit S D B K).naturality (R.hom.app n))
    have h1 : QuasiIso ((alternatingFaceMapComplex (ModuleCat.{u} B)).map
        (Functor.whiskerRight X.hom L) ≫ (alternatingFaceMapComplex (ModuleCat.{u} B)).map b) := by
      rw [← Functor.map_comp, hxy, Functor.map_comp]
      infer_instance
    exact quasiIso_of_comp_right _ ((alternatingFaceMapComplex (ModuleCat.{u} B)).map b)
  refine covered_of_resolution (polyAdj K (CommAlgCat.of K B)) (cotFun K (CommAlgCat.of K B)) X
    (hR.restrict K S B) (fun n => ?_) Q3
  obtain ⟨τ, ⟨e'⟩⟩ := barResolution_polynomial S D B n
  let E := (R.left.obj n).left
  let : Algebra K E := CommAlgCat.restrictedAlgebra (algebraMap K S) E
  have : IsScalarTower K S E := IsScalarTower.of_algebraMap_eq' rfl
  let e'' : MvPolynomial (τ ⊕ σ) K ≃ₐ[K] E :=
    ((MvPolynomial.sumAlgEquiv K τ σ).trans (MvPolynomial.mapAlgEquiv τ e)).trans
      (e'.restrictScalars K)
  exact covered_polynomial K _ _ _ (τ ⊕ σ) e''

end Localized

end AugmentedLocalizations

/-! ### Resolutions after a localization of the base -/

section LocalizedResolutions

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology Simplicial
open CategoryTheory.SimplicialObject
open scoped TensorProduct

universe u

section Away

/-- Being a localization depends only on the structure map. -/
private theorem isLocalization_congr {R A : Type u} [CommRing R] [CommRing A] (M : Submonoid R)
    (i₁ i₂ : Algebra R A) (h : @algebraMap R A _ _ i₁ = @algebraMap R A _ _ i₂)
    (H : @IsLocalization _ _ M A _ i₁) : @IsLocalization _ _ M A _ i₂ := by
  have : i₁ = i₂ := Algebra.algebra_ext _ _ (fun r => congrArg (fun f => f r) h)
  subst this
  exact H

variable (S D B : Type u) [CommRing S] [CommRing D] [CommRing B]
  [Algebra S D] [Algebra D B] [Algebra S B] [IsScalarTower S D B] (r : S)
  [IsLocalization.Away r D]

/-- A bijective map of algebras over `B` is an isomorphism. -/
private theorem isIso_of_bijective {K : Type u} [CommRing K] {B : CommAlgCat.{u} K} {P Q : Over B}
    (f : P ⟶ Q) (hf : Function.Bijective f.left.hom) : IsIso f := by
  have h1 : IsIso ((forget (CommAlgCat.{u} K)).map f.left) := by
    rw [isIso_iff_bijective]
    exact hf
  have h2 : IsIso f.left := isIso_of_reflects_iso f.left (forget (CommAlgCat.{u} K))
  have h3 : IsIso ((Over.forget B).map f) := h2
  exact isIso_of_reflects_iso f (Over.forget B)

include r in
/-- If `D` is the localization of `S` at an element, then `D → D ⊗[S] D` is an isomorphism. -/
private theorem isIso_initMap_of_away :
    IsIso (initMap D B ((extendBase S D B).obj ((restrictBase S D B).obj (initObj D B)))) := by
  apply isIso_of_bijective
  let A : CommAlgCat.{u} S := ((restrictBase S D B).obj (initObj D B)).left
  have hA : IsLocalization.Away r A :=
    isLocalization_congr (A := D) (Submonoid.powers r) inferInstance A.algebra (by
      ext x
      rfl) inferInstance
  have h1 : IsLocalization.Away (algebraMap S D r) (D ⊗[S] A) := inferInstance
  have hu : IsUnit (algebraMap S D r) := IsLocalization.Away.algebraMap_isUnit r
  exact (IsLocalization.atUnit D (D ⊗[S] A) (algebraMap S D r) hu).bijective

end Away

section LocalizedBaseChange

variable (K S D B : Type u) [CommRing K] [CommRing S] [CommRing D] [CommRing B]
  [Algebra S D] [Algebra D B] [Algebra S B] [IsScalarTower S D B]
  [Algebra K S] [Algebra K D] [Algebra K B]
  [IsScalarTower K S D] [IsScalarTower K S B] [IsScalarTower K D B] (r : S)
  [IsLocalization.Away r D]

include r in
/-- If all `K`-modules are projective, the localization of a polynomial `K`-algebra at the image of
`r` is covered for the cotangent functor over `K`. -/
private theorem covered_extendBase (hK : ∀ M : ModuleCat.{u} K, Projective M)
    (E : Over (CommAlgCat.of S B)) (σ : Type u)
    (e : MvPolynomial σ K ≃ₐ[K] ((restrictBase K S B).obj E).left) :
    Covered (polyAdj K (CommAlgCat.of K B)) (cotFun K (CommAlgCat.of K B))
      ((extendBase S D B ⋙ restrictBase K D B).obj E) := by
  have hflat : Module.Flat S D := IsLocalization.flat D (Submonoid.powers r)
  have hetale : Algebra.FormallyEtale S D :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers r)
  let A : CommAlgCat.{u} K := ((restrictBase K S B).obj E).left
  let D' : CommAlgCat.{u} K := ((extendBase S D B ⋙ restrictBase K D B).obj E).left
  let f : A →ₐ[K] D' := ((baseUnit S D B K).app E).left.hom
  let i1 : Algebra A D' := f.toRingHom.toAlgebra
  have : IsScalarTower K A D' := IsScalarTower.of_algHom f
  let i2 : Algebra D' B :=
      ((extendBase S D B ⋙ restrictBase K D B).obj E).hom.hom.toRingHom.toAlgebra
  let i3 : Algebra A B := ((restrictBase K S B).obj E).hom.hom.toRingHom.toAlgebra
  have : IsScalarTower A D' B := IsScalarTower.of_algebraMap_eq
    (fun x => (extendBaseHom_one_tmul S D B E x).symm)
  have : IsScalarTower K A B := IsScalarTower.of_algHom ((restrictBase K S B).obj E).hom.hom
  have : IsScalarTower K D' B := IsScalarTower.of_algHom
    ((extendBase S D B ⋙ restrictBase K D B).obj E).hom.hom
  have he : Algebra.FormallyEtale A D' := includeRight_formallyEtale S D E.left
  let r' : A := algebraMap S E.left r
  have hloc : IsLocalization.Away r' D' := by
    let _ : Algebra E.left (D ⊗[S] E.left) := Algebra.TensorProduct.rightAlgebra
    have h : IsLocalization.Away (algebraMap S E.left r) (D ⊗[S] E.left) := inferInstance
    exact isLocalization_congr (R := E.left) (A := D ⊗[S] E.left) _ _ i1 rfl h
  have hfl : Module.Flat A D' := IsLocalization.flat D' (Submonoid.powers r')
  have hg := covered_localized K A D' B hK (isIso_initMap_of_away A D' B r') σ e
  let P := (restrictBase K A B).obj ((restrictBase A D' B).obj (initObj D' B))
  let ε : P.left ≃ₐ[K] D' :=
    { RingEquiv.refl D' with
      commutes' := fun x => (f.commutes x) }
  refine Covered.of_iso _ (Over.isoMk (CommAlgCat.isoMk ε) ?_) hg
  apply CommAlgCat.hom_ext
  ext x
  rfl

include r in
/-- Let `f` be a map of augmented simplicial `S`-algebras over `B` which are set-level contractible
and whose terms are polynomial `K`-algebras. Suppose that `D` is the localization of `S` at `r`,
that `f` becomes an isomorphism on the targets after base change to `D`, and that all `K`-modules
are projective. Then `f` induces a quasi-isomorphism on the cotangent modules with coefficients in
`B`. -/
private theorem quasiIso_cotFun_of_localized (hK : ∀ M : ModuleCat.{u} K, Projective M)
    {X Y : SimplicialObject.Augmented (Over (CommAlgCat.of S B))} (f : X ⟶ Y)
    (hf : IsIso ((extendBase S D B).map f.right))
    (hX : SetContractible S (CommAlgCat.of S B) X) (hY : SetContractible S (CommAlgCat.of S B) Y)
    (pX : ∀ n, ∃ σ : Type u, Nonempty (MvPolynomial σ K ≃ₐ[K]
      ((restrictBase K S B).obj (X.left.obj n)).left))
    (pY : ∀ n, ∃ σ : Type u, Nonempty (MvPolynomial σ K ≃ₐ[K]
      ((restrictBase K S B).obj (Y.left.obj n)).left)) :
    QuasiIso ((alternatingFaceMapComplex (ModuleCat.{u} B)).map
      (Functor.whiskerRight f.left (restrictBase K S B ⋙ cotFun K (CommAlgCat.of K B)))) := by
  have hflat : Module.Flat S D := IsLocalization.flat D (Submonoid.powers r)
  have hetale : Algebra.FormallyEtale S D :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers r)
  let L := cotFun K (CommAlgCat.of K B)
  let W := (SimplicialObject.Augmented.whiskering _ _).obj (extendBase S D B ⋙ restrictBase K D B)
  have hiso : IsIso (W.map f).right := by
    have := hf
    exact inferInstanceAs (IsIso ((restrictBase K D B).map ((extendBase S D B).map f.right)))
  have Q1 : QuasiIso ((alternatingFaceMapComplex (ModuleCat.{u} B)).map
      (Functor.whiskerRight (W.map f).left L)) := by
    refine quasiIso_of_covered (polyAdj K (CommAlgCat.of K B)) L (W.map f)
      (hX.baseChange K S D B hK) (hY.baseChange K S D B hK) (fun n => ?_) (fun n => ?_)
    · obtain ⟨σ, ⟨e⟩⟩ := pX n
      exact covered_extendBase K S D B r hK _ σ e
    · obtain ⟨σ, ⟨e⟩⟩ := pY n
      exact covered_extendBase K S D B r hK _ σ e
  let ηL : restrictBase K S B ⋙ L ⟶ (extendBase S D B ⋙ restrictBase K D B) ⋙ L :=
    Functor.whiskerRight (baseUnit S D B K) L
  have hη : ∀ E, IsIso (ηL.app E) := fun E => isIso_cotFun_baseUnit K S D B E
  have hη' : IsIso ηL := NatIso.isIso_of_isIso_app _
  let a := Functor.whiskerLeft X.left ηL
  let b := Functor.whiskerLeft Y.left ηL
  let c : X.left ⋙ ((extendBase S D B ⋙ restrictBase K D B) ⋙ L) ⟶
      Y.left ⋙ ((extendBase S D B ⋙ restrictBase K D B) ⋙ L) :=
    Functor.whiskerRight (W.map f).left L
  have hxy : Functor.whiskerRight f.left (restrictBase K S B ⋙ L) ≫ b = a ≫ c := by
    ext1 n
    exact ηL.naturality (f.left.app n)
  have h1 : QuasiIso ((alternatingFaceMapComplex (ModuleCat.{u} B)).map
      (Functor.whiskerRight f.left (restrictBase K S B ⋙ L)) ≫
        (alternatingFaceMapComplex (ModuleCat.{u} B)).map b) := by
    rw [← Functor.map_comp, hxy, Functor.map_comp]
    have hc : QuasiIso ((alternatingFaceMapComplex (ModuleCat.{u} B)).map c) := Q1
    infer_instance
  exact quasiIso_of_comp_right _ ((alternatingFaceMapComplex (ModuleCat.{u} B)).map b)

end LocalizedBaseChange

end LocalizedResolutions

/-! ### Simplicial algebras with a marked element -/

section MarkedElements

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology Simplicial
open CategoryTheory.SimplicialObject
open scoped TensorProduct Polynomial

universe u

section Adjoin

variable {K : Type u} [CommRing K]

/-- The image of an element of degree zero in degree `n`, under the unique operator `[n] → [0]`. -/
private def degenerate (V : SimplicialObject (CommAlgCat.{u} K)) (t : V _⦋0⦌)
    (n : SimplexCategoryᵒᵖ) : V.obj n :=
  V.map (SimplexCategory.isTerminalZero.from n.unop).op t

private theorem map_degenerate (V : SimplicialObject (CommAlgCat.{u} K)) (t : V _⦋0⦌)
    {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n) : V.map f (degenerate V t m) = degenerate V t n := by
  have h : (SimplexCategory.isTerminalZero.from m.unop).op ≫ f =
      (SimplexCategory.isTerminalZero.from n.unop).op := by
    apply Quiver.Hom.unop_inj
    exact SimplexCategory.isTerminalZero.hom_ext _ _
  change (V.map _ ≫ V.map f) t = _
  rw [← V.map_comp, h]
  rfl

private theorem app_degenerate {V : SimplicialObject (CommAlgCat.{u} K)} {M : CommAlgCat.{u} K}
    (ε : V ⟶ (SimplicialObject.const _).obj M) (t : V _⦋0⦌) (n : SimplexCategoryᵒᵖ) :
    ε.app n (degenerate V t n) = ε.app (op ⦋0⦌) t := by
  have h := ConcreteCategory.congr_hom
    (ε.naturality (SimplexCategory.isTerminalZero.from n.unop).op) t
  exact h

private theorem map_app_degenerate {V V' : SimplicialObject (CommAlgCat.{u} K)} (φ : V ⟶ V')
    (t : V _⦋0⦌) (n : SimplexCategoryᵒᵖ) :
    φ.app n (degenerate V t n) = degenerate V' (φ.app (op ⦋0⦌) t) n :=
  (ConcreteCategory.congr_hom
    (φ.naturality (SimplexCategory.isTerminalZero.from n.unop).op) t)

/-- A `K`-algebra with a chosen element, as an algebra over `K[X]`. -/
private def pointedAlg (A : CommAlgCat.{u} K) (t : A) : CommAlgCat.{u} K[X] :=
  let : Algebra K[X] A := (Polynomial.aeval (R := K) t).toRingHom.toAlgebra
  CommAlgCat.of K[X] A

/-- A map of algebras which preserves the chosen elements, as a map over `K[X]`. -/
private def pointedMap {A A' : CommAlgCat.{u} K} {t : A} {t' : A'} (f : A ⟶ A') (h : f.hom t = t') :
    pointedAlg A t ⟶ pointedAlg A' t' where
  hom' :=
    { f.hom.toRingHom with
      commutes' := fun p => by
        subst h
        exact (Polynomial.aeval_algHom_apply f.hom t p).symm }

variable {B : Type u} [CommRing B] [Algebra K B] [Algebra K[X] B] [IsScalarTower K K[X] B]

/-- A map to `B` which sends the chosen element to the image of `X`, as a map over `K[X]`. -/
private def pointedHom {A : CommAlgCat.{u} K} {t : A} (f : A ⟶ CommAlgCat.of K B)
    (h : f.hom t = algebraMap K[X] B Polynomial.X) : pointedAlg A t ⟶ CommAlgCat.of K[X] B where
  hom' :=
    { f.hom.toRingHom with
      commutes' := fun p => by
        change f.hom (Polynomial.aeval t p) = algebraMap K[X] B p
        rw [← Polynomial.aeval_algHom_apply, h]
        exact (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom K K[X] B) Polynomial.X p).trans
          (congrArg _ (Polynomial.aeval_X_left_apply p)) }

end Adjoin

section AugmentedAlgebras

variable {K : Type u} [CommRing K] {B : Type u} [CommRing B] [Algebra K B]
  {V : SimplicialObject (CommAlgCat.{u} K)} {M : CommAlgCat.{u} K}

/-- An augmented simplicial algebra whose target maps to `B`, as an object over `B`. -/
private def augOver (ε : V ⟶ (SimplicialObject.const _).obj M) (m : M ⟶ CommAlgCat.of K B) :
    SimplicialObject.Augmented (Over (CommAlgCat.of K B)) where
  left :=
    { obj := fun n => Over.mk (ε.app n ≫ m)
      map := fun {i j} f => Over.homMk (V.map f) (by
        change V.map f ≫ ε.app j ≫ m = ε.app i ≫ m
        rw [← Category.assoc, ε.naturality]
        rfl)
      map_id := fun n => by ext1; exact V.map_id n
      map_comp := fun f g => by ext1; exact V.map_comp f g }
  right := Over.mk m
  hom :=
    { app := fun n => Over.homMk (ε.app n)
      naturality := fun i j f => by ext1; exact ε.naturality f }

/-- If all `K`-modules are projective, an augmented simplicial algebra whose augmentation is a
quasi-isomorphism of modules is set-level contractible. -/
private theorem augOver_setContractible (hK : ∀ N : ModuleCat.{u} K, Projective N)
    (ε : V ⟶ (SimplicialObject.const _).obj M) (m : M ⟶ CommAlgCat.of K B)
    (h : QuasiIso ((alternatingFaceMapComplex (ModuleCat.{u} K)).map
      (Functor.whiskerRight ε (algToMod K)))) :
    SetContractible K (CommAlgCat.of K B) (augOver ε m) := by
  apply SetContractible.of_acyc hK
  let N := (algToMod K).obj M
  -- the constant object is acyclic
  let Y : SimplicialObject.Augmented (ModuleCat.{u} K) :=
    ((SimplicialObject.Augmented.whiskering _ _).obj (algToMod K)).obj
      ((SimplicialObject.Augmented.const).obj M)
  have hY : QuasiIso (AlternatingFaceMapComplex.ε.app Y) :=
    ((SimplicialObject.Augmented.ExtraDegeneracy.const M).map
        (algToMod K)).homotopyEquiv.quasiIso_hom
  let X : SimplicialObject.Augmented (ModuleCat.{u} K) :=
    ((SimplicialObject.Augmented.whiskering _ _).obj (underlying K (CommAlgCat.of K B))).obj
        (augOver ε m)
  let f : X ⟶ Y :=
    { left := Functor.whiskerRight ε (algToMod K)
      right := 𝟙 _
      w := by
        ext n x
        rfl }
  have hn := AlternatingFaceMapComplex.ε.naturality f
  have h1 : QuasiIso ((alternatingFaceMapComplex (ModuleCat.{u} K)).map f.left ≫
      AlternatingFaceMapComplex.ε.app Y) := by
    have : QuasiIso ((alternatingFaceMapComplex (ModuleCat.{u} K)).map f.left) := h
    infer_instance
  have h2 : QuasiIso (AlternatingFaceMapComplex.ε.app X ≫
      (ChainComplex.single₀ (ModuleCat.{u} K)).map f.right) := hn ▸ h1
  have h3 : IsIso f.right := inferInstanceAs (IsIso (𝟙 _))
  exact quasiIso_of_comp_right (AlternatingFaceMapComplex.ε.app X)
    ((ChainComplex.single₀ (ModuleCat.{u} K)).map f.right)

variable [Algebra K[X] B] [IsScalarTower K K[X] B]

/-- The object `augOver ε m` over `K[X]`, where `X` acts by the degeneracies of an element `t` of
degree zero. -/
private def augPointed (ε : V ⟶ (SimplicialObject.const _).obj M) (m : M ⟶ CommAlgCat.of K B)
    (t : V _⦋0⦌) (ht : (ε.app (op ⦋0⦌) ≫ m).hom t = algebraMap K[X] B Polynomial.X) :
    SimplicialObject.Augmented (Over (CommAlgCat.of K[X] B)) where
  left :=
    { obj := fun n => Over.mk (pointedHom (t := degenerate V t n) (ε.app n ≫ m)
        ((congrArg m.hom (app_degenerate ε t n)).trans ht))
      map := fun {i j} f => Over.homMk (pointedMap (V.map f) (map_degenerate V t f)) (by
        apply CommAlgCat.hom_ext
        ext x
        exact congrArg m.hom (ConcreteCategory.congr_hom (ε.naturality f) x))
      map_id := fun n => by
        ext1
        apply CommAlgCat.hom_ext
        ext x
        exact ConcreteCategory.congr_hom (V.map_id n) x
      map_comp := fun f g => by
        ext1
        apply CommAlgCat.hom_ext
        ext x
        exact ConcreteCategory.congr_hom (V.map_comp f g) x }
  right := Over.mk (pointedHom (t := (ε.app (op ⦋0⦌)).hom t) m ht)
  hom :=
    { app := fun n => Over.homMk (pointedMap (ε.app n) (app_degenerate ε t n))
      naturality := fun i j f => by
        ext1
        apply CommAlgCat.hom_ext
        ext x
        exact ConcreteCategory.congr_hom (ε.naturality f) x }

/-- Set-level contractibility over `K` gives set-level contractibility over `K[X]`. -/
private theorem augPointed_setContractible (ε : V ⟶ (SimplicialObject.const _).obj M)
    (m : M ⟶ CommAlgCat.of K B)
    (t : V _⦋0⦌) (ht : (ε.app (op ⦋0⦌) ≫ m).hom t = algebraMap K[X] B Polynomial.X)
    (h : SetContractible K (CommAlgCat.of K B) (augOver ε m)) :
    SetContractible K[X] (CommAlgCat.of K[X] B) (augPointed ε m t ht) := by
  obtain ⟨ed⟩ := h
  exact ⟨ed.ofIso (Comma.isoMk (Iso.refl _) (Iso.refl _) (by
    ext n
    rfl))⟩

/-- An algebra with a chosen element is recovered by restricting the base from `K[X]` to `K`. -/
private def pointedAlgEquiv (A : CommAlgCat.{u} K) (t : A) :
    A ≃ₐ[K] (CommAlgCat.restrictScalars (algebraMap K K[X])).obj (pointedAlg A t) :=
  { RingEquiv.refl A with
    commutes' := fun r => (Polynomial.aeval_C t r).symm }

/-- The simplicial algebra of `augOver ε m` is recovered from `augPointed ε m t` by restricting the
base from `K[X]` to `K`. -/
private def augPointedIso (ε : V ⟶ (SimplicialObject.const _).obj M) (m : M ⟶ CommAlgCat.of K B)
    (t : V _⦋0⦌) (ht : (ε.app (op ⦋0⦌) ≫ m).hom t = algebraMap K[X] B Polynomial.X) :
    (augOver ε m).left ≅ (augPointed ε m t ht).left ⋙ restrictBase K K[X] B :=
  NatIso.ofComponents (fun n =>
      Over.isoMk (CommAlgCat.isoMk (pointedAlgEquiv (V.obj n) (degenerate V t n)))
    (by
      apply CommAlgCat.hom_ext
      ext x
      rfl)) (by
    intro i j f
    ext1
    apply CommAlgCat.hom_ext
    ext x
    rfl)

variable {V' : SimplicialObject (CommAlgCat.{u} K)} {M' : CommAlgCat.{u} K}

omit [Algebra K[X] B] [IsScalarTower K K[X] B] in
/-- The map of augmented simplicial algebras over `B` given by compatible maps of the simplicial
algebras and of the targets. -/
private def augOverMap {ε : V ⟶ (SimplicialObject.const _).obj M} {m : M ⟶ CommAlgCat.of K B}
    {ε' : V' ⟶ (SimplicialObject.const _).obj M'} {m' : M' ⟶ CommAlgCat.of K B}
    (φ : V ⟶ V') (μ : M ⟶ M') (h1 : φ ≫ ε' = ε ≫ (SimplicialObject.const _).map μ)
    (h2 : μ ≫ m' = m) : augOver ε m ⟶ augOver ε' m' where
  left :=
    { app := fun n => Over.homMk (φ.app n) (by
        have := congrArg (fun k => k.app n) h1
        change φ.app n ≫ ε'.app n ≫ m' = ε.app n ≫ m
        rw [← h2, ← Category.assoc, ← Category.assoc]
        exact congrArg (fun k => k ≫ m') this)
      naturality := fun i j f => by ext1; exact φ.naturality f }
  right := Over.homMk μ h2
  w := by
    ext1 n
    ext1
    exact congrArg (fun k => k.app n) h1

/-- The map `augOverMap` over `K[X]`, for an element `t` and its image. -/
private def augPointedMap {ε : V ⟶ (SimplicialObject.const _).obj M} {m : M ⟶ CommAlgCat.of K B}
    {ε' : V' ⟶ (SimplicialObject.const _).obj M'} {m' : M' ⟶ CommAlgCat.of K B}
    (φ : V ⟶ V') (μ : M ⟶ M') (h1 : φ ≫ ε' = ε ≫ (SimplicialObject.const _).map μ)
    (h2 : μ ≫ m' = m) (t : V _⦋0⦌)
    (ht : (ε.app (op ⦋0⦌) ≫ m).hom t = algebraMap K[X] B Polynomial.X)
    (ht' : (ε'.app (op ⦋0⦌) ≫ m').hom (φ.app (op ⦋0⦌) t) = algebraMap K[X] B Polynomial.X) :
    augPointed ε m t ht ⟶ augPointed ε' m' (φ.app (op ⦋0⦌) t) ht' where
  left :=
    { app := fun n => Over.homMk (pointedMap (φ.app n) (map_app_degenerate φ t n)) (by
        apply CommAlgCat.hom_ext
        ext x
        let y : V.obj n := x
        have h3 : ε'.app n (φ.app n y) = μ (ε.app n y) :=
          ConcreteCategory.congr_hom (congrArg (fun k => k.app n) h1) y
        have h4 : m' (μ (ε.app n y)) = m (ε.app n y) := ConcreteCategory.congr_hom h2 (ε.app n y)
        exact (congrArg m'.hom h3).trans h4)
      naturality := fun i j f => by
        ext1
        apply CommAlgCat.hom_ext
        ext x
        exact ConcreteCategory.congr_hom (φ.naturality f) x }
  right := Over.homMk (pointedMap μ
      (ConcreteCategory.congr_hom (congrArg (fun k => k.app (op ⦋0⦌)) h1) t).symm) (by
    apply CommAlgCat.hom_ext
    ext x
    exact ConcreteCategory.congr_hom h2 x)
  w := by
    ext1 n
    ext1
    apply CommAlgCat.hom_ext
    ext x
    let y : V.obj n := x
    exact ConcreteCategory.congr_hom (congrArg (fun k => k.app n) h1) y

end AugmentedAlgebras

section BaseChangeIso

variable (S D B : Type u) [CommRing S] [CommRing D] [CommRing B]
  [Algebra S D] [Algebra D B] [Algebra S B] [IsScalarTower S D B] (r : S)
  [IsLocalization.Away r D]

include r in
/-- A map of `S`-algebras over `B` which is a localization at the image of `r` becomes an
isomorphism after base change to the localization `D` of `S` at `r`. -/
private theorem isIso_extendBase_map {E E' : Over (CommAlgCat.of S B)} (h : E ⟶ E')
    (hloc : @IsLocalization.Away _ _ (algebraMap S E.left r) E'.left _
      h.left.hom.toRingHom.toAlgebra) : IsIso ((extendBase S D B).map h) := by
  apply isIso_of_bijective
  let A : Type u := E.left
  let A' : Type u := E'.left
  let i0 : Algebra A A' := h.left.hom.toRingHom.toAlgebra
  let rA : A := algebraMap S E.left r
  let rA' : A' := algebraMap S E'.left r
  have hr : algebraMap A A' rA = rA' := h.left.hom.commutes r
  let i1 : Algebra A (D ⊗[S] A) := Algebra.TensorProduct.rightAlgebra
  let i2 : Algebra A' (D ⊗[S] A') := Algebra.TensorProduct.rightAlgebra
  have h1 : IsLocalization.Away rA (D ⊗[S] A) := inferInstanceAs
    (IsLocalization.Away (algebraMap S E.left r) (D ⊗[S] E.left))
  have h2 : IsLocalization.Away rA' (D ⊗[S] A') := inferInstanceAs
    (IsLocalization.Away (algebraMap S E'.left r) (D ⊗[S] E'.left))
  have h0 : IsLocalization.Away rA A' := hloc
  have hu : IsUnit rA' := hr ▸ IsLocalization.Away.algebraMap_isUnit rA
  let e : A' ≃ₐ[A'] D ⊗[S] A' := IsLocalization.atUnit A' (D ⊗[S] A') rA' hu
  let i3 : Algebra A (D ⊗[S] A') := ((algebraMap A' (D ⊗[S] A')).comp (algebraMap A A')).toAlgebra
  have : IsScalarTower A A' (D ⊗[S] A') := IsScalarTower.of_algebraMap_eq' rfl
  have h3 : IsLocalization.Away rA (D ⊗[S] A') :=
    IsLocalization.isLocalization_of_algEquiv (Submonoid.powers rA) (e.restrictScalars A)
  let T : D ⊗[S] A →ₐ[A] D ⊗[S] A' :=
    { (Algebra.TensorProduct.map (AlgHom.id D D) h.left.hom).toRingHom with
      commutes' := fun x => by
        change (Algebra.TensorProduct.map (AlgHom.id D D) h.left.hom) ((1 : D) ⊗ₜ[S] x) =
          (1 : D) ⊗ₜ[S] (h.left.hom x)
        simp }
  have hsub : Subsingleton (D ⊗[S] A →ₐ[A] D ⊗[S] A') :=
    IsLocalization.algHom_subsingleton (Submonoid.powers rA)
  have hT : T = (IsLocalization.algEquiv (Submonoid.powers rA) (D ⊗[S] A) (D ⊗[S] A')).toAlgHom :=
    Subsingleton.elim _ _
  have hb : Function.Bijective T := by
    rw [hT]
    exact (IsLocalization.algEquiv (Submonoid.powers rA) (D ⊗[S] A) (D ⊗[S] A')).bijective
  exact hb

end BaseChangeIso

section Comparison

variable {K : Type u} [CommRing K] {B : Type u} [CommRing B] [Algebra K B]
  {V V' : SimplicialObject (CommAlgCat.{u} K)} {M M' : CommAlgCat.{u} K}

/-- Let `φ` be a map of simplicial resolutions by polynomial `K`-algebras which on the resolved
algebras is the localization at the image of an element `t` of degree zero. If all `K`-modules are
projective, then `φ` induces a quasi-isomorphism on the cotangent modules with coefficients in any
algebra `B` over the localized algebra. -/
private theorem quasiIso_cotFun_augOver (hK : ∀ N : ModuleCat.{u} K, Projective N)
    {ε : V ⟶ (SimplicialObject.const _).obj M} {m : M ⟶ CommAlgCat.of K B}
    {ε' : V' ⟶ (SimplicialObject.const _).obj M'} {m' : M' ⟶ CommAlgCat.of K B}
    (φ : V ⟶ V') (μ : M ⟶ M') (h1 : φ ≫ ε' = ε ≫ (SimplicialObject.const _).map μ)
    (h2 : μ ≫ m' = m) (t : V _⦋0⦌)
    (hq : QuasiIso ((alternatingFaceMapComplex (ModuleCat.{u} K)).map
      (Functor.whiskerRight ε (algToMod K))))
    (hq' : QuasiIso ((alternatingFaceMapComplex (ModuleCat.{u} K)).map
      (Functor.whiskerRight ε' (algToMod K))))
    (pV : ∀ n, ∃ σ : Type u, Nonempty (MvPolynomial σ K ≃ₐ[K] V.obj n))
    (pV' : ∀ n, ∃ σ : Type u, Nonempty (MvPolynomial σ K ≃ₐ[K] V'.obj n))
    (hloc : @IsLocalization.Away _ _ ((ε.app (op ⦋0⦌)).hom t : M) M' _
      μ.hom.toRingHom.toAlgebra) :
    QuasiIso ((alternatingFaceMapComplex (ModuleCat.{u} B)).map
      (Functor.whiskerRight (augOverMap φ μ h1 h2).left (cotFun K (CommAlgCat.of K B)))) := by
  let g₀ : M := (ε.app (op ⦋0⦌)).hom t
  let b : B := m.hom g₀
  have hb : IsUnit b := by
    have h3 : IsUnit (μ.hom g₀) := by
      let _ : Algebra M M' := μ.hom.toRingHom.toAlgebra
      have : IsLocalization.Away g₀ M' := hloc
      exact IsLocalization.Away.algebraMap_isUnit (S := M') g₀
    have h4 : m'.hom (μ.hom g₀) = b := ConcreteCategory.congr_hom h2 g₀
    rw [← h4]
    exact h3.map m'.hom
  let i1 : Algebra K[X] B := (Polynomial.aeval (R := K) b).toRingHom.toAlgebra
  have : IsScalarTower K K[X] B := IsScalarTower.of_algHom (Polynomial.aeval (R := K) b)
  have hX : algebraMap K[X] B Polynomial.X = b := Polynomial.aeval_X b
  let D : Type u := Localization.Away (Polynomial.X : K[X])
  let i2 : Algebra D B := (IsLocalization.Away.lift (S := D) (Polynomial.X : K[X])
    (g := algebraMap K[X] B) (hX ▸ hb)).toAlgebra
  have : IsScalarTower K[X] D B := IsScalarTower.of_algebraMap_eq (fun x =>
    (IsLocalization.Away.lift_eq (S := D) (Polynomial.X : K[X]) (hX ▸ hb) x).symm)
  have : IsScalarTower K D B := IsScalarTower.of_algebraMap_eq (fun x => by
    rw [IsScalarTower.algebraMap_apply K K[X] B, IsScalarTower.algebraMap_apply K[X] D B,
      ← IsScalarTower.algebraMap_apply K K[X] D])
  have ht : (ε.app (op ⦋0⦌) ≫ m).hom t = algebraMap K[X] B Polynomial.X := hX.symm
  have ht' : (ε'.app (op ⦋0⦌) ≫ m').hom (φ.app (op ⦋0⦌) t) = algebraMap K[X] B Polynomial.X := by
    rw [hX]
    have h3 : ε'.app (op ⦋0⦌) (φ.app (op ⦋0⦌) t) = μ (ε.app (op ⦋0⦌) t) :=
      ConcreteCategory.congr_hom (congrArg (fun k => k.app (op ⦋0⦌)) h1) t
    exact (congrArg m'.hom h3).trans (ConcreteCategory.congr_hom h2 (ε.app (op ⦋0⦌) t))
  let f := augPointedMap φ μ h1 h2 t ht ht'
  have hf : IsIso ((extendBase K[X] D B).map f.right) := by
    apply isIso_extendBase_map K[X] D B Polynomial.X
    have h3 : algebraMap K[X] (pointedAlg M g₀) Polynomial.X = g₀ := Polynomial.aeval_X g₀
    exact h3.symm ▸ hloc
  have key := quasiIso_cotFun_of_localized K K[X] D B Polynomial.X hK f hf
    (augPointed_setContractible ε m t ht (augOver_setContractible hK ε m hq))
    (augPointed_setContractible ε' m' _ ht' (augOver_setContractible hK ε' m' hq'))
    (fun n => by
      obtain ⟨σ, ⟨e⟩⟩ := pV n
      exact ⟨σ, ⟨e.trans (pointedAlgEquiv (V.obj n) (degenerate V t n))⟩⟩)
    (fun n => by
      obtain ⟨σ, ⟨e⟩⟩ := pV' n
      exact ⟨σ, ⟨e.trans (pointedAlgEquiv (V'.obj n) (degenerate V' _ n))⟩⟩)
  let L := cotFun K (CommAlgCat.of K B)
  let i := augPointedIso ε m t ht
  let i' := augPointedIso ε' m' _ ht'
  have hsq : Functor.whiskerRight (augOverMap φ μ h1 h2).left L ≫ Functor.whiskerRight i'.hom L =
      Functor.whiskerRight i.hom L ≫ Functor.whiskerRight f.left (restrictBase K K[X] B ⋙ L) := by
    ext1 n
    change L.map _ ≫ L.map _ = L.map _ ≫ L.map ((restrictBase K K[X] B).map _)
    rw [← L.map_comp, ← L.map_comp]
    congr 1
  have h5 : QuasiIso ((alternatingFaceMapComplex (ModuleCat.{u} B)).map
      (Functor.whiskerRight (augOverMap φ μ h1 h2).left L) ≫
        (alternatingFaceMapComplex (ModuleCat.{u} B)).map (Functor.whiskerRight i'.hom L)) := by
    rw [← Functor.map_comp, hsq, Functor.map_comp]
    infer_instance
  exact quasiIso_of_comp_right _
    ((alternatingFaceMapComplex (ModuleCat.{u} B)).map (Functor.whiskerRight i'.hom L))

end Comparison

end MarkedElements

/-! ### Elements of complexes of modules -/

section ComplexElements

open CategoryTheory CategoryTheory.Limits

universe u v

section Elements

variable {R : Type u} [Ring R] {ι : Type*} {c : ComplexShape ι}

/-- An element of a complex of modules which is killed by the differentials. -/
private def IsCocycle (P : HomologicalComplex (ModuleCat.{v} R) c) {i : ι} (x : P.X i) : Prop :=
  ∀ k, P.d i k x = 0

/-- An element of a complex of modules which is in the image of a differential. -/
private def IsBoundary (P : HomologicalComplex (ModuleCat.{v} R) c) {i : ι} (x : P.X i) : Prop :=
  ∃ l, ∃ z : P.X l, P.d l i z = x

private theorem isCocycle_iff (P : HomologicalComplex (ModuleCat.{v} R) c) {i : ι} (x : P.X i) :
    IsCocycle P x ↔ P.d i (c.next i) x = 0 := by
  refine ⟨fun h => h _, fun h k => ?_⟩
  by_cases hk : c.Rel i k
  · rw [← c.next_eq' hk]
    exact h
  · rw [P.shape i k hk]
    rfl

private theorem isBoundary_iff (P : HomologicalComplex (ModuleCat.{v} R) c) {i : ι} (x : P.X i) :
    IsBoundary P x ↔ ∃ z : P.X (c.prev i), P.d (c.prev i) i z = x := by
  constructor
  · rintro ⟨l, z, rfl⟩
    by_cases hk : c.Rel l i
    · obtain rfl := c.prev_eq' hk
      exact ⟨z, rfl⟩
    · refine ⟨0, ?_⟩
      rw [P.shape l i hk, map_zero]
      rfl
  · rintro ⟨z, hz⟩
    exact ⟨_, z, hz⟩

/-- A map of complexes of modules is a quasi-isomorphism in degree `i` if and only if a cocycle
whose image is a boundary is a boundary, and every cocycle of the target is the image of a cocycle
up to a boundary. -/
private theorem quasiIsoAt_iff_elements {P Q : HomologicalComplex (ModuleCat.{v} R) c} (f : P ⟶ Q)
    (i : ι) : QuasiIsoAt f i ↔
      (∀ x : P.X i, IsCocycle P x → IsBoundary Q (f.f i x) → IsBoundary P x) ∧
      (∀ y : Q.X i, IsCocycle Q y → ∃ x : P.X i, IsCocycle P x ∧ IsBoundary Q (f.f i x - y)) := by
  have hcyc : ∀ (K : HomologicalComplex (ModuleCat.{v} R) c) (z : K.cycles i),
      IsCocycle K (K.iCycles i z) := fun K z k => K.moduleCat_d_iCycles_apply i k z
  have hlift : ∀ (K : HomologicalComplex (ModuleCat.{v} R) c) (x : K.X i), IsCocycle K x →
      ∃ z : K.cycles i, K.iCycles i z = x := fun K x hx =>
    ⟨K.moduleCatCyclesMk x _ rfl (hx _), K.iCycles_moduleCatCyclesMk _ x _ rfl (hx _)⟩
  have hbdy : ∀ (K : HomologicalComplex (ModuleCat.{v} R) c) (z : K.cycles i),
      IsBoundary K (K.iCycles i z) ↔ K.homologyπ i z = 0 := fun K z => by
    rw [isBoundary_iff, K.moduleCat_homologyπ_eq_zero_iff rfl]
    refine exists_congr fun y => ?_
    rw [← (K.moduleCat_iCycles_injective i).eq_iff, K.moduleCat_iCycles_toCycles_apply]
  have hmap : ∀ z : P.cycles i, HomologicalComplex.homologyMap f i (P.homologyπ i z) =
      Q.homologyπ i (HomologicalComplex.cyclesMap f i z) := fun z =>
    ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality f i) z
  rw [quasiIsoAt_iff_isIso_homologyMap, ConcreteCategory.isIso_iff_bijective]
  constructor
  · rintro ⟨hi, hs⟩
    refine ⟨fun x hx hy => ?_, fun y hy => ?_⟩
    · obtain ⟨z, rfl⟩ := hlift P x hx
      rw [← P.moduleCat_iCycles_cyclesMap_apply, hbdy] at hy
      rw [hbdy]
      apply hi
      rw [hmap, hy, map_zero]
    · obtain ⟨z', rfl⟩ := hlift Q y hy
      obtain ⟨h, hh⟩ := hs (Q.homologyπ i z')
      obtain ⟨z, rfl⟩ := P.moduleCat_homologyπ_surjective i h
      refine ⟨P.iCycles i z, hcyc P z, ?_⟩
      rw [← P.moduleCat_iCycles_cyclesMap_apply, ← map_sub, hbdy, map_sub, ← hmap, hh, sub_self]
  · rintro ⟨h1, h2⟩
    constructor
    · rw [injective_iff_map_eq_zero]
      intro h hh
      obtain ⟨z, rfl⟩ := P.moduleCat_homologyπ_surjective i h
      rw [hmap, ← hbdy, P.moduleCat_iCycles_cyclesMap_apply] at hh
      exact (hbdy P z).1 (h1 _ (hcyc P z) hh)
    · intro h'
      obtain ⟨z', rfl⟩ := Q.moduleCat_homologyπ_surjective i h'
      obtain ⟨x, hx, hb⟩ := h2 _ (hcyc Q z')
      obtain ⟨z, rfl⟩ := hlift P x hx
      refine ⟨P.homologyπ i z, ?_⟩
      rw [← P.moduleCat_iCycles_cyclesMap_apply, ← map_sub, hbdy, map_sub, sub_eq_zero] at hb
      rw [hmap, hb]

private theorem IsBoundary.zero (P : HomologicalComplex (ModuleCat.{v} R) c) (i : ι) :
    IsBoundary P (0 : P.X i) :=
  ⟨i, 0, map_zero _⟩

private theorem IsBoundary.add {P : HomologicalComplex (ModuleCat.{v} R) c} {i : ι} {x y : P.X i}
    (hx : IsBoundary P x) (hy : IsBoundary P y) : IsBoundary P (x + y) := by
  obtain ⟨z, rfl⟩ := (isBoundary_iff P x).1 hx
  obtain ⟨w, rfl⟩ := (isBoundary_iff P y).1 hy
  exact ⟨_, z + w, map_add _ _ _⟩

private theorem IsBoundary.smul {P : HomologicalComplex (ModuleCat.{v} R) c} {i : ι} {x : P.X i}
    (r : R) (hx : IsBoundary P x) : IsBoundary P (r • x) := by
  obtain ⟨l, z, rfl⟩ := hx
  exact ⟨l, r • z, map_smul _ _ _⟩

private theorem IsBoundary.neg {P : HomologicalComplex (ModuleCat.{v} R) c} {i : ι} {x : P.X i}
    (hx : IsBoundary P x) : IsBoundary P (-x) := by
  obtain ⟨l, z, rfl⟩ := hx
  exact ⟨l, -z, map_neg _ _⟩

private theorem IsBoundary.sub {P : HomologicalComplex (ModuleCat.{v} R) c} {i : ι} {x y : P.X i}
    (hx : IsBoundary P x) (hy : IsBoundary P y) : IsBoundary P (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

private theorem IsCocycle.zero (P : HomologicalComplex (ModuleCat.{v} R) c) (i : ι) :
    IsCocycle P (0 : P.X i) :=
  fun _ => map_zero _

private theorem IsCocycle.add {P : HomologicalComplex (ModuleCat.{v} R) c} {i : ι} {x y : P.X i}
    (hx : IsCocycle P x) (hy : IsCocycle P y) : IsCocycle P (x + y) := fun k => by
  rw [map_add, hx k, hy k, add_zero]

private theorem IsCocycle.sub {P : HomologicalComplex (ModuleCat.{v} R) c} {i : ι} {x y : P.X i}
    (hx : IsCocycle P x) (hy : IsCocycle P y) : IsCocycle P (x - y) := fun k => by
  rw [map_sub, hx k, hy k, sub_zero]

private theorem IsCocycle.smul {P : HomologicalComplex (ModuleCat.{v} R) c} {i : ι} {x : P.X i}
    (r : R) (hx : IsCocycle P x) : IsCocycle P (r • x) := fun k => by
  rw [map_smul, hx k, smul_zero]

private theorem IsCocycle.map {P Q : HomologicalComplex (ModuleCat.{v} R) c} (f : P ⟶ Q) {i : ι}
    {x : P.X i} (hx : IsCocycle P x) : IsCocycle Q (f.f i x) := fun k => by
  have h : Q.d i k (f.f i x) = f.f k (P.d i k x) := ConcreteCategory.congr_hom (f.comm i k) x
  rw [h, hx k, map_zero]

private theorem IsBoundary.map {P Q : HomologicalComplex (ModuleCat.{v} R) c} (f : P ⟶ Q) {i : ι}
    {x : P.X i} (hx : IsBoundary P x) : IsBoundary Q (f.f i x) := by
  obtain ⟨l, z, rfl⟩ := hx
  exact ⟨l, f.f l z, ConcreteCategory.congr_hom (f.comm l i) z⟩

end Elements

section Semilinear

variable {R R' : Type u} [CommRing R] [CommRing R'] (j : R →+* R') {ι : Type*}
  {c : ComplexShape ι}

/-- A map of complexes of modules which is semilinear along a ring homomorphism `j`. -/
private structure SemiMap (P : HomologicalComplex (ModuleCat.{v} R) c)
    (P' : HomologicalComplex (ModuleCat.{v} R') c) where
  /-- The components of the map. -/
  f : ∀ i, P.X i →ₛₗ[j] P'.X i
  comm : ∀ i k (x : P.X i), P'.d i k (f i x) = f k (P.d i k x)

variable {j} {P Q : HomologicalComplex (ModuleCat.{v} R) c}
  {P' Q' : HomologicalComplex (ModuleCat.{v} R') c}

private theorem SemiMap.isCocycle (φ : SemiMap j P P') {i : ι} {x : P.X i} (hx : IsCocycle P x) :
    IsCocycle P' (φ.f i x) := fun k => by
  rw [φ.comm, hx k, map_zero]

private theorem SemiMap.isBoundary (φ : SemiMap j P P') {i : ι} {x : P.X i} (hx : IsBoundary P x) :
    IsBoundary P' (φ.f i x) := by
  obtain ⟨l, z, rfl⟩ := hx
  exact ⟨l, φ.f l z, φ.comm l i z⟩

/-- On homology in degree `i` the map is the localization at `g`: a cocycle whose image is a
boundary becomes a boundary after multiplication by a power of `g`, and every cocycle of the target
becomes the image of a cocycle, up to a boundary, after multiplication by a power of `g`. -/
private def SemiMap.LocalizesAt (φ : SemiMap j P P') (g : R) (i : ι) : Prop :=
  (∀ x : P.X i, IsCocycle P x → IsBoundary P' (φ.f i x) → ∃ N : ℕ, IsBoundary P (g ^ N • x)) ∧
  (∀ y : P'.X i, IsCocycle P' y → ∃ N : ℕ, ∃ x : P.X i, IsCocycle P x ∧
      IsBoundary P' (φ.f i x - (j g) ^ N • y))

/-- A semilinear map which is the localization at `g` in every degree is the localization at `g` on
homology. -/
private theorem SemiMap.localizesAt_of_termwise (φ : SemiMap j P P') (g : R)
    (h1 : ∀ i (x : P.X i), φ.f i x = 0 → ∃ N : ℕ, g ^ N • x = 0)
    (h2 : ∀ i (y : P'.X i), ∃ N : ℕ, ∃ x : P.X i, φ.f i x = (j g) ^ N • y) (i : ι) :
    φ.LocalizesAt g i := by
  constructor
  · intro x hx ⟨l, y, hy⟩
    obtain ⟨N, z, hz⟩ := h2 l y
    have h3 : φ.f i (g ^ N • x - P.d l i z) = 0 := by
      rw [map_sub, ← φ.comm, hz, LinearMap.map_smulₛₗ, map_smul, hy, map_pow, sub_self]
    obtain ⟨M, hM⟩ := h1 i _ h3
    refine ⟨M + N, l, g ^ M • z, ?_⟩
    rw [map_smul, pow_add, mul_smul]
    rw [smul_sub, sub_eq_zero] at hM
    exact hM.symm
  · intro y hy
    obtain ⟨N, x, hx⟩ := h2 i y
    have h3 : φ.f (c.next i) (P.d i (c.next i) x) = 0 := by
      rw [← φ.comm, hx, map_smul, hy, smul_zero]
    obtain ⟨M, hM⟩ := h1 _ _ h3
    refine ⟨M + N, g ^ M • x, ?_, ?_⟩
    · rw [isCocycle_iff, map_smul, hM]
    · have h4 : φ.f i (g ^ M • x) - (j g) ^ (M + N) • y = 0 := by
        rw [LinearMap.map_smulₛₗ, hx, pow_add, mul_smul, map_pow, sub_self]
      rw [h4]
      exact IsBoundary.zero _ _

/-- The composition of a semilinear map with a linear map of complexes. -/
private def SemiMap.postcomp (φ : SemiMap j P P') (θ : P' ⟶ Q') : SemiMap j P Q' where
  f i := (θ.f i).hom.comp (φ.f i)
  comm i k x := by
    have h : Q'.d i k (θ.f i (φ.f i x)) = θ.f k (P'.d i k (φ.f i x)) :=
      ConcreteCategory.congr_hom (θ.comm i k) (φ.f i x)
    exact h.trans (congrArg (θ.f k) (φ.comm i k x))

/-- The composition of a linear map of complexes with a semilinear map. -/
private def SemiMap.precomp (φ : SemiMap j P P') (α : Q ⟶ P) : SemiMap j Q P' where
  f i := (φ.f i).comp (α.f i).hom
  comm i k x := by
    have h : P.d i k (α.f i x) = α.f k (Q.d i k x) :=
      ConcreteCategory.congr_hom (α.comm i k) x
    exact (φ.comm i k (α.f i x)).trans (congrArg (φ.f k) h)

/-- Localization on homology is preserved by a quasi-isomorphism out of the target. -/
private theorem SemiMap.LocalizesAt.postcomp {φ : SemiMap j P P'} {g : R} {i : ι}
    (h : φ.LocalizesAt g i)
    (θ : P' ⟶ Q') [hθ : QuasiIsoAt θ i] : (φ.postcomp θ).LocalizesAt g i := by
  obtain ⟨a1, a2⟩ := (quasiIsoAt_iff_elements θ i).1 hθ
  constructor
  · intro x hx hy
    exact h.1 x hx (a1 _ (φ.isCocycle hx) hy)
  · intro y hy
    obtain ⟨x', hx', hb⟩ := a2 y hy
    obtain ⟨N, x, hx, hc⟩ := h.2 x' hx'
    refine ⟨N, x, hx, ?_⟩
    have h1 : (φ.postcomp θ).f i x - (j g) ^ N • y =
        θ.f i (φ.f i x - (j g) ^ N • x') + (j g) ^ N • (θ.f i x' - y) := by
      rw [map_sub, map_smul, smul_sub]
      change θ.f i (φ.f i x) - _ = _
      abel
    rw [h1]
    exact (hc.map θ).add (hb.smul _)

/-- Localization on homology can be checked after a quasi-isomorphism to the source. -/
private theorem SemiMap.LocalizesAt.of_precomp {φ : SemiMap j P P'} {g : R} {i : ι} (α : Q ⟶ P)
    [hα : QuasiIsoAt α i] (h : (φ.precomp α).LocalizesAt g i) : φ.LocalizesAt g i := by
  obtain ⟨a1, a2⟩ := (quasiIsoAt_iff_elements α i).1 hα
  constructor
  · intro x hx hy
    obtain ⟨x', hx', hb⟩ := a2 x hx
    have h1 : IsBoundary P' ((φ.precomp α).f i x') := by
      have h2 : (φ.precomp α).f i x' = φ.f i (α.f i x' - x) + φ.f i x := by
        rw [map_sub, sub_add_cancel]
        rfl
      rw [h2]
      exact (φ.isBoundary hb).add hy
    obtain ⟨N, hN⟩ := h.1 x' hx' h1
    refine ⟨N, ?_⟩
    have h3 : g ^ N • x = α.f i (g ^ N • x') - g ^ N • (α.f i x' - x) := by
      rw [map_smul, smul_sub]
      abel
    rw [h3]
    exact (hN.map α).sub (hb.smul _)
  · intro y hy
    obtain ⟨N, x, hx, hb⟩ := h.2 y hy
    exact ⟨N, α.f i x, hx.map α, hb⟩

/-- Localization on homology can be checked after a bijective map out of the target. -/
private theorem SemiMap.LocalizesAt.of_bijective {φ : SemiMap j P Q'} {g : R} {i : ι}
    (h : φ.LocalizesAt g i)
    (ψ : SemiMap j P P') (β : SemiMap (RingHom.id R') P' Q')
    (hβ : ∀ k, Function.Bijective (β.f k)) (hcomp : ∀ k x, β.f k (ψ.f k x) = φ.f k x) :
    ψ.LocalizesAt g i := by
  have hbdy : ∀ y : P'.X i, IsBoundary Q' (β.f i y) → IsBoundary P' y := by
    rintro y ⟨l, z, hz⟩
    obtain ⟨w, rfl⟩ := (hβ l).2 z
    refine ⟨l, w, (hβ i).1 ?_⟩
    rw [← β.comm, hz]
  constructor
  · intro x hx hy
    exact h.1 x hx (hcomp i x ▸ β.isBoundary hy)
  · intro y hy
    obtain ⟨N, x, hx, hb⟩ := h.2 _ (β.isCocycle hy)
    refine ⟨N, x, hx, hbdy _ ?_⟩
    rw [map_sub, hcomp, LinearMap.map_smulₛₗ]
    exact hb

end Semilinear

end ComplexElements

/-! ### Cotangent chains of polynomial resolutions -/

section CotangentChains

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology Simplicial
open CategoryTheory.SimplicialObject
open scoped TensorProduct Polynomial
open MathlibExt.AlgebraicGeometry.GeometricCotangentComplex

universe u

section RT

variable (P B B' Ω : Type u) [CommRing P] [CommRing B] [CommRing B'] [Algebra P B] [Algebra P B']
  [Algebra B B'] [IsScalarTower P B B'] [AddCommGroup Ω] [Module P Ω]

/-- The change of coefficients `B ⊗[P] Ω → B' ⊗[P] Ω`. -/
private def coeffMap : B ⊗[P] Ω →ₛₗ[algebraMap B B'] B' ⊗[P] Ω where
  toFun := TensorProduct.AlgebraTensorModule.rTensor P Ω (Algebra.linearMap B B')
  map_add' x y := map_add _ x y
  map_smul' b x := by
    rw [map_smul]
    exact (algebraMap_smul B' b _).symm

variable (g : B) [IsLocalization.Away g B']

private theorem coeffMap_inj (x : B ⊗[P] Ω) (hx : coeffMap P B B' Ω x = 0) :
    ∃ N : ℕ, g ^ N • x = 0 := by
  have h : IsLocalizedModule (Submonoid.powers g)
      (TensorProduct.AlgebraTensorModule.rTensor P Ω (Algebra.linearMap B B')) := inferInstance
  obtain ⟨⟨_, N, rfl⟩, hN⟩ := (IsLocalizedModule.eq_zero_iff (Submonoid.powers g)
    (TensorProduct.AlgebraTensorModule.rTensor P Ω (Algebra.linearMap B B'))).1 hx
  exact ⟨N, hN⟩

private theorem coeffMap_surj (y : B' ⊗[P] Ω) :
    ∃ N : ℕ, ∃ x : B ⊗[P] Ω, coeffMap P B B' Ω x = (algebraMap B B' g) ^ N • y := by
  have h : IsLocalizedModule (Submonoid.powers g)
      (TensorProduct.AlgebraTensorModule.rTensor P Ω (Algebra.linearMap B B')) := inferInstance
  obtain ⟨⟨x, ⟨_, N, rfl⟩⟩, hN⟩ := IsLocalizedModule.surj (Submonoid.powers g)
    (TensorProduct.AlgebraTensorModule.rTensor P Ω (Algebra.linearMap B B')) y
  refine ⟨N, x, ?_⟩
  rw [← map_pow]
  exact hN.symm.trans (algebraMap_smul B' (g ^ N) y).symm

end RT

section Chains

variable {K B B' : Type u} [CommRing K] [CommRing B] [CommRing B'] [Algebra K B] [Algebra K B']
  (j : B →ₐ[K] B') (R : PolynomialResolution K B) (Q : PolynomialResolution K B')

/-- The chain complex of cotangent modules of a resolution. -/
private abbrev cotChains (R : PolynomialResolution K B) : ChainComplex (ModuleCat.{u} B) ℕ :=
  (alternatingFaceMapComplex (ModuleCat.{u} B)).obj
    (CommAlgCat.resolutionCotangentSimplicialModule K (CommAlgCat.of K B)
      R.algebra R.augmentation).object

/-- The resolution `R` of `B`, as an augmented simplicial algebra over `B'`. -/
private abbrev resolutionAug : SimplicialObject.Augmented (Over (CommAlgCat.of K B')) :=
  augOver R.augmentation (CommAlgCat.ofHom j)

/-- The chain complex of cotangent modules of the resolution `R` with coefficients in `B'`. -/
private abbrev cotChainsOver : ChainComplex (ModuleCat.{u} B') ℕ :=
  (alternatingFaceMapComplex (ModuleCat.{u} B')).obj
    ((resolutionAug j R).left ⋙ cotFun K (CommAlgCat.of K B'))

/-- The change of coefficients from `B` to `B'` on cotangent modules, in one degree. -/
private def coeffChangeTerm (n : ℕ) :
    (cotChains R).X n →ₛₗ[(j : B →+* B')] (cotChainsOver j R).X n :=
  letI : Algebra (R.algebra.obj (op ⦋n⦌)) B := (R.augmentation.app (op ⦋n⦌)).hom.toRingHom.toAlgebra
  letI : Algebra (R.algebra.obj (op ⦋n⦌)) B' :=
    (R.augmentation.app (op ⦋n⦌) ≫ CommAlgCat.ofHom j).hom.toRingHom.toAlgebra
  letI : Algebra B B' := (j : B →+* B').toAlgebra
  haveI : IsScalarTower (R.algebra.obj (op ⦋n⦌)) B B' := IsScalarTower.of_algebraMap_eq' rfl
  coeffMap (R.algebra.obj (op ⦋n⦌)) B B' (KaehlerDifferential K (R.algebra.obj (op ⦋n⦌)))

/-- The element `1 ⊗ d p` of the cotangent module of a resolution. -/
private abbrev pureDiff (R : PolynomialResolution K B) (n : ℕ) (p : R.algebra.obj (op ⦋n⦌)) :
    (cotChains R).X n :=
  CommAlgCat.resolutionCotangentTermDifferential K (CommAlgCat.of K B) R.algebra R.augmentation
    (op ⦋n⦌) p

/-- Semilinear maps out of the cotangent modules of a resolution are equal if they agree on the
elements `1 ⊗ d p`. -/
private theorem semilinear_ext {N : ModuleCat.{u} B'} (n : ℕ)
    (α β : (cotChains R).X n →ₛₗ[(j : B →+* B')] N)
    (h : ∀ p, α (pureDiff R n p) = β (pureDiff R n p)) : α = β := by
  let T := CommAlgCat.resolutionCotangentTerm K (CommAlgCat.of K B) R.algebra R.augmentation
    (op ⦋n⦌)
  let α' : T ⟶ (ModuleCat.restrictScalars (j : B →+* B')).obj N :=
    ModuleCat.ofHom (X := T) (Y := (ModuleCat.restrictScalars (j : B →+* B')).obj N)
      { toFun := α, map_add' := map_add α, map_smul' := fun b x => α.map_smulₛₗ b x }
  let β' : T ⟶ (ModuleCat.restrictScalars (j : B →+* B')).obj N :=
    ModuleCat.ofHom (X := T) (Y := (ModuleCat.restrictScalars (j : B →+* B')).obj N)
      { toFun := β, map_add' := map_add β, map_smul' := fun b x => β.map_smulₛₗ b x }
  have h1 : α' = β' := CommAlgCat.resolutionCotangentTerm_hom_ext K (CommAlgCat.of K B)
    R.algebra R.augmentation (op ⦋n⦌) α' β' h
  ext x
  exact ConcreteCategory.congr_hom h1 x

/-- The element `1 ⊗ d p` of the cotangent module with coefficients in `B'`. -/
private abbrev pureDiffOver (n : ℕ) (p : R.algebra.obj (op ⦋n⦌)) : (cotChainsOver j R).X n :=
  CommAlgCat.cotangentTensor K (CommAlgCat.of K B') ((resolutionAug j R).left.obj (op ⦋n⦌))
    (1 : B') p

private theorem coeffChangeTerm_pureDiff (n : ℕ) (p : R.algebra.obj (op ⦋n⦌)) :
    coeffChangeTerm j R n (pureDiff R n p) = pureDiffOver j R n p := by
  have h : (j : B →+* B') 1 = 1 := map_one _
  exact congrArg (fun b : B' => CommAlgCat.cotangentTensor K (CommAlgCat.of K B')
    ((resolutionAug j R).left.obj (op ⦋n⦌)) b p) h

private theorem coeffChangeTerm_inj (g : B)
    (hloc : @IsLocalization.Away _ _ g B' _ (j : B →+* B').toAlgebra) (n : ℕ)
    (x : (cotChains R).X n) (hx : coeffChangeTerm j R n x = 0) : ∃ N : ℕ, g ^ N • x = 0 := by
  let : Algebra (R.algebra.obj (op ⦋n⦌)) B := (R.augmentation.app (op ⦋n⦌)).hom.toRingHom.toAlgebra
  let : Algebra (R.algebra.obj (op ⦋n⦌)) B' :=
    (R.augmentation.app (op ⦋n⦌) ≫ CommAlgCat.ofHom j).hom.toRingHom.toAlgebra
  let : Algebra B B' := (j : B →+* B').toAlgebra
  have : IsScalarTower (R.algebra.obj (op ⦋n⦌)) B B' := IsScalarTower.of_algebraMap_eq' rfl
  exact coeffMap_inj (R.algebra.obj (op ⦋n⦌)) B B'
    (KaehlerDifferential K (R.algebra.obj (op ⦋n⦌))) g x hx

private theorem coeffChangeTerm_surj (g : B)
    (hloc : @IsLocalization.Away _ _ g B' _ (j : B →+* B').toAlgebra)
    (n : ℕ) (y : (cotChainsOver j R).X n) :
    ∃ N : ℕ, ∃ x : (cotChains R).X n, coeffChangeTerm j R n x = (j g) ^ N • y := by
  let i1 : Algebra (R.algebra.obj (op ⦋n⦌)) B :=
    (R.augmentation.app (op ⦋n⦌)).hom.toRingHom.toAlgebra
  let i2 : Algebra (R.algebra.obj (op ⦋n⦌)) B' :=
    (R.augmentation.app (op ⦋n⦌) ≫ CommAlgCat.ofHom j).hom.toRingHom.toAlgebra
  let i3 : Algebra B B' := (j : B →+* B').toAlgebra
  have : IsScalarTower (R.algebra.obj (op ⦋n⦌)) B B' := IsScalarTower.of_algebraMap_eq' rfl
  exact @coeffMap_surj (R.algebra.obj (op ⦋n⦌)) B B'
      (KaehlerDifferential K (R.algebra.obj (op ⦋n⦌)))
    _ _ _ i1 i2 i3 this _ _ g hloc y

/-- The change of coefficients from `B` to `B'` on the chain complexes of cotangent modules. -/
private def coeffChange : SemiMap (j : B →+* B') (cotChains R) (cotChainsOver j R) where
  f := coeffChangeTerm j R
  comm i k x := by
    by_cases hik : k + 1 = i
    · subst hik
      -- compatibility with the simplicial operators
      have hop : ∀ (l : Fin (k + 2)) (z : (cotChains R).X (k + 1)),
          SimplicialObject.δ ((resolutionAug j R).left ⋙ cotFun K (CommAlgCat.of K B')) l
            (coeffChangeTerm j R (k + 1) z) =
          coeffChangeTerm j R k
              (SimplicialObject.δ (CommAlgCat.resolutionCotangentSimplicialModule K
            (CommAlgCat.of K B) R.algebra R.augmentation).object l z) := by
        intro l
        let δ₁ := SimplicialObject.δ ((resolutionAug j R).left ⋙ cotFun K (CommAlgCat.of K B')) l
        let δ₂ := SimplicialObject.δ (CommAlgCat.resolutionCotangentSimplicialModule K
            (CommAlgCat.of K B) R.algebra R.augmentation).object l
        let α : (cotChains R).X (k + 1) →ₛₗ[(j : B →+* B')] (cotChainsOver j R).X k :=
          δ₁.hom.comp (coeffChangeTerm j R (k + 1))
        let β : (cotChains R).X (k + 1) →ₛₗ[(j : B →+* B')] (cotChainsOver j R).X k :=
          (coeffChangeTerm j R k).comp δ₂.hom
        have hαβ : α = β := by
          apply semilinear_ext j R (k + 1) (N := (cotChainsOver j R).X k)
          intro p
          have e1 : α (pureDiff R (k + 1) p) = pureDiffOver j R k (R.algebra.δ l p) :=
            (congrArg δ₁ (coeffChangeTerm_pureDiff j R (k + 1) p)).trans
              (CommAlgCat.cotangentMap_tensor K (CommAlgCat.of K B')
                ((resolutionAug j R).left.δ l) (1 : B') p)
          have e2 : β (pureDiff R (k + 1) p) = pureDiffOver j R k (R.algebra.δ l p) :=
            (congrArg (coeffChangeTerm j R k)
                (CommAlgCat.resolutionCotangentMap_D K (CommAlgCat.of K B)
              R.algebra R.augmentation (SimplexCategory.δ l).op p)).trans
              (coeffChangeTerm_pureDiff j R k _)
          exact e1.trans e2.symm
        intro z
        exact LinearMap.congr_fun hαβ z
      have h1 := altC_d_apply ((resolutionAug j R).left ⋙ cotFun K (CommAlgCat.of K B')) k
        (coeffChangeTerm j R (k + 1) x)
      have h2 := altC_d_apply (CommAlgCat.resolutionCotangentSimplicialModule K
            (CommAlgCat.of K B) R.algebra R.augmentation).object k x
      rw [h2, map_sum]
      refine h1.trans (Finset.sum_congr rfl fun l _ => ?_)
      rw [map_zsmul]
      exact congrArg _ (hop l x)
    · rw [(cotChainsOver j R).shape i k hik, (cotChains R).shape i k hik]
      exact (map_zero (coeffChangeTerm j R k)).symm

/-- If `B'` is the localization of `B` at `g`, the change of coefficients is the localization at `g`
on homology. -/
private theorem coeffChange_localizesAt (g : B)
    (hloc : @IsLocalization.Away _ _ g B' _ (j : B →+* B').toAlgebra)
    (n : ℕ) : (coeffChange j R).LocalizesAt g n :=
  SemiMap.localizesAt_of_termwise _ g (coeffChangeTerm_inj j R g hloc)
      (coeffChangeTerm_surj j R g hloc) n

/-- The change of coefficients along the identity is bijective. -/
private theorem coeffChange_id_bijective (n : ℕ) :
    Function.Bijective ((coeffChange (AlgHom.id K B') Q).f n) := by
  have hloc : @IsLocalization.Away _ _ (1 : B') B' _ ((AlgHom.id K B' : B' →+* B')).toAlgebra := by
    let _ : Algebra B' B' := ((AlgHom.id K B' : B' →+* B')).toAlgebra
    exact IsLocalization.away_of_isUnit_of_bijective B' isUnit_one Function.bijective_id
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨N, hN⟩ := coeffChangeTerm_inj (AlgHom.id K B') Q 1 hloc n x hx
    simpa using hN
  · intro y
    obtain ⟨N, x, hx⟩ := coeffChangeTerm_surj (AlgHom.id K B') Q 1 hloc n y
    refine ⟨x, ?_⟩
    have hx' : coeffChangeTerm (AlgHom.id K B') Q n x = y := by simpa using hx
    exact hx'

/-- Let `B'` be the localization of `B` at `g` and let `φ` be a map of resolutions over `B → B'`. If
all `K`-modules are projective, then a semilinear map of cotangent chain complexes which sends `1 ⊗
d p` to `1 ⊗ d (φ p)` is the localization at `g` on homology. -/
private theorem resolution_localizesAt (hK : ∀ N : ModuleCat.{u} K, Projective N) (g : B)
    (hloc : @IsLocalization.Away _ _ g B' _ (j : B →+* B').toAlgebra)
    (φ : R.algebra ⟶ Q.algebra)
    (ha : φ ≫ Q.augmentation =
      R.augmentation ≫ (SimplicialObject.const _).map (CommAlgCat.ofHom j))
    (ψ : SemiMap (j : B →+* B') (cotChains R) (cotChains Q))
    (hψ : ∀ n p, ψ.f n (pureDiff R n p) = pureDiff Q n ((φ.app (op ⦋n⦌)).hom p)) (n : ℕ) :
    ψ.LocalizesAt g n := by
  obtain ⟨t, ht⟩ := R.surjective (op ⦋0⦌) g
  let F := augOverMap (B := B') (ε := R.augmentation) (m := CommAlgCat.ofHom j)
    (ε' := Q.augmentation) (m' := CommAlgCat.ofHom (AlgHom.id K B')) φ (CommAlgCat.ofHom j) ha
    (by apply CommAlgCat.hom_ext; rfl)
  let θ : cotChainsOver j R ⟶ cotChainsOver (AlgHom.id K B') Q :=
    (alternatingFaceMapComplex (ModuleCat.{u} B')).map
      (Functor.whiskerRight F.left (cotFun K (CommAlgCat.of K B')))
  have hθ : QuasiIso θ := by
    refine quasiIso_cotFun_augOver hK φ (CommAlgCat.ofHom j) ha _ t R.augmentation_quasiIso
      Q.augmentation_quasiIso R.polynomial Q.polynomial ?_
    have h3 : (R.augmentation.app (op ⦋0⦌)).hom t = g := ht
    rw [h3]
    exact hloc
  have h1 := (coeffChange_localizesAt j R g hloc n).postcomp θ
  refine h1.of_bijective ψ (coeffChange (AlgHom.id K B') Q) (coeffChange_id_bijective Q)
      (fun k x => ?_)
  let α : (cotChains R).X k →ₛₗ[(j : B →+* B')] (cotChainsOver (AlgHom.id K B') Q).X k :=
    { toFun := fun x => coeffChangeTerm (AlgHom.id K B') Q k (ψ.f k x)
      map_add' := fun x y => by rw [map_add, map_add]
      map_smul' := fun b x => by
        rw [LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ]
        rfl }
  let β : (cotChains R).X k →ₛₗ[(j : B →+* B')] (cotChainsOver (AlgHom.id K B') Q).X k :=
    ((coeffChange j R).postcomp θ).f k
  have hαβ : α = β := by
    apply semilinear_ext j R k (N := (cotChainsOver (AlgHom.id K B') Q).X k)
    intro p
    have e1 : α (pureDiff R k p) = pureDiffOver (AlgHom.id K B') Q k ((φ.app (op ⦋k⦌)).hom p) :=
      (congrArg (coeffChangeTerm (AlgHom.id K B') Q k) (hψ k p)).trans
          (coeffChangeTerm_pureDiff (AlgHom.id K B') Q k _)
    have e2 : β (pureDiff R k p) = pureDiffOver (AlgHom.id K B') Q k ((φ.app (op ⦋k⦌)).hom p) :=
      (congrArg (θ.f k) (coeffChangeTerm_pureDiff j R k p)).trans
        (CommAlgCat.cotangentMap_tensor K (CommAlgCat.of K B') (F.left.app (op ⦋k⦌)) (1 : B') p)
    exact e1.trans e2.symm
  exact LinearMap.congr_fun hαβ x

end Chains

end CotangentChains

/-! ### Extension by zero of complexes of modules -/

section ExtensionByZero

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology Simplicial

universe u v

section Extend

variable {R : Type u} [Ring R] {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
  (K : HomologicalComplex (ModuleCat.{v} R) c) (e : c.Embedding c')

/-- Cocycles of an extension by zero are the cocycles of the original complex. -/
private theorem isCocycle_extend_iff {i : ι} {i' : ι'} (hi : e.f i = i') (x : (K.extend e).X i') :
    IsCocycle (K.extend e) x ↔ IsCocycle K ((K.extendXIso e hi).hom x) := by
  constructor
  · intro h k
    have h1 := h (e.f k)
    rw [K.extend_d_eq e hi rfl] at h1
    have h2 : (K.extendXIso e (rfl : e.f k = e.f k)).inv
        (K.d i k ((K.extendXIso e hi).hom x)) = 0 := h1
    have h3 := congrArg (K.extendXIso e (rfl : e.f k = e.f k)).hom h2
    rw [map_zero] at h3
    simpa using h3
  · intro h k'
    by_cases hk : ∃ k, e.f k = k'
    · obtain ⟨k, hk⟩ := hk
      rw [K.extend_d_eq e hi hk]
      change (K.extendXIso e hk).inv (K.d i k ((K.extendXIso e hi).hom x)) = 0
      rw [h k, map_zero]
    · have hz : IsZero ((K.extend e).X k') := K.isZero_extend_X e k' (by simpa using hk)
      rw [hz.eq_of_tgt ((K.extend e).d i' k') 0]
      rfl

/-- Boundaries of an extension by zero are the boundaries of the original complex. -/
private theorem isBoundary_extend_iff {i : ι} {i' : ι'} (hi : e.f i = i') (x : (K.extend e).X i') :
    IsBoundary (K.extend e) x ↔ IsBoundary K ((K.extendXIso e hi).hom x) := by
  constructor
  · rintro ⟨l', z, rfl⟩
    by_cases hl : ∃ l, e.f l = l'
    · obtain ⟨l, hl⟩ := hl
      refine ⟨l, (K.extendXIso e hl).hom z, ?_⟩
      rw [K.extend_d_eq e hl hi]
      change _ = (K.extendXIso e hi).hom ((K.extendXIso e hi).inv
        (K.d l i ((K.extendXIso e hl).hom z)))
      simp
    · have hz : IsZero ((K.extend e).X l') := K.isZero_extend_X e l' (by simpa using hl)
      rw [hz.eq_of_src ((K.extend e).d l' i') 0]
      have : (K.extendXIso e hi).hom ((0 : (K.extend e).X l' ⟶ (K.extend e).X i') z) = 0 :=
        map_zero _
      rw [this]
      exact IsBoundary.zero _ _
  · rintro ⟨l, z, hz⟩
    refine ⟨e.f l, (K.extendXIso e rfl).inv z, ?_⟩
    rw [K.extend_d_eq e rfl hi]
    change (K.extendXIso e hi).inv (K.d l i ((K.extendXIso e rfl).hom
      ((K.extendXIso e rfl).inv z))) = x
    have h1 : (K.extendXIso e (rfl : e.f l = e.f l)).hom
      ((K.extendXIso e (rfl : e.f l = e.f l)).inv z) = z := by simp
    rw [h1, hz]
    simp

end Extend

section ExtendSemi

variable {R R' : Type u} [CommRing R] [CommRing R'] {j : R →+* R'} {ι ι' : Type*}
  {c : ComplexShape ι} {c' : ComplexShape ι'}
  {K : HomologicalComplex (ModuleCat.{v} R) c} {K' : HomologicalComplex (ModuleCat.{v} R') c}
  (e : c.Embedding c')

/-- The restriction of a semilinear map between extensions by zero to the original complexes. -/
private def SemiMap.res (Φ : SemiMap j (K.extend e) (K'.extend e)) : SemiMap j K K' where
  f i :=
    { toFun := fun x => (K'.extendXIso e (rfl : e.f i = e.f i)).hom
        (Φ.f (e.f i) ((K.extendXIso e (rfl : e.f i = e.f i)).inv x))
      map_add' := fun x y => by rw [map_add, map_add, map_add]
      map_smul' := fun r x => by rw [map_smul, LinearMap.map_smulₛₗ, map_smul] }
  comm i k x := by
    have h := Φ.comm (e.f i) (e.f k) ((K.extendXIso e rfl).inv x)
    rw [K.extend_d_eq e rfl rfl, K'.extend_d_eq e rfl rfl] at h
    change (K'.extendXIso e rfl).inv (K'.d i k ((K'.extendXIso e rfl).hom
        (Φ.f (e.f i) ((K.extendXIso e rfl).inv x)))) =
      Φ.f (e.f k) ((K.extendXIso e rfl).inv (K.d i k ((K.extendXIso e rfl).hom
        ((K.extendXIso e rfl).inv x)))) at h
    have h1 : (K.extendXIso e (rfl : e.f i = e.f i)).hom
      ((K.extendXIso e (rfl : e.f i = e.f i)).inv x) = x := by simp
    rw [h1] at h
    have h2 := congrArg (K'.extendXIso e (rfl : e.f k = e.f k)).hom h
    simpa using h2

/-- Localization on homology for a semilinear map between extensions by zero can be checked on the
original complexes. -/
private theorem SemiMap.localizesAt_of_res (Φ : SemiMap j (K.extend e) (K'.extend e)) (g : R)
    (h : ∀ i, (Φ.res e).LocalizesAt g i) (i' : ι') : Φ.LocalizesAt g i' := by
  by_cases hi : ∃ i, e.f i = i'
  · obtain ⟨i, rfl⟩ := hi
    have hf : ∀ x, (Φ.res e).f i ((K.extendXIso e rfl).hom x) =
        (K'.extendXIso e rfl).hom (Φ.f (e.f i) x) := fun x => by
      have h1 : (K.extendXIso e (rfl : e.f i = e.f i)).inv
        ((K.extendXIso e (rfl : e.f i = e.f i)).hom x) = x := by simp
      exact congrArg (fun z => (K'.extendXIso e rfl).hom (Φ.f (e.f i) z)) h1
    constructor
    · intro x hx hy
      obtain ⟨N, hN⟩ := (h i).1 _ ((isCocycle_extend_iff K e rfl x).1 hx)
        (by rw [hf]; exact (isBoundary_extend_iff K' e rfl _).1 hy)
      refine ⟨N, (isBoundary_extend_iff K e rfl _).2 ?_⟩
      rw [map_smul]
      exact hN
    · intro y hy
      obtain ⟨N, x, hx, hb⟩ := (h i).2 _ ((isCocycle_extend_iff K' e rfl y).1 hy)
      have h1 : (K.extendXIso e (rfl : e.f i = e.f i)).hom
        ((K.extendXIso e (rfl : e.f i = e.f i)).inv x) = x := by simp
      refine ⟨N, (K.extendXIso e rfl).inv x,
          (isCocycle_extend_iff K e rfl _).2 (by rw [h1]; exact hx),
        (isBoundary_extend_iff K' e rfl _).2 ?_⟩
      rw [map_sub, map_smul, ← hf, h1]
      exact hb
  · have hz : IsZero ((K.extend e).X i') := K.isZero_extend_X e i' (by simpa using hi)
    have hz' : IsZero ((K'.extend e).X i') := K'.isZero_extend_X e i' (by simpa using hi)
    have hs : Subsingleton ((K.extend e).X i') := ModuleCat.subsingleton_of_isZero hz
    have hs' : Subsingleton ((K'.extend e).X i') := ModuleCat.subsingleton_of_isZero hz'
    constructor
    · intro x _ _
      refine ⟨0, ?_⟩
      rw [Subsingleton.elim (g ^ 0 • x) 0]
      exact IsBoundary.zero _ _
    · intro y _
      refine ⟨0, 0, IsCocycle.zero _ _, ?_⟩
      rw [Subsingleton.elim (Φ.f i' 0 - (j g) ^ 0 • y) 0]
      exact IsBoundary.zero _ _

private theorem SemiMap.res_f_eq (Φ : SemiMap j (K.extend e) (K'.extend e)) {i : ι} {i' : ι'}
    (hi : e.f i = i') (x : K.X i) :
    (Φ.res e).f i x = (K'.extendXIso e hi).hom (Φ.f i' ((K.extendXIso e hi).inv x)) := by
  subst hi
  rfl

private theorem SemiMap.LocalizesAt.congr {P : HomologicalComplex (ModuleCat.{v} R) c'}
    {P' : HomologicalComplex (ModuleCat.{v} R') c'} {φ ψ : SemiMap j P P'} {g : R} {i : ι'}
    (h : φ.LocalizesAt g i) (hφ : ∀ x, φ.f i x = ψ.f i x) : ψ.LocalizesAt g i := by
  refine ⟨fun x hx hy => h.1 x hx (by rw [hφ]; exact hy), fun y hy => ?_⟩
  obtain ⟨N, x, hx, hb⟩ := h.2 y hy
  exact ⟨N, x, hx, by rw [← hφ]; exact hb⟩

end ExtendSemi

section Affine

open MathlibExt.AlgebraicGeometry.GeometricCotangentComplex

variable {K B B' : Type u} [CommRing K] [CommRing B] [CommRing B'] [Algebra K B] [Algebra K B']
  (j : B →ₐ[K] B') (R : PolynomialResolution K B) (Q : PolynomialResolution K B')

/-- The statement of `resolution_localizesAt` for the cotangent complexes in integer degrees. -/
private theorem affineComplex_localizesAt (hK : ∀ N : ModuleCat.{u} K, Projective N) (g : B)
    (hloc : @IsLocalization.Away _ _ g B' _ (j : B →+* B').toAlgebra)
    (φ : R.algebra ⟶ Q.algebra)
    (ha : φ ≫ Q.augmentation =
      R.augmentation ≫ (SimplicialObject.const _).map (CommAlgCat.ofHom j))
    (Φ : SemiMap (j : B →+* B') (affineComplex R) (affineComplex Q))
    (hΦ : ∀ (n : ℕ) p, (affineDegreeIso Q n).hom
      (Φ.f (-(n : ℤ)) ((affineDegreeIso R n).inv (pureDiff R n p))) =
          pureDiff Q n ((φ.app (op ⦋n⦌)).hom p))
    (i : ℤ) : Φ.LocalizesAt g i := by
  let e := ComplexShape.embeddingUpIntLE 0
  let Φ' : SemiMap (j : B →+* B') ((cotChains R).extend e) ((cotChains Q).extend e) := Φ
  refine SemiMap.localizesAt_of_res e Φ' g (fun n => ?_) i
  refine resolution_localizesAt j R Q hK g hloc φ ha _ (fun n p => ?_) n
  have hi : e.f n = -(n : ℤ) := by simp [e]
  exact (SemiMap.res_f_eq e Φ' hi _).trans (hΦ n p)

end Affine

end ExtensionByZero

/-! ### Towers of K-injective complexes -/

section Towers

open CategoryTheory CategoryTheory.Limits

universe w v u

section Tower

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜]

/-- An inverse system of K-injective complexes with injective terms under a complex `K`, whose stage
`m` has no cohomology below degree `-m` and receives a quasi-isomorphism from `K` in degrees at
least `-m`. -/
private structure Tower (K : CochainComplex 𝒜 ℤ) where
  /-- The stages of the tower. -/
  J : ℕ → CochainComplex 𝒜 ℤ
  /-- The transition maps. -/
  p : ∀ m, J (m + 1) ⟶ J m
  /-- The maps from the complex to the stages. -/
  ψ : ∀ m, K ⟶ J m
  comm : ∀ m, ψ (m + 1) ≫ p m = ψ m
  injective : ∀ m i, Injective ((J m).X i)
  kInjective : ∀ m, (J m).IsKInjective
  quasiIsoAt : ∀ (m : ℕ) (i : ℤ), -(m : ℤ) ≤ i → QuasiIsoAt (ψ m) i
  isGE : ∀ m : ℕ, (J m).IsGE (-(m : ℤ))

/-- Functorial K-injective resolutions turn an inverse system of truncations of `K` into a tower. -/
private theorem exists_tower_of [IsGrothendieckAbelian.{w} 𝒜] (K : CochainComplex 𝒜 ℤ)
    (T : ℕ → CochainComplex 𝒜 ℤ) (π : ∀ m, K ⟶ T m) (t : ∀ m, T (m + 1) ⟶ T m)
    (ht : ∀ m, π (m + 1) ≫ t m = π m)
    (hπ : ∀ (m : ℕ) (i : ℤ), -(m : ℤ) ≤ i → QuasiIsoAt (π m) i)
    (hT : ∀ m : ℕ, (T m).IsGE (-(m : ℤ))) : Nonempty (Tower K) := by
  let R := CochainComplex.kInjectiveResolutionFunctor.{w} 𝒜
  let η : 𝟭 _ ⟶ R := CochainComplex.kInjectiveResolutionInclusion.{w} 𝒜
  have hη : ∀ M, QuasiIso (η.app M) := fun M =>
    CochainComplex.kInjectiveResolutionInclusion_quasiIso.{w} 𝒜 M
  exact ⟨{
    J := fun m => R.obj (T m)
    p := fun m => R.map (t m)
    ψ := fun m => π m ≫ η.app (T m)
    comm := fun m => by
      have h1 : t m ≫ η.app (T m) = η.app (T (m + 1)) ≫ R.map (t m) := η.naturality (t m)
      rw [Category.assoc, ← h1, ← Category.assoc, ht]
    injective := fun m i => CochainComplex.kInjectiveResolutionFunctor_obj_X_injective.{w} 𝒜 _ i
    kInjective := fun m => CochainComplex.kInjectiveResolutionFunctor_obj_isKInjective.{w} 𝒜 _
    quasiIsoAt := fun m i hi => by
      have h1 := hπ m i hi
      have h2 : QuasiIsoAt (η.app (T m)) i := (hη _).quasiIsoAt i
      exact quasiIsoAt_comp (π m) (η.app (T m)) i
    isGE := fun m => by
      rw [CochainComplex.isGE_iff]
      intro i hi
      have h0 := hT m
      have h1 : (T m).ExactAt i := CochainComplex.exactAt_of_isGE _ (-(m : ℤ)) i hi
      have h2 : QuasiIsoAt (η.app (T m)) i := (hη _).quasiIsoAt i
      exact (exactAt_iff_of_quasiIsoAt (η.app (T m)) i).1 h1 }⟩

/-- Every cochain complex in a Grothendieck abelian category has a tower. -/
private theorem exists_tower [IsGrothendieckAbelian.{w} 𝒜] (K : CochainComplex 𝒜 ℤ) :
    Nonempty (Tower K) := by
  have h : ∀ m : ℕ, -((m + 1 : ℕ) : ℤ) ≤ -(m : ℤ) := fun m => by push_cast; lia
  exact exists_tower_of.{w} K (fun m => K.truncGE (-(m : ℤ))) (fun m => K.πTruncGE (-(m : ℤ)))
    (fun m => K.truncGETransition _ _ (h m))
    (fun m => K.πTruncGE_comp_truncGETransition _ _ (h m))
    (fun m i hi => CochainComplex.quasiIsoAt_πTruncGE K _ _ hi) (fun m => inferInstance)

end Tower

end Towers

/-! ### Constructions with K-injective complexes -/

section KInjectiveComplexes

open CategoryTheory CategoryTheory.Limits
open MathlibExt.HomologicalAlgebra.InjectiveSingleHom

universe w v u

section KInjective

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜]

attribute [local instance] HasDerivedCategory.standard in
/-- A quasi-isomorphism out of a K-injective complex has a left inverse up to homotopy. -/
private theorem exists_retraction {J T : CochainComplex 𝒜 ℤ} [J.IsKInjective] (s : J ⟶ T)
    [QuasiIso s] : ∃ r : T ⟶ J, Nonempty (Homotopy (s ≫ r) (𝟙 J)) := by
  obtain ⟨r, hr⟩ := DerivedCategory.Q_map_surjective_of_isKInjective T J
    (inv (DerivedCategory.Q.map s))
  let e := DerivedCategory.quotientCompQhIso 𝒜
  have h : ∀ g : J ⟶ J, DerivedCategory.Qh.map ((HomotopyCategory.quotient 𝒜 (.up ℤ)).map g) =
      e.hom.app J ≫ DerivedCategory.Q.map g ≫ e.inv.app J := fun g => by
    rw [← e.hom.naturality_assoc, e.hom_inv_id_app]
    exact (Category.comp_id _).symm
  refine ⟨r, ⟨HomotopyCategory.homotopyOfEq _ _
    ((CochainComplex.IsKInjective.Qh_map_bijective _ J).injective ?_)⟩⟩
  rw [h, h, Functor.map_comp, hr, IsIso.hom_inv_id, CategoryTheory.Functor.map_id]

/-- A K-injective complex without cohomology below degree `N` is contractible below degree `N`. -/
private theorem exists_contraction_below {J : CochainComplex 𝒜 ℤ} [J.IsKInjective] (N : ℤ)
    [J.IsGE N] (i : ℤ) (hi : i < N) :
    ∃ (a : J.X i ⟶ J.X ((ComplexShape.up ℤ).prev i)) (b : J.X ((ComplexShape.up ℤ).next i) ⟶ J.X i),
      J.d i _ ≫ b + a ≫ J.d _ i = 𝟙 (J.X i) := by
  obtain ⟨r, ⟨h⟩⟩ := exists_retraction (J.πTruncGE N)
  have h1 := h.comm i
  have h2 : (J.πTruncGE N ≫ r).f i = 0 := by
    have hz : IsZero ((J.truncGE N).X i) := CochainComplex.isZero_of_isStrictlyGE _ N i hi
    rw [HomologicalComplex.comp_f, hz.eq_of_tgt ((J.πTruncGE N).f i) 0, zero_comp]
  rw [h2] at h1
  refine ⟨-h.hom i _, -h.hom _ i, ?_⟩
  have h3 : dNext i h.hom = J.d i _ ≫ h.hom ((ComplexShape.up ℤ).next i) i := rfl
  have h4 : prevD i h.hom = h.hom i ((ComplexShape.up ℤ).prev i) ≫ J.d _ i := rfl
  rw [h3, h4, HomologicalComplex.id_f] at h1
  rw [Preadditive.comp_neg, Preadditive.neg_comp, ← neg_add]
  exact neg_eq_of_add_eq_zero_right h1.symm

/-- Products of K-injective complexes are K-injective. -/
private theorem isKInjective_pi {ι : Type w} [HasProductsOfShape ι 𝒜] (J : ι → CochainComplex 𝒜 ℤ)
    (hJ : ∀ m, (J m).IsKInjective) : (∏ᶜ J).IsKInjective := by
  constructor
  intro A f hA
  have h := fun m => (hJ m).homotopyZero (f ≫ Pi.π J m) hA
  have hP : ∀ j, IsLimit (Fan.mk ((∏ᶜ J).X j) (fun m => (Pi.π J m).f j)) := fun j =>
    isLimitFanMkObjOfIsLimit (HomologicalComplex.eval 𝒜 (.up ℤ) j) J _ (productIsProduct J)
  have hext : ∀ {Z : 𝒜} (j : ℤ) (a b : Z ⟶ (∏ᶜ J).X j),
      (∀ m, a ≫ (Pi.π J m).f j = b ≫ (Pi.π J m).f j) → a = b := fun j a b hab =>
    (hP j).hom_ext (fun ⟨m⟩ => hab m)
  let H : ∀ i j, A.X i ⟶ (∏ᶜ J).X j := fun i j => (hP j).lift (Fan.mk _ (fun m => (h m).hom i j))
  have hH : ∀ i j m, H i j ≫ (Pi.π J m).f j = (h m).hom i j := fun i j m =>
    (hP j).fac (Fan.mk _ (fun m => (h m).hom i j)) ⟨m⟩
  refine ⟨{ hom := H, zero := fun i j hij => ?_, comm := fun i => ?_ }⟩
  · apply hext
    intro m
    rw [hH, (h m).zero i j hij, zero_comp]
  · apply hext
    intro m
    have h1 := (h m).comm i
    have h2 : dNext i (h m).hom = A.d i _ ≫ (h m).hom ((ComplexShape.up ℤ).next i) i := rfl
    have h3 : prevD i (h m).hom = (h m).hom i ((ComplexShape.up ℤ).prev i) ≫ (J m).d _ i := rfl
    have h4 : dNext i H = A.d i _ ≫ H ((ComplexShape.up ℤ).next i) i := rfl
    have h5 : prevD i H = H i ((ComplexShape.up ℤ).prev i) ≫ (∏ᶜ J).d _ i := rfl
    rw [h2, h3, HomologicalComplex.comp_f] at h1
    rw [h1, h4, h5]
    simp only [Preadditive.add_comp, Category.assoc, hH, ← HomologicalComplex.Hom.comm]
    rw [← Category.assoc (H i _), hH]
    simp

/-- The mapping cocone of a map of K-injective complexes is K-injective. -/
private theorem isKInjective_mappingCocone {K L : CochainComplex 𝒜 ℤ} (φ : K ⟶ L)
    [hK : K.IsKInjective] [hL : L.IsKInjective] :
    (CochainComplex.mappingCocone φ).IsKInjective := by
  have h : (CochainComplex.mappingCone φ).IsKInjective := by
    rw [CochainComplex.isKInjective_iff_rightOrthogonal] at hK hL ⊢
    exact ObjectProperty.ext_of_isTriangulatedClosed₃ _ _
      (HomotopyCategory.mappingCone_triangleh_distinguished φ) hK hL
  exact inferInstanceAs ((CochainComplex.mappingCone φ)⟦(-1 : ℤ)⟧).IsKInjective

end KInjective

end KInjectiveComplexes

set_option backward.isDefEq.respectTransparency false

/-! ### Cotangent complexes on basic opens -/

section BasicOpens

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology Simplicial
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.GeometricCotangentComplex
open MathlibExt.AlgebraicGeometry.GlobalPerfectObstructionTheory
open MathlibExt.AlgebraicGeometry.GlobalObstructionMorphisms

section Geometry

variable {X Y : Scheme.{0}}

/-- Restriction of sections of a complex of module sheaves to a smaller open, as a semilinear map.
-/
private def restriction (C : Complex X) {U V : X.Opens} (h : V ≤ U) :
    SemiMap (X.presheaf.map (homOfLE h).op).hom (sectionsComplex C U) (sectionsComplex C V) where
  f i :=
    { toFun := fun x => (sectionRestriction C h).f i x
      map_add' := fun x y => map_add _ x y
      map_smul' := fun r x => map_smul ((sectionRestriction C h).f i).hom r x }
  comm i k x := by
    have := ConcreteCategory.congr_hom ((sectionRestriction C h).comm i k) x
    exact this

variable {f : X ⟶ Y} (C : CotangentNormalization f)

/-- An affine open of `X`, as a chart over the whole affine base. -/
private def topChart [IsAffine Y] {U : X.Opens} (hU : IsAffineOpen U) : AffineChart f where
  source := U
  target := ⊤
  source_affine := hU
  target_affine := isAffineOpen_top Y
  over := le_top

variable [IsAffine Y] {U : X.Opens} (hU : IsAffineOpen U) (g : Γ(X, U))

/-- The functions on an open of `X`, as an algebra over the functions on the base. -/
private abbrev topAlg (f : X ⟶ Y) (U : X.Opens) : Algebra Γ(Y, ⊤) Γ(X, U) :=
  (f.appLE ⊤ U le_top).hom.toAlgebra

/-- The chosen resolution of the functions on an affine open over the functions on the base. -/
private abbrev resTop := C.resolution (topChart hU)

/-- The cotangent complex of the chosen resolution of the functions on an affine open. -/
private abbrev cotTop : CochainComplex (ModuleCat.{0} Γ(X, U)) ℤ :=
  (affineComplex (C.resolution (topChart hU)) :)

/-- The chosen refinement from an affine open to the basic open of `g`. -/
private abbrev refinementTop :=
  C.refinement (topChart hU) (topChart (hU.basicOpen g)) (X.basicOpen_le g) le_rfl

variable (f) in
/-- Restriction of functions to the basic open of `g`, as an algebra map over the base. -/
private def basicRes : @AlgHom Γ(Y, ⊤) Γ(X, U) Γ(X, X.basicOpen g) _ _ _ (topAlg f U)
    (topAlg f (X.basicOpen g)) :=
  @AlgHom.mk _ _ _ _ _ _ (topAlg f U) (topAlg f (X.basicOpen g))
    (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom (fun r =>
      ConcreteCategory.congr_hom (f.appLE_map (U := ⊤) (V := U) (V' := X.basicOpen g) le_top
        (homOfLE (X.basicOpen_le g)).op) r)

/-- The chosen refinement to the basic open of `g`, as a map of simplicial algebras. -/
private def refinementAlg : (resTop C hU).algebra ⟶ (resTop C (hU.basicOpen g)).algebra where
  app n := CommAlgCat.ofHom
    { (refinementTop C hU g).polynomialMap n with
      commutes' := fun r => by
        refine ((refinementTop C hU g).scalar n r).trans ?_
        have h : (homOfLE (le_refl (⊤ : Y.Opens))).op = 𝟙 _ := rfl
        have h2 : (Y.presheaf.map (homOfLE (le_refl (⊤ : Y.Opens))).op).hom r = r := by
          rw [h, Y.presheaf.map_id]
          rfl
        exact congrArg _ h2 }
  naturality m n φ := by
    ext x
    exact (refinementTop C hU g).simplicial φ x

/-- The map of cotangent complexes given by the chosen refinement, as a semilinear map. -/
private def refinementMap : SemiMap (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom
    (cotTop C hU) (cotTop C (hU.basicOpen g)) where
  f i :=
    { toFun := fun x => (refinementTop C hU g).cotangentMap.f i x
      map_add' := fun x y => map_add _ x y
      map_smul' := fun r x => map_smul ((refinementTop C hU g).cotangentMap.f i).hom r x }
  comm i k x := by
    exact ConcreteCategory.congr_hom ((refinementTop C hU g).cotangentMap.comm i k) x

/-- The refinement map to the basic open of `g` is the localization at `g` on cohomology. -/
private theorem refinementMap_localizesAt (hK : ∀ N : ModuleCat.{0} Γ(Y, ⊤), Projective N) (i : ℤ) :
    (refinementMap C hU g).LocalizesAt g i := by
  refine @affineComplex_localizesAt Γ(Y, ⊤) Γ(X, U) Γ(X, X.basicOpen g) _ _ _ (topAlg f U)
    (topAlg f (X.basicOpen g)) (basicRes f g) (resTop C hU) (resTop C (hU.basicOpen g)) hK g
    ?_ (refinementAlg C hU g) ?_ (refinementMap C hU g) (fun n p => ?_) i
  · exact hU.isLocalization_basicOpen g
  · ext n x
    exact (refinementTop C hU g).augmentation n x
  · exact (refinementTop C hU g).pure_differential n p

include hU in
/-- For a normalized cotangent complex over an affine base over which all modules are projective,
restriction of sections from an affine open to the basic open of `g` is the localization at `g` on
cohomology. -/
private theorem restriction_localizesAt (hK : ∀ N : ModuleCat.{0} Γ(Y, ⊤), Projective N) (i : ℤ) :
    (restriction C.complex (X.basicOpen_le g)).LocalizesAt g i := by
  have q1 : QuasiIsoAt (C.comparison (topChart (hU.basicOpen g))) i :=
    (C.comparison_quasiIso (topChart (hU.basicOpen g))).quasiIsoAt i
  have q2 : QuasiIsoAt (C.comparison (topChart hU)) i :=
    (C.comparison_quasiIso (topChart hU)).quasiIsoAt i
  have h1 := (refinementMap_localizesAt C hU g hK i).postcomp
      (C.comparison (topChart (hU.basicOpen g)))
  have h2 : ((restriction C.complex (X.basicOpen_le g)).precomp
      (C.comparison (topChart hU))).LocalizesAt g i := by
    refine h1.congr (fun x => ?_)
    have h3 := C.naturality (topChart hU) (topChart (hU.basicOpen g)) (X.basicOpen_le g) le_rfl
    have h4 := ConcreteCategory.congr_hom (congrArg (fun k => k.f i) h3) x
    exact h4.symm
  exact h2.of_precomp (C.comparison (topChart hU))

/-- All modules over the functions on the spectrum of `ℂ` are projective. -/
private theorem projective_base (N : ModuleCat.{0} Γ(Spec (.of ℂ), ⊤)) : Projective N := by
  have h : IsSemisimpleRing Γ(Spec (.of ℂ), ⊤) :=
    ((Scheme.ΓSpecIso (.of ℂ)).commRingCatIsoToRingEquiv.symm).isSemisimpleRing
  rw [← IsProjective.iff_projective]
  exact Module.projective_of_isSemisimpleRing _ _

end Geometry

end BasicOpens

/-! ### Sections of complexes of module sheaves -/

section SheafSections

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.GlobalPerfectObstructionTheory
open MathlibExt.AlgebraicGeometry.GlobalObstructionMorphisms

variable {X : Scheme.{0}}

section Sections

/-- The module of sections of a module sheaf over an open. -/
private abbrev Sec (M : X.Modules) (U : X.Opens) : ModuleCat.{0} Γ(X, U) := (moduleSections U).obj M

/-- The restriction of a section to a smaller open. -/
private def rs (M : X.Modules) {U V : X.Opens} (h : V ≤ U) (s : Sec M U) : Sec M V :=
  M.val.map (homOfLE h).op s

/-- The image of a section under a map of module sheaves. -/
private def ms {M N : X.Modules} (φ : M ⟶ N) (U : X.Opens) (s : Sec M U) : Sec N U :=
  (moduleSections U).map φ s

private theorem rs_add (M : X.Modules) {U V : X.Opens} (h : V ≤ U) (s t : Sec M U) :
    rs M h (s + t) = rs M h s + rs M h t := map_add _ s t

private theorem rs_sub (M : X.Modules) {U V : X.Opens} (h : V ≤ U) (s t : Sec M U) :
    rs M h (s - t) = rs M h s - rs M h t := map_sub _ s t

private theorem rs_zero (M : X.Modules) {U V : X.Opens} (h : V ≤ U) : rs M h (0 : Sec M U) = 0 :=
  map_zero _

private theorem ms_add {M N : X.Modules} (φ : M ⟶ N) (U : X.Opens) (s t : Sec M U) :
    ms φ U (s + t) = ms φ U s + ms φ U t := map_add _ s t

private theorem ms_sub {M N : X.Modules} (φ : M ⟶ N) (U : X.Opens) (s t : Sec M U) :
    ms φ U (s - t) = ms φ U s - ms φ U t := map_sub _ s t

private theorem ms_zero {M N : X.Modules} (φ : M ⟶ N) (U : X.Opens) : ms φ U (0 : Sec M U) = 0 :=
  map_zero _

private theorem rs_rs (M : X.Modules) {U V W : X.Opens} (h : V ≤ U) (h' : W ≤ V) (s : Sec M U) :
    rs M h' (rs M h s) = rs M (h'.trans h) s := by
  have h1 : (homOfLE (h'.trans h)).op = (homOfLE h).op ≫ (homOfLE h').op := rfl
  have h2 := ConcreteCategory.congr_hom (M.presheaf.map_comp (homOfLE h).op (homOfLE h').op) s
  exact h2.symm

private theorem rs_ms {M N : X.Modules} (φ : M ⟶ N) {U V : X.Opens} (h : V ≤ U) (s : Sec M U) :
    rs N h (ms φ U s) = ms φ V (rs M h s) :=
  (ConcreteCategory.congr_hom (φ.val.naturality (homOfLE h).op) s).symm

private theorem ms_comp {M N P : X.Modules} (φ : M ⟶ N) (ψ : N ⟶ P) (U : X.Opens) (s : Sec M U) :
    ms (φ ≫ ψ) U s = ms ψ U (ms φ U s) := rfl

/-- A section which vanishes locally vanishes. -/
private theorem eq_zero_of_locally (M : X.Modules) {U : X.Opens} (s : Sec M U)
    (h : ∀ p ∈ U, ∃ (V : X.Opens) (hV : V ≤ U), p ∈ V ∧ rs M hV s = 0) : s = 0 := by
  choose V hV hpV hs using h
  let F : TopCat.Sheaf Ab X := ⟨M.presheaf, M.isSheaf⟩
  refine F.eq_of_locally_eq' (fun p : U => V p p.2) U (fun p => homOfLE (hV p p.2)) ?_ s 0 ?_
  · intro p hp
    exact Opens.mem_iSup.2 ⟨⟨p, hp⟩, hpV p hp⟩
  · intro p
    rw [map_zero]
    exact hs p p.2

/-- Sections lift locally along an epimorphism. -/
private theorem locally_lift {M N : X.Modules} (φ : M ⟶ N) [Epi φ] {U : X.Opens} (s : Sec N U)
    {p : X} (hp : p ∈ U) :
    ∃ (V : X.Opens) (hV : V ≤ U), p ∈ V ∧ ∃ t : Sec M V, ms φ V t = rs N hV s := by
  obtain ⟨V, hV, hpV, t, ht⟩ :=
    (Scheme.Modules.Hom.epi_iff_locallySurjective φ).1 inferInstance U s p hp
  exact ⟨V, hV, hpV, t, ht⟩

/-- A map along which sections lift locally is an epimorphism. -/
private theorem epi_of_locally_lift {M N : X.Modules} (φ : M ⟶ N)
    (h : ∀ (U : X.Opens) (s : Sec N U), ∀ p ∈ U, ∃ (V : X.Opens) (hV : V ≤ U), p ∈ V ∧
      ∃ t : Sec M V, ms φ V t = rs N hV s) : Epi φ := by
  refine (Scheme.Modules.Hom.epi_iff_locallySurjective φ).2 (fun U s p hp => ?_)
  obtain ⟨V, hV, hpV, t, ht⟩ := h U s p hp
  exact ⟨V, hV, hpV, t, ht⟩

/-- A map which is injective on sections is a monomorphism. -/
private theorem mono_of_injective {M N : X.Modules} (φ : M ⟶ N)
    (h : ∀ (U : X.Opens) (s : Sec M U), ms φ U s = 0 → s = 0) : Mono φ := by
  refine Preadditive.mono_of_cancel_zero φ (fun {P} g hg => ?_)
  apply Scheme.Modules.hom_ext
  intro U
  ext s
  refine h U (ms g U s) ?_
  rw [← ms_comp, hg]
  rfl

/-- A monomorphism is injective on sections. -/
private theorem ms_injective {M N : X.Modules} (φ : M ⟶ N) [Mono φ] (U : X.Opens) :
    Function.Injective (ms φ U) := by
  have h : PreservesFiniteLimits (moduleSections U) := inferInstanceAs
    (PreservesFiniteLimits (SheafOfModules.evaluation X.ringCatSheaf (op U)))
  exact (ModuleCat.mono_iff_injective ((moduleSections U).map φ)).1 inferInstance

/-- If `S` is exact and `S.f` is a monomorphism, a section killed by `S.g` comes from a section of
`S.X₁`. -/
private theorem exists_of_exact_mono (S : ShortComplex X.Modules) (hS : S.Exact) [Mono S.f]
    {U : X.Opens} (s : Sec S.X₂ U) (hs : ms S.g U s = 0) : ∃ t : Sec S.X₁ U, ms S.f U t = s := by
  have h : PreservesFiniteLimits (moduleSections U) := inferInstanceAs
    (PreservesFiniteLimits (SheafOfModules.evaluation X.ringCatSheaf (op U)))
  have h1 := hS.map_of_mono_of_preservesKernel (moduleSections U) inferInstance inferInstance
  rw [ShortComplex.moduleCat_exact_iff] at h1
  exact h1 s hs

end Sections

section LocalQuasiIso

/-- A cocycle of sections is a section of the sheaf of cocycles. -/
private theorem exists_iCycles (C : Complex X) (i : ℤ) {U : X.Opens} (x : (sectionsComplex C U).X i)
    (hx : IsCocycle (sectionsComplex C U) x) :
    ∃ z : Sec (C.cycles i) U, ms (C.iCycles i) U z = x := by
  have h : (ShortComplex.mk _ _ (C.sc i).iCycles_g).Exact :=
    ShortComplex.exact_of_f_is_kernel _ (C.sc i).cyclesIsKernel
  have h1 : Mono (ShortComplex.mk _ _ (C.sc i).iCycles_g).f :=
    inferInstanceAs (Mono (C.sc i).iCycles)
  exact exists_of_exact_mono _ h x (hx _)

private theorem isCocycle_iCycles (C : Complex X) (i : ℤ) {U : X.Opens} (z : Sec (C.cycles i) U) :
    IsCocycle (sectionsComplex C U) (i := i) (ms (C.iCycles i) U z) := by
  rw [isCocycle_iff]
  have h : ms (C.iCycles i ≫ C.d i ((ComplexShape.up ℤ).next i)) U z = 0 := by
    rw [C.iCycles_d]
    rfl
  exact h

private theorem ms_toCycles_i (C : Complex X) (i : ℤ) {U : X.Opens}
    (t : Sec (C.X ((ComplexShape.up ℤ).prev i)) U) :
    ms (C.iCycles i) U (ms (C.toCycles _ i) U t) = ms (C.d _ i) U t := by
  rw [← ms_comp, C.toCycles_i]

private theorem ms_homologyπ_toCycles (C : Complex X) (i : ℤ) {U : X.Opens}
    (t : Sec (C.X ((ComplexShape.up ℤ).prev i)) U) :
    ms (C.homologyπ i) U (ms (C.toCycles _ i) U t) = 0 := by
  rw [← ms_comp, C.toCycles_comp_homologyπ]
  rfl

/-- A section of the sheaf of cocycles whose cohomology class vanishes is locally a boundary. -/
private theorem locally_toCycles (C : Complex X) (i : ℤ) {U : X.Opens} (z : Sec (C.cycles i) U)
    (hz : ms (C.homologyπ i) U z = 0) {p : X} (hp : p ∈ U) :
    ∃ (V : X.Opens) (hV : V ≤ U), p ∈ V ∧
      ∃ t : Sec (C.X ((ComplexShape.up ℤ).prev i)) V, ms (C.toCycles _ i) V t = rs _ hV z := by
  let S : ShortComplex X.Modules := ShortComplex.mk _ _ (C.sc i).toCycles_comp_homologyπ
  have hS : S.Exact := ShortComplex.exact_of_g_is_cokernel _ (C.sc i).homologyIsCokernel
  have hepi : Epi S.toCycles := hS.epi_toCycles
  -- lift `z` to the kernel of the projection
  have h : (ShortComplex.mk _ _ S.iCycles_g).Exact :=
    ShortComplex.exact_of_f_is_kernel _ S.cyclesIsKernel
  have h1 : Mono (ShortComplex.mk _ _ S.iCycles_g).f := inferInstanceAs (Mono S.iCycles)
  obtain ⟨w, hw⟩ := exists_of_exact_mono _ h z hz
  obtain ⟨V, hV, hpV, t, ht⟩ := locally_lift S.toCycles w hp
  refine ⟨V, hV, hpV, t, ?_⟩
  rw [← hw]
  have h2 : ms S.f V t = ms S.iCycles V (ms S.toCycles V t) := by
    rw [← ms_comp, S.toCycles_i]
  exact h2.trans ((congrArg (ms S.iCycles V) ht).trans (rs_ms _ _ _).symm)

variable {C D : Complex X} (φ : C ⟶ D) (i : ℤ)

private theorem ms_cyclesMap_i {U : X.Opens} (z : Sec (C.cycles i) U) :
    ms (D.iCycles i) U (ms (HomologicalComplex.cyclesMap φ i) U z) =
      ms (φ.f i) U (ms (C.iCycles i) U z) := by
  rw [← ms_comp, ← ms_comp, HomologicalComplex.cyclesMap_i]

private theorem ms_homologyMap_π {U : X.Opens} (z : Sec (C.cycles i) U) :
    ms (HomologicalComplex.homologyMap φ i) U (ms (C.homologyπ i) U z) =
      ms (D.homologyπ i) U (ms (HomologicalComplex.cyclesMap φ i) U z) := by
  rw [← ms_comp, ← ms_comp, HomologicalComplex.homologyπ_naturality]

private theorem isBoundary_iCycles_iff {U : X.Opens} (z : Sec (C.cycles i) U) :
    IsBoundary (sectionsComplex C U) (i := i) (ms (C.iCycles i) U z) ↔
      ∃ t : Sec (C.X ((ComplexShape.up ℤ).prev i)) U, ms (C.toCycles _ i) U t = z := by
  rw [isBoundary_iff]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, ms_injective (C.iCycles i) U ?_⟩
    rw [ms_toCycles_i]
    exact ht
  · rintro ⟨t, rfl⟩
    exact ⟨t, (ms_toCycles_i C i t).symm⟩

/-- If `φ` is a quasi-isomorphism in degree `i`, a cocycle of sections of `C` whose image is a
boundary is locally a boundary. -/
private theorem local_mono [QuasiIsoAt φ i] {U : X.Opens} (x : (sectionsComplex C U).X i)
    (hx : IsCocycle (sectionsComplex C U) x)
    (hy : IsBoundary (sectionsComplex D U) (i := i) (ms (φ.f i) U x))
    {p : X} (hp : p ∈ U) :
    ∃ (V : X.Opens) (hV : V ≤ U), p ∈ V ∧
      IsBoundary (sectionsComplex C V) (i := i) (rs (C.X i) hV x) := by
  obtain ⟨z, rfl⟩ := exists_iCycles C i x hx
  rw [← ms_cyclesMap_i, isBoundary_iCycles_iff] at hy
  obtain ⟨t, ht⟩ := hy
  have h1 : ms (HomologicalComplex.homologyMap φ i) U (ms (C.homologyπ i) U z) = 0 := by
    rw [ms_homologyMap_π, ← ht, ms_homologyπ_toCycles]
  have h2 : ms (C.homologyπ i) U z = 0 := by
    apply ms_injective (HomologicalComplex.homologyMap φ i) U
    rw [h1, ms_zero]
  obtain ⟨V, hV, hpV, t', ht'⟩ := locally_toCycles C i z h2 hp
  refine ⟨V, hV, hpV, ?_⟩
  have h3 : rs (C.X i) hV (ms (C.iCycles i) U z) = ms (C.iCycles i) V (rs _ hV z) := rs_ms _ _ _
  rw [h3, isBoundary_iCycles_iff]
  exact ⟨t', ht'⟩

/-- If `φ` is a quasi-isomorphism in degree `i`, a cocycle of sections of `D` is locally the image
of a cocycle of sections of `C`, up to a boundary. -/
private theorem local_epi [QuasiIsoAt φ i] {U : X.Opens} (y : (sectionsComplex D U).X i)
    (hy : IsCocycle (sectionsComplex D U) y) {p : X} (hp : p ∈ U) :
    ∃ (V : X.Opens) (hV : V ≤ U), p ∈ V ∧ ∃ x : (sectionsComplex C V).X i,
      IsCocycle (sectionsComplex C V) x ∧
        IsBoundary (sectionsComplex D V) (i := i) (ms (φ.f i) V x - rs (D.X i) hV y) := by
  obtain ⟨z', rfl⟩ := exists_iCycles D i y hy
  let q : C.cycles i ⟶ D.homology i := C.homologyπ i ≫ HomologicalComplex.homologyMap φ i
  have hq : Epi q := epi_comp _ _
  obtain ⟨V, hV, hpV, z, hz⟩ := locally_lift q (ms (D.homologyπ i) U z') hp
  have h1 : ms (D.homologyπ i) V (ms (HomologicalComplex.cyclesMap φ i) V z - rs _ hV z') = 0 := by
    rw [ms_sub, ← ms_homologyMap_π, ← rs_ms, ← hz, ← ms_comp]
    exact sub_self _
  obtain ⟨W, hW, hpW, t, ht⟩ := locally_toCycles D i _ h1 hpV
  refine ⟨W, hW.trans hV, hpW, ms (C.iCycles i) W (rs _ hW z), isCocycle_iCycles C i _, ?_⟩
  have h2 : ms (φ.f i) W (ms (C.iCycles i) W (rs _ hW z)) -
      rs (D.X i) (hW.trans hV) (ms (D.iCycles i) U z') =
      ms (D.iCycles i) W (rs _ hW (ms (HomologicalComplex.cyclesMap φ i) V z - rs _ hV z')) := by
    rw [rs_sub, ms_sub, rs_ms, rs_ms (HomologicalComplex.cyclesMap φ i), ms_cyclesMap_i, rs_rs]
  have h3 : IsBoundary (sectionsComplex D W) (i := i)
      (ms (D.iCycles i) W (rs _ hW (ms (HomologicalComplex.cyclesMap φ i) V z - rs _ hV z'))) :=
    (isBoundary_iCycles_iff i _).2 ⟨t, ht⟩
  exact h2 ▸ h3

/-- A map of complexes of module sheaves which induces quasi-isomorphisms on sections over all
affine opens is a quasi-isomorphism. -/
private theorem quasiIso_of_affine (h : ∀ U : X.Opens, IsAffineOpen U →
    QuasiIso (((moduleSections U).mapHomologicalComplex (.up ℤ)).map φ)) : QuasiIso φ := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have key : ∀ U : X.Opens, IsAffineOpen U →
      (∀ x : Sec (C.X i) U, IsCocycle (sectionsComplex C U) (i := i) x →
        IsBoundary (sectionsComplex D U) (i := i) (ms (φ.f i) U x) →
          IsBoundary (sectionsComplex C U) (i := i) x) ∧
      (∀ y : Sec (D.X i) U, IsCocycle (sectionsComplex D U) (i := i) y →
        ∃ x : Sec (C.X i) U, IsCocycle (sectionsComplex C U) (i := i) x ∧
          IsBoundary (sectionsComplex D U) (i := i) (ms (φ.f i) U x - y)) := fun U hU =>
    (quasiIsoAt_iff_elements (((moduleSections U).mapHomologicalComplex (.up ℤ)).map φ) i).1
      ((h U hU).quasiIsoAt i)
  have hbase : ∀ {U : X.Opens} {p : X}, p ∈ U → ∃ V : X.Opens, IsAffineOpen V ∧ V ≤ U ∧ p ∈ V :=
    fun {U p} hp => by
      obtain ⟨V, hV, hpV, hVU⟩ := Opens.isBasis_iff_nbhd.1 X.isBasis_affineOpens hp
      exact ⟨V, hV, hVU, hpV⟩
  have hmono : Mono (HomologicalComplex.homologyMap φ i) := by
    apply mono_of_injective
    intro U m hm
    apply eq_zero_of_locally
    intro p hp
    obtain ⟨V, hV, hpV, z, hz⟩ := locally_lift (C.homologyπ i) m hp
    have h1 : ms (D.homologyπ i) V (ms (HomologicalComplex.cyclesMap φ i) V z) = 0 := by
      rw [← ms_homologyMap_π, hz, ← rs_ms, hm, rs_zero]
    obtain ⟨W, hW, hpW, t, ht⟩ := locally_toCycles D i _ h1 hpV
    obtain ⟨W', hW'a, hW'W, hpW'⟩ := hbase hpW
    refine ⟨W', (hW'W.trans hW).trans hV, hpW', ?_⟩
    have h2 : IsBoundary (sectionsComplex D W') (i := i)
        (ms (φ.f i) W' (ms (C.iCycles i) W' (rs _ (hW'W.trans hW) z))) := by
      rw [← ms_cyclesMap_i, isBoundary_iCycles_iff]
      refine ⟨rs _ hW'W t, ?_⟩
      rw [← rs_ms, ht, rs_rs, rs_ms]
    obtain ⟨t', ht'⟩ := (isBoundary_iCycles_iff i _).1
        ((key W' hW'a).1 _ (isCocycle_iCycles C i _) h2)
    rw [← rs_rs _ hV (hW'W.trans hW), ← hz, rs_ms, ← ht', ms_homologyπ_toCycles]
  have hepi : Epi (HomologicalComplex.homologyMap φ i) := by
    apply epi_of_locally_lift
    intro U n p hp
    obtain ⟨V, hV, hpV, z, hz⟩ := locally_lift (D.homologyπ i) n hp
    obtain ⟨W, hWa, hWV, hpW⟩ := hbase hpV
    obtain ⟨x, hx, hb⟩ := (key W hWa).2 (ms (D.iCycles i) W (rs _ hWV z)) (isCocycle_iCycles D i _)
    obtain ⟨w, rfl⟩ := exists_iCycles C i x hx
    refine ⟨W, hWV.trans hV, hpW, ms (C.homologyπ i) W w, ?_⟩
    rw [ms_homologyMap_π]
    have h1 : ms (φ.f i) W (ms (C.iCycles i) W w) - ms (D.iCycles i) W (rs _ hWV z) =
        ms (D.iCycles i) W (ms (HomologicalComplex.cyclesMap φ i) W w - rs _ hWV z) := by
      rw [ms_sub, ms_cyclesMap_i]
    obtain ⟨t, ht⟩ := (isBoundary_iCycles_iff i _).1 (h1 ▸ hb)
    have h2 : ms (D.homologyπ i) W
        (ms (HomologicalComplex.cyclesMap φ i) W w - rs _ hWV z) = 0 := by
      rw [← ht, ms_homologyπ_toCycles]
    rw [ms_sub, sub_eq_zero] at h2
    rw [h2, ← rs_ms, hz, rs_rs]
  exact isIso_of_mono_of_epi _

end LocalQuasiIso

end SheafSections

/-! ### Sections of injective module sheaves -/

section InjectiveSheaves

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open _root_.AlgebraicGeometry

section Injective

universe u

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- Sections of an injective sheaf of modules extend along monomorphisms of the site. -/
private theorem map_surjective_of_injective (M : SheafOfModules.{u} R) [Injective M] {V U : C}
    (f : V ⟶ U)
    [Mono f] : Function.Surjective (M.val.map f.op) := by
  intro s
  let F := PresheafOfModules.free.{u} R.obj
  let g : F.obj (yoneda.obj V) ⟶ F.obj (yoneda.obj U) := F.map (yoneda.map f)
  have hg : Mono g := by
    apply PresheafOfModules.mono_of_injective
    intro W
    have h1 : Function.Injective ((yoneda.map f).app W) := by
      intro a b hab
      exact (cancel_mono f).1 hab
    exact Finsupp.mapDomain_injective h1
  let a := PresheafOfModules.sheafification.{u} (𝟙 R.obj)
  let adj := PresheafOfModules.sheafificationAdjunction.{u} (𝟙 R.obj)
  let G := SheafOfModules.forget.{u} R ⋙ PresheafOfModules.restrictScalars (𝟙 R.obj)
  have hag : Mono (a.map g) := inferInstance
  let s' : (G.obj M).obj (op V) := s
  let σ : F.obj (yoneda.obj V) ⟶ G.obj M := PresheafOfModules.freeYonedaEquiv.symm s'
  let σ' : a.obj (F.obj (yoneda.obj V)) ⟶ M := (adj.homEquiv _ _).symm σ
  let τ' : a.obj (F.obj (yoneda.obj U)) ⟶ M := Injective.factorThru σ' (a.map g)
  have hτ' : a.map g ≫ τ' = σ' := Injective.comp_factorThru _ _
  let τ : F.obj (yoneda.obj U) ⟶ G.obj M := adj.homEquiv _ _ τ'
  have hτ : g ≫ τ = σ := by
    have h1 : adj.homEquiv _ _ (a.map g ≫ τ') = g ≫ τ := adj.homEquiv_naturality_left _ _
    rw [← h1, hτ']
    exact (adj.homEquiv _ _).apply_symm_apply σ
  refine ⟨τ.app (op U) (ModuleCat.freeMk (𝟙 U)), ?_⟩
  have h2 := ConcreteCategory.congr_hom (τ.naturality f.op) (ModuleCat.freeMk (𝟙 U))
  have h3 : σ.app (op V) (ModuleCat.freeMk (𝟙 V)) = s' :=
    PresheafOfModules.freeYonedaEquiv_symm_app (G.obj M) V s'
  have h4 : (F.obj (yoneda.obj U)).map f.op (ModuleCat.freeMk (𝟙 U)) =
      ModuleCat.freeMk (R := R.obj.obj (op V)) (X := V ⟶ U) f := by
    have h5 : (F.obj (yoneda.obj U)).map f.op (ModuleCat.freeMk (𝟙 U)) =
        ModuleCat.freeMk (R := R.obj.obj (op V)) (X := V ⟶ U) (f ≫ 𝟙 U) := by
      exact ModuleCat.freeDesc_apply (X := U ⟶ U) _ _
    rw [h5, Category.comp_id]
  have h6 : g.app (op V) (ModuleCat.freeMk (𝟙 V)) =
      ModuleCat.freeMk (R := R.obj.obj (op V)) (X := V ⟶ U) f := by
    have h7 : g.app (op V) (ModuleCat.freeMk (𝟙 V)) =
        ModuleCat.freeMk (R := R.obj.obj (op V)) (X := V ⟶ U) (𝟙 V ≫ f) := by
      exact ModuleCat.free_map_apply _ _
    rw [h7, Category.id_comp]
  have h8 : τ.app (op V) (g.app (op V) (ModuleCat.freeMk (𝟙 V))) = s' := by
    rw [← h3, ← hτ]
    rfl
  have h9 : τ.app (op V) ((F.obj (yoneda.obj U)).map f.op (ModuleCat.freeMk (𝟙 U))) =
      (G.obj M).map f.op (τ.app (op U) (ModuleCat.freeMk (𝟙 U))) := h2
  rw [h6] at h8
  rw [h4, h8] at h9
  exact h9.symm

end Injective

section Flasque

variable {X : Scheme.{0}}

/-- Sections of an injective module sheaf on a scheme extend to larger opens. -/
private theorem rs_surjective (M : X.Modules) [hM : Injective M] {U V : X.Opens} (h : V ≤ U) :
    Function.Surjective (rs M h) := by
  have hM' : @Injective (SheafOfModules.{0} X.ringCatSheaf) _ M :=
    ⟨fun g f hf => by
      have hf' : @Mono X.Modules _ _ _ f := ⟨fun a b hab => (cancel_mono f).1 hab⟩
      exact hM.factors g f⟩
  exact map_surjective_of_injective (R := X.ringCatSheaf) M (homOfLE h)

end Flasque

end InjectiveSheaves

/-! ### Gluing for localized subquotients -/

section LocalizedSubquotients

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.GlobalPerfectObstructionTheory
open MathlibExt.AlgebraicGeometry.GlobalObstructionMorphisms

section TwoCharts

universe u v

variable {A : Type u} [CommRing A] {N N₁ N₂ N₃ : Type v} [AddCommGroup N] [AddCommGroup N₁]
  [AddCommGroup N₂] [AddCommGroup N₃] [Module A N] [Module A N₁] [Module A N₂] [Module A N₃]
  (Z B : Submodule A N) (Z₁ B₁ : Submodule A N₁) (Z₂ B₂ : Submodule A N₂) (Z₃ B₃ : Submodule A N₃)

/-- The map from `Z / B` to `Z₁ / B₁` induced by the linear map `r` is the localization at `h`. -/
private structure LocalizesSubquotient (r : N →ₗ[A] N₁) (h : A) : Prop where
  mapZ : ∀ x ∈ Z, r x ∈ Z₁
  mapB : ∀ x ∈ B, r x ∈ B₁
  inj : ∀ x ∈ Z, r x ∈ B₁ → ∃ n : ℕ, h ^ n • x ∈ B
  surj : ∀ y ∈ Z₁, ∃ n : ℕ, ∃ x ∈ Z, r x - h ^ n • y ∈ B₁
  unit : ∃ u : N₁ →ₗ[A] N₁, (∀ y, h • u y = y) ∧ (∀ y ∈ Z₁, u y ∈ Z₁) ∧ (∀ y ∈ B₁, u y ∈ B₁)

variable {Z B Z₁ B₁ Z₂ B₂ Z₃ B₃}

/-- Multiplication by a power of the inverted element has a linear right inverse which preserves
both submodules. -/
private theorem LocalizesSubquotient.unitPow {r : N →ₗ[A] N₁} {h : A}
    (H : LocalizesSubquotient Z B Z₁ B₁ r h) (n : ℕ) :
    ∃ u : N₁ →ₗ[A] N₁, (∀ y, h ^ n • u y = y) ∧ (∀ y ∈ Z₁, u y ∈ Z₁) ∧ (∀ y ∈ B₁, u y ∈ B₁) := by
  obtain ⟨u, h1, h2, h3⟩ := H.unit
  induction n with
  | zero => exact ⟨LinearMap.id, fun y => by simp, fun y hy => hy, fun y hy => hy⟩
  | succ n ih =>
    obtain ⟨w, w1, w2, w3⟩ := ih
    refine ⟨w.comp u, fun y => ?_, fun y hy => w2 _ (h2 _ hy), fun y hy => w3 _ (h3 _ hy)⟩
    rw [pow_succ', mul_smul, LinearMap.comp_apply, w1, h1]

/-- An element lies in `B₁` if its multiple by a power of the inverted element does. -/
private theorem LocalizesSubquotient.mem_of_pow_smul {r : N →ₗ[A] N₁} {h : A}
    (H : LocalizesSubquotient Z B Z₁ B₁ r h) (n : ℕ)
    {y : N₁} (hy : h ^ n • y ∈ B₁) : y ∈ B₁ := by
  obtain ⟨u, u1, -, u3⟩ := H.unitPow n
  have h1 : u (h ^ n • y) = y := by rw [map_smul, u1]
  rw [← h1]
  exact u3 _ hy

variable {r₁ : N →ₗ[A] N₁} {r₂ : N →ₗ[A] N₂} {s₁ : N₁ →ₗ[A] N₃} {s₂ : N₂ →ₗ[A] N₃} {h₁ h₂ : A}

/-- If `h₁` and `h₂` generate the unit ideal, classes on the two charts which agree on the overlap
glue. -/
private theorem glue_two (H₁ : LocalizesSubquotient Z B Z₁ B₁ r₁ h₁)
    (H₂ : LocalizesSubquotient Z B Z₂ B₂ r₂ h₂)
    (H₃ : LocalizesSubquotient Z B Z₃ B₃ (s₁.comp r₁) (h₁ * h₂)) (hs : s₁.comp r₁ = s₂.comp r₂)
    (hs₁ : ∀ y ∈ B₁, s₁ y ∈ B₃) (hs₂ : ∀ y ∈ B₂, s₂ y ∈ B₃)
    (hc : IsCoprime h₁ h₂) (x₁ : N₁) (hx₁ : x₁ ∈ Z₁) (x₂ : N₂) (hx₂ : x₂ ∈ Z₂)
    (hx : s₁ x₁ - s₂ x₂ ∈ B₃) :
    ∃ b ∈ Z, r₁ b - x₁ ∈ B₁ ∧ r₂ b - x₂ ∈ B₂ := by
  obtain ⟨n₁, a₁, ha₁, e₁⟩ := H₁.surj x₁ hx₁
  obtain ⟨n₂, a₂, ha₂, e₂⟩ := H₂.surj x₂ hx₂
  -- the difference of the numerators dies on the overlap
  let d : N := (h₂ ^ (n₁ + n₂) * h₁ ^ n₂) • a₁ - (h₁ ^ (n₁ + n₂) * h₂ ^ n₁) • a₂
  have hd : d ∈ Z := Z.sub_mem (Z.smul_mem _ ha₁) (Z.smul_mem _ ha₂)
  have hd₃ : (s₁.comp r₁) d ∈ B₃ := by
    have h3 : (s₁.comp r₁) d = (h₂ ^ (n₁ + n₂) * h₁ ^ n₂) • s₁ (r₁ a₁ - h₁ ^ n₁ • x₁) -
        (h₁ ^ (n₁ + n₂) * h₂ ^ n₁) • s₂ (r₂ a₂ - h₂ ^ n₂ • x₂) +
        (h₁ ^ (n₁ + n₂) * h₂ ^ (n₁ + n₂)) • (s₁ x₁ - s₂ x₂) := by
      have h4 : (s₁.comp r₁) a₂ = s₂ (r₂ a₂) := LinearMap.congr_fun hs a₂
      have h5 : (s₁.comp r₁) a₁ = s₁ (r₁ a₁) := rfl
      simp only [d, map_sub, map_smul, h4, h5, smul_sub, smul_smul]
      rw [show h₂ ^ (n₁ + n₂) * h₁ ^ n₂ * h₁ ^ n₁ = h₁ ^ (n₁ + n₂) * h₂ ^ (n₁ + n₂) by ring,
        show h₁ ^ (n₁ + n₂) * h₂ ^ n₁ * h₂ ^ n₂ = h₁ ^ (n₁ + n₂) * h₂ ^ (n₁ + n₂) by ring]
      abel
    rw [h3]
    exact B₃.add_mem (B₃.sub_mem (B₃.smul_mem _ (hs₁ _ e₁)) (B₃.smul_mem _ (hs₂ _ e₂)))
      (B₃.smul_mem _ hx)
  obtain ⟨m, hm⟩ := H₃.inj d hd hd₃
  obtain ⟨u, v, huv⟩ := (hc.pow (m := n₁ + n₂ + m) (n := n₁ + n₂ + m))
  let c₁ : N := h₁ ^ (n₂ + m) • a₁
  let c₂ : N := h₂ ^ (n₁ + m) • a₂
  have hc₁₂ : h₂ ^ (n₁ + n₂ + m) • c₁ - h₁ ^ (n₁ + n₂ + m) • c₂ = (h₁ * h₂) ^ m • d := by
    simp only [c₁, c₂, d, smul_sub, smul_smul]
    congr 2 <;> ring
  have hr₁ : r₁ c₁ - h₁ ^ (n₁ + n₂ + m) • x₁ ∈ B₁ := by
    have : r₁ c₁ - h₁ ^ (n₁ + n₂ + m) • x₁ = h₁ ^ (n₂ + m) • (r₁ a₁ - h₁ ^ n₁ • x₁) := by
      simp only [c₁, map_smul, smul_sub, smul_smul]
      congr 2
      ring
    rw [this]
    exact B₁.smul_mem _ e₁
  have hr₂ : r₂ c₂ - h₂ ^ (n₁ + n₂ + m) • x₂ ∈ B₂ := by
    have : r₂ c₂ - h₂ ^ (n₁ + n₂ + m) • x₂ = h₂ ^ (n₁ + m) • (r₂ a₂ - h₂ ^ n₂ • x₂) := by
      simp only [c₂, map_smul, smul_sub, smul_smul]
      congr 2
      ring
    rw [this]
    exact B₂.smul_mem _ e₂
  refine ⟨u • c₁ + v • c₂, Z.add_mem (Z.smul_mem _ (Z.smul_mem _ ha₁))
    (Z.smul_mem _ (Z.smul_mem _ ha₂)), ?_, ?_⟩
  · apply H₁.mem_of_pow_smul (n₁ + n₂ + m)
    have h6 : h₁ ^ (n₁ + n₂ + m) • (u • c₁ + v • c₂) = c₁ - v • ((h₁ * h₂) ^ m • d) := by
      rw [← hc₁₂]
      nth_rewrite 2 [← one_smul A c₁]
      rw [← huv]
      module
    have h7 : h₁ ^ (n₁ + n₂ + m) • (r₁ (u • c₁ + v • c₂) - x₁) =
        (r₁ c₁ - h₁ ^ (n₁ + n₂ + m) • x₁) - r₁ (v • ((h₁ * h₂) ^ m • d)) := by
      rw [smul_sub, ← map_smul, h6, map_sub]
      abel
    rw [h7]
    exact B₁.sub_mem hr₁ (H₁.mapB _ (B.smul_mem _ hm))
  · apply H₂.mem_of_pow_smul (n₁ + n₂ + m)
    have h6 : h₂ ^ (n₁ + n₂ + m) • (u • c₁ + v • c₂) = c₂ + u • ((h₁ * h₂) ^ m • d) := by
      rw [← hc₁₂]
      nth_rewrite 2 [← one_smul A c₂]
      rw [← huv]
      module
    have h7 : h₂ ^ (n₁ + n₂ + m) • (r₂ (u • c₁ + v • c₂) - x₂) =
        (r₂ c₂ - h₂ ^ (n₁ + n₂ + m) • x₂) + r₂ (u • ((h₁ * h₂) ^ m • d)) := by
      rw [smul_sub, ← map_smul, h6, map_add]
      abel
    rw [h7]
    exact B₂.add_mem hr₂ (H₂.mapB _ (B.smul_mem _ hm))

/-- If `h₁` and `h₂` generate the unit ideal, a class on the overlap is a difference of classes on
the two charts. -/
private theorem split_two (H₁ : LocalizesSubquotient Z B Z₁ B₁ r₁ h₁)
    (H₂ : LocalizesSubquotient Z B Z₂ B₂ r₂ h₂)
    (H₃ : LocalizesSubquotient Z B Z₃ B₃ (s₁.comp r₁) (h₁ * h₂)) (hs : s₁.comp r₁ = s₂.comp r₂)
    (hc : IsCoprime h₁ h₂) (c : N₃) (hc₃ : c ∈ Z₃) :
    ∃ x₁ ∈ Z₁, ∃ x₂ ∈ Z₂, c - (s₁ x₁ - s₂ x₂) ∈ B₃ := by
  obtain ⟨n, a, ha, e⟩ := H₃.surj c hc₃
  obtain ⟨u, v, huv⟩ := (hc.pow (m := n) (n := n))
  obtain ⟨w₁, hw₁, hw₁Z, -⟩ := H₁.unitPow n
  obtain ⟨w₂, hw₂, hw₂Z, -⟩ := H₂.unitPow n
  refine ⟨v • w₁ (r₁ a), Z₁.smul_mem _ (hw₁Z _ (H₁.mapZ _ ha)), -(u • w₂ (r₂ a)),
    Z₂.neg_mem (Z₂.smul_mem _ (hw₂Z _ (H₂.mapZ _ ha))), ?_⟩
  apply H₃.mem_of_pow_smul n
  have h1 : h₁ ^ n • s₁ (w₁ (r₁ a)) = (s₁.comp r₁) a := by
    rw [← map_smul, hw₁]
    rfl
  have h2 : h₂ ^ n • s₂ (w₂ (r₂ a)) = (s₁.comp r₁) a := by
    rw [← map_smul, hw₂]
    exact (LinearMap.congr_fun hs a).symm
  have h3 : (h₁ * h₂) ^ n • (c - (s₁ (v • w₁ (r₁ a)) - s₂ (-(u • w₂ (r₂ a))))) =
      -((s₁.comp r₁) a - (h₁ * h₂) ^ n • c) := by
    have h4 : (h₁ * h₂) ^ n • (s₁ (v • w₁ (r₁ a)) - s₂ (-(u • w₂ (r₂ a)))) =
        (v * h₂ ^ n) • (h₁ ^ n • s₁ (w₁ (r₁ a))) + (u * h₁ ^ n) • (h₂ ^ n • s₂ (w₂ (r₂ a))) := by
      simp only [map_smul, map_neg]
      module
    rw [smul_sub, h4, h1, h2, ← add_smul, add_comm (v * h₂ ^ n), huv, one_smul]
    abel
  rw [h3]
  exact B₃.neg_mem e

end TwoCharts

end LocalizedSubquotients

/-! ### Section cohomology over affine opens -/

section AffineSections

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.GlobalPerfectObstructionTheory
open MathlibExt.AlgebraicGeometry.GlobalObstructionMorphisms

section Subquotients

universe u v

variable {A R : Type u} [CommRing A] [CommRing R] (j : A →+* R) {ι : Type*} {c : ComplexShape ι}

/-- The cocycles in degree `i`, as a submodule after restriction of scalars along `j`. -/
private def cocyclesOver (P : HomologicalComplex (ModuleCat.{v} R) c) (i : ι) :
    @Submodule A (P.X i) _ _ (Module.compHom _ j) :=
  letI : Module A (P.X i) := Module.compHom _ j
  { carrier := {x | IsCocycle P x}
    add_mem' := fun hx hy => IsCocycle.add hx hy
    zero_mem' := IsCocycle.zero P i
    smul_mem' := fun a _ hx => IsCocycle.smul (j a) hx }

/-- The boundaries in degree `i`, as a submodule after restriction of scalars along `j`. -/
private def boundariesOver (P : HomologicalComplex (ModuleCat.{v} R) c) (i : ι) :
    @Submodule A (P.X i) _ _ (Module.compHom _ j) :=
  letI : Module A (P.X i) := Module.compHom _ j
  { carrier := {x | IsBoundary P x}
    add_mem' := fun hx hy => IsBoundary.add hx hy
    zero_mem' := IsBoundary.zero P i
    smul_mem' := fun a _ hx => IsBoundary.smul (j a) hx }

/-- The submodule of cocycles in degree `i`. -/
private def cocycles (P : HomologicalComplex (ModuleCat.{v} A) c) (i : ι) :
    Submodule A (P.X i) where
  carrier := {x | IsCocycle P x}
  add_mem' := fun hx hy => IsCocycle.add hx hy
  zero_mem' := IsCocycle.zero P i
  smul_mem' := fun a _ hx => IsCocycle.smul a hx

/-- The submodule of boundaries in degree `i`. -/
private def boundaries (P : HomologicalComplex (ModuleCat.{v} A) c) (i : ι) :
    Submodule A (P.X i) where
  carrier := {x | IsBoundary P x}
  add_mem' := fun hx hy => IsBoundary.add hx hy
  zero_mem' := IsBoundary.zero P i
  smul_mem' := fun a _ hx => IsBoundary.smul a hx

variable {j} {P : HomologicalComplex (ModuleCat.{v} A) c}
  {P' : HomologicalComplex (ModuleCat.{v} R) c}

/-- The component of a semilinear map, as a linear map after restriction of scalars. -/
private def SemiMap.lin (φ : SemiMap j P P') (i : ι) :
    letI : Module A (P'.X i) := Module.compHom _ j
    P.X i →ₗ[A] P'.X i :=
  letI : Module A (P'.X i) := Module.compHom _ j
  { toFun := φ.f i
    map_add' := map_add _
    map_smul' := fun a x => LinearMap.map_smulₛₗ (φ.f i) a x }

/-- Localization on homology, in terms of the submodules of cocycles and boundaries. -/
private theorem SemiMap.LocalizesAt.localizesSubquotient {φ : SemiMap j P P'} {g : A} {i : ι}
    (h : φ.LocalizesAt g i)
    (hg : IsUnit (j g)) :
    letI : Module A (P'.X i) := Module.compHom _ j
    LocalizesSubquotient (cocycles P i) (boundaries P i) (cocyclesOver j P' i)
        (boundariesOver j P' i) (φ.lin i) g := by
  let i₁ : Module A (P'.X i) := Module.compHom _ j
  refine ⟨fun x hx => φ.isCocycle hx, fun x hx => φ.isBoundary hx, h.1, fun y hy => ?_, ?_⟩
  · obtain ⟨n, x, hx, hb⟩ := h.2 y hy
    refine ⟨n, x, hx, ?_⟩
    have h1 : g ^ n • y = (j g) ^ n • y := by
      change j (g ^ n) • y = _
      rw [map_pow]
    rw [h1]
    exact hb
  · obtain ⟨w, hw⟩ := hg
    refine ⟨{ toFun := fun y => (↑w⁻¹ : R) • y
              map_add' := fun x y => smul_add _ x y
              map_smul' := fun a x => ?_ }, fun y => ?_, fun y hy => ?_, fun y hy => ?_⟩
    · change (↑w⁻¹ : R) • (j a • x) = j a • ((↑w⁻¹ : R) • x)
      rw [smul_smul, smul_smul, mul_comm]
    · change j g • ((↑w⁻¹ : R) • y) = y
      rw [smul_smul, ← hw, Units.mul_inv, one_smul]
    · exact IsCocycle.smul (↑w⁻¹ : R) hy
    · exact IsBoundary.smul (↑w⁻¹ : R) hy

end Subquotients

section Glue

variable {X : Scheme.{0}}

/-- Sections on two opens which agree on the intersection glue. -/
private theorem glue_sections (M : X.Modules) {W V₁ V₂ V₃ : X.Opens} (h₁ : V₁ ≤ W) (h₂ : V₂ ≤ W)
    (h₃₁ : V₃ ≤ V₁) (h₃₂ : V₃ ≤ V₂) (hc : W ≤ V₁ ⊔ V₂) (hV₃ : V₁ ⊓ V₂ ≤ V₃) (t₁ : Sec M V₁)
    (t₂ : Sec M V₂) (ht : rs M h₃₁ t₁ = rs M h₃₂ t₂) :
    ∃ t : Sec M W, rs M h₁ t = t₁ ∧ rs M h₂ t = t₂ := by
  let F : TopCat.Sheaf Ab X := ⟨M.presheaf, M.isSheaf⟩
  let U : Bool → X.Opens := fun b => Bool.rec V₂ V₁ b
  let iU : ∀ b, U b ⟶ W := fun b => Bool.rec (homOfLE h₂) (homOfLE h₁) b
  let sf : ∀ b, ToType (F.1.obj (op (U b))) := fun b => Bool.rec t₂ t₁ b
  have hcomp : TopCat.Presheaf.IsCompatible F.1 U sf := by
    have key : ∀ (a₁ : V₁ ⊓ V₂ ≤ V₁) (a₂ : V₁ ⊓ V₂ ≤ V₂), rs M a₁ t₁ = rs M a₂ t₂ := by
      intro a₁ a₂
      rw [← rs_rs M h₃₁ hV₃, ← rs_rs M h₃₂ hV₃, ht]
    have key' : ∀ (a₁ : V₂ ⊓ V₁ ≤ V₁) (a₂ : V₂ ⊓ V₁ ≤ V₂), rs M a₂ t₂ = rs M a₁ t₁ := by
      intro a₁ a₂
      have h : V₂ ⊓ V₁ ≤ V₁ ⊓ V₂ := le_inf a₁ a₂
      rw [← rs_rs M h₃₁ (h.trans hV₃), ← rs_rs M h₃₂ (h.trans hV₃), ht]
    intro a b
    cases a <;> cases b
    · rfl
    · exact key' _ _
    · exact key _ _
    · rfl
  obtain ⟨t, ht', -⟩ := F.existsUnique_gluing' U W iU (by
    intro p hp
    rcases hc hp with hp | hp
    · exact Opens.mem_iSup.2 ⟨true, hp⟩
    · exact Opens.mem_iSup.2 ⟨false, hp⟩) sf hcomp
  exact ⟨t, ht' true, ht' false⟩

/-- Two sections are equal if they agree on the two opens of a cover. -/
private theorem eq_of_two (M : X.Modules) {W V₁ V₂ : X.Opens} (h₁ : V₁ ≤ W) (h₂ : V₂ ≤ W)
    (hc : W ≤ V₁ ⊔ V₂) (s t : Sec M W) (e₁ : rs M h₁ s = rs M h₁ t) (e₂ : rs M h₂ s = rs M h₂ t) :
    s = t :=
  TopCat.Sheaf.eq_of_locally_eq₂ (⟨M.presheaf, M.isSheaf⟩ : TopCat.Sheaf Ab X) (homOfLE h₁)
    (homOfLE h₂) hc s t e₁ e₂

end Glue

section Descent

variable {X : Scheme.{0}}

/-- For every affine open `U` and every function `g` on `U`, restriction of sections of `C` from `U`
to the basic open of `g` is the localization at `g` on cohomology. -/
private def LocalizesSections (C : Complex X) : Prop :=
  ∀ (U : X.Opens) (_ : IsAffineOpen U) (g : Γ(X, U)) (i : ℤ),
    (restriction C (X.basicOpen_le g)).LocalizesAt g i

/-- The restriction of a cocycle of sections is a cocycle. -/
private theorem IsCocycle.rs {C : Complex X} {U V : X.Opens} (h : V ≤ U) {i : ℤ} {x : Sec (C.X i) U}
    (hx : IsCocycle (sectionsComplex C U) (i := i) x) :
    IsCocycle (sectionsComplex C V) (i := i) (rs (C.X i) h x) := (restriction C h).isCocycle hx

/-- The restriction of a boundary is a boundary. -/
private theorem IsBoundary.rs {C : Complex X} {U V : X.Opens} (h : V ≤ U) {i : ℤ}
    {x : Sec (C.X i) U}
    (hx : IsBoundary (sectionsComplex C U) (i := i) x) :
    IsBoundary (sectionsComplex C V) (i := i) (rs (C.X i) h x) := (restriction C h).isBoundary hx

/-- The image of a cocycle of sections under a map of complexes is a cocycle. -/
private theorem IsCocycle.ms {C D : Complex X} (φ : C ⟶ D) {U : X.Opens} {i : ℤ} {x : Sec (C.X i) U}
    (hx : IsCocycle (sectionsComplex C U) (i := i) x) :
    IsCocycle (sectionsComplex D U) (i := i) (ms (φ.f i) U x) :=
  IsCocycle.map (((moduleSections U).mapHomologicalComplex (.up ℤ)).map φ) hx

/-- The image of a boundary under a map of complexes is a boundary. -/
private theorem IsBoundary.ms {C D : Complex X} (φ : C ⟶ D) {U : X.Opens} {i : ℤ}
    {x : Sec (C.X i) U}
    (hx : IsBoundary (sectionsComplex C U) (i := i) x) :
    IsBoundary (sectionsComplex D U) (i := i) (ms (φ.f i) U x) :=
  IsBoundary.map (((moduleSections U).mapHomologicalComplex (.up ℤ)).map φ) hx

variable {C : Complex X} (hC : LocalizesSections C)

include hC in
/-- A cocycle of sections over an affine open which is locally a boundary is a boundary. -/
private theorem isBoundary_of_locally {W : X.Opens} (hW : IsAffineOpen W) {i : ℤ}
    (x : Sec (C.X i) W)
    (hx : IsCocycle (sectionsComplex C W) (i := i) x)
    (h : ∀ p ∈ W, ∃ (V : X.Opens) (hV : V ≤ W), p ∈ V ∧
      IsBoundary (sectionsComplex C V) (i := i) (rs (C.X i) hV x)) :
    IsBoundary (sectionsComplex C W) (i := i) x := by
  let I : Ideal Γ(X, W) :=
    Submodule.comap (LinearMap.toSpanSingleton Γ(X, W) (Sec (C.X i) W) x)
      (boundaries (sectionsComplex C W) i)
  have hI : ∀ a : Γ(X, W), a ∈ I ↔ IsBoundary (sectionsComplex C W) (i := i) (a • x) :=
    fun a => Iff.rfl
  have htop : I = ⊤ := by
    have h1 : Ideal.span (I : Set Γ(X, W)) = ⊤ := by
      rw [← hW.iSup_basicOpen_eq_self_iff]
      apply le_antisymm
      · exact iSup_le fun a => X.basicOpen_le _
      · intro p hp
        obtain ⟨V, hV, hpV, hb⟩ := h p hp
        obtain ⟨g, hgV, hpg⟩ := hW.exists_basicOpen_le ⟨p, hpV⟩ hp
        have h2 : IsBoundary (sectionsComplex C (X.basicOpen g)) (i := i)
            (rs (C.X i) (X.basicOpen_le g) x) := by
          have h3 := hb.rs hgV
          rwa [rs_rs] at h3
        obtain ⟨N, hN⟩ := (hC W hW g i).1 x hx h2
        have h4 : g ^ (N + 1) ∈ I := by
          rw [hI, pow_succ', mul_smul]
          exact hN.smul g
        refine Opens.mem_iSup.2 ⟨⟨g ^ (N + 1), h4⟩, ?_⟩
        have h5 : X.basicOpen (g ^ (N + 1)) = X.basicOpen g := X.basicOpen_pow g N.succ_pos
        exact h5.symm ▸ hpg
    rwa [Ideal.span_eq] at h1
  have h1 : (1 : Γ(X, W)) ∈ I := htop ▸ Submodule.mem_top
  rw [hI, one_smul] at h1
  exact h1

/-- The restriction of functions to a smaller open. -/
private abbrev resHom {U V : X.Opens} (h : V ≤ U) : Γ(X, U) →+* Γ(X, V) :=
  (X.presheaf.map (homOfLE h).op).hom

private theorem rs_smul (M : X.Modules) {U V : X.Opens} (h : V ≤ U) (a : Γ(X, U)) (s : Sec M U) :
    rs M h (a • s) = resHom h a • rs M h s := map_smul (M.val.map (homOfLE h).op).hom a s

private theorem resHom_resHom {U V W : X.Opens} (h : V ≤ U) (h' : W ≤ V) (a : Γ(X, U)) :
    resHom h' (resHom h a) = resHom (h'.trans h) a :=
  (ConcreteCategory.congr_hom (X.presheaf.map_comp (homOfLE h).op (homOfLE h').op) a).symm

/-- Restriction of sections between two opens inside `U`, as a linear map over the functions on `U`.
-/
private def resLin (M : X.Modules) {U V W : X.Opens} (h : V ≤ U) (h' : W ≤ V) :
    letI : Module Γ(X, U) (Sec M V) := Module.compHom _ (resHom h)
    letI : Module Γ(X, U) (Sec M W) := Module.compHom _ (resHom (h'.trans h))
    Sec M V →ₗ[Γ(X, U)] Sec M W :=
  letI : Module Γ(X, U) (Sec M V) := Module.compHom _ (resHom h)
  letI : Module Γ(X, U) (Sec M W) := Module.compHom _ (resHom (h'.trans h))
  { toFun := rs M h'
    map_add' := rs_add M h'
    map_smul' := fun a x => by
      change rs M h' (resHom h a • x) = resHom (h'.trans h) a • rs M h' x
      rw [rs_smul, resHom_resHom] }

private theorem isUnit_resHom {W : X.Opens} (hW : IsAffineOpen W) (g : Γ(X, W)) :
    IsUnit (resHom (X.basicOpen_le g) g) := by
  have h := hW.isLocalization_basicOpen g
  exact IsLocalization.Away.algebraMap_isUnit (S := Γ(X, X.basicOpen g)) g

include hC in
/-- Suppose that `h₁` and `h₂` generate the unit ideal of the functions on an affine open. Then
section cohomology classes on their basic opens which agree on the overlap glue, and every class on
the overlap is a difference of classes on the two basic opens. -/
private theorem classes_on_two_charts (i : ℤ) {W : X.Opens} (hW : IsAffineOpen W) (h₁ h₂ : Γ(X, W))
    (hc : IsCoprime h₁ h₂) (l₁ : X.basicOpen h₁ ≤ W) (l₂ : X.basicOpen h₂ ≤ W)
    (l₃₁ : X.basicOpen (h₁ * h₂) ≤ X.basicOpen h₁) (l₃₂ : X.basicOpen (h₁ * h₂) ≤ X.basicOpen h₂) :
    (∀ (x₁ : Sec (C.X i) (X.basicOpen h₁)) (x₂ : Sec (C.X i) (X.basicOpen h₂)),
      IsCocycle (sectionsComplex C _) (i := i) x₁ → IsCocycle (sectionsComplex C _) (i := i) x₂ →
      IsBoundary (sectionsComplex C _) (i := i) (rs (C.X i) l₃₁ x₁ - rs (C.X i) l₃₂ x₂) →
      ∃ b : Sec (C.X i) W, IsCocycle (sectionsComplex C W) (i := i) b ∧
        IsBoundary (sectionsComplex C _) (i := i) (rs (C.X i) l₁ b - x₁) ∧
        IsBoundary (sectionsComplex C _) (i := i) (rs (C.X i) l₂ b - x₂)) ∧
    ∀ z : Sec (C.X i) (X.basicOpen (h₁ * h₂)), IsCocycle (sectionsComplex C _) (i := i) z →
      ∃ x₁ : Sec (C.X i) (X.basicOpen h₁), IsCocycle (sectionsComplex C _) (i := i) x₁ ∧
        ∃ x₂ : Sec (C.X i) (X.basicOpen h₂), IsCocycle (sectionsComplex C _) (i := i) x₂ ∧
          IsBoundary (sectionsComplex C _) (i := i)
            (z - (rs (C.X i) l₃₁ x₁ - rs (C.X i) l₃₂ x₂)) := by
  let i₁ : Module Γ(X, W) (Sec (C.X i) (X.basicOpen h₁)) := Module.compHom _ (resHom l₁)
  let i₂ : Module Γ(X, W) (Sec (C.X i) (X.basicOpen h₂)) := Module.compHom _ (resHom l₂)
  let i₃ : Module Γ(X, W) (Sec (C.X i) (X.basicOpen (h₁ * h₂))) :=
    Module.compHom _ (resHom (l₃₁.trans l₁))
  have H₁ := (hC W hW h₁ i).localizesSubquotient (isUnit_resHom hW h₁)
  have H₂ := (hC W hW h₂ i).localizesSubquotient (isUnit_resHom hW h₂)
  have H₃ := (hC W hW (h₁ * h₂) i).localizesSubquotient (isUnit_resHom hW (h₁ * h₂))
  let r₁ : Sec (C.X i) W →ₗ[Γ(X, W)] Sec (C.X i) (X.basicOpen h₁) := (restriction C l₁).lin i
  let r₂ : Sec (C.X i) W →ₗ[Γ(X, W)] Sec (C.X i) (X.basicOpen h₂) := (restriction C l₂).lin i
  let s₁ : Sec (C.X i) (X.basicOpen h₁) →ₗ[Γ(X, W)] Sec (C.X i) (X.basicOpen (h₁ * h₂)) :=
    resLin (C.X i) l₁ l₃₁
  let s₂ : Sec (C.X i) (X.basicOpen h₂) →ₗ[Γ(X, W)] Sec (C.X i) (X.basicOpen (h₁ * h₂)) :=
    resLin (C.X i) l₂ l₃₂
  have hs₁ : s₁.comp r₁ = (restriction C (l₃₁.trans l₁)).lin i := by
    ext x
    exact rs_rs (C.X i) l₁ l₃₁ x
  have hs₂ : s₂.comp r₂ = (restriction C (l₃₁.trans l₁)).lin i := by
    ext x
    exact rs_rs (C.X i) l₂ l₃₂ x
  have H₃' := hs₁.symm ▸ H₃
  exact ⟨fun x₁ x₂ hx₁ hx₂ hx => glue_two (s₁ := s₁) (s₂ := s₂) H₁ H₂ H₃' (hs₁.trans hs₂.symm)
      (fun y hy => IsBoundary.rs l₃₁ hy) (fun y hy => IsBoundary.rs l₃₂ hy) hc x₁ hx₁ x₂ hx₂ hx,
    fun z hz => split_two (s₁ := s₁) (s₂ := s₂) H₁ H₂ H₃' (hs₁.trans hs₂.symm) hc z hz⟩

/-- A boundary is the differential of a section in the previous degree. -/
private theorem isBoundary_iff_prev {U : X.Opens} {i : ℤ} (x : Sec (C.X i) U) :
    IsBoundary (sectionsComplex C U) (i := i) x ↔
      ∃ t : Sec (C.X ((ComplexShape.up ℤ).prev i)) U, ms (C.d _ i) U t = x :=
  isBoundary_iff (sectionsComplex C U) x

/-- A section in the degree before `n` is a cocycle if its differential in degree `n` vanishes. -/
private theorem isCocycle_of_prev {U : X.Opens} {n : ℤ}
    (x : Sec (C.X ((ComplexShape.up ℤ).prev n)) U)
    (h : ms (C.d _ n) U x = 0) :
    IsCocycle (sectionsComplex C U) (i := (ComplexShape.up ℤ).prev n) x := by
  rw [isCocycle_iff]
  have h1 : (ComplexShape.up ℤ).next ((ComplexShape.up ℤ).prev n) = n :=
    (ComplexShape.up ℤ).next_eq' (by simp)
  rw [h1]
  exact h

private theorem ms_d_of_isCocycle {U : X.Opens} {i : ℤ} {x : Sec (C.X i) U}
    (h : IsCocycle (sectionsComplex C U) (i := i) x) (k : ℤ) : ms (C.d i k) U x = 0 := h k

/-- Over every affine open, each cocycle of `J` in degree `n` is the image of a cocycle of `C`, up
to a boundary. -/
private def SurjectiveAt {C J : Complex X} (ψ : C ⟶ J) (n : ℤ) : Prop :=
  ∀ (W : X.Opens), IsAffineOpen W → ∀ y : Sec (J.X n) W,
      IsCocycle (sectionsComplex J W) (i := n) y →
    ∃ x : Sec (C.X n) W, IsCocycle (sectionsComplex C W) (i := n) x ∧
      IsBoundary (sectionsComplex J W) (i := n) (ms (ψ.f n) W x - y)

/-- Over every affine open, a cocycle of `C` in degree `n` whose image in `J` is a boundary is a
boundary. -/
private def InjectiveAt {C J : Complex X} (ψ : C ⟶ J) (n : ℤ) : Prop :=
  ∀ (W : X.Opens), IsAffineOpen W → ∀ x : Sec (C.X n) W,
      IsCocycle (sectionsComplex C W) (i := n) x →
      IsBoundary (sectionsComplex J W) (i := n) (ms (ψ.f n) W x) →
        IsBoundary (sectionsComplex C W) (i := n) x

variable {J : Complex X} (ψ : C ⟶ J)

include hC in
/-- If `ψ` is a quasi-isomorphism in degree `n`, it is injective on the cohomology of sections over
affine opens in degree `n`. -/
private theorem injectiveAt_of_quasiIsoAt (n : ℤ) [QuasiIsoAt ψ n] : InjectiveAt ψ n :=
  fun _ hW x hx hb =>
  isBoundary_of_locally hC hW x hx fun _ hp => local_mono ψ n x hx hb hp

include hC in
/-- Suppose that `h₁` and `h₂` generate the unit ideal of the functions on an affine open. A cocycle
of `J` which comes from `C` over both basic opens, up to boundaries, comes from `C` up to a
boundary. -/
private theorem glue_step (hJ : ∀ i, Injective (J.X i)) (n : ℤ) (hinj : InjectiveAt ψ n)
    (hsur : SurjectiveAt ψ ((ComplexShape.up ℤ).prev n)) {W : X.Opens} (hW : IsAffineOpen W)
    (h₁ h₂ : Γ(X, W)) (hc : IsCoprime h₁ h₂) (y : Sec (J.X n) W)
    (x₁ : Sec (C.X n) (X.basicOpen h₁))
    (hx₁ : IsCocycle (sectionsComplex C (X.basicOpen h₁)) (i := n) x₁)
    (hb₁ : IsBoundary (sectionsComplex J (X.basicOpen h₁)) (i := n)
      (ms (ψ.f n) _ x₁ - rs (J.X n) (X.basicOpen_le h₁) y))
    (x₂ : Sec (C.X n) (X.basicOpen h₂))
    (hx₂ : IsCocycle (sectionsComplex C (X.basicOpen h₂)) (i := n) x₂)
    (hb₂ : IsBoundary (sectionsComplex J (X.basicOpen h₂)) (i := n)
      (ms (ψ.f n) _ x₂ - rs (J.X n) (X.basicOpen_le h₂) y)) :
    ∃ x : Sec (C.X n) W, IsCocycle (sectionsComplex C W) (i := n) x ∧
      IsBoundary (sectionsComplex J W) (i := n) (ms (ψ.f n) W x - y) := by
  let V₁ := X.basicOpen h₁
  let V₂ := X.basicOpen h₂
  let V₃ := X.basicOpen (h₁ * h₂)
  have l₁ : V₁ ≤ W := X.basicOpen_le h₁
  have l₂ : V₂ ≤ W := X.basicOpen_le h₂
  have l₃ : V₃ ≤ W := X.basicOpen_le _
  have hV₃ : V₃ = V₁ ⊓ V₂ := X.basicOpen_mul h₁ h₂
  have l₃₁ : V₃ ≤ V₁ := hV₃ ▸ inf_le_left
  have l₃₂ : V₃ ≤ V₂ := hV₃ ▸ inf_le_right
  have hcov : W ≤ V₁ ⊔ V₂ := by
    obtain ⟨u, v, huv⟩ := hc
    calc W = X.basicOpen (u * h₁ + v * h₂) := by rw [huv, X.basicOpen_one]
      _ ≤ X.basicOpen (u * h₁) ⊔ X.basicOpen (v * h₂) := X.basicOpen_add_le _ _
      _ ≤ V₁ ⊔ V₂ := by
        rw [X.basicOpen_mul, X.basicOpen_mul]
        exact sup_le_sup inf_le_right inf_le_right
  have aV₃ : IsAffineOpen V₃ := hW.basicOpen _
  -- glue the two classes to a class of `C` on `W`
  have h12 : IsBoundary (sectionsComplex C V₃) (i := n)
      (rs (C.X n) l₃₁ x₁ - rs (C.X n) l₃₂ x₂) := by
    refine hinj V₃ aV₃ _ ((hx₁.rs l₃₁).sub (hx₂.rs l₃₂)) ?_
    have e : ms (ψ.f n) V₃ (rs (C.X n) l₃₁ x₁ - rs (C.X n) l₃₂ x₂) =
        rs (J.X n) l₃₁ (ms (ψ.f n) _ x₁ - rs (J.X n) (X.basicOpen_le h₁) y) -
          rs (J.X n) l₃₂ (ms (ψ.f n) _ x₂ - rs (J.X n) (X.basicOpen_le h₂) y) := by
      rw [ms_sub, rs_sub, rs_sub, rs_rs, rs_rs, rs_ms, rs_ms]
      abel
    rw [e]
    exact (hb₁.rs l₃₁).sub (hb₂.rs l₃₂)
  obtain ⟨b, hb, hbx₁, hbx₂⟩ := (classes_on_two_charts hC n hW h₁ h₂ hc l₁ l₂ l₃₁ l₃₂).1 x₁ x₂
    hx₁ hx₂ h12
  refine ⟨b, hb, ?_⟩
  -- the remaining cocycle is a boundary on both charts
  let y' : Sec (J.X n) W := ms (ψ.f n) W b - y
  have hy₁ : IsBoundary (sectionsComplex J V₁) (i := n) (rs (J.X n) l₁ y') := by
    have e : rs (J.X n) l₁ y' = ms (ψ.f n) V₁ (rs (C.X n) l₁ b - x₁) +
        (ms (ψ.f n) _ x₁ - rs (J.X n) (X.basicOpen_le h₁) y) := by
      rw [rs_sub, ms_sub, rs_ms]
      abel
    rw [e]
    exact (hbx₁.ms ψ).add hb₁
  have hy₂ : IsBoundary (sectionsComplex J V₂) (i := n) (rs (J.X n) l₂ y') := by
    have e : rs (J.X n) l₂ y' = ms (ψ.f n) V₂ (rs (C.X n) l₂ b - x₂) +
        (ms (ψ.f n) _ x₂ - rs (J.X n) (X.basicOpen_le h₂) y) := by
      rw [rs_sub, ms_sub, rs_ms]
      abel
    rw [e]
    exact (hbx₂.ms ψ).add hb₂
  obtain ⟨t₁, ht₁⟩ := (isBoundary_iff_prev _).1 hy₁
  obtain ⟨t₂, ht₂⟩ := (isBoundary_iff_prev _).1 hy₂
  -- the difference of the two primitives is a cocycle one degree lower
  let k := (ComplexShape.up ℤ).prev n
  have hτ : IsCocycle (sectionsComplex J V₃) (i := k) (rs (J.X k) l₃₁ t₁ - rs (J.X k) l₃₂ t₂) := by
    apply isCocycle_of_prev
    rw [ms_sub, ← rs_ms, ← rs_ms, ht₁, ht₂, rs_rs, rs_rs, sub_self]
  obtain ⟨c, hcC, hcb⟩ := hsur V₃ aV₃ _ hτ
  obtain ⟨z₁, hz₁, z₂, hz₂, hz⟩ :=
    (classes_on_two_charts hC k hW h₁ h₂ hc l₁ l₂ l₃₁ l₃₂).2 c hcC
  let u₁ : Sec (J.X k) V₁ := t₁ - ms (ψ.f k) V₁ z₁
  let u₂ : Sec (J.X k) V₂ := t₂ - ms (ψ.f k) V₂ z₂
  have hu : IsBoundary (sectionsComplex J V₃) (i := k) (rs (J.X k) l₃₁ u₁ - rs (J.X k) l₃₂ u₂) := by
    have e : rs (J.X k) l₃₁ u₁ - rs (J.X k) l₃₂ u₂ =
        ms (ψ.f k) V₃ (c - (rs (C.X k) l₃₁ z₁ - rs (C.X k) l₃₂ z₂)) -
          (ms (ψ.f k) V₃ c - (rs (J.X k) l₃₁ t₁ - rs (J.X k) l₃₂ t₂)) := by
      rw [rs_sub, rs_sub, ms_sub, ms_sub, rs_ms, rs_ms]
      abel
    rw [e]
    exact (hz.ms ψ).sub hcb
  obtain ⟨e, he⟩ := (isBoundary_iff_prev _).1 hu
  have := hJ ((ComplexShape.up ℤ).prev k)
  obtain ⟨e', he'⟩ := rs_surjective (J.X ((ComplexShape.up ℤ).prev k)) l₃₁ e
  -- after a correction the primitives agree on the overlap, hence glue
  obtain ⟨t, htV₁, htV₂⟩ := glue_sections (J.X k) l₁ l₂ l₃₁ l₃₂ hcov hV₃.ge
    (u₁ - ms (J.d _ k) V₁ e') u₂ (by
      rw [rs_sub, rs_ms, he', he]
      abel)
  refine (isBoundary_iff_prev _).2 ⟨t, eq_of_two (J.X n) l₁ l₂ hcov _ _ ?_ ?_⟩
  · have h1 : ms (J.d k n) V₁ (ms (ψ.f k) V₁ z₁) = 0 := ms_d_of_isCocycle (hz₁.ms ψ) n
    have h2 : ms (J.d k n) V₁ (ms (J.d _ k) V₁ e') = 0 := by
      rw [← ms_comp, J.d_comp_d]
      rfl
    rw [rs_ms, htV₁, ms_sub, ms_sub, h1, h2, sub_zero, sub_zero]
    exact ht₁
  · have h1 : ms (J.d k n) V₂ (ms (ψ.f k) V₂ z₂) = 0 := ms_d_of_isCocycle (hz₂.ms ψ) n
    rw [rs_ms, htV₂, ms_sub, h1, sub_zero]
    exact ht₂

include hC in
/-- If `ψ` is a quasi-isomorphism in degree `n`, surjectivity on the cohomology of sections over
affine opens passes from the previous degree to degree `n`. -/
private theorem surjectiveAt_step (hJ : ∀ i, Injective (J.X i)) (n : ℤ) [QuasiIsoAt ψ n]
    (hsur : SurjectiveAt ψ ((ComplexShape.up ℤ).prev n)) : SurjectiveAt ψ n := by
  intro W hW y hy
  have hinj : InjectiveAt ψ n := injectiveAt_of_quasiIsoAt hC ψ n
  -- opens on which `y` comes from `C`
  let G : X.Opens → Prop := fun V => ∃ (l : V ≤ W), ∃ x : Sec (C.X n) V,
    IsCocycle (sectionsComplex C V) (i := n) x ∧
      IsBoundary (sectionsComplex J V) (i := n) (ms (ψ.f n) V x - rs (J.X n) l y)
  have hG_mono : ∀ {V V' : X.Opens}, V' ≤ V → G V → G V' := by
    rintro V V' h ⟨l, x, hx, hb⟩
    refine ⟨h.trans l, rs (C.X n) h x, hx.rs h, ?_⟩
    have e : ms (ψ.f n) V' (rs (C.X n) h x) - rs (J.X n) (h.trans l) y =
        rs (J.X n) h (ms (ψ.f n) V x - rs (J.X n) l y) := by
      rw [rs_sub, rs_ms, rs_rs]
    rw [e]
    exact hb.rs h
  have hG_add : ∀ g g' : Γ(X, W), G (X.basicOpen g) → G (X.basicOpen g') →
      G (X.basicOpen (g + g')) := by
    intro g g' hg hg'
    have aW' : IsAffineOpen (X.basicOpen (g + g')) := hW.basicOpen _
    have lW' : X.basicOpen (g + g') ≤ W := X.basicOpen_le _
    let h₁ : Γ(X, X.basicOpen (g + g')) := resHom lW' g
    let h₂ : Γ(X, X.basicOpen (g + g')) := resHom lW' g'
    have hu : IsUnit (h₁ + h₂) := by
      have h := isUnit_resHom hW (g + g')
      rwa [map_add] at h
    have hc : IsCoprime h₁ h₂ := by
      obtain ⟨w, hw⟩ := hu
      exact ⟨↑w⁻¹, ↑w⁻¹, by rw [← mul_add, ← hw, Units.inv_mul]⟩
    have k₁ : X.basicOpen h₁ ≤ X.basicOpen g := by
      rw [show X.basicOpen h₁ = _ from X.basicOpen_res g (homOfLE lW').op]
      exact inf_le_right
    have k₂ : X.basicOpen h₂ ≤ X.basicOpen g' := by
      rw [show X.basicOpen h₂ = _ from X.basicOpen_res g' (homOfLE lW').op]
      exact inf_le_right
    obtain ⟨l₁, x₁, hx₁, hb₁⟩ := hG_mono k₁ hg
    obtain ⟨l₂, x₂, hx₂, hb₂⟩ := hG_mono k₂ hg'
    obtain ⟨x, hx, hb⟩ := glue_step hC ψ hJ n hinj hsur aW' h₁ h₂ hc (rs (J.X n) lW' y) x₁ hx₁
      (by rw [rs_rs]; exact hb₁) x₂ hx₂ (by rw [rs_rs]; exact hb₂)
    exact ⟨lW', x, hx, hb⟩
  let I : Ideal Γ(X, W) :=
    { carrier := {g | G (X.basicOpen g)}
      add_mem' := fun {a b} ha hb => hG_add a b ha hb
      zero_mem' := by
        refine ⟨X.basicOpen_le _, 0, IsCocycle.zero _ _, ?_⟩
        have e : ms (ψ.f n) (X.basicOpen (0 : Γ(X, W))) 0 -
            rs (J.X n) (X.basicOpen_le 0) y = 0 := by
          apply eq_zero_of_locally
          intro p hp
          rw [X.basicOpen_zero] at hp
          exact hp.elim
        rw [e]
        exact IsBoundary.zero _ _
      smul_mem' := fun a g hg => by
        refine hG_mono ?_ hg
        change X.basicOpen (a * g) ≤ _
        rw [X.basicOpen_mul]
        exact inf_le_right }
  have htop : I = ⊤ := by
    have h1 : Ideal.span (I : Set Γ(X, W)) = ⊤ := by
      rw [← hW.iSup_basicOpen_eq_self_iff]
      apply le_antisymm
      · exact iSup_le fun a => X.basicOpen_le _
      · intro p hp
        obtain ⟨V, hV, hpV, x, hx, hb⟩ := local_epi ψ n y hy hp
        obtain ⟨g, hgV, hpg⟩ := hW.exists_basicOpen_le ⟨p, hpV⟩ hp
        have h4 : g ∈ I := hG_mono hgV ⟨hV, x, hx, hb⟩
        exact Opens.mem_iSup.2 ⟨⟨g, h4⟩, hpg⟩
    rwa [Ideal.span_eq] at h1
  have h1 : (1 : Γ(X, W)) ∈ I := htop ▸ Submodule.mem_top
  have h2 : G W := by
    have h3 : G (X.basicOpen (1 : Γ(X, W))) := h1
    rwa [X.basicOpen_one] at h3
  obtain ⟨l, x, hx, hb⟩ := h2
  refine ⟨x, hx, ?_⟩
  have e : rs (J.X n) l y = y := ConcreteCategory.congr_hom ((J.X n).presheaf.map_id (op W)) y
  rwa [e] at hb

include hC in
/-- Let `J` be a complex of injective sheaves whose section cohomology vanishes below degree `m`,
and let `ψ : C ⟶ J` be a quasi-isomorphism in degrees at least `m`. Then `ψ` is surjective on the
cohomology of sections over affine opens in every degree. -/
private theorem surjectiveAt_of_descent (hJ : ∀ i, Injective (J.X i)) (m : ℤ)
    (hψ : ∀ i, m ≤ i → QuasiIsoAt ψ i)
    (hJ0 : ∀ i, i < m → ∀ (U : X.Opens) (y : Sec (J.X i) U),
      IsCocycle (sectionsComplex J U) (i := i) y → IsBoundary (sectionsComplex J U) (i := i) y)
    (n : ℤ) : SurjectiveAt ψ n := by
  have hlow : ∀ n, n < m → SurjectiveAt ψ n := by
    intro n hn W hW y hy
    refine ⟨0, IsCocycle.zero _ _, ?_⟩
    rw [ms_zero, zero_sub]
    exact (hJ0 n hn W y hy).neg
  rcases lt_or_ge n m with hn | hn
  · exact hlow n hn
  · induction n, hn using Int.leInduction with
    | base =>
      have := hψ m le_rfl
      refine surjectiveAt_step hC ψ hJ m (hlow _ ?_)
      simp
    | succ k hk ih =>
      have := hψ (k + 1) (by lia)
      refine surjectiveAt_step hC ψ hJ (k + 1) ?_
      have e : (ComplexShape.up ℤ).prev (k + 1) = k := by simp
      rw [e]
      exact ih

end Descent

end AffineSections

/-! ### Sections of homotopy fibres and products -/

section FibreSections

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.GlobalPerfectObstructionTheory
open MathlibExt.AlgebraicGeometry.GlobalObstructionMorphisms

section Fibre

variable {X : Scheme.{0}} {K L : Complex X} (u : K ⟶ L)

open CochainComplex.HomComplex

/-- The second projection of the mapping cocone of `u` anticommutes with the differentials up to the
composition of the first projection with `u`. -/
private theorem fibre_d_snd (n k : ℤ) (h : n + -1 = k) :
    (CochainComplex.mappingCocone.snd u).v n k h ≫ L.d k n +
      (CochainComplex.mappingCocone u).d n (n + 1) ≫
        (CochainComplex.mappingCocone.snd u).v (n + 1) n (by lia) =
      -((CochainComplex.mappingCocone.fst u).f n ≫ u.f n) := by
  have h1 := CochainComplex.mappingCocone.δ_descCochain u (n := 0) (m := -1) (M := L) 0
    (Cochain.ofHom (𝟙 L)) (by lia) 1 (by lia)
  have h2 : CochainComplex.mappingCocone.descCochain u (n := 0) (m := -1) (M := L) 0
      (Cochain.ofHom (𝟙 L)) (by lia) = CochainComplex.mappingCocone.snd u := by
    ext p q hpq
    rw [← Category.id_comp ((CochainComplex.mappingCocone.descCochain u _ _ _).v p q hpq),
      ← CochainComplex.mappingCocone.id_X u p q hpq, Preadditive.add_comp, Category.assoc,
      Category.assoc, CochainComplex.mappingCocone.inl_v_descCochain_v,
      CochainComplex.mappingCocone.inr_v_descCochain_v]
    simp
  rw [h2] at h1
  have h3 := congrArg (fun z => z.v n n (add_zero n)) h1
  have h4 := δ_v (-1) 0 (by lia) (CochainComplex.mappingCocone.snd u) n n (add_zero n) k (n + 1)
    (by lia) rfl
  rw [h4] at h3
  simpa using h3

variable {u}

/-- A section of a mapping cocone with zero coordinates is zero. -/
private theorem fibre_ext {W : X.Opens} {n k : ℤ} (h : n + -1 = k)
    (s : Sec ((CochainComplex.mappingCocone u).X n) W)
    (h1 : ms ((CochainComplex.mappingCocone.fst u).f n) W s = 0)
    (h2 : ms ((CochainComplex.mappingCocone.snd u).v n k h) W s = 0) : s = 0 := by
  have e : ms (𝟙 ((CochainComplex.mappingCocone u).X n)) W s = 0 := by
    rw [← CochainComplex.mappingCocone.id_X u n k h]
    change ms ((CochainComplex.mappingCocone.inl u).v n n (add_zero n)) W
        (ms ((CochainComplex.mappingCocone.fst u).f n) W s) +
      ms ((CochainComplex.mappingCocone.inr u).1.v k n (by lia)) W
        (ms ((CochainComplex.mappingCocone.snd u).v n k h) W s) = 0
    rw [h1, h2, ms_zero, ms_zero, add_zero]
  exact e

/-- There is a section of the mapping cocone with any given coordinates. -/
private theorem fibre_mk {W : X.Opens} {n k : ℤ} (h : n + -1 = k) (a : Sec (K.X n) W)
    (b : Sec (L.X k) W) :
    ∃ s : Sec ((CochainComplex.mappingCocone u).X n) W,
      ms ((CochainComplex.mappingCocone.fst u).f n) W s = a ∧
      ms ((CochainComplex.mappingCocone.snd u).v n k h) W s = b := by
  refine ⟨ms ((CochainComplex.mappingCocone.inl u).v n n (add_zero n)) W a +
    ms ((CochainComplex.mappingCocone.inr u).1.v k n (by lia)) W b, ?_, ?_⟩
  · rw [ms_add, ← ms_comp, ← ms_comp, CochainComplex.mappingCocone.inl_v_fst_f,
      CochainComplex.mappingCocone.inr_v_fst_f]
    exact add_zero a
  · rw [ms_add, ← ms_comp, ← ms_comp, CochainComplex.mappingCocone.inl_v_snd_v,
      CochainComplex.mappingCocone.inr_v_snd_v]
    exact zero_add b

/-- The second coordinate of the differential of a section of the mapping cocone. -/
private theorem fibre_snd_d {W : X.Opens} {n k : ℤ} (h : n + -1 = k)
    (s : Sec ((CochainComplex.mappingCocone u).X n) W) :
    ms ((CochainComplex.mappingCocone.snd u).v (n + 1) n (by lia)) W
      (ms ((CochainComplex.mappingCocone u).d n (n + 1)) W s) =
    -(ms (L.d k n) W (ms ((CochainComplex.mappingCocone.snd u).v n k h) W s) +
      ms (u.f n) W (ms ((CochainComplex.mappingCocone.fst u).f n) W s)) := by
  have h1 := congrArg (fun φ => ms φ W s) (fibre_d_snd u n k h)
  have h2 : ms (L.d k n) W (ms ((CochainComplex.mappingCocone.snd u).v n k h) W s) +
      ms ((CochainComplex.mappingCocone.snd u).v (n + 1) n (by lia)) W
        (ms ((CochainComplex.mappingCocone u).d n (n + 1)) W s) =
      -(ms (u.f n) W (ms ((CochainComplex.mappingCocone.fst u).f n) W s)) := h1
  rw [neg_add, ← h2]
  abel

end Fibre

section Product

variable {X : Scheme.{0}} (J : ℕ → Complex X)

/-- Sections of a product of complexes are families of sections of the factors. -/
private theorem pi_sections (W : X.Opens) (n : ℤ) :
    (∀ t : ∀ m, Sec ((J m).X n) W, ∃ s : Sec ((∏ᶜ J).X n) W,
      ∀ m, ms ((Pi.π J m).f n) W s = t m) ∧
    (∀ s : Sec ((∏ᶜ J).X n) W, (∀ m, ms ((Pi.π J m).f n) W s = 0) → s = 0) := by
  have h1 : IsLimit (Fan.mk ((∏ᶜ J).X n) (fun m => (Pi.π J m).f n)) :=
    isLimitFanMkObjOfIsLimit (HomologicalComplex.eval X.Modules (.up ℤ) n) J _ (productIsProduct J)
  have h2 : PreservesLimitsOfSize.{0, 0} (moduleSections W) := inferInstanceAs
    (PreservesLimitsOfSize.{0, 0} (SheafOfModules.evaluation X.ringCatSheaf (op W)))
  have h3 : IsLimit (Fan.mk ((moduleSections W ⋙ forget _).obj ((∏ᶜ J).X n))
      (fun m => (moduleSections W ⋙ forget _).map ((Pi.π J m).f n))) :=
    isLimitFanMkObjOfIsLimit (moduleSections W ⋙ forget _) (fun m => (J m).X n) _ h1
  constructor
  · intro t
    let c : Fan (fun m => (moduleSections W ⋙ forget _).obj ((J m).X n)) :=
      Fan.mk PUnit (fun m => ↾fun _ => t m)
    refine ⟨h3.lift c PUnit.unit, fun m => ?_⟩
    exact ConcreteCategory.congr_hom (h3.fac c ⟨m⟩) PUnit.unit
  · intro s hs
    let f₁ : PUnit ⟶ (moduleSections W ⋙ forget _).obj ((∏ᶜ J).X n) := ↾fun _ => s
    let f₂ : PUnit ⟶ (moduleSections W ⋙ forget _).obj ((∏ᶜ J).X n) :=
      ↾fun _ => (0 : Sec ((∏ᶜ J).X n) W)
    have h4 : f₁ = f₂ := by
      refine h3.hom_ext (fun ⟨m⟩ => ?_)
      ext
      exact (hs m).trans (ms_zero ((Pi.π J m).f n) W).symm
    exact ConcreteCategory.congr_hom h4 PUnit.unit

end Product

end FibreSections

/-! ### Homotopy limits of towers -/

section HomotopyLimits

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.GlobalPerfectObstructionTheory
open MathlibExt.AlgebraicGeometry.GlobalObstructionMorphisms

section HoLim

variable {X : Scheme.{0}} {C : Complex X} (hC : LocalizesSections C) (T : Tower C)

/-- Below the lowest cohomology sheaf of a K-injective complex, cocycles of sections are boundaries.
-/
private theorem isBoundary_below {J : Complex X} (hJ : J.IsKInjective) (N : ℤ)
    (hN : CochainComplex.IsGE J N)
    (i : ℤ) (hi : i < N) (U : X.Opens) (y : Sec (J.X i) U)
    (hy : IsCocycle (sectionsComplex J U) (i := i) y) :
    IsBoundary (sectionsComplex J U) (i := i) y := by
  obtain ⟨a, b, hab⟩ := exists_contraction_below (J := J) N i hi
  refine (isBoundary_iff_prev y).2 ⟨ms a U y, ?_⟩
  have h1 : ms (𝟙 (J.X i)) U y = ms b U (ms (J.d i _) U y) + ms (J.d _ i) U (ms a U y) := by
    rw [← hab]
    rfl
  have h2 : ms (J.d i ((ComplexShape.up ℤ).next i)) U y = 0 := hy _
  rw [h2, ms_zero, zero_add] at h1
  exact h1.symm

include hC in
/-- The map to each stage of a tower is surjective on the cohomology of sections over affine opens.
-/
private theorem surjectiveAt_tower (m : ℕ) (n : ℤ) : SurjectiveAt (T.ψ m) n :=
  surjectiveAt_of_descent hC (T.ψ m) (T.injective m) (-(m : ℤ)) (T.quasiIsoAt m)
    (isBoundary_below (T.kInjective m) _ (T.isGE m)) n

include hC in
/-- The map to the stage `m` of a tower is injective on the cohomology of sections over affine opens
in degrees at least `-m`. -/
private theorem injectiveAt_tower (m : ℕ) (n : ℤ) (h : -(m : ℤ) ≤ n) : InjectiveAt (T.ψ m) n := by
  have := T.quasiIsoAt m n h
  exact injectiveAt_of_quasiIsoAt hC (T.ψ m) n

private theorem ms_p_ψ (m : ℕ) (n : ℤ) {W : X.Opens} (x : Sec (C.X n) W) :
    ms ((T.p m).f n) W (ms ((T.ψ (m + 1)).f n) W x) = ms ((T.ψ m).f n) W x := by
  rw [← ms_comp, ← HomologicalComplex.comp_f, T.comm]

include hC in
/-- A family of section cohomology classes of the stages which is compatible with the transition
maps comes from a section cohomology class of `C`. -/
private theorem exists_compatible {W : X.Opens} (hW : IsAffineOpen W) (n : ℤ)
    (y : ∀ m, Sec ((T.J m).X n) W)
    (hy : ∀ m, IsCocycle (sectionsComplex (T.J m) W) (i := n) (y m))
    (hyp : ∀ m, IsBoundary (sectionsComplex (T.J m) W) (i := n)
      (y m - ms ((T.p m).f n) W (y (m + 1)))) :
    ∃ x : Sec (C.X n) W, IsCocycle (sectionsComplex C W) (i := n) x ∧
      ∀ m, IsBoundary (sectionsComplex (T.J m) W) (i := n) (ms ((T.ψ m).f n) W x - y m) := by
  let M : ℕ := (-n).toNat
  have hM : ∀ m, M ≤ m → -(m : ℤ) ≤ n := fun m hm => by
    have h1 : -n ≤ ((-n).toNat : ℤ) := Int.self_le_toNat _
    have h2 : (M : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
    have h3 : (M : ℤ) = ((-n).toNat : ℤ) := rfl
    lia
  obtain ⟨x, hx, hb⟩ := surjectiveAt_tower hC T M n W hW (y M) (hy M)
  refine ⟨x, hx, fun m => ?_⟩
  -- upwards from the stage `M`
  have hup : ∀ m, M ≤ m → IsBoundary (sectionsComplex (T.J m) W) (i := n)
      (ms ((T.ψ m).f n) W x - y m) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact hb
    | succ m hm ih =>
      obtain ⟨x', hx', hb'⟩ := surjectiveAt_tower hC T (m + 1) n W hW (y (m + 1)) (hy (m + 1))
      have h1 : IsBoundary (sectionsComplex (T.J m) W) (i := n) (ms ((T.ψ m).f n) W (x' - x)) := by
        have e : ms ((T.ψ m).f n) W (x' - x) =
            ms ((T.p m).f n) W (ms ((T.ψ (m + 1)).f n) W x' - y (m + 1)) -
              (y m - ms ((T.p m).f n) W (y (m + 1))) - (ms ((T.ψ m).f n) W x - y m) := by
          rw [ms_sub, ms_sub, ms_p_ψ]
          abel
        rw [e]
        exact ((hb'.ms (T.p m)).sub (hyp m)).sub ih
      have h2 := injectiveAt_tower hC T m n (hM m hm) W hW _ (hx'.sub hx) h1
      have e : ms ((T.ψ (m + 1)).f n) W x - y (m + 1) =
          (ms ((T.ψ (m + 1)).f n) W x' - y (m + 1)) - ms ((T.ψ (m + 1)).f n) W (x' - x) := by
        rw [ms_sub]
        abel
      rw [e]
      exact hb'.sub (h2.ms (T.ψ (m + 1)))
  -- downwards
  have hdown : ∀ k m, m + k = M → IsBoundary (sectionsComplex (T.J m) W) (i := n)
      (ms ((T.ψ m).f n) W x - y m) := by
    intro k
    induction k with
    | zero =>
      intro m hm
      exact hup m (by lia)
    | succ k ih =>
      intro m hm
      have h1 := ih (m + 1) (by lia)
      have e : ms ((T.ψ m).f n) W x - y m =
          ms ((T.p m).f n) W (ms ((T.ψ (m + 1)).f n) W x - y (m + 1)) -
            (y m - ms ((T.p m).f n) W (y (m + 1))) := by
        rw [ms_sub, ms_p_ψ]
        abel
      rw [e]
      exact (h1.ms (T.p m)).sub (hyp m)
  rcases le_total M m with hm | hm
  · exact hup m hm
  · exact hdown (M - m) m (by lia)

include hC in
/-- The first derived limit of the section cohomology of a tower over an affine open vanishes. -/
private theorem exists_lim_one {W : X.Opens} (hW : IsAffineOpen W) (k : ℤ)
    (w : ∀ m, Sec ((T.J m).X k) W)
    (hw : ∀ m, IsCocycle (sectionsComplex (T.J m) W) (i := k) (w m)) :
    ∃ a : ∀ m, Sec ((T.J m).X k) W, (∀ m, IsCocycle (sectionsComplex (T.J m) W) (i := k) (a m)) ∧
      ∀ m, IsBoundary (sectionsComplex (T.J m) W) (i := k)
        (w m + (a m - ms ((T.p m).f k) W (a (m + 1)))) := by
  have step : ∀ m (a : {x : Sec ((T.J m).X k) W //
        IsCocycle (sectionsComplex (T.J m) W) (i := k) x}),
      ∃ a' : {x : Sec ((T.J (m + 1)).X k) W //
          IsCocycle (sectionsComplex (T.J (m + 1)) W) (i := k) x},
        IsBoundary (sectionsComplex (T.J m) W) (i := k)
          (w m + (a.1 - ms ((T.p m).f k) W a'.1)) := by
    intro m a
    obtain ⟨x, hx, hb⟩ := surjectiveAt_tower hC T m k W hW (a.1 + w m) (a.2.add (hw m))
    refine ⟨⟨ms ((T.ψ (m + 1)).f k) W x, hx.ms (T.ψ (m + 1))⟩, ?_⟩
    have e : w m + (a.1 - ms ((T.p m).f k) W (ms ((T.ψ (m + 1)).f k) W x)) =
        -(ms ((T.ψ m).f k) W x - (a.1 + w m)) := by
      rw [ms_p_ψ]
      abel
    rw [e]
    exact hb.neg
  choose f hf using step
  let a : ∀ m, {x : Sec ((T.J m).X k) W // IsCocycle (sectionsComplex (T.J m) W) (i := k) x} :=
    fun m => Nat.rec ⟨0, IsCocycle.zero _ _⟩ f m
  exact ⟨fun m => (a m).1, fun m => (a m).2, fun m => hf m (a m)⟩

/-- The identity minus the shift, on the product of the stages of a tower. -/
private def oneSubShift : ∏ᶜ T.J ⟶ ∏ᶜ T.J := 𝟙 _ - Pi.lift (fun m => Pi.π T.J (m + 1) ≫ T.p m)

private theorem oneSubShift_π (m : ℕ) :
    oneSubShift T ≫ Pi.π T.J m = Pi.π T.J m - Pi.π T.J (m + 1) ≫ T.p m := by
  rw [oneSubShift, Preadditive.sub_comp, Category.id_comp]
  congr 1
  simp

/-- The map from the complex to the product of the stages of a tower. -/
private def towerAug : C ⟶ ∏ᶜ T.J := Pi.lift T.ψ

private theorem towerAug_π (m : ℕ) : towerAug T ≫ Pi.π T.J m = T.ψ m := by simp [towerAug]

private theorem towerAug_oneSubShift : towerAug T ≫ oneSubShift T = 0 := by
  apply Pi.hom_ext
  intro m
  rw [Category.assoc, oneSubShift_π, Preadditive.comp_sub, towerAug_π, ← Category.assoc,
    towerAug_π, T.comm, sub_self, zero_comp]

/-- The homotopy limit of a tower: the mapping cocone of the identity minus the shift. -/
private abbrev holim : Complex X := CochainComplex.mappingCocone (oneSubShift T)

/-- The map from the complex to the homotopy limit of a tower. -/
private def toHolim : C ⟶ holim T :=
  CochainComplex.mappingCocone.lift (oneSubShift T) (towerAug T) 0
      (by rw [towerAug_oneSubShift]; simp)

private theorem toHolim_fst (m : ℕ) (n : ℤ) {W : X.Opens} (x : Sec (C.X n) W) :
    ms ((Pi.π T.J m).f n) W (ms ((CochainComplex.mappingCocone.fst (oneSubShift T)).f n) W
      (ms ((toHolim T).f n) W x)) = ms ((T.ψ m).f n) W x := by
  rw [← ms_comp ((toHolim T).f n), toHolim, CochainComplex.mappingCocone.lift_f_fst_f, ← ms_comp,
    ← HomologicalComplex.comp_f, towerAug_π]

private theorem toHolim_snd (n k : ℤ) (h : n + -1 = k) {W : X.Opens} (x : Sec (C.X n) W) :
    ms ((CochainComplex.mappingCocone.snd (oneSubShift T)).v n k h) W
      (ms ((toHolim T).f n) W x) = 0 := by
  rw [← ms_comp, toHolim, CochainComplex.mappingCocone.lift_f_snd_v]
  rfl

/-- The second coordinate of the differential of a section of the mapping cocone, for arbitrary
names of the degrees. -/
private theorem fibre_snd_d' {K L : Complex X} {u : K ⟶ L} {W : X.Opens} {n k l : ℤ}
    (h : n + -1 = k) (h' : k + -1 = l) (s : Sec ((CochainComplex.mappingCocone u).X k) W) :
    ms ((CochainComplex.mappingCocone.snd u).v n k h) W
      (ms ((CochainComplex.mappingCocone u).d k n) W s) =
    -(ms (L.d l k) W (ms ((CochainComplex.mappingCocone.snd u).v k l h') W s) +
      ms (u.f k) W (ms ((CochainComplex.mappingCocone.fst u).f k) W s)) := by
  obtain rfl : n = k + 1 := by lia
  exact fibre_snd_d h' s

private theorem ms_oneSubShift_π (m : ℕ) (n : ℤ) {W : X.Opens} (y : Sec ((∏ᶜ T.J).X n) W) :
    ms ((Pi.π T.J m).f n) W (ms ((oneSubShift T).f n) W y) =
      ms ((Pi.π T.J m).f n) W y - ms ((T.p m).f n) W (ms ((Pi.π T.J (m + 1)).f n) W y) := by
  rw [← ms_comp, ← HomologicalComplex.comp_f, oneSubShift_π]
  rfl

private theorem ms_f_d {C D : Complex X} (φ : C ⟶ D) (i j : ℤ) {W : X.Opens} (x : Sec (C.X i) W) :
    ms (φ.f j) W (ms (C.d i j) W x) = ms (D.d i j) W (ms (φ.f i) W x) := by
  rw [← ms_comp, ← ms_comp, HomologicalComplex.Hom.comm]

/-- The homotopy limit of a tower is K-injective. -/
private theorem holim_isKInjective : (holim T).IsKInjective := by
  have := isKInjective_pi T.J T.kInjective
  exact isKInjective_mappingCocone (oneSubShift T)

include hC in
/-- The map to the homotopy limit of a tower is a quasi-isomorphism on sections over affine opens.
-/
private theorem quasiIso_toHolim {W : X.Opens} (hW : IsAffineOpen W) :
    QuasiIso (((moduleSections W).mapHomologicalComplex (.up ℤ)).map (toHolim T)) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_elements]
  constructor
  · intro x hx hb
    let m : ℕ := (-n).toNat
    have hm : -(m : ℤ) ≤ n := by
      have h1 : -n ≤ ((-n).toNat : ℤ) := Int.self_le_toNat _
      have h3 : (m : ℤ) = ((-n).toNat : ℤ) := rfl
      lia
    obtain ⟨t, ht⟩ := (isBoundary_iff_prev (C := holim T) _).1 hb
    refine injectiveAt_tower hC T m n hm W hW x hx ((isBoundary_iff_prev _).2
      ⟨ms ((Pi.π T.J m).f _) W
        (ms ((CochainComplex.mappingCocone.fst (oneSubShift T)).f _) W t), ?_⟩)
    have ht' : ms ((holim T).d _ n) W t = ms ((toHolim T).f n) W x := ht
    rw [← toHolim_fst T m n x, ← ht', ms_f_d, ms_f_d]
  · rintro (s : Sec ((holim T).X n) W) hs
    let k : ℤ := (ComplexShape.up ℤ).prev n
    let l : ℤ := (ComplexShape.up ℤ).prev k
    have h : n + -1 = k := by simp [k]; lia
    have h' : k + -1 = l := by simp [l]; lia
    -- the coordinates of the cocycle
    let y' : Sec ((∏ᶜ T.J).X n) W := ms ((CochainComplex.mappingCocone.fst (oneSubShift T)).f n) W s
    let z' : Sec ((∏ᶜ T.J).X k) W :=
        ms ((CochainComplex.mappingCocone.snd (oneSubShift T)).v n k h) W s
    let y : ∀ m, Sec ((T.J m).X n) W := fun m => ms ((Pi.π T.J m).f n) W y'
    let z : ∀ m, Sec ((T.J m).X k) W := fun m => ms ((Pi.π T.J m).f k) W z'
    have hs' : IsCocycle (sectionsComplex (holim T) W) (i := n) s := hs
    have hy : ∀ m, IsCocycle (sectionsComplex (T.J m) W) (i := n) (y m) := fun m =>
      IsCocycle.ms (Pi.π T.J m)
          (IsCocycle.ms (CochainComplex.mappingCocone.fst (oneSubShift T)) hs')
    have hz : ∀ m, ms ((T.J m).d k n) W (z m) = -(y m - ms ((T.p m).f n) W (y (m + 1))) := by
      intro m
      have h1 := fibre_snd_d (u := oneSubShift T) h s
      have h2 : ms ((holim T).d n (n + 1)) W s = 0 := hs' _
      rw [h2, ms_zero] at h1
      have h3 : ms ((∏ᶜ T.J).d k n) W z' + ms ((oneSubShift T).f n) W y' = 0 := by
        rw [← neg_eq_zero]
        exact h1.symm
      have h4 := congrArg (ms ((Pi.π T.J m).f n) W) h3
      rw [ms_add, ms_zero, ms_f_d, ms_oneSubShift_π] at h4
      exact eq_neg_of_add_eq_zero_left h4
    obtain ⟨x, hx, hb⟩ := exists_compatible hC T hW n y hy (fun m => (isBoundary_iff_prev _).2
      ⟨-z m, by
        have h1 : ms ((T.J m).d k n) W (-z m) = -ms ((T.J m).d k n) W (z m) :=
          map_neg ((moduleSections W).map ((T.J m).d k n)).hom (z m)
        rw [h1, hz, neg_neg]⟩)
    choose t ht using fun m => (isBoundary_iff_prev _).1 (hb m)
    -- the remaining class one degree lower
    let w : ∀ m, Sec ((T.J m).X k) W := fun m => (t m - ms ((T.p m).f k) W (t (m + 1))) - z m
    have hw : ∀ m, IsCocycle (sectionsComplex (T.J m) W) (i := k) (w m) := by
      intro m
      apply isCocycle_of_prev
      have h1 : ms ((T.J m).d k n) W (t m) = ms ((T.ψ m).f n) W x - y m := ht m
      have h2 : ms ((T.J m).d k n) W (ms ((T.p m).f k) W (t (m + 1))) =
          ms ((T.ψ m).f n) W x - ms ((T.p m).f n) W (y (m + 1)) := by
        rw [← ms_f_d, ht (m + 1), ms_sub, ms_p_ψ]
      rw [ms_sub, ms_sub, h1, h2, hz]
      abel
    obtain ⟨a, ha, hab⟩ := exists_lim_one hC T hW k w hw
    choose b hb' using fun m => (isBoundary_iff_prev _).1 (hab m)
    -- the primitive on the homotopy fibre
    obtain ⟨c', hc'⟩ := (pi_sections T.J W k).1 (fun m => t m + a m)
    obtain ⟨b', hb''⟩ := (pi_sections T.J W l).1 (fun m => -b m)
    obtain ⟨τ, hτ₁, hτ₂⟩ := fibre_mk (u := oneSubShift T) h' c' b'
    refine ⟨x, hx, (isBoundary_iff_prev (C := holim T) _).2 ⟨τ, ?_⟩⟩
    change ms ((holim T).d k n) W τ = ms ((toHolim T).f n) W x - s
    rw [← sub_eq_zero]
    have hneg : ∀ {M N : X.Modules} (φ : M ⟶ N) (v : Sec M W), ms φ W (-v) = -ms φ W v :=
      fun φ v => map_neg ((moduleSections W).map φ).hom v
    apply fibre_ext h
    · apply (pi_sections T.J W n).2
      intro m
      have e1 : ms ((Pi.π T.J m).f n) W
          (ms ((CochainComplex.mappingCocone.fst (oneSubShift T)).f n) W
          (ms ((holim T).d k n) W τ)) = ms ((T.ψ m).f n) W x - y m := by
        rw [ms_f_d, ms_f_d, hτ₁, hc', ms_add, ms_d_of_isCocycle (ha m) n, add_zero]
        exact ht m
      rw [ms_sub, ms_sub, ms_sub, ms_sub, e1, toHolim_fst]
      exact sub_self _
    · apply (pi_sections T.J W k).2
      intro m
      have e1 : ms ((Pi.π T.J m).f k) W
          (ms ((CochainComplex.mappingCocone.snd (oneSubShift T)).v n k h) W
          (ms ((holim T).d k n) W τ)) = -z m := by
        rw [fibre_snd_d' h h' τ, hτ₁, hτ₂, hneg, ms_add, ms_f_d, ms_oneSubShift_π, hb'', hc', hc',
          hneg, show ms ((T.J m).d l k) W (b m) = _ from hb' m, ms_add]
        simp only [w]
        abel
      rw [ms_sub, ms_sub, ms_sub, ms_sub, e1, toHolim_snd, ms_zero, zero_sub, sub_neg_eq_add]
      exact neg_add_cancel _

end HoLim

end HomotopyLimits

end MathlibExt.AlgebraicGeometry.DerivedObstructionCochainPresentation

/-! ### The cochain presentation -/

namespace WantedExt.AlgebraicGeometry.VirtualLocalizationSources

open _root_.CategoryTheory _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry MathlibExt.HomologicalAlgebra.InjectiveSingleHom
open AlgebraicWeightBundleModels DerivedObstructionCochainPresentation
open GlobalObstructionMorphisms DerivedTwoTermObstructionModels
open GlobalPerfectObstructionTheory GlobalPOTVirtualClass
attribute [local instance] HasDerivedCategory.standard

/-- The map on complexes of sections over an open induced by a map of complexes. -/
private def sectionsMap {X : Scheme.{0}} {C D : Complex X} (φ : C ⟶ D) (U : X.Opens) :
    sectionsComplex C U ⟶ sectionsComplex D U :=
  ((moduleSections U).mapHomologicalComplex (.up ℤ)).map φ

/-- The complex of a normalized cotangent system on a scheme over `ℂ` maps to a K-injective complex
by a quasi-isomorphism which is a quasi-isomorphism on sections over every affine open. -/
private theorem exists_replacement (X : Over base) (C : CotangentNormalization X.hom) :
    ∃ (I : Complex X.left) (φ : C.complex ⟶ I), I.IsKInjective ∧ QuasiIso φ ∧
      ∀ U : X.left.Opens, IsAffineOpen U → QuasiIso (sectionsMap φ U) := by
  have hC : LocalizesSections C.complex := fun U hU g i =>
    restriction_localizesAt C hU g projective_base i
  obtain ⟨T⟩ := exists_tower C.complex
  have h := fun (U : X.left.Opens) (hU : IsAffineOpen U) => quasiIso_toHolim hC T hU
  exact ⟨holim T, toHolim T, holim_isKInjective T,
    quasiIso_of_affine (toHolim T) h, h⟩

/-- Restriction of sections is natural in the complex. -/
private theorem sectionRestriction_naturality {X : Scheme.{0}} {C D : Complex X} (φ : C ⟶ D)
    {U V : X.Opens} (h : V ≤ U) :
    sectionsMap φ U ≫ sectionRestriction D h =
      sectionRestriction C h ≫
        ((ModuleCat.restrictScalars (X.presheaf.map (homOfLE h).op).hom).mapHomologicalComplex
          (ComplexShape.up ℤ)).map (sectionsMap φ V) := by
  ext n x
  exact (ConcreteCategory.congr_hom ((φ.f n).val.naturality (homOfLE h).op) x).symm

/-- A normalized cotangent system can be transported along a map to a K-injective complex which is a
quasi-isomorphism on sections over every affine open. -/
private def replacementOf {X : Over base} (C : CotangentNormalization X.hom) (I : Complex X.left)
    (φ : C.complex ⟶ I) (hI : I.IsKInjective) (hφ : QuasiIso φ)
    (hU : ∀ U : X.left.Opens, IsAffineOpen U → QuasiIso (sectionsMap φ U)) :
    CotangentKInjectiveReplacement C where
  cotangent :=
    { complex := I
      resolution := C.resolution
      comparison := fun a => C.comparison a ≫ sectionsMap φ a.source
      comparison_quasiIso := fun a => by
        have := hU a.source a.source_affine
        infer_instance
      refinement := C.refinement
      naturality := fun a b h h' => by
        rw [Category.assoc, sectionRestriction_naturality, ← Category.assoc,
          C.naturality a b h h', Category.assoc, Functor.map_comp]
      identity := C.identity
      composition := C.composition }
  injective := hI
  map := φ
  quasiIso := hφ
  affine := fun _ => rfl
  comparison := fun _ => HEq.rfl
  affineQuasiIso := fun a => hU a.source a.source_affine

/-- Represent the given derived map, using its actual native injective replacement. -/
@[nolint defsWithUnderscore]
public def original_derived_pot_presentation (X : Over base) (P : DerivedPOT X) :
    CochainPresentation P :=
  let h := exists_replacement X P.cotangent
  let I := h.choose
  let φ : P.cotangent.complex ⟶ I := h.choose_spec.choose
  let hs := h.choose_spec.choose_spec
  let hg := have := hs.1
    DerivedCategory.Q_map_surjective_of_isKInjective (sourceComplex P.model) I
      (P.map ≫ DerivedCategory.Q.map φ)
  { replacement := replacementOf P.cotangent I φ hs.1 hs.2.1 hs.2.2
    map := (hg.choose : sourceComplex P.model ⟶ I)
    normalized := hg.choose_spec
    h0 := by
      have h1 : QuasiIso φ := hs.2.1
      have h2 := P.h0
      have h3 : DerivedCategory.Q.map hg.choose = P.map ≫ DerivedCategory.Q.map φ := hg.choose_spec
      change IsIso ((DerivedCategory.homologyFunctor X.left.Modules 0).map
        (DerivedCategory.Q.map hg.choose))
      rw [h3, Functor.map_comp]
      infer_instance
    hMinus := by
      have h1 : QuasiIso φ := hs.2.1
      have h2 := P.hMinus
      have h3 : DerivedCategory.Q.map hg.choose = P.map ≫ DerivedCategory.Q.map φ := hg.choose_spec
      change Epi ((DerivedCategory.homologyFunctor X.left.Modules (-1)).map
        (DerivedCategory.Q.map hg.choose))
      rw [h3, Functor.map_comp]
      infer_instance }

end WantedExt.AlgebraicGeometry.VirtualLocalizationSources
