/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.Internal.ContCocycle.Basic
public import MathlibExt.AlgebraicGeometry.ProEtaleCohomologyFunctoriality
public import MathlibExt.CategoryTheory.Sites.Internal.CechClass

/-!
# Čech cocycles for the first pro-étale cohomology of continuous functions

Let `M` be a topological module over a commutative ring `R` and `X` a scheme. A class of the first
pro-étale cohomology of `X` with coefficients in the sheaf of continuous functions to `M` is given
by a continuous cocycle on a weakly étale morphism `p : W ⟶ X` (`RepresentedBy`). Every class on a
quasi-compact and quasi-separated scheme is given by a cocycle on an affine covering
(`exists_representedBy`), every cocycle on a quasi-compact covering gives a class
(`exists_representedBy_of_contCocycle`), and this class vanishes exactly when the cocycle is a
coboundary (`RepresentedBy.eq_zero_iff`).
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

universe u

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
open MathlibExt.AlgebraicGeometry.ContinuousAdicCoefficients
open MathlibExt.AlgebraicGeometry.ProEtaleCohomologyFunctoriality

namespace AlgebraicGeometry.ProEtaleCechClass

section Site

variable {X : Scheme.{u}}

private instance wEqualsLocallyBijective (R : Type) [CommRing R] :
    (ProEt.topology X).WEqualsLocallyBijective (ModuleCat.{u + 1} R) := by
  let : HasLimits (ModuleCat.{u + 1} R) :=
    ModuleCat.hasLimitsOfSize.{u + 1, u + 1, u + 1, 0}
  let : PreservesColimitsOfSize.{u + 1, u + 1}
      (forget₂ (ModuleCat.{u + 1} R) AddCommGrpCat.{u + 1}) :=
    ModuleCat.forget₂PreservesColimitsOfSize.{u + 1, 0, u + 1, u + 1} R
  let : PreservesFilteredColimits (forget (ModuleCat.{u + 1} R)) :=
    comp_preservesFilteredColimits.{u + 1, u + 1}
      (forget₂ (ModuleCat.{u + 1} R) AddCommGrpCat.{u + 1})
      (forget AddCommGrpCat.{u + 1})
  let : PreservesFilteredColimitsOfSize.{u + 1, u + 1}
      (forget (ModuleCat.{u + 1} R)) := inferInstance
  infer_instance

-- A surjective quasi-compact morphism of the pro-étale site is a covering.
private lemma generate_singleton_mem {Y T : X.ProEt} (g : Y ⟶ T) [Surjective g.left]
    [QuasiCompact g.left] :
    Sieve.generate (Presieve.singleton g) ∈ ProEt.topology X T := by
  have : WeaklyEtale (g.left ≫ T.hom) := by
    rw [show g.left ≫ T.hom = Y.hom from Over.w g.hom]
    infer_instance
  have : WeaklyEtale g.left := WeaklyEtale.of_comp g.left T.hom
  apply Precoverage.generate_mem_toGrothendieck
  rw [ProEt.precoverage, Precoverage.mem_comap_iff, Presieve.map_singleton]
  exact Hom.singleton_mem_propQCPrecoverage (P := @WeaklyEtale) (f := g.left) this

variable (X) in
private lemma isIso_terminal_hom : IsIso (⊤_ X.ProEt).hom := by
  let e := (terminalIsTerminal (C := X.ProEt)).uniqueUpToIso
    (MorphismProperty.Over.mkIdTerminal (@WeaklyEtale) X)
  have he : e.hom.left ≫ 𝟙 X = (⊤_ X.ProEt).hom := Over.w e.hom.hom
  have : IsIso e.hom.left :=
    inferInstanceAs (IsIso ((ProEt.forget X ⋙ Over.forget X).map e.hom))
  rw [← he]
  have h1 : IsIso (𝟙 X) := IsIso.id X
  exact IsIso.comp_isIso (f := e.hom.left) (h := 𝟙 X)

private lemma generate_from_mem (Y : X.ProEt) [Surjective Y.hom] [QuasiCompact Y.hom] :
    Sieve.generate (Presieve.singleton ((terminalIsTerminal (C := X.ProEt)).from Y)) ∈
      ProEt.topology X (⊤_ X.ProEt) := by
  have h : ((terminalIsTerminal (C := X.ProEt)).from Y).left ≫ (⊤_ X.ProEt).hom = Y.hom :=
    Over.w ((terminalIsTerminal (C := X.ProEt)).from Y).hom
  have := isIso_terminal_hom X
  have h' : ((terminalIsTerminal (C := X.ProEt)).from Y).left = Y.hom ≫ inv (⊤_ X.ProEt).hom := by
    rw [← h, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have : Surjective ((terminalIsTerminal (C := X.ProEt)).from Y).left := by
    rw [h']; infer_instance
  have : QuasiCompact ((terminalIsTerminal (C := X.ProEt)).from Y).left := by
    rw [h']; infer_instance
  exact generate_singleton_mem _

-- A covering sieve of an object of the pro-étale site with quasi-compact underlying scheme contains
-- finitely many arrows from affine schemes that are jointly surjective.
private lemma exists_finite_affine {T : X.ProEt} [CompactSpace T.left] {S : Sieve T}
    (hS : S ∈ ProEt.topology X T) :
    ∃ (n : ℕ) (U : Fin n → X.ProEt) (f : ∀ i, U i ⟶ T),
      (∀ i, IsAffine (U i).left) ∧ (∀ i, S (f i)) ∧
        ∀ t : T.left, ∃ i, t ∈ Set.range (f i).left := by
  replace hS : S.functorPushforward (ProEt.forget X) ∈ (proetaleTopology.over X) _ :=
    (MorphismProperty.coverPreserving_comap_forget _
      proetalePrecoverage_le_precoverage_weaklyEtale).cover_preserve hS
  rw [GrothendieckTopology.mem_over_iff,
    Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition] at hS
  obtain ⟨P, hP, hPS⟩ := hS
  obtain ⟨𝒰, _, rfl⟩ := mem_propQCPrecoverage_iff_exists_quasiCompactCover.1 hP
  obtain ⟨n, a, V, hV, hVU⟩ := QuasiCompactCover.exists_isAffineOpen_of_isCompact
    𝒰.toPreZeroHypercover (U := ⊤) (isCompact_univ (X := T.left))
  have h1 (i : Fin n) : ∃ (Z : X.ProEt) (g : Z ⟶ T) (h : 𝒰.X (a i) ⟶ Z.left),
      S g ∧ h ≫ g.left = 𝒰.f (a i) := by
    have := hPS _ _ (Presieve.ofArrows.mk (a i))
    rw [Sieve.overEquiv_iff] at this
    obtain ⟨Z, g, h, hg, hh⟩ := this
    exact ⟨Z, g, h.left, hg, congrArg (fun f ↦ f.left) hh.symm⟩
  choose Z g h hg hh using h1
  have hw (i : Fin n) : WeaklyEtale (𝒰.f (a i)) := 𝒰.map_prop (a i)
  have hf (i : Fin n) : WeaklyEtale ((V i).ι ≫ 𝒰.f (a i) ≫ T.hom) := inferInstance
  refine ⟨n, fun i ↦ ProEt.mk ((V i).ι ≫ 𝒰.f (a i) ≫ T.hom),
    fun i ↦ MorphismProperty.Over.homMk ((V i).ι ≫ 𝒰.f (a i)) (by simp), fun i ↦ hV i, fun i ↦ ?_,
    fun t ↦ ?_⟩
  · have h2 : (MorphismProperty.Over.homMk ((V i).ι ≫ 𝒰.f (a i)) (by simp) :
        ProEt.mk ((V i).ι ≫ 𝒰.f (a i) ≫ T.hom) ⟶ T) =
        (MorphismProperty.Over.homMk ((V i).ι ≫ h i) (by
          have : (g i).left ≫ T.hom = (Z i).hom := Over.w (g i).hom
          change ((V i).ι ≫ h i) ≫ (Z i).hom = (V i).ι ≫ 𝒰.f (a i) ≫ T.hom
          rw [← this, Category.assoc, reassoc_of% (hh i)])) ≫ g i := by
      apply MorphismProperty.Over.Hom.ext
      change (V i).ι ≫ 𝒰.f (a i) = ((V i).ι ≫ h i) ≫ (g i).left
      rw [Category.assoc, hh]
    exact (congrArg (fun f ↦ S.arrows f) h2).mpr (S.downward_closed (hg i) _)
  · have ht : t ∈ ⋃ i, 𝒰.f (a i) '' (V i) := hVU ▸ (Set.mem_univ t)
    obtain ⟨i, x, hx, rfl⟩ := Set.mem_iUnion.1 ht
    exact ⟨i, ⟨x, hx⟩, rfl⟩

-- The disjoint union of a finite family of objects of the pro-étale site.
private noncomputable def sigmaObj {n : ℕ} (U : Fin n → X.ProEt) : X.ProEt :=
  have : WeaklyEtale (Sigma.desc fun i ↦ (U i).hom) :=
    IsZariskiLocalAtSource.sigmaDesc (P := @WeaklyEtale) fun i ↦ (U i).prop
  ProEt.mk (Sigma.desc fun i ↦ (U i).hom)

private noncomputable def sigmaMap {n : ℕ} (U : Fin n → X.ProEt) (i : Fin n) : U i ⟶ sigmaObj U :=
  MorphismProperty.Over.homMk (Sigma.ι (fun i ↦ (U i).left) i) (Sigma.ι_comp_desc _ _)

private lemma ofArrows_sigmaMap_mem {n : ℕ} (U : Fin n → X.ProEt) :
    Presieve.ofArrows U (sigmaMap U) ∈ ProEt.precoverage X (sigmaObj U) := by
  rw [ProEt.precoverage, Precoverage.mem_comap_iff, Presieve.map_ofArrows]
  apply zariskiPrecoverage_le_propQCPrecoverage
  exact (sigmaOpenCover (fun i ↦ (U i).left)).mem₀

private lemma existsUnique_glue {R : Type} [CommRing R]
    (F : Sheaf (ProEt.topology X) (ModuleCat.{u + 1} R)) {n : ℕ}
    (U : Fin n → X.ProEt) (s : ∀ i, F.obj.obj (op (U i))) :
    ∃! t : F.obj.obj (op (sigmaObj U)), ∀ i, Sheaf.res F (sigmaMap U i) t = s i := by
  have h₁ := (isSheaf_iff_isSheaf_of_type _ _).1
    ((sheafCompose (ProEt.topology X) (forget _)).obj F).property
  have h₂ := h₁.isSheafFor_of_mem_precoverage (ofArrows_sigmaMap_mem U)
  rw [Presieve.isSheafFor_arrows_iff] at h₂
  refine h₂ s fun i j Z a b hab ↦ ?_
  have hab' : a.left ≫ Sigma.ι (fun i ↦ (U i).left) i = b.left ≫ Sigma.ι (fun i ↦ (U i).left) j :=
    congrArg (fun f ↦ f.left) hab
  rcases eq_or_ne i j with rfl | hij
  · have : a = b := by
      apply MorphismProperty.Over.Hom.ext
      exact (cancel_mono (Sigma.ι (fun i ↦ (U i).left) i)).1 hab'
    rw [this]
  · have : IsEmpty Z.left := isEmpty_of_commSq_sigmaι_of_ne ⟨hab'⟩ hij
    have h₃ := h₁ _ (ProEt.bot_mem_topology Z)
    exact (h₃.isSeparatedFor).ext fun Y f hf ↦ hf.elim

-- The product of an object of the pro-étale site with itself.
private noncomputable def square (Y : X.ProEt) : X.ProEt :=
  ProEt.mk (pullback.fst Y.hom Y.hom ≫ Y.hom)

private noncomputable def squareFst (Y : X.ProEt) : square Y ⟶ Y :=
  MorphismProperty.Over.homMk (pullback.fst Y.hom Y.hom)

private noncomputable def squareSnd (Y : X.ProEt) : square Y ⟶ Y :=
  MorphismProperty.Over.homMk (pullback.snd Y.hom Y.hom) pullback.condition.symm

end Site

variable (R : Type) [CommRing R] (M : Type (u + 1)) [TopologicalSpace M] [AddCommGroup M]
  [Module R M] [IsTopologicalAddGroup M] [ContinuousConstSMul R M] {X X' : Scheme.{u}}

-- The first pro-étale cohomology of a scheme `X` with coefficients in the sheaf of continuous
-- functions to a topological module `M` over a commutative ring `R`.
abbrev H1 (X : Scheme.{u}) := Cohomology R X (continuousModuleSheaf R M X) 1

-- Let `M` be a topological module over a commutative ring `R`, and `Y` an object of the pro-étale
-- site of a scheme `X`. The class `x` of the first pro-étale cohomology of `X` with coefficients in
-- the continuous functions to `M` is given on `Y` by the values of the cocycle `c` for `Y ⟶ X`, in
-- the sense of `CategoryTheory.Sheaf.Rep`.
def Represents (x : H1 R M X) (Y : X.ProEt) (c : ContCocycle Y.hom M) : Prop :=
  Sheaf.Rep (terminalIsTerminal (C := X.ProEt)) x Y
    fun _ a b ↦ (c.val a.left b.left ((Over.w a.hom).trans (Over.w b.hom).symm) : C(_, M))

variable {R M} in
-- The sections giving a class form a cocycle.
private lemma exists_represents_of_rep {x : H1 R M X} {Y : X.ProEt}
    {c : Sheaf.Cochain (continuousModuleSheaf R M X) Y}
    (h : Sheaf.Rep (terminalIsTerminal (C := X.ProEt)) x Y c) :
    ∃ c' : ContCocycle Y.hom M, Represents R M x Y c' := by
  let φ : C((pullback Y.hom Y.hom : Scheme.{u}), M) := c (squareFst Y) (squareSnd Y)
  have key {Z : X.ProEt} (a b : Z ⟶ Y) (hab : a.left ≫ Y.hom = b.left ≫ Y.hom) :
      (c a b : C(Z.left, M)) = φ.comp (pullback.lift a.left b.left hab).base.hom := by
    let t : Z ⟶ square Y := MorphismProperty.Over.homMk (pullback.lift a.left b.left hab) (by
      change pullback.lift a.left b.left hab ≫ pullback.fst Y.hom Y.hom ≫ Y.hom = Z.hom
      rw [pullback.lift_fst_assoc]
      exact Over.w a.hom)
    have ha : t ≫ squareFst Y = a := MorphismProperty.Over.Hom.ext (pullback.lift_fst _ _ _)
    have hb : t ≫ squareSnd Y = b := MorphismProperty.Over.Hom.ext (pullback.lift_snd _ _ _)
    have := h.natural t (squareFst Y) (squareSnd Y)
    rw [ha, hb] at this
    exact this
  refine ⟨ContCocycle.ofUniversal φ fun Z a b d hab hbd ↦ ?_, ?_⟩
  · let Q : X.ProEt := ProEt.mk (pullback.fst (square Y).hom Y.hom ≫ (square Y).hom)
    let q₁₂ : Q ⟶ square Y := MorphismProperty.Over.homMk (pullback.fst (square Y).hom Y.hom)
    let q₃ : Q ⟶ Y := MorphismProperty.Over.homMk (pullback.snd (square Y).hom Y.hom)
      pullback.condition.symm
    have hq (a b : Q ⟶ Y) : a.left ≫ Y.hom = b.left ≫ Y.hom :=
      (Over.w a.hom).trans (Over.w b.hom).symm
    have h1 := h.additive (q₁₂ ≫ squareFst Y) (q₁₂ ≫ squareSnd Y) q₃
    have h2 := congrArg₂ HAdd.hAdd (key (q₁₂ ≫ squareFst Y) (q₁₂ ≫ squareSnd Y) (hq _ _))
      (key (q₁₂ ≫ squareSnd Y) q₃ (hq _ _))
    have h3 := (h2.symm.trans h1).trans (key (q₁₂ ≫ squareFst Y) q₃ (hq _ _))
    let τ : Z ⟶ Q.left := pullback.lift (pullback.lift a b hab) d (by
      change pullback.lift a b hab ≫ pullback.fst Y.hom Y.hom ≫ Y.hom = _
      rw [pullback.lift_fst_assoc, hab, hbd])
    have h4 := congrArg (fun ψ : C(Q.left, M) ↦ ψ.comp τ.base.hom) h3
    have τ₁ : τ ≫ (q₁₂ ≫ squareFst Y).left = a := by
      change τ ≫ pullback.fst (square Y).hom Y.hom ≫ pullback.fst Y.hom Y.hom = a
      rw [pullback.lift_fst_assoc, pullback.lift_fst]
    have τ₂ : τ ≫ (q₁₂ ≫ squareSnd Y).left = b := by
      change τ ≫ pullback.fst (square Y).hom Y.hom ≫ pullback.snd Y.hom Y.hom = b
      rw [pullback.lift_fst_assoc, pullback.lift_snd]
    have τ₃ : τ ≫ q₃.left = d := pullback.lift_snd _ _ _
    have key' {u v : Q ⟶ Y} {u' v' : Z ⟶ Y.left} (hu : τ ≫ u.left = u') (hv : τ ≫ v.left = v')
        (huv : u' ≫ Y.hom = v' ≫ Y.hom) :
        (φ.comp (pullback.lift u.left v.left (hq u v)).base.hom).comp τ.base.hom =
          φ.comp (pullback.lift u' v' huv).base.hom := by
      have : pullback.lift u' v' huv = τ ≫ pullback.lift u.left v.left (hq u v) := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, hu]
        · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, hv]
      rw [this]
      rfl
    rw [← key' τ₁ τ₂, ← key' τ₂ τ₃, ← key' τ₁ τ₃]
    exact h4
  · exact h.congr fun Z a b ↦ key a b _

-- Every class is given by a cocycle on an affine covering.
private theorem exists_represents [CompactSpace X] (x : H1 R M X) :
    ∃ (Y : X.ProEt) (c : ContCocycle Y.hom M), IsAffine Y.left ∧ Surjective Y.hom ∧
      Represents R M x Y c := by
  obtain ⟨q, hq⟩ := Sheaf.exists_section_forall_exists_rep
    (hT := terminalIsTerminal (C := X.ProEt)) x
  obtain ⟨S, hS, hS'⟩ := Sheaf.exists_sieve_forall_exists_lift (continuousModuleSheaf R M X) q
  have := isIso_terminal_hom X
  have : CompactSpace (⊤_ X.ProEt).left := by
    let e : (⊤_ X.ProEt).left ≅ X := asIso (⊤_ X.ProEt).hom
    exact (Scheme.homeoOfIso e).symm.compactSpace
  obtain ⟨n, U, f, hU, hf, hf'⟩ := exists_finite_affine hS
  choose i hi using fun j ↦ hS' (f j) (hf j)
  obtain ⟨i₀, hi₀, -⟩ := existsUnique_glue _ U i
  obtain ⟨c, hc⟩ := hq i₀ (by
    refine (existsUnique_glue _ U fun j ↦ Sheaf.res _ (f j) q).unique (fun j ↦ ?_) (fun j ↦ ?_)
    · refine (NatTrans.naturality_apply _ (sigmaMap U j).op i₀).symm.trans ?_
      exact (congrArg _ (hi₀ j)).trans (hi j)
    · rw [← (terminalIsTerminal (C := X.ProEt)).hom_ext (sigmaMap U j ≫ _) (f j)]
      exact (ConcreteCategory.congr_hom (Functor.map_comp _ _ (sigmaMap U j).op) q).symm)
  obtain ⟨c', hc'⟩ := exists_represents_of_rep hc
  refine ⟨sigmaObj U, c', ?_, ⟨fun x ↦ ?_⟩, hc'⟩
  · exact inferInstanceAs (IsAffine (∐ fun j ↦ (U j).left))
  · obtain ⟨t, rfl⟩ := (⊤_ X.ProEt).hom.surjective x
    obtain ⟨j, u, rfl⟩ := hf' t
    have h₁ : (sigmaMap U j).left ≫ (sigmaObj U).hom = (U j).hom := Over.w (sigmaMap U j).hom
    have h₂ : (f j).left ≫ (⊤_ X.ProEt).hom = (U j).hom := Over.w (f j).hom
    refine ⟨(sigmaMap U j).left u, ?_⟩
    exact congrArg (fun φ : (U j).left ⟶ X ↦ φ u) (h₁.trans h₂.symm)

variable {M} in
omit [Module R M] [ContinuousConstSMul R M] in
private lemma val_comp_baseChange_map {Y Z : X.ProEt} (c : ContCocycle Y.hom M) (b : Z ⟶ Y)
    (h : (pullback.fst Z.hom Y.hom ≫ b.left) ≫ Y.hom = pullback.snd Z.hom Y.hom ≫ Y.hom) :
    (c.val (pullback.fst Y.hom Y.hom) (pullback.snd Y.hom Y.hom) pullback.condition).comp
      (((baseChange Y.hom).map b).left : pullback Z.hom Y.hom ⟶ pullback Y.hom Y.hom).base.hom =
    c.val (pullback.fst Z.hom Y.hom ≫ b.left) (pullback.snd Z.hom Y.hom) h := by
  have h1 : (((baseChange Y.hom).map b).left : pullback Z.hom Y.hom ⟶ pullback Y.hom Y.hom) ≫
      pullback.fst Y.hom Y.hom = pullback.fst Z.hom Y.hom ≫ b.left := pullback.lift_fst _ _ _
  have h2 : (((baseChange Y.hom).map b).left : pullback Z.hom Y.hom ⟶ pullback Y.hom Y.hom) ≫
      pullback.snd Y.hom Y.hom = pullback.snd Z.hom Y.hom := pullback.lift_snd _ _ _
  rw [← c.val_comp _ _ _ _ (by rw [h1, h2, h])]
  exact c.val_congr h1 h2 _ _

omit [Module R M] [ContinuousConstSMul R M] in
variable {M} in
private lemma val_sub_aux {Y Z : X.ProEt} (c : ContCocycle Y.hom M) (a b : Z ⟶ Y)
    (h : a.left ≫ Y.hom = b.left ≫ Y.hom)
    (ha : (pullback.fst Z.hom Y.hom ≫ a.left) ≫ Y.hom = pullback.snd Z.hom Y.hom ≫ Y.hom)
    (hb : (pullback.fst Z.hom Y.hom ≫ b.left) ≫ Y.hom = pullback.snd Z.hom Y.hom ≫ Y.hom) :
    - c.val (pullback.fst Z.hom Y.hom ≫ b.left) (pullback.snd Z.hom Y.hom) hb -
      - c.val (pullback.fst Z.hom Y.hom ≫ a.left) (pullback.snd Z.hom Y.hom) ha =
    (c.val a.left b.left h).comp (pullback.fst Z.hom Y.hom).base.hom := by
  rw [← c.val_comp _ _ _ h (by rw [ha, hb]), ← c.val_add _ _ _ (ha.trans hb.symm) hb]
  abel

-- Every cocycle on a covering gives a class.
private theorem exists_class (Y : X.ProEt) [Surjective Y.hom] [QuasiCompact Y.hom]
    (c : ContCocycle Y.hom M) : ∃ x, Represents R M x Y c := by
  let A : CoefficientSheaf X R := (pushforward R Y.hom).obj (continuousModuleSheaf R M Y.left)
  let η : continuousModuleSheaf R M X ⟶ A := coefficientPushforward R M Y.hom
  have : Mono η := by
    refine ⟨fun {F} g h hgh ↦ ?_⟩
    apply ObjectProperty.hom_ext
    ext U s
    have hfg : ((g.hom.app U).hom s : C(U.unop.left, M)).comp
        (pullback.fst U.unop.hom Y.hom).base.hom =
        ((h.hom.app U).hom s : C(U.unop.left, M)).comp
          (pullback.fst U.unop.hom Y.hom).base.hom :=
      congrArg (fun φ : F ⟶ A ↦ (φ.hom.app U).hom s) hgh
    exact (ContinuousMap.cancel_right (pullback.fst U.unop.hom Y.hom).surjective).1 hfg
  let i : C((pullback Y.hom Y.hom : Scheme.{u}), M) :=
    - c.val (pullback.fst Y.hom Y.hom) (pullback.snd Y.hom Y.hom) pullback.condition
  refine Sheaf.exists_rep_of_mono (hT := terminalIsTerminal (C := X.ProEt)) η
    (generate_from_mem Y) (i : A.obj.obj (op Y)) fun Z a b ↦ ?_
  have hw (b : Z ⟶ Y) : (pullback.fst Z.hom Y.hom ≫ b.left) ≫ Y.hom =
      pullback.snd Z.hom Y.hom ≫ Y.hom := by
    rw [Category.assoc, ← pullback.condition]
    congr 1
    exact Over.w b.hom
  have key (b : Z ⟶ Y) : (Sheaf.res A b (i : A.obj.obj (op Y)) :
      C((pullback Z.hom Y.hom : Scheme.{u}), M)) =
      - c.val (pullback.fst Z.hom Y.hom ≫ b.left) (pullback.snd Z.hom Y.hom) (hw b) :=
    congrArg Neg.neg (val_comp_baseChange_map c b (hw b))
  change (Sheaf.res A b (i : A.obj.obj (op Y)) : C((pullback Z.hom Y.hom : Scheme.{u}), M)) -
    (Sheaf.res A a (i : A.obj.obj (op Y)) : C((pullback Z.hom Y.hom : Scheme.{u}), M)) =
    (c.val a.left b.left _).comp (pullback.fst Z.hom Y.hom).base.hom
  rw [key, key]
  exact val_sub_aux c a b _ (hw a) (hw b)

variable {R M}

private theorem Represents.unique {x x' : H1 R M X} {Y : X.ProEt} [Surjective Y.hom]
    [QuasiCompact Y.hom] {c : ContCocycle Y.hom M} (h : Represents R M x Y c)
    (h' : Represents R M x' Y c) : x = x' := by
  unfold Represents at h h'
  exact Sheaf.Rep.unique (C := X.ProEt) (J := ProEt.topology X)
    (hT := terminalIsTerminal (C := X.ProEt)) (F := continuousModuleSheaf R M X) h h'
    (generate_from_mem Y)

private theorem Represents.eq_zero_iff {x : H1 R M X} {Y : X.ProEt} [Surjective Y.hom]
    [QuasiCompact Y.hom] {c : ContCocycle Y.hom M} (h : Represents R M x Y c) :
    x = 0 ↔ c.IsCoboundary := by
  unfold Represents at h
  constructor
  · rintro rfl
    obtain ⟨f, hf⟩ := Sheaf.Rep.exists_of_eq_zero h
    let Z : X.ProEt := ProEt.mk (pullback.fst Y.hom Y.hom ≫ Y.hom)
    let a : Z ⟶ Y := MorphismProperty.Over.homMk (pullback.fst Y.hom Y.hom)
    let b : Z ⟶ Y := MorphismProperty.Over.homMk (pullback.snd Y.hom Y.hom)
      pullback.condition.symm
    exact ⟨(f : C(Y.left, M)), ContCocycle.HasPrimitive.of_universal (hf a b)⟩
  · rintro ⟨f, hf⟩
    exact Sheaf.Rep.eq_zero (C := X.ProEt) (J := ProEt.topology X)
      (hT := terminalIsTerminal (C := X.ProEt)) (F := continuousModuleSheaf R M X) h
      (generate_from_mem Y) (f : C(Y.left, M)) fun Z a b ↦ hf a.left b.left _

variable (R M) in
private lemma onSections_unitSection (f : X' ⟶ X) (Z : X.ProEt) (s : C(Z.left, M)) :
    (Sheaf.onSections (coefficientPullback R M f) ((baseChange f).obj Z)
      (Sheaf.unitSection (pullbackAdjunction R f) (continuousModuleSheaf R M X) Z s) :
        C((Limits.pullback Z.hom f : Scheme.{u}), M)) = s.comp (pullback.fst Z.hom f).base.hom := by
  have h : (pullbackAdjunction R f).unit.app (continuousModuleSheaf R M X) ≫
      (pushforward R f).map (coefficientPullback R M f) = coefficientPushforward R M f :=
    ((pullbackAdjunction R f).homEquiv_unit _ _ _).symm.trans (Equiv.apply_symm_apply _ _)
  exact congrArg (fun φ : continuousModuleSheaf R M X ⟶
    (pushforward R f).obj (continuousModuleSheaf R M X') ↦ (Sheaf.onSections φ Z s)) h

private theorem Represents.pullback_aux {x : H1 R M X} {Y : X.ProEt} {c : ContCocycle Y.hom M}
    (h : Represents R M x Y c) (f : X' ⟶ X) :
    Sheaf.Rep (IsTerminal.isTerminalObj (baseChange f) _ (terminalIsTerminal (C := X.ProEt)))
      (continuousCohomologyPullback R M f 1 x) ((baseChange f).obj Y)
      fun _ a b ↦ ((c.comap (pullback.fst Y.hom f) f pullback.condition.symm).val a.left b.left
        ((Over.w a.hom).trans (Over.w b.hom).symm) : C(_, M)) := by
  unfold Represents at h
  refine Sheaf.Rep.map
    (hT' := IsTerminal.isTerminalObj (baseChange f) _ (terminalIsTerminal (C := X.ProEt)))
    (pullbackAdjunction R f) (coefficientPullback R M f) h ?_
  intro Z' a b
  have ha : a.left ≫ pullback.snd Y.hom f = Z'.hom := Over.w a.hom
  have hb : b.left ≫ pullback.snd Y.hom f = Z'.hom := Over.w b.hom
  have hab : (a.left ≫ pullback.fst Y.hom f) ≫ Y.hom = (b.left ≫ pullback.fst Y.hom f) ≫ Y.hom := by
    rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% ha, reassoc_of% hb]
  let g₀ : Z'.left ⟶ Limits.pullback (square Y).hom f :=
    pullback.lift (pullback.lift (a.left ≫ pullback.fst Y.hom f) (b.left ≫ pullback.fst Y.hom f)
      hab) Z'.hom (by
        change pullback.lift _ _ hab ≫ pullback.fst Y.hom Y.hom ≫ Y.hom = _
        rw [pullback.lift_fst_assoc, Category.assoc, pullback.condition, reassoc_of% ha])
  let g : Z' ⟶ (baseChange f).obj (square Y) :=
    MorphismProperty.Over.homMk g₀ (pullback.lift_snd _ _ _)
  refine ⟨square Y, squareFst Y, squareSnd Y, g, ?_, ?_, ?_⟩
  · apply MorphismProperty.Over.Hom.ext
    apply pullback.hom_ext
    · have h1 : ((baseChange f).map (squareFst Y)).left ≫ pullback.fst Y.hom f =
          pullback.fst (square Y).hom f ≫ pullback.fst Y.hom Y.hom := pullback.lift_fst _ _ _
      change (g₀ ≫ ((baseChange f).map (squareFst Y)).left) ≫ pullback.fst Y.hom f = _
      rw [Category.assoc, h1, pullback.lift_fst_assoc, pullback.lift_fst]
    · exact (Over.w (g ≫ (baseChange f).map (squareFst Y)).hom).trans ha.symm
  · apply MorphismProperty.Over.Hom.ext
    apply pullback.hom_ext
    · have h1 : ((baseChange f).map (squareSnd Y)).left ≫ pullback.fst Y.hom f =
          pullback.fst (square Y).hom f ≫ pullback.snd Y.hom Y.hom := pullback.lift_fst _ _ _
      change (g₀ ≫ ((baseChange f).map (squareSnd Y)).left) ≫ pullback.fst Y.hom f = _
      rw [Category.assoc, h1, pullback.lift_fst_assoc, pullback.lift_snd]
    · exact (Over.w (g ≫ (baseChange f).map (squareSnd Y)).hom).trans hb.symm
  · have h1 := onSections_unitSection R M f (square Y)
      (c.val (squareFst Y).left (squareSnd Y).left pullback.condition)
    have h2 : c.val (a.left ≫ pullback.fst Y.hom f) (b.left ≫ pullback.fst Y.hom f) hab =
        ((c.val (squareFst Y).left (squareSnd Y).left pullback.condition).comp
          (pullback.fst (square Y).hom f).base.hom).comp g₀.base.hom := by
      have h3 : (g₀ ≫ pullback.fst (square Y).hom f) ≫ (squareFst Y).left =
          a.left ≫ pullback.fst Y.hom f := by
        rw [pullback.lift_fst]; exact pullback.lift_fst _ _ _
      have h4 : (g₀ ≫ pullback.fst (square Y).hom f) ≫ (squareSnd Y).left =
          b.left ≫ pullback.fst Y.hom f := by
        rw [pullback.lift_fst]; exact pullback.lift_snd _ _ _
      refine (c.val_congr h3.symm h4.symm _ (by rw [h3, h4, hab])).trans ?_
      exact c.val_comp _ _ _ _ _
    refine h2.trans ?_
    rw [← h1]
    rfl

-- The inverse image of a class is given by the pullback of the cocycle.
private theorem Represents.pullback {x : H1 R M X} {Y : X.ProEt} {c : ContCocycle Y.hom M}
    (h : Represents R M x Y c) (f : X' ⟶ X) (Y' : X'.ProEt) (g : Y'.left ⟶ Y.left)
    (w : Y'.hom ≫ f = g ≫ Y.hom) :
    Represents R M (continuousCohomologyPullback R M f 1 x) Y' (c.comap g f w) := by
  have h1 := (h.pullback_aux f).terminal (terminalIsTerminal (C := X'.ProEt))
  let r : Y' ⟶ (baseChange f).obj Y :=
    MorphismProperty.Over.homMk (pullback.lift g Y'.hom w.symm) (pullback.lift_snd _ _ _)
  have h2 := h1.res r
  unfold Represents
  refine h2.congr fun Z a b ↦ ?_
  have h3 (a : Z ⟶ Y') : (a ≫ r).left ≫ pullback.fst Y.hom f = a.left ≫ g := by
    change (a.left ≫ pullback.lift g Y'.hom w.symm) ≫ _ = _
    rw [Category.assoc, pullback.lift_fst]
  exact c.val_congr (h3 a) (h3 b) _ _

/-! ### Classes given by cocycles on a weakly étale covering -/

section RepresentedBy

variable {W : Scheme.{u}}

variable (R) in
-- Let `M` be a topological module over a commutative ring `R`, `p : W ⟶ X` a weakly étale morphism
-- and `c` a cocycle for `p` with values in `M`. The class `x` of the first pro-étale cohomology of
-- `X` with coefficients in the continuous functions to `M` is given by `c`. This means that, for an
-- embedding of the sheaf `F` of continuous functions to `M` in an injective sheaf `I`, the class
-- `x` is the image of a global section of `I/F` that lifts to a section `i` of `I` over `W` with
-- `b^* i - a^* i = c a b` for all morphisms `a b : Z ⟶ W` over `X` from an object `Z` of the
-- pro-étale site of `X`.
def RepresentedBy (x : H1 R M X) (p : W ⟶ X) [WeaklyEtale p] (c : ContCocycle p M) : Prop :=
  Represents R M x (ProEt.mk p) c

-- Let `M` be a topological module over a commutative ring. Every class of the first pro-étale
-- cohomology of a quasi-compact and quasi-separated scheme `X` with coefficients in the continuous
-- functions to `M` is given by a cocycle for a weakly étale, surjective and quasi-compact morphism
-- from an affine scheme to `X`.
theorem exists_representedBy [CompactSpace X] [QuasiSeparatedSpace X] (x : H1 R M X) :
    ∃ (W : Scheme.{u}) (p : W ⟶ X) (_ : WeaklyEtale p) (_ : IsAffine W) (_ : Surjective p)
      (_ : QuasiCompact p) (c : ContCocycle p M), RepresentedBy R x p c := by
  obtain ⟨Y, c, hY, hY', hc⟩ := exists_represents R M x
  let p : Y.left ⟶ X := Y.hom
  have hp : WeaklyEtale p := Y.prop
  exact ⟨Y.left, p, hp, hY, hY', quasiCompact_of_compactSpace p, c, hc⟩

-- Let `M` be a topological module over a commutative ring. Every cocycle with values in `M` for a
-- weakly étale, surjective and quasi-compact morphism to a scheme `X` gives a class of the first
-- pro-étale cohomology of `X` with coefficients in the continuous functions to `M`.
theorem exists_representedBy_of_contCocycle (R : Type) [CommRing R] [Module R M]
    [ContinuousConstSMul R M] (p : W ⟶ X) [WeaklyEtale p] [Surjective p] [QuasiCompact p]
    (c : ContCocycle p M) : ∃ x : H1 R M X, RepresentedBy R x p c :=
  have : Surjective (ProEt.mk p).hom := ‹Surjective p›
  have : QuasiCompact (ProEt.mk p).hom := ‹QuasiCompact p›
  exists_class R M (ProEt.mk p) c

variable {p : W ⟶ X} [WeaklyEtale p] {c : ContCocycle p M}

-- Let `M` be a topological module over a commutative ring. Two classes of the first pro-étale
-- cohomology of a scheme `X` with coefficients in the continuous functions to `M` that are given by
-- the same cocycle for a weakly étale, surjective and quasi-compact morphism to `X` are equal.
theorem RepresentedBy.unique [Surjective p] [QuasiCompact p] {x x' : H1 R M X}
    (h : RepresentedBy R x p c) (h' : RepresentedBy R x' p c) : x = x' :=
  have : Surjective (ProEt.mk p).hom := ‹Surjective p›
  have : QuasiCompact (ProEt.mk p).hom := ‹QuasiCompact p›
  Represents.unique h h'

-- Let `M` be a topological module over a commutative ring. A class of the first pro-étale
-- cohomology of a scheme `X` with coefficients in the continuous functions to `M` that is given by
-- a cocycle for a weakly étale, surjective and quasi-compact morphism to `X` vanishes exactly when
-- the cocycle is a coboundary.
theorem RepresentedBy.eq_zero_iff [Surjective p] [QuasiCompact p] {x : H1 R M X}
    (h : RepresentedBy R x p c) : x = 0 ↔ c.IsCoboundary :=
  have : Surjective (ProEt.mk p).hom := ‹Surjective p›
  have : QuasiCompact (ProEt.mk p).hom := ‹QuasiCompact p›
  Represents.eq_zero_iff h

-- Let `M` be a topological module over a commutative ring, and let the weakly étale morphisms
-- `p : W ⟶ X` and `p' : W' ⟶ X'` form a commutative square with `g : W' ⟶ W` and `f : X' ⟶ X`. If a
-- class of the first pro-étale cohomology of `X` with coefficients in the continuous functions to
-- `M` is given by a cocycle for `p`, its inverse image along `f` is given by the pullback of this
-- cocycle to `p'`.
theorem RepresentedBy.pullback {x : H1 R M X} (h : RepresentedBy R x p c) (f : X' ⟶ X)
    {W' : Scheme.{u}} (p' : W' ⟶ X') [WeaklyEtale p'] (g : W' ⟶ W) (w : p' ≫ f = g ≫ p) :
    RepresentedBy R (continuousCohomologyPullback R M f 1 x) p' (c.comap g f w) :=
  Represents.pullback h f (ProEt.mk p') g w

theorem RepresentedBy.add {x x' : H1 R M X} {c' c'' : ContCocycle p M}
    (h : RepresentedBy R x p c) (h' : RepresentedBy R x' p c')
    (hc : ∀ {Z : Scheme.{u}} (a b : Z ⟶ W) (h : a ≫ p = b ≫ p),
      c''.val a b h = c.val a b h + c'.val a b h) : RepresentedBy R (x + x') p c'' :=
  (Sheaf.Rep.add h h').congr fun _ a b ↦ (hc a.left b.left _).symm

theorem RepresentedBy.smul {x : H1 R M X} {c' : ContCocycle p M} (r : R)
    (h : RepresentedBy R x p c)
    (hc : ∀ {Z : Scheme.{u}} (a b : Z ⟶ W) (h : a ≫ p = b ≫ p),
      c'.val a b h = r • c.val a b h) : RepresentedBy R (r • x) p c' :=
  (Sheaf.Rep.smul h r).congr fun _ a b ↦ (hc a.left b.left _).symm

end RepresentedBy

end AlgebraicGeometry.ProEtaleCechClass
