/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.FiniteEtaleFibreFunctor

/-!
# Finite étale schemes over a separably closed field

Let `k` be a separably closed field. The functor of `k`-points
`fintypeFibreFunctor (𝟙 (Spec k))`, which sends a finite étale scheme `Y` over `Spec k` to the
finite set of morphisms `Spec k ⟶ Y` over `Spec k`, is an equivalence from the category of finite
étale schemes over `Spec k` to the category of finite sets
(`WantedExt.AlgebraicGeometry.FiniteEtaleSepClosedWanted.finiteEtalePointsEquivalence`).

The proof writes a finite étale `k`-scheme as the constant scheme `∐_P Spec k` on a finite set `P`
(`AlgebraicGeometry.Scheme.finiteEtaleIsoConstant`): its `k`-points are the inclusions of the
copies of `Spec k`, and a morphism out of it is given by its values on these copies.

Source: The Stacks Project, Example 58.5.1
([Tag 0BN8](https://stacks.math.columbia.edu/tag/0BN8)) and Lemma 29.37.7
([Tag 02GL](https://stacks.math.columbia.edu/tag/02GL)).
-/

public section

open CategoryTheory Limits
open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme

universe u

namespace MathlibExt.AlgebraicGeometry.EtaleFibreFrobenius

variable {k : Type u}

section CommRing

variable [CommRing k]

section Constant

variable (P : Type u)

/-- The inclusion of the copy of `Spec k` indexed by `p` into the constant scheme on `P`. -/
private noncomputable def constantι (p : P) : Spec (.of k) ⟶ (constant (Spec (.of k)) P).left :=
  Sigma.ι (fun _ : P ↦ Spec (.of k)) p

/-- The morphism out of the constant scheme on `P` with the given value on each copy of
`Spec k`. -/
private noncomputable def constantDesc {W : Scheme.{u}} (f : P → (Spec (.of k) ⟶ W)) :
    (constant (Spec (.of k)) P).left ⟶ W :=
  Sigma.desc f

variable {P}

private theorem constantι_constantDesc {W : Scheme.{u}} (f : P → (Spec (.of k) ⟶ W)) (p : P) :
    constantι P p ≫ constantDesc P f = f p :=
  Sigma.ι_comp_desc _ _

private theorem constantι_hom (p : P) :
    constantι P p ≫ (constant (Spec (.of k)) P).hom = 𝟙 _ :=
  Sigma.ι_comp_desc _ _

private theorem constant_hom_ext {W : Scheme.{u}} {f g : (constant (Spec (.of k)) P).left ⟶ W}
    (h : ∀ p, constantι P p ≫ f = constantι P p ≫ g) : f = g :=
  Sigma.hom_ext _ _ h

/-- The inclusions of the copies of `Spec k` into the constant scheme are pairwise distinct. -/
private theorem constantι_injective [Nontrivial k] :
    Function.Injective (constantι (k := k) P) := by
  intro p q h
  let x : Spec (.of k) :=
    ⟨(Ideal.exists_maximal k).choose, (Ideal.exists_maximal k).choose_spec.isPrime⟩
  have hp := constantIndex_ι (S := Spec (.of k)) p x
  change constantIndex _ P ((constantι P p) x) = p at hp
  rw [h] at hp
  change constantIndex _ P (Sigma.ι (fun _ : P ↦ Spec (.of k)) q x) = p at hp
  rw [constantIndex_ι] at hp
  exact hp.symm

end Constant

private theorem isFinite_toComma_hom (Y : FiniteEtaleOver (Spec (.of k))) :
    IsFinite Y.toComma.hom :=
  Y.prop.1

private theorem etale_toComma_hom (Y : FiniteEtaleOver (Spec (.of k))) :
    Etale Y.toComma.hom :=
  Y.prop.2

end CommRing

variable [Field k]

section Constant

variable {P : Type u}

/-- A section of the constant scheme on `P` over `Spec k` is the inclusion of one copy of
`Spec k`. -/
private theorem exists_eq_constantι (s : Spec (.of k) ⟶ (constant (Spec (.of k)) P).left)
    (hs : s ≫ (constant (Spec (.of k)) P).hom = 𝟙 _) : ∃ p : P, s = constantι P p := by
  let T : Over (Spec (.of k)) := Over.mk (𝟙 _)
  let g : T ⟶ constant (Spec (.of k)) P := Over.homMk s hs
  let p : P := constantHomEquiv _ P T g (default : Spec (.of k))
  refine ⟨p, ?_⟩
  let g' : T ⟶ constant (Spec (.of k)) P := Over.homMk (constantι P p) (constantι_hom p)
  have h : g = g' := by
    apply (constantHomEquiv _ P T).injective
    ext x
    rw [Subsingleton.elim (α := Spec (.of k)) x default]
    change constantIndex _ P (s default) =
      constantIndex _ P (Sigma.ι (fun _ : P ↦ Spec (.of k)) p default)
    rw [constantIndex_ι]
    rfl
  exact congrArg CommaMorphism.left h

end Constant

private theorem fibreFunctor_map_val {Y Z : FiniteEtaleOver (Spec (.of k))} (g : Y ⟶ Z)
    (s : geometricFibre (𝟙 (Spec (.of k))) Y) :
    ((fibreFunctor (𝟙 (Spec (.of k)))).map g s).1 = s.1 ≫ g.left :=
  rfl

attribute [local instance] isFinite_toComma_hom etale_toComma_hom

/-- The constant scheme on a finite set, as a finite étale `k`-scheme. -/
private noncomputable def constantCover (T : FintypeCat.{u}) : FiniteEtaleOver (Spec (.of k)) :=
  MorphismProperty.Over.mk ⊤ (constant (Spec (.of k)) T.obj).hom ⟨inferInstance, inferInstance⟩

/-- The functor of `k`-points of finite étale `k`-schemes is essentially surjective. -/
private theorem pointsFunctor_essSurj : (fintypeFibreFunctor (𝟙 (Spec (.of k)))).EssSurj where
  mem_essImage T := by
    let e : T.obj ≃ geometricFibre (𝟙 (Spec (.of k))) (constantCover T) :=
      Equiv.ofBijective (fun p ↦ ⟨constantι _ p, constantι_hom p⟩)
        ⟨fun p q h ↦ constantι_injective (congrArg Subtype.val h),
          fun s ↦ (exists_eq_constantι s.1 s.2).imp fun p hp ↦ Subtype.ext hp.symm⟩
    exact ⟨constantCover T, ⟨FintypeCat.equivEquivIso e.symm⟩⟩

variable [IsSepClosed k]

section Points

variable (Y : FiniteEtaleOver (Spec (.of k)))

/-- A finite étale `k`-scheme as a constant scheme. -/
private noncomputable abbrev isoConstant :
    Y.toComma ≅ constant (Spec (.of k)) (finiteEtalePoints Y.toComma) :=
  finiteEtaleIsoConstant Y.toComma

/-- The `k`-point of `Y` given by a copy of `Spec k` in its decomposition as a constant scheme. -/
private noncomputable def pointOfConstant (p : finiteEtalePoints Y.toComma) :
    geometricFibre (𝟙 (Spec (.of k))) Y :=
  ⟨constantι _ p ≫ (isoConstant Y).inv.left, by
    change constantι _ p ≫ (isoConstant Y).inv.left ≫ Y.toComma.hom = 𝟙 _
    rw [Over.w (isoConstant Y).inv, constantι_hom]⟩

private theorem pointOfConstant_surjective : Function.Surjective (pointOfConstant Y) := by
  intro s
  obtain ⟨p, hp⟩ := exists_eq_constantι (s.1 ≫ (isoConstant Y).hom.left) (by
    rw [Category.assoc, Over.w (isoConstant Y).hom]
    exact s.2)
  refine ⟨p, Subtype.ext ?_⟩
  change constantι _ p ≫ (isoConstant Y).inv.left = s.1
  rw [← hp, Category.assoc, ← Over.comp_left, Iso.hom_inv_id, Over.id_left, Category.comp_id]

end Points

/-- The functor of `k`-points of finite étale `k`-schemes is faithful. -/
private theorem pointsFunctor_faithful : (fintypeFibreFunctor (𝟙 (Spec (.of k)))).Faithful where
  map_injective {Y Z} g h hgh := by
    have hgh' : (fibreFunctor (𝟙 (Spec (.of k)))).map g =
        (fibreFunctor (𝟙 (Spec (.of k)))).map h :=
      congrArg FintypeCat.incl.map hgh
    have hfib (s : geometricFibre (𝟙 (Spec (.of k))) Y) : s.1 ≫ g.left = s.1 ≫ h.left := by
      rw [← fibreFunctor_map_val, ← fibreFunctor_map_val, hgh']
    apply MorphismProperty.Over.Hom.ext
    rw [← cancel_epi (isoConstant Y).inv.left]
    refine constant_hom_ext fun p ↦ ?_
    have hp := hfib (pointOfConstant Y p)
    change (constantι _ p ≫ (isoConstant Y).inv.left) ≫ g.left =
      (constantι _ p ≫ (isoConstant Y).inv.left) ≫ h.left at hp
    simpa only [Category.assoc] using hp

/-- The functor of `k`-points of finite étale `k`-schemes is full. -/
private theorem pointsFunctor_full : (fintypeFibreFunctor (𝟙 (Spec (.of k)))).Full where
  map_surjective {Y Z} φ := by
    let ψ : geometricFibre (𝟙 (Spec (.of k))) Y → geometricFibre (𝟙 (Spec (.of k))) Z :=
      FintypeCat.incl.map φ
    let f : Y.left ⟶ Z.left :=
      (isoConstant Y).hom.left ≫ constantDesc _ fun p ↦ (ψ (pointOfConstant Y p)).1
    have hf : f ≫ Z.hom = Y.hom := by
      have h : (constantDesc _ fun p ↦ (ψ (pointOfConstant Y p)).1) ≫ Z.hom =
          (constant (Spec (.of k)) (finiteEtalePoints Y.toComma)).hom :=
        constant_hom_ext fun p ↦ by
          rw [← Category.assoc, constantι_constantDesc, constantι_hom]
          exact (ψ (pointOfConstant Y p)).2
      change (isoConstant Y).hom.left ≫
        (constantDesc _ fun p ↦ (ψ (pointOfConstant Y p)).1) ≫ Z.hom = Y.toComma.hom
      rw [h]
      exact Over.w (isoConstant Y).hom
    refine ⟨MorphismProperty.Over.homMk f hf trivial, ?_⟩
    apply FintypeCat.incl.map_injective
    ext s
    obtain ⟨p, rfl⟩ := pointOfConstant_surjective Y s
    apply Subtype.ext
    change (constantι _ p ≫ (isoConstant Y).inv.left) ≫ (isoConstant Y).hom.left ≫ _ =
      (ψ (pointOfConstant Y p)).1
    rw [Category.assoc, ← Category.assoc (isoConstant Y).inv.left, ← Over.comp_left,
      Iso.inv_hom_id, Over.id_left, Category.id_comp, constantι_constantDesc]

end MathlibExt.AlgebraicGeometry.EtaleFibreFrobenius

namespace WantedExt.AlgebraicGeometry.FiniteEtaleSepClosedWanted

open MathlibExt.AlgebraicGeometry.EtaleFibreFrobenius

/-- Over a separably closed field `k`, the functor of `k`-points is an equivalence from finite
étale schemes over `Spec k` to finite sets, including the empty set. Its inclusion into `Type`
is naturally isomorphic to `fibreFunctor` at the identity of `Spec k`, whose objects are
`{s : Spec k ⟶ Y.left // s ≫ Y.hom = 𝟙 (Spec k)}` and whose morphisms act by postcomposition.

The constant-scheme classification `finiteEtaleIsoConstant` and the identification of its
points `pointsEquivOfIsoConstant` explain this equivalence.

Sources: Stacks Project, Example 58.5.1 (Tag 0BN8),
https://stacks.math.columbia.edu/tag/0BN8, and Lemma 29.37.7 (Tag 02GL),
https://stacks.math.columbia.edu/tag/02GL. -/
theorem finiteEtalePointsEquivalence (k : Type u) [Field k] [IsSepClosed k] :
    ∃ F : FiniteEtaleOver (Spec (.of k)) ⥤ FintypeCat.{u},
      F.IsEquivalence ∧
        Nonempty (F ⋙ FintypeCat.incl ≅ fibreFunctor (𝟙 (Spec (.of k)))) :=
  ⟨fintypeFibreFunctor (𝟙 (Spec (.of k))),
    Functor.IsEquivalence.mk pointsFunctor_faithful pointsFunctor_full pointsFunctor_essSurj,
    ⟨Iso.refl _⟩⟩

end WantedExt.AlgebraicGeometry.FiniteEtaleSepClosedWanted
