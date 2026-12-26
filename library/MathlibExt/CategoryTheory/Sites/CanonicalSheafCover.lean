/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.EffectiveEpi.Coproduct
public import Mathlib.CategoryTheory.Sites.Canonical
public import Mathlib.CategoryTheory.Sites.EffectiveEpimorphic
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.CategoryTheory.Sites.RegularEpi
public import Mathlib.CategoryTheory.Sites.Subcanonical
public import MathlibExt.CategoryTheory.Sites.SheafRepresentablePresentation
public import MathlibExt.CategoryTheory.Sites.SmallSheafImageRange
public import MathlibExt.CategoryTheory.Sites.SheafificationUnit

/-!
# Canonical covers of categories of sheaves

On a subcanonical site `(C, J)`, this file gives a representable-local criterion for a family
of morphisms of sheaves valued in `Type (max u v w)` to cover for the canonical topology.
The indexing type may lie in an independent universe, but is required to be small in the
sheaf-value universe for the canonical-cover and converse epimorphy results, which also assume
`HasSheafify J (Type (max u v w))`.

For arrows `p i : U i ⟶ X`, local factorization means that for every represented section
`x : y(V) ⟶ X` there is a `J`-covering sieve `R` on `V` such that, for every `g : W ⟶ V` in
`R`, there are `i` and `y : y(W) ⟶ U i` with `y(g) ≫ x = y ≫ p i`. The summand may depend
on `g`. Here `y(-)` is the universe-raised sheaf Yoneda functor. The forward implication from
this condition to epimorphy requires only the particular coproduct of `U`, with no index-smallness
or sheafification hypothesis.
-/

@[expose] public section

universe t w v u

namespace CategoryTheory

open Category Limits

variable {C : Type u} [Category.{v} C]

namespace GrothendieckTopology

variable (J : GrothendieckTopology C) [J.Subcanonical]

/-- On a subcanonical site for sheaves valued in `Type (max u v w)`, local
factorizations through `p i : U i ⟶ X` are preserved by supplied squares
`IsPullback (a i) (q i) (p i) f`. Thus, if every represented section of `X`
factors through some `p i` after restriction along each arrow of a suitable
`J`-covering sieve, the same holds for represented sections of `Y` through
`q i : Q i ⟶ Y`. Neither index-smallness nor sheafification is required. -/
theorem uliftYoneda_locally_factors_pullback
    {ι : Type t} (U : ι → Sheaf J (Type max u v w))
    (X : Sheaf J (Type max u v w)) (p : (i : ι) → U i ⟶ X)
    (hlocal : ∀ (V : C)
      (x : (GrothendieckTopology.uliftYoneda.{max u w} J).obj V ⟶ X),
      ∃ R : Sieve V, R ∈ J V ∧
        ∀ ⦃W : C⦄ (g : W ⟶ V), R g →
          ∃ (i : ι)
            (y : (GrothendieckTopology.uliftYoneda.{max u w} J).obj W ⟶ U i),
            (GrothendieckTopology.uliftYoneda.{max u w} J).map g ≫ x = y ≫ p i)
    {Y : Sheaf J (Type max u v w)} (f : Y ⟶ X)
    (Q : ι → Sheaf J (Type max u v w))
    (a : (i : ι) → Q i ⟶ U i) (q : (i : ι) → Q i ⟶ Y)
    (hQ : ∀ i, IsPullback (a i) (q i) (p i) f) :
    ∀ (V : C)
      (x : (GrothendieckTopology.uliftYoneda.{max u w} J).obj V ⟶ Y),
      ∃ R : Sieve V, R ∈ J V ∧
        ∀ ⦃W : C⦄ (g : W ⟶ V), R g →
          ∃ (i : ι)
            (y : (GrothendieckTopology.uliftYoneda.{max u w} J).obj W ⟶ Q i),
            (GrothendieckTopology.uliftYoneda.{max u w} J).map g ≫ x = y ≫ q i := by
  intro V x
  obtain ⟨R, hR, hfac⟩ := hlocal V (x ≫ f)
  refine ⟨R, hR, ?_⟩
  intro W g hg
  obtain ⟨i, z, hz⟩ := hfac g hg
  let t : (GrothendieckTopology.uliftYoneda.{max u w} J).obj W ⟶ Y :=
    (GrothendieckTopology.uliftYoneda.{max u w} J).map g ≫ x
  have hzt : z ≫ p i = t ≫ f := by
    simpa only [t, Category.assoc] using hz.symm
  exact ⟨i, (hQ i).lift z t hzt, ((hQ i).lift_snd z t hzt).symm⟩

/-- On a subcanonical site, sections of a coproduct of sheaves valued in
`Type (max u v w)` locally factor through one summand when its indexing type
satisfies `Small.{max u v w} ι`. Explicitly, for `x : y(V) ⟶ ∐ U`, there is a
`J`-covering sieve `R` such that each `g : W ⟶ V` in `R` admits `i` and
`y : y(W) ⟶ U i` with `y(g) ≫ x = y ≫ Sigma.ι U i`. Here `y(-)` is the
universe-raised sheaf Yoneda functor. No `HasSheafify` instance is required. -/
lemma sheaf_coproduct_ι_locally_factors
    {ι : Type t} [Small.{max u v w} ι] (U : ι → Sheaf J (Type max u v w))
    (V : C) (x : (GrothendieckTopology.uliftYoneda.{max u w} J).obj V ⟶ ∐ U) :
    ∃ R : Sieve V, R ∈ J V ∧
      ∀ ⦃W : C⦄ (g : W ⟶ V), R g →
        ∃ (i : ι)
          (y : (GrothendieckTopology.uliftYoneda.{max u w} J).obj W ⟶ U i),
          (GrothendieckTopology.uliftYoneda.{max u w} J).map g ≫ x =
            y ≫ Sigma.ι U i := by
  let : HasSheafify J (Type (max u v w)) :=
    HasSheafify.mk' J (Type (max u v w))
      (plusPlusAdjunction J (Type (max u v w)))
  let F : Discrete ι ⥤ Sheaf J (Type max u v w) := Discrete.functor U
  let E := colimit.cocone (F ⋙ sheafToPresheaf J (Type max u v w))
  let c := Sheaf.sheafifyCocone E
  let hc := Sheaf.isColimitSheafifyCocone E (colimit.isColimit _)
  let e : c.pt ≅ ∐ U := hc.coconePointUniqueUpToIso (coproductIsCoproduct U)
  let q := CategoryTheory.toSheafify J E.pt
  have hq_ι (i : ι) : E.ι.app ⟨i⟩ ≫ q = (c.ι.app ⟨i⟩).hom := by
    dsimp only [q]
    exact (Sheaf.sheafifyCocone_ι_app_val E ⟨i⟩).symm
  let _ : Presheaf.IsLocallySurjective J q := by
    dsimp only [q]
    exact Presheaf.isLocallySurjective_toAbstractSheafify_large
      (J := J) E.pt
  let x' : (GrothendieckTopology.uliftYoneda.{max u w} J).obj V ⟶ c.pt :=
    x ≫ e.inv
  let x₀ : c.pt.obj.obj (Opposite.op V) :=
    GrothendieckTopology.uliftYonedaEquiv.{max u w} J x'
  refine ⟨Presheaf.imageSieve q x₀, Presheaf.imageSieve_mem J q x₀, ?_⟩
  intro W g hg
  obtain ⟨a, ha⟩ := hg
  obtain ⟨⟨i⟩, z, rfl⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves ((evaluation _ _).obj (Opposite.op W)) (colimit.isColimit _)) a
  let y : (GrothendieckTopology.uliftYoneda.{max u w} J).obj W ⟶ U i :=
    (GrothendieckTopology.uliftYonedaEquiv.{max u w} J).symm z
  refine ⟨i, y, ?_⟩
  have hsection : c.pt.obj.map g.op x₀ =
      ((c.ι.app ⟨i⟩).hom.app (Opposite.op W)) z := by
    have happ := ConcreteCategory.congr_hom
      (NatTrans.congr_app (hq_ι i) (Opposite.op W)) z
    exact ha.symm.trans happ
  have hright : ((c.ι.app ⟨i⟩).hom.app (Opposite.op W)) z =
      GrothendieckTopology.uliftYonedaEquiv.{max u w} J
        (y ≫ c.ι.app ⟨i⟩) := by
    rw [GrothendieckTopology.uliftYonedaEquiv_comp]
    dsimp only [y]
    rw [Equiv.apply_symm_apply]
  have hlocal_c : (GrothendieckTopology.uliftYoneda.{max u w} J).map g ≫ x' =
      y ≫ c.ι.app ⟨i⟩ := by
    apply (GrothendieckTopology.uliftYonedaEquiv.{max u w} J).injective
    exact (GrothendieckTopology.uliftYonedaEquiv_naturality J x' g).symm |>.trans
      (hsection.trans hright)
  calc
    (GrothendieckTopology.uliftYoneda.{max u w} J).map g ≫ x =
        ((GrothendieckTopology.uliftYoneda.{max u w} J).map g ≫ x') ≫ e.hom := by
      dsimp only [x']
      simp
    _ = (y ≫ c.ι.app ⟨i⟩) ≫ e.hom :=
      congrArg (fun z ↦ z ≫ e.hom) hlocal_c
    _ = y ≫ Sigma.ι U i := by
      have heq : c.ι.app ⟨i⟩ ≫ e.hom = Sigma.ι U i :=
        IsColimit.comp_coconePointUniqueUpToIso_hom hc
          (coproductIsCoproduct U) ⟨i⟩
      simpa only [Category.assoc] using congrArg (fun z ↦ y ≫ z) heq

variable [HasSheafify J (Type max u v w)]

/-- On a subcanonical site with `HasSheafify J (Type (max u v w))`, for a family indexed by
`Small.{max u v w} ι` and any `T` with `q : T ⟶ ∐ U`, the map
`Sigma.desc (fun i ↦ pullback.fst q (Sigma.ι U i))` from the coproduct of the pullbacks of the
summand inclusions along `q` to `T` is an epimorphism. -/
lemma sheaf_epi_sigmaDesc_pullback_fst
    {ι : Type t} [Small.{max u v w} ι] (U : ι → Sheaf J (Type max u v w))
    {T : Sheaf J (Type max u v w)} (q : T ⟶ ∐ U) :
    Epi (Sigma.desc (fun i ↦ pullback.fst q (Sigma.ι U i))) := by
  apply (Sheaf.isLocallySurjective_iff_epi _).1
  constructor
  intro V x
  let xmap : (GrothendieckTopology.uliftYoneda.{max u w} J).obj V ⟶ T :=
    (GrothendieckTopology.uliftYonedaEquiv.{max u w} J).symm x
  obtain ⟨R, hR, hfac⟩ :=
    sheaf_coproduct_ι_locally_factors J U V (xmap ≫ q)
  apply J.superset_covering ?_ hR
  intro W g hg
  obtain ⟨i, y, hy⟩ := hfac g hg
  let tmap : (GrothendieckTopology.uliftYoneda.{max u w} J).obj W ⟶ T :=
    (GrothendieckTopology.uliftYoneda.{max u w} J).map g ≫ xmap
  let lift : (GrothendieckTopology.uliftYoneda.{max u w} J).obj W ⟶
      Limits.pullback q (Sigma.ι U i) :=
    pullback.lift tmap y hy
  let preimage : (GrothendieckTopology.uliftYoneda.{max u w} J).obj W ⟶
      ∐ fun i ↦ Limits.pullback q (Sigma.ι U i) :=
    lift ≫ Sigma.ι (fun i ↦ Limits.pullback q (Sigma.ι U i)) i
  refine ⟨GrothendieckTopology.uliftYonedaEquiv.{max u w} J preimage, ?_⟩
  change GrothendieckTopology.uliftYonedaEquiv.{max u w} J
      (preimage ≫ Sigma.desc (fun i ↦ pullback.fst q (Sigma.ι U i))) =
    T.obj.map g.op x
  have hrhs : T.obj.map g.op x =
      GrothendieckTopology.uliftYonedaEquiv.{max u w} J
        ((GrothendieckTopology.uliftYoneda.{max u w} J).map g ≫ xmap) := by
    rw [← (GrothendieckTopology.uliftYonedaEquiv.{max u w} J).apply_symm_apply x]
    exact GrothendieckTopology.uliftYonedaEquiv_naturality J xmap g
  rw [hrhs]
  apply congrArg (GrothendieckTopology.uliftYonedaEquiv.{max u w} J)
  dsimp only [preimage, lift, tmap, xmap]
  rw [Category.assoc, Sigma.ι_comp_desc, pullback.lift_fst]

omit [HasSheafify J (Type max u v w)] in
/-- On a subcanonical site, let `p i : U i ⟶ X` be maps of sheaves valued in
`Type (max u v w)` whose domains have a coproduct. If, for every
`x : y(V) ⟶ X`, there is a `J`-covering sieve `R` on `V` such that each
`g : W ⟶ V` in `R` admits `i` and `y : y(W) ⟶ U i` with `y(g) ≫ x = y ≫ p i`,
then `Sigma.desc p : ∐ U ⟶ X` is an epimorphism. Here `y(-)` is
universe-raised sheaf Yoneda. No size bound on the index and no
sheafification hypothesis is needed. -/
theorem epi_sigmaDesc_of_uliftYoneda_locally_factors
    {ι : Type t} (U : ι → Sheaf J (Type max u v w)) [HasCoproduct U]
    (X : Sheaf J (Type max u v w))
    (p : (i : ι) → U i ⟶ X)
    (hlocal : ∀ (V : C)
      (x : (GrothendieckTopology.uliftYoneda.{max u w} J).obj V ⟶ X),
      ∃ R : Sieve V, R ∈ J V ∧
        ∀ ⦃W : C⦄ (g : W ⟶ V), R g →
          ∃ (i : ι)
            (y : (GrothendieckTopology.uliftYoneda.{max u w} J).obj W ⟶ U i),
            (GrothendieckTopology.uliftYoneda.{max u w} J).map g ≫ x = y ≫ p i) :
    Epi (Sigma.desc p) := by
  constructor
  intro Z f g hfg
  ext V x
  let x' : (GrothendieckTopology.uliftYoneda.{max u w} J).obj V.unop ⟶ X :=
    (GrothendieckTopology.uliftYonedaEquiv.{max u w} J).symm x
  obtain ⟨R, hR, hfac⟩ := hlocal V.unop x'
  apply (((isSheaf_iff_isSheaf_of_type _ _).1 Z.2).isSeparated R hR).ext
  intro W k hk
  obtain ⟨i, y, hy⟩ := hfac k hk
  have hi : p i ≫ f = p i ≫ g := by
    rw [← Sigma.ι_comp_desc p i, Category.assoc, hfg, ← Category.assoc,
      Sigma.ι_comp_desc]
  change Z.obj.map k.op (f.hom.app V x) = Z.obj.map k.op (g.hom.app V x)
  rw [← (GrothendieckTopology.uliftYonedaEquiv.{max u w} J).apply_symm_apply x]
  rw [← GrothendieckTopology.uliftYonedaEquiv_comp J x' f,
    ← GrothendieckTopology.uliftYonedaEquiv_comp J x' g,
    GrothendieckTopology.uliftYonedaEquiv_naturality' J,
    GrothendieckTopology.uliftYonedaEquiv_naturality' J]
  apply congrArg (GrothendieckTopology.uliftYonedaEquiv.{max u w} J)
  change ((GrothendieckTopology.uliftYoneda.{max u w} J).map k ≫ x') ≫ f =
    ((GrothendieckTopology.uliftYoneda.{max u w} J).map k ≫ x') ≫ g
  rw [hy]
  simp only [Category.assoc]
  rw [hi]

/-- With `HasSheafify J (Type (max u v w))` on a subcanonical site, an epic
`Sigma.desc p` for a family indexed by `Small.{max u v w} ι` implies: for every
`x : y(V) ⟶ X`, there is a `J`-covering sieve `R` on `V` such that each
`g : W ⟶ V` in `R` admits `i` and `y : y(W) ⟶ U i` with `y(g) ≫ x = y ≫ p i`.
Here `y(-)` is universe-raised sheaf Yoneda, and `i` may depend on `g`. -/
theorem uliftYoneda_locally_factors_of_epi_sigmaDesc
    {ι : Type t} [Small.{max u v w} ι]
    (U : ι → Sheaf J (Type max u v w)) (X : Sheaf J (Type max u v w))
    (p : (i : ι) → U i ⟶ X) [Epi (Sigma.desc p)] :
    ∀ (V : C)
      (x : (GrothendieckTopology.uliftYoneda.{max u w} J).obj V ⟶ X),
      ∃ R : Sieve V, R ∈ J V ∧
        ∀ ⦃W : C⦄ (g : W ⟶ V), R g →
          ∃ (i : ι)
            (y : (GrothendieckTopology.uliftYoneda.{max u w} J).obj W ⟶ U i),
            (GrothendieckTopology.uliftYoneda.{max u w} J).map g ≫ x = y ≫ p i := by
  let F : Discrete ι ⥤ Sheaf J (Type max u v w) := Discrete.functor U
  let I := sheafToPresheaf J (Type max u v w)
  let E := colimit.cocone (F ⋙ I)
  let c := Sheaf.sheafifyCocone E
  let hc := Sheaf.isColimitSheafifyCocone E (colimit.isColimit _)
  let e : c.pt ≅ ∐ U := hc.coconePointUniqueUpToIso (coproductIsCoproduct U)
  let qE : E.pt ⟶ c.pt.obj := CategoryTheory.toSheafify J E.pt
  let ρ : E.pt ⟶ X.obj := qE ≫ e.hom.hom ≫ (Sigma.desc p).hom
  have hq_ι (i : ι) : E.ι.app ⟨i⟩ ≫ qE = (c.ι.app ⟨i⟩).hom := by
    dsimp only [qE]
    exact (Sheaf.sheafifyCocone_ι_app_val E ⟨i⟩).symm
  have he_ι (i : ι) : c.ι.app ⟨i⟩ ≫ e.hom = Sigma.ι U i :=
    IsColimit.comp_coconePointUniqueUpToIso_hom hc (coproductIsCoproduct U) ⟨i⟩
  have hρ_ι (i : ι) : E.ι.app ⟨i⟩ ≫ ρ = (p i).hom := by
    calc
      _ = (E.ι.app ⟨i⟩ ≫ qE) ≫ (I.map e.hom ≫ I.map (Sigma.desc p)) := by
        dsimp only [ρ]
        exact (Category.assoc _ _ _).symm
      _ = I.map (c.ι.app ⟨i⟩) ≫ (I.map e.hom ≫ I.map (Sigma.desc p)) := by
        rw [hq_ι]
        rfl
      _ = I.map (c.ι.app ⟨i⟩ ≫ e.hom ≫ Sigma.desc p) := by
        rw [← I.map_comp, ← I.map_comp]
      _ = I.map (p i) := by
        rw [← Category.assoc, he_ι, Sigma.ι_comp_desc]
      _ = (p i).hom := rfl
  let _ : Presheaf.IsLocallySurjective J qE := by
    dsimp only [qE]
    exact Presheaf.isLocallySurjective_toAbstractSheafify_large (J := J) E.pt
  let _ : Sheaf.IsLocallySurjective e.hom := by infer_instance
  let _ : Sheaf.IsLocallySurjective (Sigma.desc p) :=
    (Sheaf.isLocallySurjective_iff_epi (Sigma.desc p)).2 inferInstance
  let _ : Presheaf.IsLocallySurjective J ρ := by
    dsimp only [ρ]
    infer_instance
  intro V x
  let x₀ : X.obj.obj (Opposite.op V) :=
    GrothendieckTopology.uliftYonedaEquiv.{max u w} J x
  let R : Sieve V := Presheaf.imageSieve ρ x₀
  refine ⟨R, Presheaf.imageSieve_mem J ρ x₀, ?_⟩
  intro W g hg
  let a : E.pt.obj (Opposite.op W) := Presheaf.localPreimage ρ x₀ g hg
  have ha : ρ.app (Opposite.op W) a = X.obj.map g.op x₀ :=
    Presheaf.app_localPreimage ρ x₀ g hg
  obtain ⟨⟨i⟩, z, hz⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves ((evaluation _ _).obj (Opposite.op W)) (colimit.isColimit _)) a
  let y : (GrothendieckTopology.uliftYoneda.{max u w} J).obj W ⟶ U i :=
    (GrothendieckTopology.uliftYonedaEquiv.{max u w} J).symm z
  refine ⟨i, y, ?_⟩
  have happ := ConcreteCategory.congr_hom
    (NatTrans.congr_app (hρ_ι i) (Opposite.op W)) z
  have hsection : X.obj.map g.op x₀ = (p i).hom.app (Opposite.op W) z := by
    calc
      _ = ρ.app (Opposite.op W) a := ha.symm
      _ = ρ.app (Opposite.op W) ((E.ι.app ⟨i⟩).app (Opposite.op W) z) :=
        congrArg (ρ.app (Opposite.op W)) hz.symm
      _ = _ := happ
  apply (GrothendieckTopology.uliftYonedaEquiv.{max u w} J).injective
  calc
    _ = X.obj.map g.op x₀ :=
      (GrothendieckTopology.uliftYonedaEquiv_naturality J x g).symm
    _ = (p i).hom.app (Opposite.op W) z := hsection
    _ = GrothendieckTopology.uliftYonedaEquiv.{max u w} J (y ≫ p i) := by
      rw [GrothendieckTopology.uliftYonedaEquiv_comp]
      dsimp only [y]
      rw [Equiv.apply_symm_apply]

/-- On a subcanonical site with `HasSheafify J (Type (max u v w))`, a family
`p i : U i ⟶ X` indexed by `Small.{max u v w} ι` has an epic `Sigma.desc p`
exactly when, for every `x : y(V) ⟶ X`, there is a `J`-covering sieve `R` such
that each `g : W ⟶ V` in `R` admits `i` and `y : y(W) ⟶ U i` with
`y(g) ≫ x = y ≫ p i`. Here `y(-)` is universe-raised sheaf Yoneda. -/
theorem epi_sigmaDesc_iff_uliftYoneda_locally_factors
    {ι : Type t} [Small.{max u v w} ι]
    (U : ι → Sheaf J (Type max u v w)) (X : Sheaf J (Type max u v w))
    (p : (i : ι) → U i ⟶ X) :
    Epi (Sigma.desc p) ↔
      (∀ (V : C)
        (x : (GrothendieckTopology.uliftYoneda.{max u w} J).obj V ⟶ X),
        ∃ R : Sieve V, R ∈ J V ∧
          ∀ ⦃W : C⦄ (g : W ⟶ V), R g →
            ∃ (i : ι)
              (y : (GrothendieckTopology.uliftYoneda.{max u w} J).obj W ⟶ U i),
              (GrothendieckTopology.uliftYoneda.{max u w} J).map g ≫ x = y ≫ p i) := by
  constructor
  · intro h
    let _ : Epi (Sigma.desc p) := h
    exact uliftYoneda_locally_factors_of_epi_sigmaDesc J U X p
  · intro h
    letI : HasCoproduct U := inferInstance
    exact epi_sigmaDesc_of_uliftYoneda_locally_factors (ι := ι) J U X p h

/-- On a subcanonical site with `HasSheafify J (Type (max u v w))`, a family
`p i : U i ⟶ X` indexed by `Small.{max u v w} ι` is effective epimorphic if,
for every `x : y(V) ⟶ X`, there is a `J`-covering sieve `R` on `V` such that
each `g : W ⟶ V` in `R` admits `i` and `y : y(W) ⟶ U i` with
`y(g) ≫ x = y ≫ p i`. Here `y(-)` denotes universe-raised sheaf Yoneda, and
both the summand and its factorization may depend on the covering arrow `g`. -/
theorem effectiveEpiFamily_of_uliftYoneda_locally_factors
    {ι : Type t} [Small.{max u v w} ι]
    (U : ι → Sheaf J (Type max u v w)) (X : Sheaf J (Type max u v w))
    (p : (i : ι) → U i ⟶ X)
    (hlocal : ∀ (V : C)
      (x : (GrothendieckTopology.uliftYoneda.{max u w} J).obj V ⟶ X),
      ∃ R : Sieve V, R ∈ J V ∧
        ∀ ⦃W : C⦄ (g : W ⟶ V), R g →
          ∃ (i : ι)
            (y : (GrothendieckTopology.uliftYoneda.{max u w} J).obj W ⟶ U i),
            (GrothendieckTopology.uliftYoneda.{max u w} J).map g ≫ x = y ≫ p i) :
    EffectiveEpiFamily U p := by
  letI : HasCoproduct U := inferInstance
  have hp_epi : Epi (Sigma.desc p) :=
    epi_sigmaDesc_of_uliftYoneda_locally_factors (ι := ι) J U X p hlocal
  let _ : EffectiveEpi (Sigma.desc p) :=
    (regularEpiOfEpi (Sigma.desc p)).effectiveEpi
  let _ : ∀ {T : Sheaf J (Type max u v w)} (q : T ⟶ ∐ U),
      Epi (Sigma.desc (fun i ↦ pullback.fst q (Sigma.ι U i))) :=
    fun q ↦ sheaf_epi_sigmaDesc_pullback_fst J U q
  exact ⟨⟨effectiveEpiFamilyStructOfEffectiveEpiDesc U p⟩⟩

/-- On a subcanonical site with `HasSheafify J (Type (max u v w))`, a family
`p i : U i ⟶ X` indexed by `Small.{max u v w} ι` generates a covering sieve
for the canonical topology on `Sheaf J (Type (max u v w))` if, for every
`x : y(V) ⟶ X`, there is a `J`-covering sieve `R` such that each `g : W ⟶ V`
in `R` admits `i` and `y : y(W) ⟶ U i` with `y(g) ≫ x = y ≫ p i`.
Here `y(-)` is universe-raised sheaf Yoneda; the summand may depend on `g`. -/
theorem canonicalCover_of_uliftYoneda_locally_factors
    {ι : Type t} [Small.{max u v w} ι]
    (U : ι → Sheaf J (Type max u v w)) (X : Sheaf J (Type max u v w))
    (p : (i : ι) → U i ⟶ X)
    (hlocal : ∀ (V : C)
      (x : (GrothendieckTopology.uliftYoneda.{max u w} J).obj V ⟶ X),
      ∃ R : Sieve V, R ∈ J V ∧
        ∀ ⦃W : C⦄ (g : W ⟶ V), R g →
          ∃ (i : ι)
            (y : (GrothendieckTopology.uliftYoneda.{max u w} J).obj W ⟶ U i),
            (GrothendieckTopology.uliftYoneda.{max u w} J).map g ≫ x = y ≫ p i) :
    Sieve.ofArrows U p ∈
      Sheaf.canonicalTopology (Sheaf J (Type max u v w)) X := by
  rw [Sheaf.canonicalTopology, Sheaf.finestTopology,
    GrothendieckTopology.mem_sInf]
  intro K hK
  obtain ⟨P, ⟨T, rfl⟩, rfl⟩ := hK
  intro Y f
  let Q : ι → Sheaf J (Type max u v w) := fun i ↦ Limits.pullback (p i) f
  let q : (i : ι) → Q i ⟶ Y := fun i ↦ pullback.snd (p i) f
  have hlocalQ := uliftYoneda_locally_factors_pullback J U X p hlocal f Q
    (fun i ↦ pullback.fst (p i) f) q (fun i ↦ IsPullback.of_hasPullback (p i) f)
  have hQ : EffectiveEpiFamily Q q :=
    effectiveEpiFamily_of_uliftYoneda_locally_factors J Q Y q hlocalQ
  have hQ' : (Presieve.ofArrows Q q).EffectiveEpimorphic :=
    (Sieve.effectiveEpimorphic_family Q q).2 hQ
  have hsieve : (Sieve.ofArrows U p).pullback f = Sieve.ofArrows Q q := by
    rw [← Sieve.pullbackArrows_comm f (Presieve.ofArrows U p)]
    congr 1
    exact (Presieve.ofArrows_pullback (f := f) U p).symm
  rw [hsieve]
  exact (Presieve.isSheafFor_iff_generate (Presieve.ofArrows Q q)).1
    (hQ'.isSheafFor_of_isRepresentable (CategoryTheory.yoneda.obj T))

/-- On a subcanonical site with `HasSheafify J (Type (max u v w))`, the category-of-elements
presentation legs `y(j.unop.obj.unop) ⟶ X` of any `X : Sheaf J (Type (max u v w))`, indexed by
`j : X.obj.Elementsᵒᵖ`, generate a covering sieve of `X` for the canonical topology. -/
theorem canonicalCover_representableColimitPresentation
    (X : Sheaf J (Type max u v w)) :
    Sieve.ofArrows
      (fun j : X.obj.Elementsᵒᵖ ↦
        (Sheaf.representableColimitPresentation.{max u w} J X).diag.obj j)
      (fun j ↦ (Sheaf.representableColimitPresentation.{max u w} J X).ι.app j) ∈
      Sheaf.canonicalTopology (Sheaf J (Type max u v w)) X := by
  apply canonicalCover_of_uliftYoneda_locally_factors J
  intro V x
  refine ⟨⊤, J.top_mem V, ?_⟩
  intro W g _
  let y := (GrothendieckTopology.uliftYoneda.{max u w} J).map g ≫ x
  let j : X.obj.Elementsᵒᵖ := Opposite.op
    (Functor.elementsMk X.obj (Opposite.op W) (J.uliftYonedaEquiv y))
  refine ⟨j, 𝟙 _, ?_⟩
  change y = 𝟙 _ ≫ (Sheaf.representableColimitPresentation.{max u w} J X).ι.app j
  rw [Category.id_comp]
  apply (J.uliftYonedaEquiv.{max u w}).injective
  exact (Sheaf.representableColimitPresentation_ι_uliftYonedaEquiv.{max u w} J X j).symm

end GrothendieckTopology

namespace SheafImageRangeSelection

variable {J : GrothendieckTopology C} [J.Subcanonical]
  [HasSheafify J (Type max u v w)]
  {I : Type t} {U : I → Sheaf J (Type max u v w)}
  {X : Sheaf J (Type max u v w)} {p : (i : I) → U i ⟶ X}

/-- On a subcanonical site with `HasSheafify J (Type (max u v w))`, let `S` be an image-range
selection from an effective epimorphic family `p i : U i ⟶ X`. Then the selected original arrows
`S.arrows k : U (S.select k) ⟶ X` generate a covering sieve of `X` for the canonical topology.
The original index has no size bound. -/
theorem canonicalCover (S : SheafImageRangeSelection U p)
    [EffectiveEpiFamily U p] :
    Sieve.ofArrows S.objects S.arrows ∈
      Sheaf.canonicalTopology (Sheaf J (Type max u v w)) X := by
  let _ : Epi (Sigma.desc S.arrows) := S.epi_sigmaDesc_of_effectiveEpiFamily
  exact GrothendieckTopology.canonicalCover_of_uliftYoneda_locally_factors
    J S.objects X S.arrows
    (GrothendieckTopology.uliftYoneda_locally_factors_of_epi_sigmaDesc
      J S.objects X S.arrows)

end SheafImageRangeSelection

end CategoryTheory
