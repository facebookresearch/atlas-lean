/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SphericalTwists.PullbackStalk
public import MathlibExt.AlgebraicGeometry.SchemeModulesEpi
public import MathlibExt.Algebra.Homology.DerivedCategory.AdaptedClass
public import Mathlib.Topology.Sheaves.Flasque

/-!
# Flasque module sheaves on schemes

Injective module sheaves on a scheme are flasque (`flq_of_injective`), and the flasque ones are
adapted to every functor that is exact on the sequences that are surjective on sections
(`isAdapted`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry

universe u

namespace MathlibExt.AlgebraicGeometry.FlasqueModules

open PullbackStalk

noncomputable section

variable {X : Scheme.{u}}

/-- **Flasque module sheaves.** The module sheaves on a scheme whose underlying presheaf of abelian
groups is flasque: every restriction map is surjective. -/
def flq (X : Scheme.{u}) : ObjectProperty X.Modules :=
  fun M => ∀ ⦃U V : X.Opens⦄ (i : U ≤ V), Function.Surjective (M.presheaf.map (homOfLE i).op)

lemma flq_iff (M : X.Modules) : flq X M ↔ TopCat.Presheaf.IsFlasque M.presheaf := by
  constructor
  · intro h
    exact ⟨fun {U V} i => (AddCommGrpCat.epi_iff_surjective _).2 (h i.unop.le)⟩
  · intro h U V i
    exact (AddCommGrpCat.epi_iff_surjective _).1 (h.epi (homOfLE i).op)

-- The underlying sheaf of abelian groups.
abbrev toAb (X : Scheme.{u}) : X.Modules ⥤ TopCat.Sheaf Ab.{u} X :=
  SheafOfModules.toSheaf X.ringCatSheaf

instance instAdditiveToAb : (toAb X).Additive where
  map_add := rfl

lemma shortExact_toAb {S : ShortComplex X.Modules} (hS : S.ShortExact) :
    (S.map (toAb X)).ShortExact := by
  have h1 := hS.mono_f
  have h2 := hS.epi_g
  have h3 : PreservesFiniteLimits (toAb X) :=
    inferInstanceAs (PreservesFiniteLimits (SheafOfModules.toSheaf X.ringCatSheaf))
  exact { exact := hS.exact.map_of_mono_of_preservesKernel (toAb X) h1 inferInstance
          mono_f := inferInstanceAs (Mono ((toAb X).map S.f))
          epi_g := @SheafOfModules.epi_toSheaf_map_of_epi _ _ _ X.ringCatSheaf _ _ S.X₂ S.X₃ S.g
            ⟨fun g h w => (cancel_epi S.g).1 w⟩ }

lemma app_surjective {S : ShortComplex X.Modules} (hS : S.ShortExact) (h : flq X S.X₁)
    (U : X.Opens) : Function.Surjective (S.g.app U) := by
  have h1 := shortExact_toAb hS
  have h2 : TopCat.Sheaf.IsFlasque (S.map (toAb X)).X₁ := (flq_iff _).1 h
  exact (AddCommGrpCat.epi_iff_surjective _).1 (TopCat.Sheaf.IsFlasque.epi_of_shortExact h1)

lemma flq_quot {S : ShortComplex X.Modules} (hS : S.ShortExact) (h : flq X S.X₁)
    (h' : flq X S.X₂) : flq X S.X₃ := by
  intro U V i s
  obtain ⟨t, rfl⟩ := app_surjective hS h U s
  obtain ⟨t, rfl⟩ := h' i t
  exact ⟨S.g.app V t, (congr($(S.g.mapPresheaf.naturality (homOfLE i).op) t)).symm⟩

lemma flq_biprod (A B : X.Modules) (hA : flq X A) (hB : flq X B) : flq X (A ⊞ B) := by
  intro U V i s
  obtain ⟨a, ha⟩ := hA i ((biprod.fst : A ⊞ B ⟶ A).app U s)
  obtain ⟨b, hb⟩ := hB i ((biprod.snd : A ⊞ B ⟶ B).app U s)
  refine ⟨(biprod.inl : A ⟶ A ⊞ B).app V a + (biprod.inr : B ⟶ A ⊞ B).app V b, ?_⟩
  have h1 := congr($((biprod.inl : A ⟶ A ⊞ B).mapPresheaf.naturality (homOfLE i).op) a)
  have h2 := congr($((biprod.inr : B ⟶ A ⊞ B).mapPresheaf.naturality (homOfLE i).op) b)
  have h3 := congr($(congrArg (fun φ => Scheme.Modules.Hom.app φ U)
    (biprod.total : biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr = 𝟙 (A ⊞ B))) s)
  refine (map_add _ _ _).trans ?_
  refine (congrArg₂ (· + ·) h1.symm h2.symm).trans ?_
  refine Eq.trans ?_ h3
  change (biprod.inl : A ⟶ A ⊞ B).app U (A.presheaf.map (homOfLE i).op a) +
    (biprod.inr : B ⟶ A ⊞ B).app U (B.presheaf.map (homOfLE i).op b) = _
  rw [ha, hb]
  rfl

lemma flq_of_isZero (A : X.Modules) (h : IsZero A) : flq X A := by
  intro U V i s
  have h1 : 𝟙 A = 0 := h.eq_of_src _ _
  have h2 := congr($(congrArg (fun φ => Scheme.Modules.Hom.app φ U) h1) s)
  exact ⟨0, (map_zero _).trans h2.symm⟩

instance instIsClosedUnderIsomorphismsFlq : (flq X).IsClosedUnderIsomorphisms where
  of_iso {A B} e h := by
    intro U V i s
    obtain ⟨a, ha⟩ := h i (e.inv.app U s)
    refine ⟨e.hom.app V a, ?_⟩
    have h1 := congr($(e.hom.mapPresheaf.naturality (homOfLE i).op) a)
    refine h1.symm.trans ?_
    refine (congrArg (e.hom.app U) ha).trans ?_
    exact congr($(congrArg (fun φ => Scheme.Modules.Hom.app φ U) e.inv_hom_id) s)

section Godement

variable (N : X → Type u) [∀ x, AddCommGroup (N x)] [∀ x, Module (X.presheaf.stalk x) (N x)]

-- Sections of the module of discontinuous sections.
def GodSec (U : X.Opens) : Type u := ∀ x : U, N x

instance instAddCommGroupGodSec (U : X.Opens) : AddCommGroup (GodSec N U) :=
  inferInstanceAs (AddCommGroup (∀ x : U, N x))

instance instModuleGodSec (U : X.Opens) : Module Γ(X, U) (GodSec N U) where
  smul r f := fun x => X.presheaf.germ U x x.2 r • f x
  one_smul f := by
    funext x
    change X.presheaf.germ U x x.2 1 • f x = f x
    rw [map_one, one_smul]
  mul_smul r s f := by
    funext x
    change X.presheaf.germ U x x.2 (r * s) • f x =
      X.presheaf.germ U x x.2 r • X.presheaf.germ U x x.2 s • f x
    rw [map_mul, mul_smul]
  smul_zero r := by
    funext x
    exact smul_zero (X.presheaf.germ U x x.2 r)
  smul_add r f g := by
    funext x
    exact smul_add (X.presheaf.germ U x x.2 r) (f x) (g x)
  add_smul r s f := by
    funext x
    change X.presheaf.germ U x x.2 (r + s) • f x =
      X.presheaf.germ U x x.2 r • f x + X.presheaf.germ U x x.2 s • f x
    rw [map_add, add_smul]
  zero_smul f := by
    funext x
    change X.presheaf.germ U x x.2 0 • f x = 0
    rw [map_zero, zero_smul]

-- The presheaf of modules of discontinuous sections.
def godPre : PresheafOfModules.{u} X.ringCatSheaf.obj where
  obj U := ModuleCat.of (Γ(X, U.unop)) (GodSec N U.unop)
  map {U V} i := ModuleCat.ofHom (Y := (ModuleCat.restrictScalars
    (X.ringCatSheaf.obj.map i).hom).obj (ModuleCat.of (Γ(X, V.unop)) (GodSec N V.unop)))
    { toFun := fun f x => f ⟨x.1, i.unop.le x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun r f => by
        funext x
        change X.presheaf.germ U.unop x (i.unop.le x.2) r • f ⟨x.1, i.unop.le x.2⟩ =
          X.presheaf.germ V.unop x x.2 (X.presheaf.map i r) • f ⟨x.1, i.unop.le x.2⟩
        congr 1
        exact (X.presheaf.germ_res_apply i.unop x x.2 r).symm }
  map_id U := by
    ext f
    rfl
  map_comp f g := by
    ext f
    rfl

-- The sheaf of modules of discontinuous sections.
def god : X.Modules where
  val := godPre N
  isSheaf := by
    refine (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget Ab.{u}) _).mpr ?_
    refine TopCat.Presheaf.isSheaf_of_isSheafUniqueGluing_types _ ?_
    intro ι U sf hsf
    change ∀ i, GodSec N (U i) at sf
    have key : ∀ i j (x : X) (hi : x ∈ U i) (hj : x ∈ U j), sf i ⟨x, hi⟩ = sf j ⟨x, hj⟩ := by
      intro i j x hi hj
      exact congrFun (hsf i j) ⟨x, hi, hj⟩
    classical
    have hex : ∀ x : (iSup U : X.Opens), ∃ i, (x : X) ∈ U i := fun x => Opens.mem_iSup.mp x.2
    refine ⟨fun x => sf (hex x).choose ⟨x, (hex x).choose_spec⟩, fun i => ?_, fun t ht => ?_⟩
    · funext x
      exact key _ _ _ _ _
    · funext x
      exact congrFun (ht (hex x).choose) ⟨x, (hex x).choose_spec⟩

lemma flq_god : flq X (god N) := by
  classical
  intro U V i s
  change GodSec N U at s
  refine ⟨show GodSec N V from fun x => if h : (x : X) ∈ U then s ⟨x, h⟩ else 0, ?_⟩
  funext x
  exact dite_eq_left x.2

end Godement

-- The embedding of a module into the module of its discontinuous sections.
def toGod (M : X.Modules) : M ⟶ god (fun x => M.presheaf.stalk x) where
  val := PresheafOfModules.homMk (M₁ := M.val) (M₂ := godPre (fun x => M.presheaf.stalk x))
    { app := fun U => AddCommGrpCat.ofHom (X := Γ(M, U.unop))
        (Y := AddCommGrpCat.of (GodSec (fun x => M.presheaf.stalk x) U.unop))
        (AddMonoidHom.mk' (fun m x => M.presheaf.germ U.unop x x.2 m) (fun a b => by
          funext x
          exact map_add (M.presheaf.germ U.unop x x.2).hom a b))
      naturality := fun U V i => by
        ext m
        funext x
        exact M.presheaf.germ_res_apply i.unop x.1 x.2 m }
    (fun U (r : Γ(X, U.unop)) (m : Γ(M, U.unop)) => by
      funext x
      exact Scheme.Modules.germ_smul M x U.unop x.2 r m)

instance instMonoToGod (M : X.Modules) : Mono (toGod M) := by
  refine ⟨fun a b hab => ?_⟩
  ext U m
  refine TopCat.Presheaf.section_ext (⟨M.presheaf, M.isSheaf⟩ : TopCat.Sheaf Ab.{u} X) U _ _ ?_
  intro x hx
  exact congrFun (congr($(congrArg (fun c => Scheme.Modules.Hom.app c U) hab) m)) ⟨x, hx⟩

/-- **Injective module sheaves are flasque.** Every injective object of the category of module
sheaves on a scheme is flasque. -/
lemma flq_of_injective (M : X.Modules) [Injective M] : flq X M := by
  intro U V i s
  have h1 : toGod M ≫ Injective.factorThru (𝟙 M) (toGod M) = 𝟙 M := Injective.comp_factorThru _ _
  obtain ⟨t, ht⟩ := flq_god (fun x => M.presheaf.stalk x) i ((toGod M).app U s)
  refine ⟨(Injective.factorThru (𝟙 M) (toGod M)).app V t, ?_⟩
  have h2 := congr($((Injective.factorThru (𝟙 M) (toGod M)).mapPresheaf.naturality
    (homOfLE i).op) t)
  refine h2.symm.trans ?_
  refine (congrArg ((Injective.factorThru (𝟙 M) (toGod M)).app U) ht).trans ?_
  exact congr($(congrArg (fun c => Scheme.Modules.Hom.app c U) h1) s)

/-- **Flasque module sheaves are adapted.** Let `G` be a functor from the category of module sheaves
on a scheme that sends `M₂ ⟶ M₃` to an epimorphism for every short exact sequence
`0 → M₁ → M₂ → M₃ → 0` in which `M₂ ⟶ M₃` is surjective on the sections over every open subset. The
class of the flasque module sheaves is adapted to `G` (`RightDerivedKInjective.IsAdapted`). -/
lemma isAdapted {D : Type*} [Category* D] (G : X.Modules ⥤ D)
    (hG : ∀ S : ShortComplex X.Modules, S.ShortExact →
      (∀ U, Function.Surjective (S.g.app U)) → Epi (G.map S.g)) :
    RightDerivedKInjective.IsAdapted G (flq X) where
  zero := flq_of_isZero
  biprod := flq_biprod
  quot _ hS := flq_quot hS
  epi S hS h := hG S hS (app_surjective hS h)

end

end MathlibExt.AlgebraicGeometry.FlasqueModules
