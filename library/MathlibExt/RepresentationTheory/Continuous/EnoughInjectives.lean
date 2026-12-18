/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RepresentationTheory.Continuous.DiscreteGModules
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.RepresentationTheory.Rep.Iso
public import Mathlib.Tactic.Group
public import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Discrete `G`-modules have enough injectives

For a topological group `G`, the smooth part of an action of `G` on an abelian group `X` is the
subgroup of elements whose stabilizer is open. It is a discrete `G`-module, and every equivariant
map from a discrete `G`-module to `X` lands in it. So the smooth part of an injective action is
injective among discrete `G`-modules. Actions of `G` on abelian groups have enough injectives,
since they are modules over the group ring, and embedding a discrete module into an injective
action and taking the smooth part gives an injective presentation.
-/

@[expose] public noncomputable section

open CategoryTheory DiscreteGModules
open scoped DiscreteGModules

namespace DiscreteGModules.SmoothPart

variable {G : Type} [Group G]

/-- The action of `g` on an element of `X`. -/
private abbrev act (X : Action (ModuleCat.{0} ℤ) G) (g : G) (x : X.V) : X.V := (X.ρ g).asHom.hom x

private lemma act_mul (X : Action (ModuleCat.{0} ℤ) G) (a b : G) (x : X.V) :
    act X (a * b) x = act X a (act X b x) := by
  simp only [act, map_mul]
  rfl

private lemma act_one (X : Action (ModuleCat.{0} ℤ) G) (x : X.V) : act X 1 x = x := by
  simp only [act, map_one]
  rfl

/-- The stabilizer of an element of `X`. -/
private def stab (X : Action (ModuleCat.{0} ℤ) G) (x : X.V) : Subgroup G where
  carrier := {g | act X g x = x}
  one_mem' := act_one X x
  mul_mem' := by
    intro a b ha hb
    change act X (a * b) x = x
    change act X b x = x at hb
    change act X a x = x at ha
    rw [act_mul, hb, ha]
  inv_mem' := by
    intro a ha
    change act X a x = x at ha
    change act X a⁻¹ x = x
    calc act X a⁻¹ x = act X a⁻¹ (act X a x) := by rw [ha]
      _ = x := by rw [← act_mul, inv_mul_cancel, act_one]

private lemma mem_stab {X : Action (ModuleCat.{0} ℤ) G} {x : X.V} {g : G} :
    g ∈ stab X x ↔ act X g x = x := Iff.rfl

private lemma act_hom {B I : Action (ModuleCat.{0} ℤ) G} (φ : B ⟶ I) (g : G) (b : B.V) :
    act I g (φ.hom.hom b) = φ.hom.hom (act B g b) :=
  (congrArg (fun f => f.hom b) (φ.comm g)).symm

variable [TopologicalSpace G]

private lemma isOpen_stab_of_isContinuous {Y : Action (ModuleCat.{0} ℤ) G} (hY : Y.IsContinuous)
    (y : Y.V) : IsOpen (stab Y y : Set G) := by
  have : DiscreteTopology ((forget₂ (ModuleCat.{0} ℤ) TopCat).obj Y.V) := ⟨rfl⟩
  exact continuous_discrete_rng.mp
    ((continuous_prod_of_discrete_right.mp ((Action.isContinuous_def Y).mp hY)) y) y

variable [IsTopologicalGroup G]

/-- The smooth part of `X`: the elements with an open stabilizer. -/
private def smooth (X : Action (ModuleCat.{0} ℤ) G) : Submodule ℤ X.V where
  carrier := {x | IsOpen (stab X x : Set G)}
  zero_mem' := by
    have : stab X 0 = ⊤ := by
      ext g
      simp only [mem_stab, act, map_zero, Subgroup.mem_top]
    change IsOpen (stab X 0 : Set G)
    rw [this]
    exact isOpen_univ
  add_mem' := by
    intro x y hx hy
    refine Subgroup.isOpen_mono (H₁ := stab X x ⊓ stab X y) ?_ (hx.inter hy)
    intro g hg
    rw [Subgroup.mem_inf, mem_stab, mem_stab] at hg
    rw [mem_stab, act, map_add]
    exact congrArg₂ (· + ·) hg.1 hg.2
  smul_mem' := by
    intro c x hx
    refine Subgroup.isOpen_mono (H₁ := stab X x) ?_ hx
    intro g hg
    rw [mem_stab] at hg
    rw [mem_stab, act, LinearMap.map_smul, show (ModuleCat.Hom.hom (X.ρ g).asHom) x = x from hg]

private lemma act_mem_smooth {X : Action (ModuleCat.{0} ℤ) G} {x : X.V} (hx : x ∈ smooth X)
    (h : G) : act X h x ∈ smooth X := by
  have heq : (stab X (act X h x) : Set G) = (fun g => h⁻¹ * g * h) ⁻¹' (stab X x : Set G) := by
    ext g
    simp only [Set.mem_preimage, SetLike.mem_coe, mem_stab]
    constructor
    · intro hg
      rw [act_mul, act_mul, hg, ← act_mul, inv_mul_cancel, act_one]
    · intro hg
      calc act X g (act X h x) = act X h (act X (h⁻¹ * g * h) x) := by
            rw [← act_mul, ← act_mul]
            congr 1
            group
        _ = act X h x := by rw [hg]
  change IsOpen (stab X (act X h x) : Set G)
  rw [heq]
  exact hx.preimage ((continuous_const.mul continuous_id).mul continuous_const)

/-- The smooth part of `X`, as a module. -/
private abbrev smoothV (X : Action (ModuleCat.{0} ℤ) G) : ModuleCat.{0} ℤ :=
  @ModuleCat.of ℤ _ (smooth X) (smooth X).addCommGroup (smooth X).module

/-- The action of `g` on the smooth part of `X`. -/
private def smoothAct (X : Action (ModuleCat.{0} ℤ) G) (g : G) : smoothV X ⟶ smoothV X :=
  @ModuleCat.ofHom ℤ _ (smooth X) (smooth X) (smooth X).addCommGroup (smooth X).module
    (smooth X).addCommGroup (smooth X).module
    ((X.ρ g).asHom.hom.restrict (fun _ hx => act_mem_smooth hx g))

/-- The smooth part of `X`, as an action. -/
private abbrev smoothObj (X : Action (ModuleCat.{0} ℤ) G) : Action (ModuleCat.{0} ℤ) G where
  V := smoothV X
  ρ :=
    { toFun := fun g => End.of (smoothAct X g)
      map_one' := by
        ext1
        apply ModuleCat.hom_ext
        refine DFunLike.ext _ _ fun x => ?_
        apply Subtype.ext
        exact act_one X x.1
      map_mul' := by
        intro a b
        ext1
        apply ModuleCat.hom_ext
        refine DFunLike.ext _ _ fun x => ?_
        apply Subtype.ext
        exact act_mul X a b x.1 }

private lemma act_smoothObj (X : Action (ModuleCat.{0} ℤ) G) (g : G) (x : smooth X) :
    @Subtype.val X.V (· ∈ smooth X) (act (smoothObj X) g x) = act X g x.1 := rfl

/-- The inclusion of the smooth part of `X` into `X`. -/
private def smoothι (X : Action (ModuleCat.{0} ℤ) G) : smoothObj X ⟶ X where
  hom := @ModuleCat.ofHom ℤ _ (smooth X) X.V (smooth X).addCommGroup (smooth X).module
    _ _ (smooth X).subtype
  comm _ := rfl

private lemma isOpen_setOf_act_eq (Y : Action (ModuleCat.{0} ℤ) G)
    (h : ∀ y : Y.V, IsOpen (stab Y y : Set G)) (y z : Y.V) :
    IsOpen {g : G | act Y g y = z} := by
  by_cases hz : ∃ g₀, act Y g₀ y = z
  · obtain ⟨g₀, rfl⟩ := hz
    have heq : {g : G | act Y g y = act Y g₀ y} =
        (fun g => g₀⁻¹ * g) ⁻¹' (stab Y y : Set G) := by
      ext g
      change act Y g y = act Y g₀ y ↔ act Y (g₀⁻¹ * g) y = y
      constructor
      · intro hg
        rw [act_mul, hg, ← act_mul, inv_mul_cancel, act_one]
      · intro hg
        calc act Y g y = act Y g₀ (act Y (g₀⁻¹ * g) y) := by
              rw [← act_mul]
              congr 1
              group
          _ = act Y g₀ y := by rw [hg]
    rw [heq]
    exact (h y).preimage (continuous_const.mul continuous_id)
  · rw [show {g : G | act Y g y = z} = ∅ from
      Set.eq_empty_of_forall_notMem (s := {g : G | act Y g y = z}) fun g hg => hz ⟨g, hg⟩]
    exact isOpen_empty

private lemma isContinuous_of_isOpen_stab (Y : Action (ModuleCat.{0} ℤ) G)
    (h : ∀ y : Y.V, IsOpen (stab Y y : Set G)) : Y.IsContinuous := by
  have : DiscreteTopology ((forget₂ (ModuleCat.{0} ℤ) TopCat).obj Y.V) := ⟨rfl⟩
  rw [Action.isContinuous_def, continuous_prod_of_discrete_right]
  intro y
  rw [continuous_discrete_rng]
  intro z
  exact isOpen_setOf_act_eq Y h y z

private lemma stab_smoothObj (X : Action (ModuleCat.{0} ℤ) G) (x : smooth X) :
    (stab (smoothObj X) x : Set G) = (stab X x.1 : Set G) := by
  ext g
  change act (smoothObj X) g x = x ↔ act X g x.1 = x.1
  constructor
  · intro hg
    exact (act_smoothObj X g x).symm.trans (congrArg (@Subtype.val X.V (· ∈ smooth X)) hg)
  · intro hg
    exact Subtype.ext ((act_smoothObj X g x).trans hg)

private lemma smoothObj_isContinuous (X : Action (ModuleCat.{0} ℤ) G) :
    (smoothObj X).IsContinuous := by
  apply isContinuous_of_isOpen_stab
  intro x
  rw [stab_smoothObj X x]
  exact x.2

private lemma mem_smooth_of_hom {B I : Action (ModuleCat.{0} ℤ) G}
    (hB : ∀ b : B.V, IsOpen (stab B b : Set G)) (φ : B ⟶ I) (b : B.V) :
    φ.hom.hom b ∈ smooth I := by
  refine Subgroup.isOpen_mono (H₁ := stab B b) ?_ (hB b)
  intro g hg
  rw [mem_stab] at hg ⊢
  rw [act_hom, hg]

/-- An equivariant map from an action whose stabilizers are open lands in the smooth part. -/
private def liftSmooth {B I : Action (ModuleCat.{0} ℤ) G}
    (hB : ∀ b : B.V, IsOpen (stab B b : Set G)) (φ : B ⟶ I) : B ⟶ smoothObj I where
  hom := @ModuleCat.ofHom ℤ _ B.V (smooth I) _ _ (smooth I).addCommGroup (smooth I).module
    (φ.hom.hom.codRestrict (smooth I) (mem_smooth_of_hom hB φ))
  comm g := by
    ext1
    refine DFunLike.ext _ _ fun b => ?_
    apply Subtype.ext
    exact (act_hom φ g b).symm

private lemma liftSmooth_smoothι {B I : Action (ModuleCat.{0} ℤ) G}
    (hB : ∀ b : B.V, IsOpen (stab B b : Set G)) (φ : B ⟶ I) :
    liftSmooth hB φ ≫ smoothι I = φ :=
  rfl

private lemma smoothι_mono (X : Action (ModuleCat.{0} ℤ) G) : Mono (smoothι X) where
  right_cancellation f g h := by
    ext1
    ext1
    refine DFunLike.ext _ _ fun z => ?_
    apply Subtype.ext
    exact congrArg (fun k => k.hom.hom z) h

/-- The inclusion of discrete `G`-modules into actions of `G` on abelian groups. -/
private abbrev incl (G : Type) [Group G] [TopologicalSpace G] :
    ContinuousGModule.{0, 0} G ⥤ Action (ModuleCat.{0} ℤ) G :=
  ObjectProperty.ι _ ⋙ ObjectProperty.ι _

omit [IsTopologicalGroup G] in
private lemma isOpen_stab_obj (M : ContinuousGModule.{0, 0} G) (m : M.obj.obj.V) :
    IsOpen (stab M.obj.obj m : Set G) :=
  isOpen_stab_of_isContinuous M.obj.property m

/-- The smooth part of an action, as a discrete `G`-module. -/
private def smoothDiscrete (X : Action (ModuleCat.{0} ℤ) G) : ContinuousGModule.{0, 0} G :=
  ⟨⟨smoothObj X, smoothObj_isContinuous X⟩, ⟨rfl⟩⟩

omit [IsTopologicalGroup G] in
private lemma mono_incl_map {A B : ContinuousGModule.{0, 0} G} (f : A ⟶ B) [Mono f] :
    Mono ((incl G).map f) := by
  have h₁ := ObjectProperty.preservesMonomorphisms_ι_of_isNormalEpiCategory
    (ContAction.IsDiscrete (V := ModuleCat.{0} ℤ) (G := G))
  have h₂ := ObjectProperty.preservesMonomorphisms_ι_of_isNormalEpiCategory
    (Action.IsContinuous (V := ModuleCat.{0} ℤ) (G := G))
  have : Mono ((ObjectProperty.ι _).map f) :=
    @Functor.PreservesMonomorphisms.preserves _ _ _ _ _ h₁ _ _ f (by assumption)
  exact h₂.preserves ((ObjectProperty.ι _).map f)

omit [IsTopologicalGroup G] in
private lemma incl_map_injective {A B : ContinuousGModule.{0, 0} G} {a b : A ⟶ B}
    (h : (incl G).map a = (incl G).map b) : a = b := by
  apply ObjectProperty.hom_ext
  apply ObjectProperty.hom_ext
  exact h

omit [IsTopologicalGroup G] in
private lemma mono_of_incl_map {A B : ContinuousGModule.{0, 0} G} (f : A ⟶ B)
    (h : Mono ((incl G).map f)) : Mono f :=
  ⟨fun a b hab => by
    apply incl_map_injective
    have h' := congrArg (incl G).map hab
    rw [Functor.map_comp, Functor.map_comp] at h'
    exact (cancel_mono _).mp h'⟩

/-- The smooth part of an injective action is injective among discrete `G`-modules. -/
private lemma smoothDiscrete_injective (X : Action (ModuleCat.{0} ℤ) G) [Injective X] :
    Injective (smoothDiscrete X) where
  factors {A B} g f _ := by
    have := smoothι_mono X
    have : Mono ((incl G).map f) := mono_incl_map f
    let φ : (incl G).obj B ⟶ X :=
      Injective.factorThru ((incl G).map g ≫ smoothι X) ((incl G).map f)
    refine ⟨ObjectProperty.homMk (ObjectProperty.homMk (liftSmooth (isOpen_stab_obj B) φ)), ?_⟩
    apply incl_map_injective
    have key : (incl G).map f ≫ liftSmooth (isOpen_stab_obj B) φ = (incl G).map g := by
      refine (cancel_mono (smoothι X)).mp ?_
      rw [Category.assoc, liftSmooth_smoothι]
      exact Injective.comp_factorThru _ _
    exact ((incl G).map_comp _ _).trans key

end DiscreteGModules.SmoothPart

namespace DiscreteGModules

/-- Actions of a group on abelian groups have enough injectives: they are modules over the
group ring. -/
private lemma enoughInjectives_action (G : Type) [Group G] :
    EnoughInjectives (Action (ModuleCat.{0} ℤ) G) := by
  have : EnoughInjectives (Rep.{0, 0, 0} ℤ G) :=
    EnoughInjectives.of_equivalence (Rep.equivalenceModuleMonoidAlgebra (k := ℤ) (G := G)).functor
  exact EnoughInjectives.of_equivalence (Rep.ActionToRep ℤ G)

end DiscreteGModules

namespace WantedExt.AlgebraicGeometry.BrauerInteroperabilityWanted

open DiscreteGModules.SmoothPart

/-- For every topological group $G$, the category of discrete $G$-modules (`ContinuousGModule`:
abelian groups with an action of $G$ that is continuous for the discrete topology) has enough
injectives. -/
theorem source_enough_injectives (G : Type) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] :
    EnoughInjectives (ContinuousGModule.{0, 0} G) where
  presentation M := by
    have := DiscreteGModules.enoughInjectives_action G
    let p := (EnoughInjectives.presentation ((incl G).obj M)).some
    have := p.injective
    have := p.mono
    have := smoothDiscrete_injective p.J
    let ψ := liftSmooth (isOpen_stab_obj M) p.f
    have hψ : Mono ψ := mono_of_mono_fac (liftSmooth_smoothι (isOpen_stab_obj M) p.f)
    let f : M ⟶ smoothDiscrete p.J := ObjectProperty.homMk (ObjectProperty.homMk ψ)
    have : Mono f := mono_of_incl_map f hψ
    exact ⟨{ J := smoothDiscrete p.J
             f := f }⟩

attribute [instance] source_enough_injectives

end WantedExt.AlgebraicGeometry.BrauerInteroperabilityWanted
