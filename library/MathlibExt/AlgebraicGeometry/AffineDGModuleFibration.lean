/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DerivedQCohModuleFamilies
import MathlibExt.AlgebraicTopology.CategoricalSource.HornBasic
import MathlibExt.Topology.Homotopy.BasepointChange
import MathlibExt.Topology.Homotopy.WeakHomotopyEquivalence

/-!
# The cocartesian family of affine DG modules

Restriction acts on all right modules. The objects in the total category
are cofibrant, but a restricted target in a mapping space can be arbitrary.
The coherent nerve projects to the ordinary nerve by recording the algebra
arrow of each mapping simplex. Its identity summands recover the native fibres.

For an outer horn, the given faces and composites determine the sides and
the zero face of the long mapping cube. Complementing interior vertices
identifies this part with a horn in the opposite cube. Fill it inside the
prescribed summand, then use the enriched adjunction to recover the missing
tail cube from the one face. This gives the relative lifting property for
the mixed edges of the scalar-extension homotopy.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MathlibExt.AlgebraicGeometry.AffineDGModuleFibration

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.MonoidalCategory
open _root_.Opposite
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.PerfectDGModuleModels
open MathlibExt.CategoryTheory.DGScalarExtensionModels
open MathlibExt.CategoryTheory.NativeDGNerveModels
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.AlgebraicTopology.CategoricalCocartesianSections
open MathlibExt.AlgebraicTopology.QuasicategoricalModels
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.DerivedQCohModuleFamilies
open scoped Simplicial

universe u

variable {k : Type u} [CommRing k]

section Restriction

variable {C D : DGCat k}

/-- Use `DGFunctor.dgHom_ext` after identifying both modules. -/
private theorem component_heq {M N M' N' : RightModule k C} (p : M = M') (q : N = N')
    {i : ℤ} {a : DGHom k i M N} {b : DGHom k i M' N'}
    (h : ∀ x, HEq (DGFunctor.dgApp k i x a) (DGFunctor.dgApp k i x b)) :
    HEq a b := by
  subst M' N'
  exact heq_of_eq (DGFunctor.dgHom_ext k fun x => eq_of_heq (h x))

/-- Apply `EnrichedFunctor.ext` using `component_heq` in every cochain degree. -/
private theorem restriction_ext
    {F G : EnrichedFunctor (Cochains k) (RightModule k C) (RightModule k D)}
    (e : ∀ M, F.obj M = G.obj M)
    (h : ∀ (M N : RightModule k C) (i : ℤ) (a : DGHom k i M N) (x : Dᵒᵖ),
      HEq (DGFunctor.dgApp k i x (F.dgMap i a)) (DGFunctor.dgApp k i x (G.dgMap i a))) :
    F = G := by
  refine EnrichedFunctor.ext (Cochains k) e ?_
  intro M N
  ext i a
  have p := component_heq (e M) (e N) (h M N i a)
  rw [EnrichedFunctor.dgMap_apply, EnrichedFunctor.dgMap_apply] at p
  have cast {X Y : Cochains k} (q : X = Y) {a : X.X i} {b : Y.X i} (r : HEq a b) :
      ((eqToHom q).f i).hom a = b := by
    subst Y
    exact eq_of_heq r
  exact cast _ p

variable {N : ShuffleAlgebraFunctor k} (S : AffineScalarSystem N) {A B E : SAlg k}

private theorem restriction_id (A : SAlg k) :
    (S.restriction A A (𝟙 A)).functor =
      EnrichedFunctor.id (Cochains k) (RightModule k (coefficientCategory N A)) := by
  apply restriction_ext
  · intro M
    rw [(S.restriction A A (𝟙 A)).object_eq]
    unfold coefficientMap
    rw [N.functor.map_id]
    rfl
  · intro M P i a x
    rw [EnrichedFunctor.id_dgMap]
    exact (S.restriction A A (𝟙 A)).component_eq M P i a x

private theorem restriction_comp (f : A ⟶ B) (g : B ⟶ E) :
    ((S.restriction B E g).functor.comp (Cochains k) (S.restriction A B f).functor) =
      (S.restriction A E (f ≫ g)).functor := by
  apply restriction_ext
  · intro M
    change (S.restriction A B f).functor.obj ((S.restriction B E g).functor.obj M) = _
    rw [(S.restriction A B f).object_eq, (S.restriction B E g).object_eq,
      (S.restriction A E (f ≫ g)).object_eq]
    unfold coefficientMap
    rw [N.functor.map_comp]
    rfl
  · intro M P i a x
    rw [EnrichedFunctor.comp_dgMap]
    exact ((S.restriction A B f).component_eq _ _ _ _ x).trans
      (((S.restriction B E g).component_eq M P i a (op ((coefficientMap N f).obj x.unop))).trans
        ((S.restriction A E (f ≫ g)).component_eq M P i a x).symm)

end Restriction

variable {N : ShuffleAlgebraFunctor k} (S : AffineScalarSystem N)
    {A B D E : SAlg k}

private abbrev Raw (N : ShuffleAlgebraFunctor k) (A : SAlg k) :=
  DGSimplicial (k := k) (RightModule k (coefficientCategory N A))

private abbrev Fibre (N : ShuffleAlgebraFunctor k) (A : SAlg k) :=
  DGSimplicial (k := k) (DGDerivedModules k (coefficientCategory N A))

private def forgetFibre (X : Fibre N A) : Raw N A :=
  ForgetEnrichment.of _ ((op ∘ op)
    ((ForgetEnrichment.to SSet.{u} X).underlying k).obj)

private def pull (f : A ⟶ B) : EnrichedFunctor SSet.{u} (Raw N B) (Raw N A) :=
  dgSimplicialFunctor (S.restriction A B f).functor

/-- Use `restriction_id` and `Functor.map_id` on the native mapping spaces. -/
private theorem pull_id (A : SAlg k) :
    pull S (𝟙 A) = EnrichedFunctor.id SSet.{u} (Raw N A) := by
  unfold pull
  rw [restriction_id]
  refine EnrichedFunctor.ext SSet (fun _ => rfl) ?_
  intro X Y
  rw [eqToHom_refl, Category.comp_id]
  exact (cochainToSSet k).map_id _

/-- Use `restriction_comp` and `Functor.map_comp` on the native mapping spaces. -/
private theorem pull_comp (f : A ⟶ B) (g : B ⟶ D) :
    pull S (f ≫ g) = (pull S g).comp SSet (pull S f) := by
  unfold pull
  rw [← restriction_comp]
  refine EnrichedFunctor.ext SSet (fun _ => rfl) ?_
  intro X Y
  rw [eqToHom_refl, Category.comp_id]
  exact (cochainToSSet k).map_comp _ _

private structure Point {N : ShuffleAlgebraFunctor k} (_S : AffineScalarSystem N) where
  base : SAlg k
  mod : Fibre N base

variable {S}

private abbrev Point.raw (X : Point S) : Raw N X.base := forgetFibre X.mod

private abbrev space (X Y : Point S) (f : X.base ⟶ Y.base) : SSet.{u} :=
  X.raw ⟶[SSet.{u}] (pull S f).obj Y.raw

private def tagged (X Y : Point S) : SSet.{u} where
  obj n := Σ f : X.base ⟶ Y.base, (space X Y f).obj n
  map θ := ↾fun a => ⟨a.1, (space X Y a.1).map θ a.2⟩
  map_id n := by
    apply ConcreteCategory.hom_ext
    rintro ⟨f, a⟩
    exact congrArg (Sigma.mk f) (ConcreteCategory.congr_hom ((space X Y f).map_id n) a)
  map_comp θ φ := by
    apply ConcreteCategory.hom_ext
    rintro ⟨f, a⟩
    exact congrArg (Sigma.mk f) (ConcreteCategory.congr_hom ((space X Y f).map_comp θ φ) a)

section Operations

variable {U : Type*} {V : Type*} [EnrichedCategory SSet.{u} U] [EnrichedCategory SSet.{u} V]
    {n : SimplexCategoryᵒᵖ} {X Y Z T : U}

private abbrev At (X Y : U) (n : SimplexCategoryᵒᵖ) := (X ⟶[SSet.{u}] Y).obj n

private abbrev one (X : U) (n : SimplexCategoryᵒᵖ) : At X X n :=
  (eId SSet.{u} X).app n PUnit.unit

private abbrev mul (a : At X Y n) (b : At Y Z n) : At X Z n :=
  (eComp SSet.{u} X Y Z).app n (a, b)

private abbrev act (F : EnrichedFunctor SSet.{u} U V) (a : At X Y n) :
    At (F.obj X) (F.obj Y) n :=
  (F.map X Y).app n a

/-- Evaluate `e_id_comp` in simplicial degree `n`. -/
private theorem one_mul (a : At X Y n) : mul (one X n) a = a :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (e_id_comp SSet X Y) n) a

/-- Evaluate `e_comp_id` in simplicial degree `n`. -/
private theorem mul_one (a : At X Y n) : mul a (one Y n) = a :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (e_comp_id SSet X Y) n) a

/-- Evaluate `e_assoc` on a triple of mapping simplices. -/
private theorem mul_assoc (a : At X Y n) (b : At Y Z n) (c : At Z T n) :
    mul (mul a b) c = mul a (mul b c) := by
  let abc : ((X ⟶[SSet] Y) ⊗ (Y ⟶[SSet] Z) ⊗ (Z ⟶[SSet] T)).obj n := (a, b, c)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (e_assoc SSet X Y Z T) n) abc

/-- The pointwise form of `EnrichedFunctor.map_comp`. -/
private theorem act_mul (F : EnrichedFunctor SSet.{u} U V) (a : At X Y n) (b : At Y Z n) :
    act F (mul a b) = mul (act F a) (act F b) := by
  let ab : ((X ⟶[SSet] Y) ⊗ (Y ⟶[SSet] Z)).obj n := (a, b)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_comp X Y Z) n) ab

/-- The pointwise form of `EnrichedFunctor.map_id`. -/
private theorem act_one (F : EnrichedFunctor SSet.{u} U V) (X : U) (n : SimplexCategoryᵒᵖ) :
    act F (one X n) = one (F.obj X) n :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_id X) n) PUnit.unit

/-- Transport a mapping space in its target using `eqToHom`. -/
private def retarget (X : U) (p : Y = Z) : (X ⟶[SSet.{u}] Y) ⟶ (X ⟶[SSet.{u}] Z) :=
  eqToHom (congrArg (fun W => X ⟶[SSet.{u}] W) p)

private theorem retarget_heq (a : At X Y n) (p : Y = Z) :
    HEq ((retarget X p).app n a) a := by
  subst Z
  rfl

private theorem mul_heq {X' Y' Z' : U} {a : At X Y n} {a' : At X' Y' n}
    {b : At Y Z n} {b' : At Y' Z' n}
    (s : X = X') (p : Y = Y') (q : Z = Z') (h : HEq a a') (i : HEq b b') :
    HEq (mul a b) (mul a' b') := by
  subst X' Y' Z'
  rw [eq_of_heq h, eq_of_heq i]

private theorem act_heq {F G : EnrichedFunctor SSet.{u} U V}
    {Z' : U} {a : At X Z n} {a' : At X Z' n}
    (p : F = G) (q : Z = Z') (h : HEq a a') : HEq (act F a) (act G a') := by
  subst G Z'
  rw [eq_of_heq h]

end Operations

variable {X Y Z W : Point S} {n : SimplexCategoryᵒᵖ}

/-- Evaluate `pull_id` on the raw module. -/
private theorem unit_target (X : Point S) :
    X.raw = (pull S (𝟙 X.base)).obj X.raw :=
  congrArg (fun F => EnrichedFunctor.obj F X.raw) (pull_id S X.base).symm

/-- Evaluate `pull_comp` on the raw target. -/
private theorem comp_target (f : X.base ⟶ Y.base) (g : Y.base ⟶ Z.base) :
    (pull S f).obj ((pull S g).obj Z.raw) = (pull S (f ≫ g)).obj Z.raw :=
  congrArg (fun F => EnrichedFunctor.obj F Z.raw) (pull_comp S f g).symm

private def taggedId (X : Point S) : 𝟙_ SSet.{u} ⟶ tagged X X where
  app n := ↾fun a => ⟨𝟙 _, (eId SSet X.raw ≫ retarget X.raw (unit_target X)).app n a⟩
  naturality i j θ := by
    apply ConcreteCategory.hom_ext
    intro a
    exact congrArg (Sigma.mk (𝟙 X.base)) (ConcreteCategory.congr_hom
      ((eId SSet X.raw ≫ retarget X.raw (unit_target X)).naturality θ) a)

private def compose (f : X.base ⟶ Y.base) (g : Y.base ⟶ Z.base) :
    space X Y f ⊗ space Y Z g ⟶ space X Z (f ≫ g) :=
  (𝟙 _ ⊗ₘ (pull S f).map Y.raw ((pull S g).obj Z.raw)) ≫
    eComp SSet X.raw _ _ ≫ retarget X.raw (comp_target (X := X) (Y := Y) (Z := Z) f g)

private def taggedComp (X Y Z : Point S) : tagged X Y ⊗ tagged Y Z ⟶ tagged X Z where
  app n := ↾fun a => ⟨a.1.1 ≫ a.2.1, (compose (X := X) (Y := Y) (Z := Z) a.1.1 a.2.1).app n
    (a.1.2, a.2.2)⟩
  naturality i j θ := by
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨f, a⟩, ⟨g, b⟩⟩
    let ab : (space X Y f ⊗ space Y Z g).obj i := (a, b)
    have h := ConcreteCategory.congr_hom ((compose (X := X) (Y := Y) (Z := Z) f g).naturality θ)
      ab
    exact congrArg (Sigma.mk (f ≫ g)) h

private theorem compose_heq {f : X.base ⟶ Y.base} {g : Y.base ⟶ Z.base}
    (a : (space X Y f).obj n) (b : (space Y Z g).obj n) :
    HEq ((compose (X := X) (Y := Y) (Z := Z) f g).app n (a, b))
      (mul (X := X.raw) (Y := (pull S f).obj Y.raw)
        (Z := (pull S f).obj ((pull S g).obj Z.raw)) a
        (act (X := Y.raw) (Y := (pull S g).obj Z.raw) (pull S f) b)) :=
  retarget_heq _ (comp_target (X := X) (Y := Y) (Z := Z) f g)

private theorem tagged_id_comp (X Y : Point S) :
    (λ_ (tagged X Y)).inv ≫ taggedId X ▷ _ ≫ taggedComp X X Y = 𝟙 _ := by
  ext n ⟨f, a⟩
  refine Sigma.ext (Category.id_comp f) ?_
  let b := (retarget X.raw (unit_target X)).app n (one X.raw n)
  refine (compose_heq (X := X) (Y := X) (Z := Y) (f := 𝟙 _) (g := f) b a).trans ?_
  have p : (pull S (𝟙 X.base)).obj ((pull S f).obj Y.raw) = (pull S f).obj Y.raw := by
    rw [pull_id]
    rfl
  refine HEq.trans ?_ (heq_of_eq (one_mul (X := X.raw) (Y := (pull S f).obj Y.raw) a))
  refine mul_heq rfl (unit_target X).symm p (retarget_heq _ _) ?_
  exact act_heq (F := pull S (𝟙 X.base)) (G := EnrichedFunctor.id SSet (Raw N X.base))
    (X := X.raw) (Z := (pull S f).obj Y.raw) (a := a) (a' := a)
    (pull_id S X.base) rfl HEq.rfl

private theorem tagged_comp_id (X Y : Point S) :
    (ρ_ (tagged X Y)).inv ≫ _ ◁ taggedId Y ≫ taggedComp X Y Y = 𝟙 _ := by
  ext n ⟨f, a⟩
  refine Sigma.ext (Category.comp_id f) ?_
  let b := (retarget Y.raw (unit_target Y)).app n (one Y.raw n)
  refine (compose_heq (X := X) (Y := Y) (Z := Y) (f := f) (g := 𝟙 _) a b).trans ?_
  refine HEq.trans ?_ (heq_of_eq (mul_one (X := X.raw) (Y := (pull S f).obj Y.raw) a))
  refine mul_heq rfl rfl (congrArg (pull S f).obj (unit_target Y).symm) HEq.rfl ?_
  exact (act_heq (F := pull S f) (X := Y.raw) (a := b) (a' := one Y.raw n)
    rfl (unit_target Y).symm (retarget_heq _ _)).trans
      (heq_of_eq (act_one (pull S f) Y.raw n))

private theorem tagged_assoc (X Y Z W : Point S) :
    (α_ (tagged X Y) (tagged Y Z) (tagged Z W)).inv ≫
      taggedComp X Y Z ▷ _ ≫ taggedComp X Z W =
    _ ◁ taggedComp Y Z W ≫ taggedComp X Y W := by
  ext n ⟨⟨f, a⟩, ⟨g, b⟩, ⟨h, c⟩⟩
  refine Sigma.ext (Category.assoc f g h) ?_
  let ab := (compose (X := X) (Y := Y) (Z := Z) f g).app n (a, b)
  let bc := (compose (X := Y) (Y := Z) (Z := W) g h).app n (b, c)
  let b' := act (X := Y.raw) (Y := (pull S g).obj Z.raw) (pull S f) b
  let c' := act (X := Z.raw) (Y := (pull S h).obj W.raw) (pull S g) c
  let c'' := act (X := (pull S g).obj Z.raw)
    (Y := (pull S g).obj ((pull S h).obj W.raw)) (pull S f) c'
  have ab' := compose_heq (X := X) (Y := Y) (Z := Z) (f := f) (g := g) a b
  have bc' := compose_heq (X := Y) (Y := Z) (Z := W) (f := g) (g := h) b c
  refine (compose_heq (X := X) (Y := Z) (Z := W) (f := f ≫ g) (g := h) ab c).trans ?_
  refine HEq.trans ?_ (compose_heq (X := X) (Y := Y) (Z := W) (f := f) (g := g ≫ h) a bc).symm
  refine HEq.trans ?_ ((heq_of_eq (mul_assoc (X := X.raw) (Y := (pull S f).obj Y.raw)
    (Z := (pull S f).obj ((pull S g).obj Z.raw))
    (T := (pull S f).obj ((pull S g).obj ((pull S h).obj W.raw))) a b' c'')).trans ?_)
  · refine mul_heq rfl (comp_target (X := X) (Y := Y) (Z := Z) f g).symm
      (congrArg (fun F => EnrichedFunctor.obj F ((pull S h).obj W.raw)) (pull_comp S f g))
      ab' ?_
    exact act_heq (X := Z.raw) (Z := (pull S h).obj W.raw) (a := c) (a' := c)
      (pull_comp S f g) rfl HEq.rfl
  · symm
    refine mul_heq rfl rfl (congrArg (pull S f).obj
      (comp_target (X := Y) (Y := Z) (Z := W) g h).symm) HEq.rfl ?_
    refine (act_heq (F := pull S f) (X := Y.raw) rfl
      (comp_target (X := Y) (Y := Z) (Z := W) g h).symm bc').trans ?_
    exact heq_of_eq (act_mul (pull S f) (X := Y.raw) (Y := (pull S g).obj Z.raw)
      (Z := (pull S g).obj ((pull S h).obj W.raw)) b c')

private instance : EnrichedCategory SSet.{u} (Point S) where
  Hom := tagged
  id := taggedId
  comp := taggedComp
  id_comp := tagged_id_comp
  comp_id := tagged_comp_id
  assoc := tagged_assoc

private abbrev Total {N : ShuffleAlgebraFunctor k} (S : AffineScalarSystem N) :=
  ForgetEnrichment SSet.{u} (Point S)

open SSet
open scoped SSet.modelCategoryQuillen

private def injectTag (X Y : Point S) (f : X.base ⟶ Y.base) :
    space X Y f ⟶ tagged X Y where
  app _ := ↾fun a => ⟨f, a⟩
  naturality _ _ _ := by ext x; rfl

private instance (X Y : Point S) (f : X.base ⟶ Y.base) : Mono (injectTag X Y f) := by
  constructor
  intro K a b h
  ext n x
  have q := ConcreteCategory.congr_hom (NatTrans.congr_app h n) x
  change Sigma.mk (β := fun f => (space X Y f).obj n) f (a.app n x) = ⟨f, b.app n x⟩ at q
  exact eq_of_heq (Sigma.mk.inj q).2

private theorem factor {K : SSet.{u}} (a : K ⟶ tagged X Y) (f : X.base ⟶ Y.base)
    (h : ∀ n x, (a.app n x).1 = f) :
    ∃ b : K ⟶ space X Y f, b ≫ injectTag X Y f = a := by
  have ex (n) (x : K.obj n) : ∃ y, (injectTag X Y f).app n y = a.app n x := by
    have := h n x
    subst f
    exact ⟨_, rfl⟩
  choose b hb using ex
  refine ⟨{ app := fun n => ↾(b n), naturality := ?_ }, ?_⟩
  · intro i j θ
    ext x
    apply (mono_iff_injective ((injectTag X Y f).app j)).mp inferInstance
    change (injectTag X Y f).app j (b j (K.map θ x)) =
      (injectTag X Y f).app j ((space X Y f).map θ (b i x))
    rw [hb, a.naturality_apply, (injectTag X Y f).naturality_apply, hb]
  · ext n x
    exact hb n x

private instance (X Y : Point S) (f : X.base ⟶ Y.base) : KanComplex (space X Y f) := by
  change KanComplex ((cochainToSSet k).obj (dgHomComplex k
    ((ForgetEnrichment.to SSet X.raw).underlying k)
    ((ForgetEnrichment.to SSet ((pull S f).obj Y.raw)).underlying k)))
  infer_instance

/-- The tag is unchanged by the reindexing in `yonedaEquiv_symm_app`. -/
private theorem simplex_tag {m : ℕ} (a : Δ[m] ⟶ tagged X Y)
    (n) (s : (Δ[m] : SSet.{u}).obj n) :
    (a.app n s).1 = (yonedaEquiv a).1 := by
  conv_lhs => rw [← yonedaEquiv.symm_apply_apply a, yonedaEquiv_symm_app]
  rfl

private theorem shared_tag {m : ℕ} {i : Fin (m + 2)}
    (a : ∀ (j : Fin (m + 2)) (_ : j ≠ i), Δ[m] ⟶ tagged X Y)
    (h : horn.IsCompatible a) (p q : Fin (m + 2)) (hp : p ≠ i) (hq : q ≠ i) :
    (yonedaEquiv (a p hp)).1 = (yonedaEquiv (a q hq)).1 := by
  wlog hpq : p < q generalizing p q
  · rcases le_iff_lt_or_eq.mp (le_of_not_gt hpq) with hq' | rfl
    · exact (this q p hq hp hq').symm
    · rfl
  cases m with
  | zero => omega
  | succ m =>
    let t : (Δ[m] : SSet.{u}) _⦋0⦌ := stdSimplex.const _ 0 _
    have ht := ConcreteCategory.congr_hom (NatTrans.congr_app (h.δ_pred_comp p q hp hq hpq)
      (op ⦋0⦌)) t
    have ht' := congrArg Sigma.fst ht
    exact (simplex_tag (a p hp) _
      ((stdSimplex.δ (q.pred (Fin.ne_zero_of_lt hpq))).app _ t)).symm.trans
        (ht'.trans (simplex_tag (a q hq) _
        ((stdSimplex.δ (p.castPred (Fin.ne_last_of_lt hpq))).app _ t)))

/-- Compatibility forces all faces into the same summand, where `KanComplex.iff` applies. -/
private theorem tagged_kan (X Y : Point S) : KanComplex (tagged X Y) := by
  rw [KanComplex.iff]
  intro m i a h
  obtain ⟨q, hq⟩ := exists_ne i
  let f := (yonedaEquiv (a q hq)).1
  choose b hb using fun j hj => factor (a j hj) f fun n x =>
    (simplex_tag (a j hj) n x).trans (shared_tag a h j q hj hq)
  have hb' : horn.IsCompatible b := by
    cases m with
    | zero => trivial
    | succ m =>
      intro j l hj hl hjl
      rw [← cancel_mono (injectTag X Y f), Category.assoc, Category.assoc, hb, hb]
      exact h.δ_pred_comp _ _ hj hl hjl
  obtain ⟨t, ht⟩ := hb'.exists_lift_of_kanComplex
  exact ⟨t ≫ injectTag X Y f, fun j hj => by rw [← Category.assoc, ht j hj, hb]⟩

private instance (S : AffineScalarSystem N) : Quasicategory (SimplicialNerve (Total S)) :=
  @SimplicialNerve.quasicategory (Total S) _ _ fun X Y =>
    tagged_kan (ForgetEnrichment.to SSet X) (ForgetEnrichment.to SSet Y)

open SimplicialThickening

private abbrev Line (m : ℕ) := SimplicialThickening (ULift.{u} (Fin (m + 1)))

variable {m : ℕ} {i j l : Fin (m + 1)}

private abbrev vx (i : Fin (m + 1)) : Line.{u} m := ⟨⟨i⟩⟩

private abbrev Ch (i j : Fin (m + 1)) (n : SimplexCategoryᵒᵖ) :=
  ComposableArrows (SimplicialThickening.Path (ULift.up.{u} i) (ULift.up.{u} j)) n.unop.len

private abbrev fullPath (h : i ≤ j) (n : SimplexCategoryᵒᵖ) : Ch.{u} i j n :=
  (Functor.const _).obj (Path.Icc (show ULift.up.{u} i ≤ ULift.up.{u} j from h))

private abbrev pt (a : Total S) := ForgetEnrichment.to SSet a

private abbrev Simplex (S : AffineScalarSystem N) (m : ℕ) :=
  EnrichedFunctor SSet (Line.{u} m) (Total S)

private abbrev value (a : Simplex S m) (p : Ch.{u} i j n) :
    (tagged (pt (a.obj (vx i))) (pt (a.obj (vx j)))).obj n :=
  (a.map (vx i) (vx j)).app n p

private theorem tag_change (a : Simplex S m) {d : SimplexCategoryᵒᵖ} (θ : n ⟶ d)
    (p : Ch.{u} i j n) :
    (value a (((vx i ⟶[SSet.{u}] vx j)).map θ p)).1 = (value a p).1 := by
  exact congrArg Sigma.fst ((a.map (vx i) (vx j)).naturality_apply θ p)

private abbrev edgeTag (a : Simplex S m) (h : i ≤ j) :=
  (value a (fullPath h (op ⦋0⦌))).1

/-- Every path includes into the full interval. This connects all vertices of the
path space, so the algebra arrow is independent of the chosen chain. -/
private theorem value_tag (a : Simplex S m) (h : i ≤ j) (p : Ch.{u} i j n) :
    (value a p).1 = edgeTag a h := by
  let r : p.obj 0 ⟶ (fullPath.{u} h (op ⦋0⦌)).obj 0 := InducedCategory.homMk
    (homOfLE (by
      change (p.obj 0).I ⊆ (Path.Icc (show ULift.up.{u} i ≤ ULift.up.{u} j from h)).I
      rw [Path.Icc_I]
      exact fun t ht => ⟨(p.obj 0).left_le _ ht, (p.obj 0).le_right _ ht⟩))
  let e : Ch.{u} i j (op ⦋1⦌) := ComposableArrows.mk₁ r
  have h₀ := tag_change a (SimplexCategory.δ (1 : Fin 2)).op e
  have h₁ := tag_change a (SimplexCategory.δ (0 : Fin 2)).op e
  have hp := tag_change a (SimplexCategory.const ⦋0⦌ n.unop 0).op p
  refine hp.symm.trans (Eq.trans ?_ (h₀.trans (h₁.symm.trans ?_)))
  · exact congrArg (fun q : Ch.{u} i j (op ⦋0⦌) => (value a q).1)
      (ComposableArrows.ext₀ rfl)
  · exact congrArg (fun q : Ch.{u} i j (op ⦋0⦌) => (value a q).1)
      (ComposableArrows.ext₀ rfl)

private def project (a : Simplex S m) : ComposableArrows (SAlg k) m where
  obj i := (pt (a.obj (vx i))).base
  map h := edgeTag a (leOfHom h)
  map_id i := by
    refine (value_tag a le_rfl (one (vx.{u} i) (op ⦋0⦌))).symm.trans ?_
    exact congrArg Sigma.fst (act_one a (vx i) (op ⦋0⦌))
  map_comp {i j l} f g := by
    let p := fullPath.{u} (leOfHom f) (op ⦋0⦌)
    let q := fullPath.{u} (leOfHom g) (op ⦋0⦌)
    refine (value_tag a (leOfHom (f ≫ g))
      (mul (X := vx i) (Y := vx j) (Z := vx l) p q)).symm.trans ?_
    exact congrArg Sigma.fst (act_mul a (X := vx i) (Y := vx j) (Z := vx l) p q)

private def projection (S : AffineScalarSystem N) :
    SimplicialNerve (Total S) ⟶ nerve (SAlg k) where
  app _ := ↾fun a => project a
  naturality n d θ := by
    apply ConcreteCategory.hom_ext
    intro a
    refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
    intro i j h
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    let F := SimplicialThickening.functor.{u} θ.unop.toOrderHom.uliftMap
    exact value_tag a (θ.unop.toOrderHom.monotone (leOfHom h))
      (act F (X := vx i) (Y := vx j) (fullPath (leOfHom h) (op ⦋0⦌)))

/-- The first and last faces give the data required by `ComposableArrows.ext_succ`. -/
private theorem inner_unique {i : Fin (m + 3)} (h₀ : 0 < i) (h₁ : i < Fin.last _)
    {a b : Δ[m + 2] ⟶ nerve (SAlg k)} (h : Λ[m + 2, i].ι ≫ a = Λ[m + 2, i].ι ≫ b) :
    a = b := by
  have face (j : Fin (m + 3)) (hj : j ≠ i) :
      (nerve (SAlg k)).δ j (yonedaEquiv a) = (nerve (SAlg k)).δ j (yonedaEquiv b) := by
    apply yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, ← stdSimplex.δ_comp_yonedaEquiv_symm,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply, ← horn.ι_ι i j hj,
      Category.assoc, Category.assoc, h]
  have hl := face (Fin.last _) h₁.ne'
  have δl (x : ComposableArrows (SAlg k) (m + 2)) :
      (nerve (SAlg k)).δ (Fin.last _) x = x.δlast := by
    have e : (SimplexCategory.toCat.map (SimplexCategory.δ (Fin.last (m + 2)))).toFunctor =
        Fin.castSuccFunctor (m + 2) := by
      refine CategoryTheory.Functor.ext (fun i => ?_) (by intros; rfl)
      exact Fin.succAbove_last_apply _
    exact congrArg (fun G => G ⋙ x) e
  rw [δl, δl] at hl
  refine yonedaEquiv.injective (ComposableArrows.ext_succ
    (CategoryTheory.Functor.congr_obj hl 0) (face 0 h₀.ne) ?_)
  exact CategoryTheory.Functor.congr_hom hl (homOfLE (show (0 : Fin (m + 2)) ≤ 1 from
    Fin.zero_le _))

/-- Apply `Quasicategory.hornFilling` upstairs and `inner_unique` downstairs. -/
private theorem projection_inner (S : AffineScalarSystem N) : InnerFibration (projection S) := by
  constructor
  intro _ _ _ hi
  obtain ⟨i, h₀, h₁⟩ := hi
  refine ⟨fun {a b} sq => ?_⟩
  obtain ⟨t, ht⟩ := Quasicategory.hornFilling h₀ h₁ a
  refine ⟨⟨t, ht.symm, inner_unique h₀ h₁ ?_⟩⟩
  rw [← Category.assoc, ← ht]
  exact sq.w

section Vertical

variable (S) {U V T : Fibre N A}

private abbrev over (S : AffineScalarSystem N) (U : Fibre N A) : Total S :=
  ForgetEnrichment.of SSet (⟨A, U⟩ : Point S)

private def verticalIso (U V : Fibre N A) :
    (U ⟶[SSet] V) ≅ space (pt (over S U)) (pt (over S V)) (𝟙 A) :=
  eqToIso (congrArg (fun X => forgetFibre U ⟶[SSet] X) (unit_target (pt (over S V))))

private def vertical (U V : Fibre N A) : (U ⟶[SSet] V) ⟶ (over S U ⟶[SSet] over S V) :=
  (verticalIso S U V).hom ≫ injectTag (pt (over S U)) (pt (over S V)) (𝟙 A)

private instance (U V : Fibre N A) : Mono (vertical S U V) := by
  unfold vertical
  infer_instance

/-- Apply `retarget_heq` to the identity algebra arrow. -/
private theorem vert_heq (a : At U V n) :
    HEq (((verticalIso S U V).hom).app n a) a :=
  retarget_heq (X := forgetFibre U) (Y := forgetFibre V) a (unit_target (pt (over S V)))

private theorem vertical_comp (a : At U V n) (b : At V T n) :
    (vertical S U T).app n (mul a b) =
      mul (X := over S U) (Y := over S V) (Z := over S T)
        ((vertical S U V).app n a) ((vertical S V T).app n b) := by
  symm
  refine Sigma.ext (Category.id_comp (𝟙 A)) ?_
  let a' := (verticalIso S U V).hom.app n a
  let b' := (verticalIso S V T).hom.app n b
  refine (compose_heq (X := pt (over S U)) (Y := pt (over S V)) (Z := pt (over S T))
    (f := 𝟙 A) (g := 𝟙 A) a' b').trans ?_
  refine HEq.trans ?_ (vert_heq S (U := U) (V := T) (mul a b)).symm
  have p : (pull S (𝟙 A)).obj ((pull S (𝟙 A)).obj (forgetFibre T)) = forgetFibre T := by
    rw [pull_id]
    rfl
  refine mul_heq (X := forgetFibre U) (X' := forgetFibre U)
    (Y' := forgetFibre V) (Z' := forgetFibre T) (a' := a) (b' := b) rfl
    (unit_target (pt (over S V))).symm p (vert_heq S (U := U) (V := V) a) ?_
  exact act_heq (F := pull S (𝟙 A)) (G := EnrichedFunctor.id SSet (Raw N A))
    (X := forgetFibre V) (Z' := forgetFibre T) (a := b') (a' := b) (pull_id S A)
    (unit_target (pt (over S T))).symm (vert_heq S (U := V) (V := T) b)

private def includeFibre (A : SAlg k) : EnrichedFunctor SSet (Fibre N A) (Total S) where
  obj := over S
  map := vertical S
  map_id U := by ext n a; rfl
  map_comp U V T := by
    ext n ⟨a, b⟩
    exact vertical_comp S (U := U) (V := V) (T := T) a b

end Vertical

section FibreEquivalence

private theorem over_injective (A : SAlg k) :
    Function.Injective (over (A := A) S) := by
  intro U V h
  change Point.mk A U = Point.mk A V at h
  exact eq_of_heq (Point.mk.inj h).2

private theorem over_surj (A : SAlg k) (X : Total S) (h : (pt X).base = A) :
    ∃ U : Fibre N A, over S U = X := by
  subst A
  exact ⟨(pt X).mod, rfl⟩

/-- A simplex over the constant algebra diagram factors through the identity summands. -/
private theorem fibre_factor (a : Simplex S m)
    (h : project a = (Functor.const _).obj A) :
    ∃ b : EnrichedFunctor SSet (Line.{u} m) (Fibre N A), b.comp SSet (includeFibre S A) = a := by
  choose U hU using fun i : Line.{u} m =>
    over_surj A (a.obj i) (CategoryTheory.Functor.congr_obj h i.as.down)
  obtain ⟨o, maps, ids, comps⟩ := a
  change ∀ i, over S (U i) = o i at hU
  obtain rfl : o = fun i => over S (U i) := (funext hU).symm
  let a : Simplex S m := ⟨_, maps, ids, comps⟩
  have lift (x y : Line.{u} m) :
      ∃ b : (x ⟶[SSet] y) ⟶ (U x ⟶[SSet] U y), b ≫ vertical S (U x) (U y) = maps x y := by
    obtain ⟨⟨i⟩⟩ := x
    obtain ⟨⟨j⟩⟩ := y
    obtain ⟨b, hb⟩ := factor (X := pt (over S (U (vx i)))) (Y := pt (over S (U (vx j))))
      (maps _ _) (𝟙 A) (by
        intro n p
        have le : i ≤ j := ULift.up_le.mp (Path.le (p.obj 0))
        refine (value_tag a le p).trans ?_
        have e := CategoryTheory.Functor.congr_hom h (homOfLE le)
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at e
        exact e)
    refine ⟨b ≫ (verticalIso S _ _).inv, ?_⟩
    rw [vertical, Category.assoc, Iso.inv_hom_id_assoc]
    exact hb
  choose b hb using lift
  refine ⟨{ obj := U, map := b, map_id := ?_, map_comp := ?_ }, ?_⟩
  · intro x
    rw [← cancel_mono (vertical S (U x) (U x)), Category.assoc, hb, ids]
    exact ((includeFibre S A).map_id _).symm
  · intro x y z
    rw [← cancel_mono (vertical S (U x) (U z)), Category.assoc, hb, comps, Category.assoc]
    change _ = _ ≫ eComp SSet _ _ _ ≫ (includeFibre S A).map _ _
    rw [EnrichedFunctor.map_comp, ← Category.assoc, tensorHom_comp_tensorHom]
    change _ = ((b x y ≫ vertical S _ _) ⊗ₘ (b y z ≫ vertical S _ _)) ≫ _
    rw [hb, hb]
    rfl
  · refine EnrichedFunctor.ext SSet (fun _ => rfl) ?_
    intro x y
    rw [eqToHom_refl, Category.comp_id]
    exact hb x y

private theorem fibre_inj (A : SAlg k) (m : ℕ) :
    Function.Injective ((simplicialNerveMap (includeFibre S A)).app (op ⦋m⦌)) := by
  rintro ⟨o, f, i, c⟩ ⟨o', g, i', c'⟩ h
  rw [simplicialNerveMap_app, simplicialNerveMap_app] at h
  have e : o = o' := funext fun x => over_injective (S := S) A
    (congrArg (fun a : Simplex S m => a.obj x) h)
  subst o'
  refine EnrichedFunctor.ext SSet (fun _ => rfl) ?_
  intro x y
  rw [eqToHom_refl, Category.comp_id]
  change f x y = g x y
  apply (cancel_mono (vertical S (o x) (o y))).mp
  simp only [EnrichedFunctor.comp] at h
  have he := (EnrichedFunctor.mk.inj h).2
  exact congrFun (congrFun (eq_of_heq he) x) y

private abbrev native (N : ShuffleAlgebraFunctor k) (A : SAlg k) :=
  SimplicialNerve (Fibre N A)

private def realize (S : AffineScalarSystem N) (A : SAlg k) :
    native N A ⟶ moduleFibre (projection S) A :=
  pullback.lift (simplicialNerveMap (includeFibre S A)) (stdSimplex.isTerminalObj₀.from _)
    (by
      apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      intro a
      simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, simplicialNerveMap_app]
      refine CategoryTheory.Functor.ext (fun x => rfl) ?_
      intro x y f
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl)

/-- Use `pullback.lift_fst` to compute the inclusion into the total space. -/
private theorem realize_fst (S : AffineScalarSystem N) (A : SAlg k) :
    realize S A ≫ pullback.fst _ _ = simplicialNerveMap (includeFibre S A) :=
  pullback.lift_fst _ _ _

private instance (S : AffineScalarSystem N) (A : SAlg k) : IsIso (realize S A) := by
  rw [NatTrans.isIso_iff_isIso_app]
  rintro ⟨⟨m⟩⟩
  rw [isIso_iff_bijective]
  constructor
  · intro a b h
    apply fibre_inj A m (S := S)
    rw [← realize_fst]
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, h]
  · intro x
    let y := yonedaEquiv.symm x ≫ pullback.fst (projection S) (algebraPoint A)
    have h : project (yonedaEquiv y) = (Functor.const _).obj A := by
      change (projection S).app _ (yonedaEquiv y) = _
      rw [← yonedaEquiv_comp]
      unfold y
      rw [Category.assoc, pullback.condition]
      refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
      intro i j f
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl
    obtain ⟨b, hb⟩ := fibre_factor (yonedaEquiv y) h
    refine ⟨b, yonedaEquiv.symm.injective ?_⟩
    rw [← SSet.yonedaEquiv_symm_comp]
    apply pullback.hom_ext
    · rw [Category.assoc, realize_fst]
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply, simplicialNerveMap_app]
      exact hb
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

end FibreEquivalence

/-- Use the actual isomorphism of fibres on functor cores and the realized
criterion `isWeakHomotopyEquivalence_iff_bijective`. -/
private theorem realize_weak (S : AffineScalarSystem N) (A : SAlg k) :
    CategoricalWeakEquivalence (realize S A) := by
  intro Z _
  have hp : IsIso (precomposition (realize S A) Z) := by
    unfold precomposition
    infer_instance
  let f := precomposition (realize S A) Z
  have : IsIso (coreMap f) :=
    ⟨coreMap (inv f), by rw [← coreMap_comp, IsIso.hom_inv_id, coreMap_id],
      by rw [← coreMap_comp, IsIso.inv_hom_id, coreMap_id]⟩
  let g := SSet.toTop.map (coreMap f)
  apply (SimplicialDerivedModels.isWeakHomotopyEquivalence_iff_bijective g).mpr
  refine ⟨?_, fun x n => HomotopyGroup.mapOfEqMonoidHom_bijective_of_homotopyEquiv
    (TopCat.homeoOfIso (asIso g)).toHomotopyEquiv n x⟩
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨TopCat.zerothHomotopyMap (inv g), ?_, ?_⟩
  · intro x
    rw [← TopCat.zerothHomotopyMap_comp_apply, IsIso.hom_inv_id,
      TopCat.zerothHomotopyMap_id_apply]
  · intro x
    rw [← TopCat.zerothHomotopyMap_comp_apply, IsIso.inv_hom_id,
      TopCat.zerothHomotopyMap_id_apply]

section Adjunction

open HomologicalComplex

private abbrev aw {I J K : Cochains k} (h : I ⊗ J ⟶ K) :
    (cochainToSSet k).obj I ⊗ (cochainToSSet k).obj J ⟶ (cochainToSSet k).obj K :=
  (β_ _ _).hom ≫ Functor.LaxMonoidal.μ (cochainToSSet k) J I ≫
    (cochainToSSet k).map ((β_ J I).hom ≫ h)

/-- Move both inputs through the two braidings and `Functor.LaxMonoidal.μ_natural`. -/
private theorem aw_pre {I J K I' J' : Cochains k} (a : I ⟶ I') (b : J ⟶ J')
    (h : I' ⊗ J' ⟶ K) :
    aw ((a ⊗ₘ b) ≫ h) = ((cochainToSSet k).map a ⊗ₘ (cochainToSSet k).map b) ≫ aw h := by
  unfold aw
  rw [BraidedCategory.braiding_naturality_assoc, Functor.LaxMonoidal.μ_natural_assoc,
    ← Functor.map_comp, BraidedCategory.braiding_naturality_assoc]

/-- The postcomposition law follows from `CategoryTheory.Functor.map_comp`. -/
private theorem aw_post {I J K K' : Cochains k} (h : I ⊗ J ⟶ K) (a : K ⟶ K') :
    aw (h ≫ a) = aw h ≫ (cochainToSSet k).map a := by
  unfold aw
  simp only [Functor.map_comp, Category.assoc]

private abbrev modObj (U : Fibre N A) :=
  (ForgetEnrichment.to SSet U).underlying k

private abbrev rawObj (P : Raw N A) :=
  (ForgetEnrichment.to SSet P).underlying k

variable (S) (f : A ⟶ B)

private abbrev push := dgSimplicialFunctor (S.extension A B f).functor

private def adj (U : Fibre N A) (P : Raw N B) :
    (forgetFibre ((push S f).obj U) ⟶[SSet] P) ≅
      (forgetFibre U ⟶[SSet] (pull S f).obj P) :=
  (cochainToSSet k).mapIso ((S.extension A B f).homIso (modObj U) (rawObj P))

variable {C D : DGCat k} {g : C ⟶ D} {R : RestrictionModel g}

private theorem adj_target_dg (L : ExtensionModel g R)
    (M : DGDerivedModules k C) (P Q : RightModule k D) :
    eComp (Cochains k) (L.functor.obj M).obj P Q ≫ (L.homIso M Q).hom =
      ((L.homIso M P).hom ⊗ₘ R.functor.map P Q) ≫
        eComp (Cochains k) M.obj (R.functor.obj P) (R.functor.obj Q) := by
  ext n : 1
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q h
  rw [comp_f, comp_f, tensorHom_eq_mapBifunctorMap, ι_mapBifunctorMap_assoc]
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro a b
  have key := L.target_naturality M P Q p q n a b h
  rw [← dgCompMap_tmul, ← dgCompMap_tmul, dgCompMap_def, dgCompMap_def] at key
  simpa [EnrichedFunctor.dgMap_apply] using key

private theorem adj_source_dg (L : ExtensionModel g R)
    (M T : DGDerivedModules k C) (P : RightModule k D) :
    (L.functor.map M T ⊗ₘ 𝟙 (dgHomComplex k (L.functor.obj T).obj P)) ≫
      eComp (Cochains k) (L.functor.obj M).obj (L.functor.obj T).obj P ≫ (L.homIso M P).hom =
      (𝟙 (dgHomComplex k M.obj T.obj) ⊗ₘ (L.homIso T P).hom) ≫
        eComp (Cochains k) M.obj T.obj (R.functor.obj P) := by
  ext n : 1
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q h
  rw [comp_f, comp_f, comp_f, tensorHom_eq_mapBifunctorMap, ι_mapBifunctorMap_assoc,
    tensorHom_eq_mapBifunctorMap, ι_mapBifunctorMap_assoc]
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro a b
  have key := L.source_naturality M T P p q n a b h
  rw [← dgCompMap_tmul, ← dgCompMap_tmul, dgCompMap_def, dgCompMap_def] at key
  simpa [EnrichedFunctor.dgMap_apply] using key

variable {U V : Fibre N A} {P Q : Raw N B}

/-- Transport `ExtensionModel.target_naturality` with the native Alexander–Whitney order. -/
private theorem adj_target (a : At (forgetFibre ((push S f).obj U)) P n) (b : At P Q n) :
    (adj S f U Q).hom.app n (mul a b) =
      mul (X := forgetFibre U) (Y := (pull S f).obj P) (Z := (pull S f).obj Q)
        ((adj S f U P).hom.app n a) (act (pull S f) b) := by
  have e := congrArg aw (adj_target_dg (S.extension A B f) (modObj U) (rawObj P) (rawObj Q))
  rw [aw_post, aw_pre] at e
  let ab : ((forgetFibre ((push S f).obj U) ⟶[SSet] P) ⊗ (P ⟶[SSet] Q)).obj n := (a, b)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app e n) ab

/-- Transport `ExtensionModel.source_naturality` with the native Alexander–Whitney order. -/
private theorem adj_source (a : At U V n) (b : At (forgetFibre ((push S f).obj V)) P n) :
    (adj S f U P).hom.app n (mul (X := forgetFibre ((push S f).obj U))
      (Y := forgetFibre ((push S f).obj V)) (Z := P) (act (push S f) a) b) =
      mul (X := forgetFibre U) (Y := forgetFibre V) (Z := (pull S f).obj P)
        a ((adj S f V P).hom.app n b) := by
  have e := congrArg aw (adj_source_dg (S.extension A B f) (modObj U) (modObj V) (rawObj P))
  rw [aw_pre, aw_post, aw_pre, (cochainToSSet k).map_id] at e
  erw [(cochainToSSet k).map_id (dgHomComplex k (modObj U).obj (modObj V).obj)] at e
  let ab : ((U ⟶[SSet] V) ⊗ (forgetFibre ((push S f).obj V) ⟶[SSet] P)).obj n := (a, b)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app e n) ab

private abbrev unit (U : Fibre N A) (n : SimplexCategoryᵒᵖ) :
    At (forgetFibre U) ((pull S f).obj (forgetFibre ((push S f).obj U))) n :=
  (adj S f U (forgetFibre ((push S f).obj U))).hom.app n (one (forgetFibre ((push S f).obj U)) n)

/-- Use `adj_target` with the identity simplex on the extended source. -/
private theorem unit_comp (b : At (forgetFibre ((push S f).obj U)) P n) :
    mul (unit S f U n) (act (pull S f) b) = (adj S f U P).hom.app n b := by
  simpa only [one_mul] using (adj_target S f (one _ n) b).symm

end Adjunction

section Extension

variable (S) (f : A ⟶ B) {U V T : Fibre N A}

private abbrev dest (U : Fibre N A) := over S ((push S f).obj U)

private def cross (U V : Fibre N A) : (U ⟶[SSet] V) ⟶ (over S U ⟶[SSet] dest S f V) :=
  (push S f).map U V ≫ (adj S f U (forgetFibre ((push S f).obj V))).hom ≫
    injectTag (pt (over S U)) (pt (dest S f V)) f

private abbrev crossVal (a : At U V n) :
    At (forgetFibre U) ((pull S f).obj (forgetFibre ((push S f).obj V))) n :=
  (adj S f U (forgetFibre ((push S f).obj V))).hom.app n (act (push S f) a)

private theorem vertical_cross (a : At U V n) (b : At V T n) :
    (cross S f U T).app n (mul a b) =
      mul (X := over S U) (Y := over S V) (Z := dest S f T)
        ((vertical S U V).app n a) ((cross S f V T).app n b) := by
  symm
  refine Sigma.ext (Category.id_comp f) ?_
  let a' := (verticalIso S U V).hom.app n a
  let b' := crossVal S f b
  let P := forgetFibre ((push S f).obj T)
  refine (compose_heq (X := pt (over S U)) (Y := pt (over S V)) (Z := pt (dest S f T))
    (f := 𝟙 A) (g := f) a' b').trans ?_
  change HEq _ (crossVal S f (mul a b))
  unfold crossVal
  rw [act_mul]
  refine HEq.trans ?_ (heq_of_eq (adj_source S f (U := U) (V := V) (P := P) a
    (act (push S f) b)).symm)
  have p : (pull S (𝟙 A)).obj ((pull S f).obj P) = (pull S f).obj P := by
    rw [pull_id]
    rfl
  refine mul_heq rfl (unit_target (pt (over S V))).symm p (vert_heq S (U := U) (V := V) a) ?_
  exact act_heq (F := pull S (𝟙 A)) (G := EnrichedFunctor.id SSet (Raw N A))
    (X := forgetFibre V) (a := b') (a' := b') (pull_id S A) rfl HEq.rfl

private theorem cross_vertical (a : At U V n) (b : At V T n) :
    (cross S f U T).app n (mul a b) =
      mul (X := over S U) (Y := dest S f V) (Z := dest S f T)
        ((cross S f U V).app n a)
        ((vertical S ((push S f).obj V) ((push S f).obj T)).app n (act (push S f) b)) := by
  symm
  refine Sigma.ext (Category.comp_id f) ?_
  let a' := crossVal S f a
  let b' := (verticalIso S ((push S f).obj V) ((push S f).obj T)).hom.app n (act (push S f) b)
  refine (compose_heq (X := pt (over S U)) (Y := pt (dest S f V)) (Z := pt (dest S f T))
    (f := f) (g := 𝟙 B) a' b').trans ?_
  change HEq _ (crossVal S f (mul a b))
  unfold crossVal
  rw [act_mul]
  refine HEq.trans ?_ (heq_of_eq (adj_target S f (U := U)
    (P := forgetFibre ((push S f).obj V)) (Q := forgetFibre ((push S f).obj T))
    (act (push S f) a) (act (push S f) b)).symm)
  have p := (unit_target (pt (dest S f T))).symm
  refine mul_heq rfl rfl (congrArg (pull S f).obj p) HEq.rfl ?_
  exact act_heq (F := pull S f) (X := forgetFibre ((push S f).obj V))
    (a := b') (a' := act (push S f) b) rfl p (vert_heq S (act (push S f) b))

private def unitIso (U : Fibre N A) (Z : Total S) (g : B ⟶ (pt Z).base) :
    space (pt (dest S f U)) (pt Z) g ≅ space (pt (over S U)) (pt Z) (f ≫ g) :=
  adj S f U ((pull S g).obj (pt Z).raw) ≪≫ eqToIso
    (congrArg (fun P => forgetFibre U ⟶[SSet] P)
      (comp_target (X := pt (over S U)) (Y := pt (dest S f U)) (Z := pt Z) f g))

/-- Precomposition by the mixed edge identifies the chosen outgoing summand over
`g` with the summand over `f ≫ g`, by the adjunction on arbitrary targets. -/
private theorem unitIso_comp (U : Fibre N A) (Z : Total S) (g : B ⟶ (pt Z).base)
    (b : (space (pt (dest S f U)) (pt Z) g).obj n) :
    (injectTag (pt (over S U)) (pt Z) (f ≫ g)).app n ((unitIso S f U Z g).hom.app n b) =
      mul (X := over S U) (Y := dest S f U) (Z := Z)
        ((cross S f U U).app n (one U n)) (⟨g, b⟩) := by
  refine congrArg (Sigma.mk (β := fun h => (space (pt (over S U)) (pt Z) h).obj n) (f ≫ g)) ?_
  change (unitIso S f U Z g).hom.app n b =
    (compose (X := pt (over S U)) (Y := pt (dest S f U)) (Z := pt Z) f g).app n
      (crossVal S f (U := U) (V := U) (one U n), b)
  have hu : crossVal S f (U := U) (V := U) (one U n) = unit S f U n :=
    congrArg ((adj S f U (forgetFibre ((push S f).obj U))).hom.app n) (act_one (push S f) U n)
  rw [hu]
  exact congrArg ((retarget (forgetFibre U)
    (comp_target (X := pt (over S U)) (Y := pt (dest S f U)) (Z := pt Z) f g)).app n)
      (unit_comp S f (U := U) (P := (pull S g).obj (pt Z).raw) b).symm

end Extension

section Transport

variable (S) (f : A ⟶ B) {U V T : Fibre N A}

private abbrev stage (U : Fibre N A) := ComposableArrows.Mk₁.obj (over S U) (dest S f U)

private def step (U V : Fibre N A) (r s : Fin 2) (h : r ≤ s) :
    (U ⟶[SSet] V) ⟶ (stage S f U r ⟶[SSet] stage S f V s) := by
  exact match r, s, h with
    | ⟨0, _⟩, ⟨0, _⟩, _ => vertical S U V
    | ⟨0, _⟩, ⟨1, _⟩, _ => cross S f U V
    | ⟨1, _⟩, ⟨1, _⟩, _ => (push S f).map U V ≫ vertical S _ _

private theorem step_mul (a : At U V n) (b : At V T n) {r s t : Fin 2}
    (p : r ≤ s) (q : s ≤ t) :
    (step S f U T r t (p.trans q)).app n (mul a b) =
      mul (X := stage S f U r) (Y := stage S f V s) (Z := stage S f T t)
        ((step S f U V r s p).app n a) ((step S f V T s t q).app n b) := by
  fin_cases r <;> fin_cases s <;> fin_cases t <;> try exact absurd p (by decide : ¬(1 : Fin 2) ≤ 0)
  all_goals try exact absurd q (by decide : ¬(1 : Fin 2) ≤ 0)
  · exact vertical_comp S (U := U) (V := V) (T := T) a b
  · exact vertical_cross S f (U := U) (V := V) (T := T) a b
  · exact cross_vertical S f (U := U) (V := V) (T := T) a b
  · exact act_mul ((push S f).comp SSet (includeFibre S B)) a b

private theorem step_one (U : Fibre N A) (r : Fin 2) :
    (step S f U U r r le_rfl).app n (one U n) = one (stage S f U r) n := by
  fin_cases r
  · exact act_one (includeFibre S A) U n
  · exact act_one ((push S f).comp SSet (includeFibre S B)) U n

private theorem stage_base (U : Fibre N A) (r : Fin 2) :
    (pt (stage S f U r)).base = (ComposableArrows.mk₁ f).obj r := by
  fin_cases r <;> rfl

private theorem step_base (U V : Fibre N A) (a : At U V n) (r s : Fin 2) (p : r ≤ s) :
    (show (tagged (pt (stage S f U r)) (pt (stage S f V s))).obj n from
      (step S f U V r s p).app n a).1 =
        eqToHom (stage_base S f U r) ≫ (ComposableArrows.mk₁ f).map (homOfLE p) ≫
          eqToHom (stage_base S f V s).symm := by
  fin_cases r <;> fin_cases s <;> try exact absurd p (by decide : ¬(1 : Fin 2) ≤ 0)
  all_goals simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl

private def move (a : EnrichedFunctor SSet (Line.{u} m) (Fibre N A))
    (t : Fin (m + 1) →o Fin 2) : Simplex S m where
  obj x := stage S f (a.obj x) (t x.as.down)
  map x y := {
    app n := ↾fun p => (step S f (a.obj x) (a.obj y) (t x.as.down) (t y.as.down)
      (t.monotone (show x.as ≤ y.as from SimplicialThickening.Path.le (p.obj 0)))).app n
        ((a.map x y).app n p)
    naturality i j θ := by
      ext p
      have h : x.as.down ≤ y.as.down := show x.as ≤ y.as from SimplicialThickening.Path.le (p.obj 0)
      exact ((a.map x y) ≫ step S f _ _ _ _ (t.monotone h)).naturality_apply θ p }
  map_id x := by
    ext n u
    change (step S f (a.obj x) (a.obj x) (t x.as.down) _ le_rfl).app n
      (act a (one x n)) = _
    rw [act_one]
    exact step_one S f (a.obj x) _
  map_comp x y z := by
    ext n ⟨p, q⟩
    have h : x.as.down ≤ y.as.down := show x.as ≤ y.as from SimplicialThickening.Path.le (p.obj 0)
    have h' : y.as.down ≤ z.as.down := show y.as ≤ z.as from SimplicialThickening.Path.le (q.obj 0)
    change (step S f _ _ _ _ (t.monotone (h.trans h'))).app n
      (act a (X := x) (Y := z) (mul (X := x) (Y := y) (Z := z) p q)) = _
    rw [act_mul]
    exact step_mul S f (act a (X := x) (Y := y) p) (act a (X := y) (Y := z) q)
      (t.monotone h) (t.monotone h')

private def transport : native N A ⊗ (Δ[1] : SSet.{u + 1}) ⟶ SimplicialNerve (Total S) where
  app _ := ↾fun x => move S f x.1 (stdSimplex.objEquiv x.2).toOrderHom
  naturality n d θ := by
    apply ConcreteCategory.hom_ext
    rintro ⟨a, t⟩
    refine EnrichedFunctor.ext SSet (fun _ => rfl) ?_
    intro x y
    rw [eqToHom_refl, Category.comp_id]
    ext n p
    rfl

private theorem transport_base (n : SimplexCategoryᵒᵖ) (a : (native N A).obj n)
    (t : (Δ[1] : SSet.{u + 1}).obj n) :
    (projection S).app n ((transport S f).app n (a, t)) =
      (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f)).app n t := by
  rw [SSet.yonedaEquiv_symm_app]
  let u := (stdSimplex.objEquiv t).toOrderHom
  refine CategoryTheory.Functor.ext (fun i => stage_base S f (a.obj (vx i)) (u i)) ?_
  intro i j g
  exact step_base S f (a.obj (vx i)) (a.obj (vx j))
    ((a.map (vx i) (vx j)).app _ (fullPath (leOfHom g) (op ⦋0⦌)))
    _ _ (u.monotone (leOfHom g))

private theorem transport_source :
    parameterAt _ 0 ≫ transport S f = realize S A ≫ pullback.fst _ _ := by
  rw [realize_fst]
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro a
  rw [simplicialNerveMap_app]
  refine EnrichedFunctor.ext SSet (fun _ => rfl) ?_
  intro x y
  rw [eqToHom_refl, Category.comp_id]
  ext n p
  rfl

private theorem transport_target :
    parameterAt _ 1 ≫ transport S f =
      dgNerveMap (S.extension A B f).functor ≫ realize S B ≫ pullback.fst _ _ := by
  rw [realize_fst, dgNerveMap]
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro a
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
  erw [simplicialNerveMap_app, simplicialNerveMap_app]
  refine EnrichedFunctor.ext SSet (fun _ => rfl) ?_
  intro x y
  rw [eqToHom_refl, Category.comp_id]
  ext n p
  rfl

end Transport

section PathCubes

open MathlibExt.CategoricalSource
open SSet.modelCategoryQuillen

variable {d : SimplexCategoryᵒᵖ} {m : ℕ} {i j l : Fin (m + 1)}

private abbrev Cube (i j : Fin (m + 1)) : SSet.{u} := vx i ⟶[SSet] vx j

private abbrev reindex (θ : n ⟶ d) (p : Ch.{u} i j n) : Ch.{u} i j d :=
  (Cube.{u} i j).map θ p

/-- Apply `nerve.ext_of_isThin` and path extensionality to a chain of paths. -/
private theorem ch_ext {p q : Ch.{u} i j n}
    (h : ∀ t r, ULift.up r ∈ (p.obj t).I ↔ ULift.up r ∈ (q.obj t).I) : p = q := by
  apply nerve.ext_of_isThin
  funext t
  apply SimplicialThickening.Path.ext
  ext ⟨r⟩
  exact h t r

private def flipPath {x y : ULift.{u} (Fin (m + 1))} (p : SimplicialThickening.Path x y) :
    SimplicialThickening.Path x y where
  I := {t | x ≤ t ∧ t ≤ y ∧ (t = x ∨ t = y ∨ t ∉ p.I)}
  left := ⟨le_rfl, p.le, Or.inl rfl⟩
  right := ⟨p.le, le_rfl, Or.inr (Or.inl rfl)⟩
  left_le _ h := h.1
  le_right _ h := h.2.1

/-- Complement the interior vertices and reverse the chain to restore inclusion. -/
private def dual (p : Ch.{u} i j n) : Ch.{u} i j n :=
  chainMk (fun t => flipPath (p.obj t.rev)) (by
    intro r s h z hz
    exact ⟨hz.1, hz.2.1, hz.2.2.imp_right (Or.imp_right fun hn ht =>
      hn (monotone_chain p (Fin.rev_le_rev.mpr h) ht))⟩)

private theorem dual_dual (p : Ch.{u} i j n) : dual (dual p) = p := by
  apply ch_ext
  intro t r
  simp only [dual, chainMk_obj, Fin.rev_rev, flipPath, Set.mem_ofPred_eq]
  have a := (p.obj t).left
  have b := (p.obj t).right
  have c := (p.obj t).left_le ⟨r⟩
  have e := (p.obj t).le_right ⟨r⟩
  grind

private abbrev revOp (θ : n ⟶ d) := (SimplexCategory.rev.map θ.unop).op

/-- Whiskering a chain by an ordinal map evaluates it at the corresponding vertex. -/
private theorem reindex_obj (θ : n ⟶ d) (p : Ch.{u} i j n) (t) :
    (reindex θ p).obj t = p.obj (θ.unop.toOrderHom t) := rfl

private theorem dual_natural (θ : n ⟶ d) (p : Ch.{u} i j n) :
    dual (reindex θ p) = reindex (revOp θ) (dual p) := by
  apply ch_ext
  intro t r
  simp only [dual, chainMk_obj, reindex_obj, revOp, Quiver.Hom.unop_op]
  rw [SimplexCategory.rev_map_apply, Fin.rev_rev]
  rfl

variable {r : ℕ}

private abbrev last (r : ℕ) : Fin (r + 3) := Fin.last (r + 2)

private def Miss (p : Ch.{u} i j n) (k : Fin (m + 1)) : Prop :=
  ∀ t, ULift.up k ∉ (p.obj t).I

private def Via (p : Ch.{u} i j n) (k : Fin (m + 1)) : Prop :=
  ∀ t, ULift.up k ∈ (p.obj t).I

private def Given (p : Ch.{u} i j n) : Prop :=
  ∃ k, k ≠ 0 ∧ Miss p k

private def Rim (p : Ch.{u} 0 (last r) n) : Prop :=
  Given p ∨ ∃ k, 1 < k ∧ k < last r ∧ Via p k

private abbrev H (r : ℕ) :=
  hornPaths (ULift.up.{u} (0 : Fin (r + 3))) (ULift.up (last r)) (ULift.up 1)

private theorem via_zero (p : Ch.{u} i j n) (k : Fin (m + 1)) :
    Via p k ↔ ULift.up k ∈ (p.obj 0).I :=
  ⟨fun h => h 0, fun h t => monotone_chain p (Fin.zero_le t) h⟩

private theorem miss_last (p : Ch.{u} i j n) (k : Fin (m + 1)) :
    Miss p k ↔ ULift.up k ∉ (p.obj (Fin.last _)).I :=
  ⟨fun h => h _, fun h t ht => h (monotone_chain p (Fin.le_last t) ht)⟩

/-- Under reversal and complementation, the two alternatives of `mem_hornPaths_iff`
become the prescribed composites and the given faces, respectively. -/
private theorem rim_dual (p : Ch.{u} 0 (last r) n) :
    Rim (dual p) ↔ p ∈ (H r).obj n := by
  rw [H, mem_hornPaths_iff]
  simp only [Rim, Given, via_zero, miss_last, dual, chainMk_obj, Fin.rev_last, Fin.rev_zero,
    flipPath, Set.mem_ofPred_eq, ULift.up_le, ULift.up_inj, ULift.exists, ULift.up_lt]
  constructor
  · rintro (⟨l, hl, he⟩ | ⟨l, h₁, h₂, he⟩)
    · have hv := mt (fun h => And.intro (Fin.zero_le l) (And.intro (Fin.le_last _) h)) he
      exact Or.inr ⟨l, lt_of_le_of_ne (Fin.zero_le _) (Ne.symm hl),
        lt_of_le_of_ne (Fin.le_last _) (fun e => hv (Or.inr (Or.inl e))),
        not_not.mp fun e => hv (Or.inr (Or.inr e))⟩
    · have hl := lt_trans (show (0 : Fin (r + 3)) < 1 by exact Fin.zero_lt_one) h₁
      exact Or.inl ⟨l, hl, h₂, fun e => h₁.ne' (congrArg ULift.down e),
        (he.2.2.resolve_left hl.ne').resolve_left h₂.ne⟩
  · rintro (⟨l, h₁, h₂, hn, he⟩ | ⟨l, h₁, h₂, he⟩)
    · have hn' : l ≠ 1 := fun e => hn (congrArg ULift.up e)
      have hl : 1 ≤ l := by rw [Fin.le_def, Fin.val_one]; exact h₁
      exact Or.inr ⟨l, lt_of_le_of_ne hl hn'.symm, h₂, Fin.zero_le _, Fin.le_last _,
        Or.inr (Or.inr he)⟩
    · exact Or.inl ⟨l, h₁.ne', fun e => ((e.2.2.resolve_left h₁.ne').resolve_left h₂.ne) he⟩

/-- Apply `anodyneExtensions_hornPaths_ι` to the opposite of the Kan target.
Complementation swaps the missing zero face with the missing one face. -/
private theorem extend_rim {W : SSet.{u}} [KanComplex W]
    (u : ∀ {n}, (p : Ch.{u} 0 (last r) n) → Rim p → W.obj n)
    (hu : ∀ {n d} (θ : n ⟶ d) (p : Ch.{u} 0 (last r) n) (h : Rim p)
      (h' : Rim (reindex θ p)), u (reindex θ p) h' = W.map θ (u p h)) :
    ∃ v : Cube 0 (last r) ⟶ W, ∀ {n} (p : Ch.{u} 0 (last r) n) (h : Rim p), v.app n p = u p h := by
  have uc {d} {p q : Ch.{u} 0 (last r) d} (e : p = q) (hp : Rim p) (hq : Rim q) :
      u p hp = u q hq := by subst q; rfl
  let a : (H r : SSet.{u}) ⟶ W.op := {
    app n := ↾fun p => opObjEquiv.symm (u (dual p.1) ((rim_dual p.1).mpr p.2))
    naturality n d θ := by
      apply ConcreteCategory.hom_ext
      intro p
      have e := dual_natural θ p.val
      have h := (rim_dual (reindex θ p.val)).mpr ((H r).map θ p.2)
      have h' := (rim_dual p.val).mpr p.2
      have ht := e ▸ h
      exact congrArg (opObjEquiv (X := W)).symm
        ((uc e h ht).trans (hu (revOp θ) (dual p.val) h' ht)) }
  have ha : SSet.anodyneExtensions (H.{u} r).ι :=
    anodyneExtensions_hornPaths_ι (ULift.up_lt.mpr Fin.zero_lt_one)
      (ULift.up_lt.mpr (Fin.one_lt_last (n := r + 1)))
  have := ha (terminal.from W.op) (HomotopicalAlgebra.mem_fibrations (terminal.from W.op))
  have sq : CommSq a (H r).ι (terminal.from W.op) (terminal.from _) :=
    ⟨Subsingleton.elim _ _⟩
  refine ⟨{ app := fun n => ↾fun p => opObjEquiv (sq.lift.app n (dual p))
            naturality := ?_ }, ?_⟩
  · intro n d θ
    ext p
    change opObjEquiv (sq.lift.app d (dual (reindex θ p))) = _
    rw [dual_natural]
    have e := sq.lift.naturality_apply (revOp θ) (dual p)
    rw [SSet.op_map, revOp, Quiver.Hom.unop_op, SimplexCategory.rev_map_rev_map] at e
    exact congrArg opObjEquiv e
  · intro n p h
    have hp := (rim_dual (dual p)).mp (by rwa [dual_dual])
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left n) ⟨dual p, hp⟩
    refine (congrArg opObjEquiv e).trans ?_
    exact uc (dual_dual p) ((rim_dual (dual p)).mpr hp) h

end PathCubes

section HornData

variable {d : SimplexCategoryᵒᵖ} {m : ℕ} {i j l : Fin (m + 1)} {r : ℕ}

private abbrev times (p : Ch.{u} i j n) (q : Ch.{u} j l n) : Ch.{u} i l n :=
  mul (X := vx i) (Y := vx j) (Z := vx l) p q

private abbrev ident (i : Fin (m + 1)) (n : SimplexCategoryᵒᵖ) : Ch.{u} i i n :=
  one (vx i) n

/-- Apply `Path.le` to the first path of a chain. -/
private theorem ch_le (p : Ch.{u} i j n) : i ≤ j :=
  (ULift.up_le.{0, u}).mp (p.obj 0).le

private theorem ch_heq {i' j' : Fin (m + 1)} {p : Ch.{u} i j n} {q : Ch.{u} i' j' n}
    (hi : i = i') (hj : j = j')
    (h : ∀ t r, ULift.up r ∈ (p.obj t).I ↔ ULift.up r ∈ (q.obj t).I) : HEq p q := by
  subst i' j'
  exact heq_of_eq (ch_ext h)

private theorem value_heq {i' j' : Fin (m + 1)} (a : Simplex S m)
    {p : Ch.{u} i j n} {q : Ch.{u} i' j' n} (hi : i = i') (hj : j = j')
    (h : HEq p q) : HEq (value a p) (value a q) := by
  subst i' j'
  rw [eq_of_heq h]

private abbrev img {b : ℕ} (α : Fin (m + 1) →o Fin (b + 1))
    (p : Ch.{u} i j n) : Ch.{u} (α i) (α j) n :=
  act (SimplicialThickening.functor α.uliftMap) (X := vx i) (Y := vx j) p

/-- Membership in the image set defining `SimplicialThickening.functorMap`. -/
private theorem mem_img {b : ℕ} (α : Fin (m + 1) →o Fin (b + 1)) (p : Ch.{u} i j n)
    (t z) : ULift.up z ∈ ((img α p).obj t).I ↔
      ∃ y, ULift.up y ∈ (p.obj t).I ∧ α y = z := by
  change ULift.up z ∈ α.uliftMap '' (p.obj t).I ↔ _
  exact ⟨fun ⟨⟨y⟩, hy, e⟩ => ⟨y, hy, congrArg ULift.down e⟩,
    fun ⟨y, hy, e⟩ => ⟨⟨y⟩, hy, congrArg ULift.up e⟩⟩

private theorem value_fix (a : Simplex S m) (α : Fin (m + 1) →o Fin (m + 1))
    (p : Ch.{u} i j n) (h : ∀ t z, ULift.up z ∈ (p.obj t).I → α z = z) :
    HEq (value a (img α p)) (value a p) := by
  have hi := h 0 i (p.obj 0).left
  have hj := h 0 j (p.obj 0).right
  refine value_heq a hi hj (ch_heq hi hj ?_)
  intro t z
  rw [mem_img]
  exact ⟨fun ⟨y, hy, e⟩ => (h t y hy).symm.trans e ▸ hy, fun hz => ⟨z, hz, h t z hz⟩⟩

section Faces

private abbrev Shape (r m : ℕ) := (Λ[r + 2, 0] : SSet.{u + 1}) _⦋m⦌

private def clamp (k : Fin (m + 1)) : Fin (m + 1) →o Fin (m + 1) where
  toFun x := if x = k then ⟨k.val - 1, by omega⟩ else x
  monotone' := by
    intro x y h
    dsimp only
    split <;> split <;> simp only [Fin.le_def] <;> omega

private theorem clamp_fixed {x k : Fin (m + 1)} (h : x ≠ k) : clamp k x = x :=
  ite_eq_right h

private theorem clamp_miss {x k : Fin (m + 1)} (h : k ≠ 0) : clamp k x ≠ k := by
  change (if x = k then (⟨k.val - 1, by omega⟩ : Fin (m + 1)) else x) ≠ k
  split
  · intro e
    have hh : k.val ≠ 0 := Fin.val_ne_zero_iff.mpr h
    have e' := congrArg Fin.val e
    simp only at e'
    omega
  · assumption

private def face (k : Fin (r + 3)) (h : k ≠ 0) : Shape.{u} r (r + 2) :=
  ⟨stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk (clamp k)),
    (mem_horn_iff_notMem_range _ _).mpr ⟨k, h, fun ⟨_, e⟩ => clamp_miss h e⟩⟩

private abbrev Diagram (S : AffineScalarSystem N) (r : ℕ) :=
  (Λ[r + 2, 0] : SSet.{u + 1}) ⟶ SimplicialNerve (Total S)

variable (a : Diagram S r)

private abbrev sample (s : Shape.{u} r m) : Simplex S m := a.app _ s

private abbrev pre {b : ℕ} (s : Shape.{u} r m) (α : Fin (b + 1) →o Fin (m + 1)) :
    Shape.{u} r b :=
  (Λ[r + 2, 0] : SSet.{u + 1}).map (Quiver.Hom.op (SimplexCategory.Hom.mk α)) s

/-- Apply `NatTrans.naturality_apply` to the order map in the coherent nerve. -/
private theorem sample_pre {b : ℕ} (s : Shape.{u} r m) (α : Fin (b + 1) →o Fin (m + 1)) :
    sample a (pre s α) =
      (SimplicialThickening.functor α.uliftMap).comp SSet (sample a s) :=
  a.naturality_apply (Quiver.Hom.op (SimplexCategory.Hom.mk α)) s

private theorem sample_fix (s : Shape.{u} r m) (α : Fin (m + 1) →o Fin (m + 1))
    (p : Ch.{u} i j n) (h : ∀ t z, ULift.up z ∈ (p.obj t).I → α z = z) :
    HEq (value (sample a (pre s α)) p) (value (sample a s) p) := by
  rw [sample_pre]
  exact value_fix _ _ _ h

variable {x y z : Fin (r + 3)}

/-- Apply `stdSimplex.ext` to the underlying simplex in the horn. -/
private theorem pre_eq {s t : Shape.{u} r m} (h : ∀ x, s.1 x = t.1 x) : s = t :=
  Subtype.ext (stdSimplex.ext _ _ h)

/-- The two collapses onto faces admit a common refinement fixing the given paths. -/
private theorem independent (p : Ch.{u} x y n)
    (j l : Fin (r + 3)) (hj : j ≠ 0) (hl : l ≠ 0) (pj : Miss p j) (pl : Miss p l) :
    HEq (value (sample a (face j hj)) p) (value (sample a (face l hl)) p) := by
  wlog h : j ≤ l generalizing j l
  · exact (this l j hl hj pl pj (le_of_not_ge h)).symm
  by_cases e : j = l
  · subst l
    rfl
  let α := (clamp j).comp (clamp l)
  have hfix (t w) (hw : ULift.up w ∈ (p.obj t).I) : clamp l w = w :=
    clamp_fixed (by rintro rfl; exact pl t hw)
  have hα (t w) (hw : ULift.up w ∈ (p.obj t).I) : α w = w := by
    change clamp j (clamp l w) = _
    rw [hfix t w hw]
    exact clamp_fixed (by rintro rfl; exact pj t hw)
  have eq : pre (face.{u} j hj) (clamp l) = pre (face l hl) α := by
    apply pre_eq
    intro w
    change α w = clamp l (α w)
    symm
    apply clamp_fixed
    by_cases he : clamp l w = j
    · change clamp j (clamp l w) ≠ _
      rw [he]
      have lt : j < l := lt_of_le_of_ne h e
      have hle : clamp j j ≤ j := by
        simp [clamp, Fin.le_def]
      exact (hle.trans_lt lt).ne
    · change clamp j (clamp l w) ≠ _
      rw [clamp_fixed he]
      exact clamp_miss hl
  have q := sample_fix a (face j hj) (clamp l) p hfix
  rw [eq] at q
  exact q.symm.trans (sample_fix a (face l hl) α p hα)

private def vertex (x : Fin (r + 3)) : Shape.{u} r 0 :=
  ⟨stdSimplex.const _ x _, (mem_horn_iff_notMem_range _ _).mpr (by
    obtain ⟨l, hl, h₀⟩ : ∃ l : Fin (r + 3), l ≠ x ∧ l ≠ 0 := by
      by_cases h : x = 1
      · exact ⟨⟨2, by omega⟩, by rw [h]; simp [Fin.ext_iff], by simp [Fin.ext_iff]⟩
      · exact ⟨1, Ne.symm h, Fin.zero_lt_one.ne'⟩
    exact ⟨l, h₀, fun ⟨_, e⟩ => hl e.symm⟩)⟩

private abbrev obj (x : Fin (r + 3)) := (sample a (vertex x)).obj (vx 0)

private theorem sample_obj (s : Shape.{u} r m) (i : Fin (m + 1)) :
    (sample a s).obj (vx i) = obj a (s.val i) := by
  have e := sample_pre a s (OrderHom.const (Fin 1) i)
  have e' : pre s (OrderHom.const (Fin 1) i) = vertex (s.val i) := pre_eq fun _ => rfl
  rw [e'] at e
  exact congrArg (fun b : Simplex S 0 => b.obj (vx 0)) e.symm

private theorem face_obj {l : Fin (r + 3)} (hl : l ≠ 0) (hx : x ≠ l) :
    (sample a (face l hl)).obj (vx x) = obj a x :=
  (sample_obj a (face l hl) x).trans (congrArg (obj a) (clamp_fixed hx))

/-- Use `Path.left` at the first vertex. -/
private theorem miss_left (p : Ch.{u} i j n) (h : Miss p l) : i ≠ l := by
  rintro rfl
  exact h 0 (p.obj 0).left

/-- Use `Path.right` at the first vertex. -/
private theorem miss_right (p : Ch.{u} i j n) (h : Miss p l) : j ≠ l := by
  rintro rfl
  exact h 0 (p.obj 0).right

private theorem exists_val (p : Ch.{u} x y n) (h : Given p) :
    ∃ v : At (obj a x) (obj a y) n,
      ∀ l (hl : l ≠ 0), Miss p l → HEq v (value (sample a (face l hl)) p) := by
  obtain ⟨j, hj, pj⟩ := h
  have e : ∃ v : At (obj a x) (obj a y) n, HEq v (value (sample a (face j hj)) p) := by
    rw [← face_obj a hj (miss_left p pj), ← face_obj a hj (miss_right p pj)]
    exact ⟨_, HEq.rfl⟩
  obtain ⟨v, hv⟩ := e
  exact ⟨v, fun l hl pl => hv.trans (independent a p j l hj hl pj pl)⟩

/-- Read a path chain from any face containing it. -/
private def get (p : Ch.{u} x y n) (h : Given p) : At (obj a x) (obj a y) n :=
  (exists_val a p h).choose

private theorem get_face (p : Ch.{u} x y n) (h : Given p) {l : Fin (r + 3)}
    (hl : l ≠ 0) (pl : Miss p l) :
    HEq (get a p h) (value (sample a (face l hl)) p) :=
  (exists_val a p h).choose_spec l hl pl

private theorem map_congr {X Y X' Y' : Total S} (hx : X = X') (hy : Y = Y')
    {a : At X Y n} {a' : At X' Y' n} (ha : HEq a a') (θ : n ⟶ d) :
    HEq ((X ⟶[SSet] Y).map θ a) ((X' ⟶[SSet] Y').map θ a') := by
  subst X' Y'
  rw [eq_of_heq ha]

private theorem get_natural (θ : n ⟶ d) (p : Ch.{u} x y n) (h : Given p)
    (h' : Given (reindex θ p)) :
    get a (reindex θ p) h' = (obj a x ⟶[SSet] obj a y).map θ (get a p h) := by
  obtain ⟨j, hj, pj⟩ := h
  have pj' : Miss (reindex θ p) j := fun t => pj _
  apply eq_of_heq
  refine (get_face a _ h' hj pj').trans ?_
  refine (heq_of_eq (((sample a (face j hj)).map (vx x) (vx y)).naturality_apply θ p)).trans ?_
  exact (map_congr (face_obj a hj (miss_left p pj)).symm
    (face_obj a hj (miss_right p pj)).symm (get_face a _ _ hj pj) θ).symm

private theorem get_mul (p : Ch.{u} x y n) (q : Ch.{u} y z n) (h : Given (times p q))
    (hp : Given p) (hq : Given q) :
    get a (times p q) h = mul (get a p hp) (get a q hq) := by
  obtain ⟨j, hj, hm⟩ := h
  have pj : Miss p j := fun t ht => hm t (Or.inl ht)
  have qj : Miss q j := fun t ht => hm t (Or.inr ht)
  apply eq_of_heq
  refine (get_face a _ _ hj hm).trans ?_
  refine (heq_of_eq (act_mul (sample a (face j hj))
    (X := vx x) (Y := vx y) (Z := vx z) p q)).trans ?_
  exact (mul_heq (face_obj a hj (miss_left p pj)).symm
    (face_obj a hj (miss_right p pj)).symm (face_obj a hj (miss_right q qj)).symm
    (get_face a p hp hj pj) (get_face a q hq hj qj)).symm

private theorem get_id (x : Fin (r + 3)) (h : Given (ident.{u} x n)) :
    get a (ident x n) h = one (obj a x) n := by
  obtain ⟨l, hl, pl⟩ := h
  apply eq_of_heq
  refine (get_face a _ _ hl pl).trans ?_
  refine (heq_of_eq (act_one (sample a (face l hl)) (vx x) n)).trans ?_
  rw [face_obj a hl (miss_left _ pl)]

private abbrev shapeMap (s : Shape.{u} r m) := (stdSimplex.objEquiv s.val).toOrderHom

private theorem img_given (s : Shape.{u} r m) (p : Ch.{u} i j n) : Given (img (shapeMap s) p) := by
  obtain ⟨l, hl, h⟩ := (mem_horn_iff_notMem_range _ _).mp s.property
  refine ⟨l, hl, fun t ht => ?_⟩
  obtain ⟨w, _, e⟩ := (mem_img _ _ _ _).mp ht
  exact h ⟨w, e⟩

private theorem get_img (s : Shape.{u} r m) (p : Ch.{u} i j n) :
    HEq (get a (img (shapeMap s) p) (img_given s p)) (value (sample a s) p) := by
  obtain ⟨l, hl, h⟩ := (mem_horn_iff_notMem_range _ _).mp s.property
  have pl : Miss (img (shapeMap s) p) l := by
    intro t ht
    obtain ⟨w, _, e⟩ := (mem_img _ _ _ _).mp ht
    exact h ⟨w, e⟩
  have he : s = pre (face l hl) (shapeMap s) :=
    pre_eq fun w => (clamp_fixed (fun e => h ⟨w, e⟩)).symm
  refine (get_face a _ _ hl pl).trans ?_
  have he' := (congrArg (sample a) he).trans (sample_pre a (face l hl) (shapeMap s))
  rw [he']
  rfl

/-- Use `EnrichedFunctor.ext` with pointwise heterogeneous equality on path chains. -/
private theorem val_ext {a b : Simplex S m}
    (ho : ∀ i, a.obj (vx i) = b.obj (vx i))
    (hm : ∀ {i j n} (p : Ch.{u} i j n), HEq (value a p) (value b p)) : a = b := by
  refine EnrichedFunctor.ext SSet (fun x => ho x.as.down) ?_
  rintro ⟨⟨i⟩⟩ ⟨⟨j⟩⟩
  ext n p
  have cast {I J : SSet.{u}} (e : I = J) {x : I.obj n} {y : J.obj n} (h : HEq x y) :
      (eqToHom e).app n x = y := by
    subst J
    exact eq_of_heq h
  exact cast _ (hm p)

private theorem on_horn (F : Simplex S (r + 2))
    (ho : ∀ x, F.obj (vx x) = obj a x)
    (hm : ∀ {x y n} (p : Ch.{u} x y n) (h : Given p), HEq (value F p) (get a p h)) :
    Λ[r + 2, 0].ι ≫ SSet.yonedaEquiv.symm F = a := by
  apply NatTrans.ext
  funext ⟨⟨m⟩⟩
  apply ConcreteCategory.hom_ext
  intro s
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, SSet.yonedaEquiv_symm_app]
  apply val_ext
  · intro i
    exact (ho (s.val i)).trans (sample_obj a s i).symm
  · intro i j d p
    exact (hm (img (shapeMap s) p) (img_given s p)).trans (get_img a s p)

end Faces

section Labels

variable {x y z : Fin (r + 3)}

private abbrev label {X Y : Total S} (a : At X Y n) : (pt X).base ⟶ (pt Y).base :=
  (show (tagged (pt X) (pt Y)).obj n from a).1

private theorem label_heq {X Y X' Y' : Total S} {a : At X Y n} {a' : At X' Y' n}
    (hx : X = X') (hy : Y = Y') (h : HEq a a') :
    HEq (label a) (label a') := by
  subst X' Y'
  rw [eq_of_heq h]

private theorem arrow_heq {m : ℕ} {b b' : ComposableArrows (SAlg k) m} (e : b = b')
    {i j i' j' : Fin (m + 1)} (hi : i = i') (hj : j = j') (h : i ≤ j) (h' : i' ≤ j') :
    HEq (b.map (homOfLE h)) (b'.map (homOfLE h')) := by
  subst b' i' j'
  rfl

variable (a : Diagram S r) (b : ComposableArrows (SAlg k) (r + 2))
  (sq : a ≫ projection S = Λ[r + 2, 0].ι ≫ SSet.yonedaEquiv.symm b)

include sq in
private theorem sample_base (s : Shape.{u} r m) :
    project (sample a s) = (shapeMap s).monotone.functor ⋙ b := by
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app sq (op ⦋m⦌)) s
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply, NatTrans.comp_app,
    ConcreteCategory.comp_apply, SSet.yonedaEquiv_symm_app] at e
  exact e

include sq in
private theorem obj_base (x : Fin (r + 3)) : (pt (obj a x)).base = b.obj x :=
  CategoryTheory.Functor.congr_obj (sample_base a b sq (vertex x)) 0

private def route (sq : a ≫ projection S = Λ[r + 2, 0].ι ≫ SSet.yonedaEquiv.symm b) (h : x ≤ y) :
    (pt (obj a x)).base ⟶ (pt (obj a y)).base :=
  eqToHom (obj_base a b sq x) ≫ b.map (homOfLE h) ≫ eqToHom (obj_base a b sq y).symm

private theorem route_comp (h : x ≤ y) (k : y ≤ z) :
    route a b sq h ≫ route a b sq k = route a b sq (h.trans k) := by
  simp only [route, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Category.assoc (b.map _), ← b.map_comp]
  rfl

private theorem get_label (p : Ch.{u} x y n) (h : Given p) :
    label (get a p h) = route a b sq (ch_le p) := by
  obtain ⟨l, hl, pl⟩ := h
  let s := face.{u} l hl
  have e := sample_base a b sq s
  refine (conj_eqToHom_iff_heq _ _ (obj_base a b sq x) (obj_base a b sq y)).mpr ?_
  refine (label_heq (face_obj a hl (miss_left p pl)).symm
    (face_obj a hl (miss_right p pl)).symm (get_face a _ _ hl pl)).trans ?_
  refine (heq_of_eq (value_tag (sample a s) (ch_le p) p)).trans ?_
  have h₁ : shapeMap s x = x := clamp_fixed (miss_left _ pl)
  have h₂ : shapeMap s y = y := clamp_fixed (miss_right _ pl)
  refine (arrow_heq e rfl rfl (ch_le p) (ch_le p)).trans ?_
  exact arrow_heq (b := b) rfl h₁ h₂ ((shapeMap s).monotone (ch_le p)) (ch_le p)

end Labels

end HornData

section Splitting

variable {d : SimplexCategoryᵒᵖ} {m : ℕ} {i j l t : Fin (m + 1)} {r : ℕ}

/-- The left endpoint bound `Path.left_le` in each path of a chain. -/
private theorem ch_left (p : Ch.{u} i j n) {b z} (h : ULift.up z ∈ (p.obj b).I) : i ≤ z :=
  (p.obj b).left_le _ h

/-- The right endpoint bound `Path.le_right` in each path of a chain. -/
private theorem ch_right (p : Ch.{u} i j n) {b z} (h : ULift.up z ∈ (p.obj b).I) : z ≤ j :=
  (p.obj b).le_right _ h

/-- The membership form of `SimplicialThickening.comp_I` at each vertex of a chain. -/
private theorem times_mem (p : Ch.{u} i j n) (q : Ch.{u} j l n) (b z) :
    ULift.up z ∈ ((times p q).obj b).I ↔
      ULift.up z ∈ (p.obj b).I ∨ ULift.up z ∈ (q.obj b).I := Iff.rfl

/-- Specialize `mul_assoc` to the composition of path chains. -/
private theorem times_assoc (p : Ch.{u} i j n) (q : Ch.{u} j l n) (w : Ch.{u} l t n) :
    times (times p q) w = times p (times q w) :=
  mul_assoc (X := vx i) (Y := vx j) (Z := vx l) (T := vx t) p q w

private theorem split_at (p : Ch.{u} i j n) (h : Via p l) :
    ∃ (q : Ch.{u} i l n) (w : Ch.{u} l j n), times q w = p := by
  let a (b : Fin (n.unop.len + 1)) : SimplicialThickening.Path (ULift.up.{u} i) (ULift.up l) := {
    I := (p.obj b).I ∩ Set.Iic (ULift.up l)
    left := ⟨(p.obj b).left, (p.obj b).left_le _ (h b)⟩
    right := ⟨h b, Set.mem_Iic.mpr le_rfl⟩
    left_le _ e := (p.obj b).left_le _ e.1
    le_right _ e := e.2 }
  let c (b : Fin (n.unop.len + 1)) : SimplicialThickening.Path (ULift.up.{u} l) (ULift.up j) := {
    I := (p.obj b).I ∩ Set.Ici (ULift.up l)
    left := ⟨h b, Set.mem_Ici.mpr le_rfl⟩
    right := ⟨(p.obj b).right, (p.obj b).le_right _ (h b)⟩
    left_le _ e := e.2
    le_right _ e := (p.obj b).le_right _ e.1 }
  have ha : Monotone fun b => (a b).I :=
    fun _ _ e _ f => ⟨monotone_chain p e f.1, f.2⟩
  have hc : Monotone fun b => (c b).I :=
    fun _ _ e _ f => ⟨monotone_chain p e f.1, f.2⟩
  refine ⟨chainMk a ha, chainMk c hc, ch_ext fun b z => ?_⟩
  simp only [times_mem, chainMk_obj, a, c, Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ici,
    ULift.up_le]
  exact ⟨fun e => e.elim And.left And.left,
    fun e => (le_total z l).imp (And.intro e) (And.intro e)⟩

private theorem times_inj {p p' : Ch.{u} i j n} {q q' : Ch.{u} j l n}
    (h : times p q = times p' q') : p = p' ∧ q = q' := by
  have e (b z) := (times_mem p q b z).symm.trans
    ((iff_of_eq (congrArg (fun c => ULift.up z ∈ (c.obj b).I) h)).trans (times_mem p' q' b z))
  constructor
  · apply ch_ext
    intro b z
    rcases lt_trichotomy z j with hl | rfl | hl
    · exact (or_iff_left (fun a => hl.not_ge (ch_left q a))).symm.trans
        ((e b z).trans (or_iff_left (fun a => hl.not_ge (ch_left q' a))))
    · exact iff_of_true (p.obj b).right (p'.obj b).right
    · exact iff_of_false (fun a => hl.not_ge (ch_right p a)) (fun a => hl.not_ge (ch_right p' a))
  · apply ch_ext
    intro b z
    rcases lt_trichotomy z j with hl | rfl | hl
    · exact iff_of_false (fun a => hl.not_ge (ch_left q a)) (fun a => hl.not_ge (ch_left q' a))
    · exact iff_of_true (q.obj b).left (q'.obj b).left
    · exact (or_iff_right (fun a => hl.not_ge (ch_right p a))).symm.trans
        ((e b z).trans (or_iff_right (fun a => hl.not_ge (ch_right p' a))))

variable {x y z : Fin (r + 3)}

private theorem before (p : Ch.{u} x y n) (h : y < last r) : Given p :=
  ⟨last r, (lt_of_le_of_lt (Fin.zero_le _) h).ne', fun _ a => h.not_ge (ch_right p a)⟩

private theorem after (p : Ch.{u} x y n) (h : 1 < x) : Given p :=
  ⟨1, Fin.zero_lt_one.ne', fun _ a => h.not_ge (ch_left p a)⟩

/-- A common omitted vertex stays omitted under simplex restriction. -/
private theorem given_map (θ : n ⟶ d) (p : Ch.{u} i j n) (h : Given p) : Given (reindex θ p) := by
  obtain ⟨z, hz, hp⟩ := h
  exact ⟨z, hz, fun b => hp (θ.unop.toOrderHom b)⟩

variable (a : Diagram S r)

/-- A common refinement at both cut vertices makes the two products equal
by associativity. -/
private theorem split_agree (hi : 1 < x) (hi' : x < last r) (hj : 1 < y) (hj' : y < last r)
    (p : Ch.{u} 0 x n) (q : Ch.{u} x (last r) n)
    (p' : Ch.{u} 0 y n) (q' : Ch.{u} y (last r) n)
    (e : times p q = times p' q') :
    mul (get a p (before p hi')) (get a q (after q hi)) =
      mul (get a p' (before p' hj')) (get a q' (after q' hj)) := by
  wlog h : x ≤ y generalizing x y
  · exact (this hj hj' hi hi' p' q' p q e.symm (le_of_not_ge h)).symm
  rcases h.eq_or_lt with rfl | hxy
  · obtain ⟨rfl, rfl⟩ := times_inj e
    rfl
  have hv : Via q y := by
    intro b
    have he : ULift.up y ∈ ((times p' q').obj b).I := Or.inl (p'.obj b).right
    rw [← e, times_mem] at he
    exact he.resolve_left (fun t => hxy.not_ge (ch_right p t))
  obtain ⟨u, w, rfl⟩ := split_at q hv
  rw [← times_assoc] at e
  obtain ⟨rfl, rfl⟩ := times_inj e
  rw [get_mul a u w _ (before _ hj') (after _ hj), get_mul a p u _ (before _ hi') (before _ hj'),
    mul_assoc]

private def Matches (p : Ch.{u} 0 (last r) n) (v : At (obj a 0) (obj a (last r)) n) : Prop :=
  (∀ h : Given p, v = get a p h) ∧
  ∀ x (hi : 1 < x) (hi' : x < last r) (q : Ch.{u} 0 x n) (w : Ch.{u} x (last r) n),
    times q w = p → v = mul (get a q (before q hi')) (get a w (after w hi))

private theorem rim_exists (p : Ch.{u} 0 (last r) n) (h : Rim p) :
    ∃ v, Matches a p v := by
  rcases h with h | ⟨x, hx, hx', hv⟩
  · refine ⟨get a p h, fun _ => rfl, ?_⟩
    rintro x hi hi' q w rfl
    exact get_mul a _ _ _ _ _
  · obtain ⟨q, w, rfl⟩ := split_at p hv
    refine ⟨mul (get a q (before _ hx')) (get a w (after _ hx)), ?_, ?_⟩
    · exact fun h => (get_mul a _ _ h _ _).symm
    · intro y hy hy' q' w' e
      exact split_agree a hx hx' hy hy' q w q' w' e.symm

private def rimVal (p : Ch.{u} 0 (last r) n) (h : Rim p) : At (obj a 0) (obj a (last r)) n :=
  (rim_exists a p h).choose

private theorem rim_get (p : Ch.{u} 0 (last r) n) (h : Rim p) (hp : Given p) :
    rimVal a p h = get a p hp :=
  (rim_exists a p h).choose_spec.1 hp

private theorem rim_times (p : Ch.{u} 0 x n) (q : Ch.{u} x (last r) n) (h : Rim (times p q))
    (hx : 1 < x) (hx' : x < last r) :
    rimVal a (times p q) h = mul (get a p (before _ hx')) (get a q (after _ hx)) :=
  (rim_exists a _ h).choose_spec.2 _ hx hx' p q rfl

private theorem rim_natural (θ : n ⟶ d) (p : Ch.{u} 0 (last r) n) (h : Rim p)
    (h' : Rim (reindex θ p)) :
    rimVal a (reindex θ p) h' = (obj a 0 ⟶[SSet] obj a (last r)).map θ (rimVal a p h) := by
  rcases h with h | ⟨x, hx, hx', hv⟩
  · rw [rim_get a p _ h, rim_get a _ _ (given_map θ p h), get_natural]
  · obtain ⟨q, w, rfl⟩ := split_at p hv
    rw [rim_times a q w _ hx hx']
    change rimVal a (times (reindex θ q) (reindex θ w)) _ = _
    rw [rim_times a _ _ _ hx hx', get_natural a θ q (before _ hx'), get_natural a θ w (after _ hx)]
    let qw : ((obj a 0 ⟶[SSet] obj a x) ⊗ (obj a x ⟶[SSet] obj a (last r))).obj n :=
      (get a q (before _ hx'), get a w (after _ hx))
    exact (eComp SSet (obj a 0) (obj a x) (obj a (last r))).naturality_apply θ qw

variable (b : ComposableArrows (SAlg k) (r + 2))
  (sq : a ≫ projection S = Λ[r + 2, 0].ι ≫ SSet.yonedaEquiv.symm b)

private theorem rim_label (p : Ch.{u} 0 (last r) n) (h : Rim p) :
    label (rimVal a p h) = route a b sq (Fin.zero_le (last r)) := by
  rcases h with h | ⟨x, hx, hx', hv⟩
  · rw [rim_get a p _ h]
    exact get_label a b sq p h
  · obtain ⟨q, w, rfl⟩ := split_at p hv
    rw [rim_times a q w _ hx hx']
    change label (get a q (before _ hx')) ≫ label (get a w (after _ hx)) = _
    rw [get_label a b sq, get_label a b sq, route_comp]

/-- Extend the prescribed part of the long mapping cube inside its algebra summand. -/
private theorem fill_front :
    ∃ v : Cube.{u} 0 (last r) ⟶ space (pt (obj a 0)) (pt (obj a (last r)))
        (route a b sq (Fin.zero_le (last r))),
      ∀ {n} (p : Ch.{u} 0 (last r) n) (h : Rim p),
        (injectTag (pt (obj a 0)) (pt (obj a (last r))) (route a b sq (Fin.zero_le (last r)))).app n
          (v.app n p) = rimVal a p h := by
  let X := pt (obj a 0)
  let Y := pt (obj a (last r))
  let f := route a b sq (Fin.zero_le (last r))
  have ex {n} (p : Ch.{u} 0 (last r) n) (h : Rim p) :
      ∃ w, (injectTag X Y f).app n w = rimVal a p h := by
    change ∃ w, (injectTag X Y f).app n w = (show (tagged X Y).obj n from rimVal a p h)
    have e : ∀ t : (tagged X Y).obj n, t.1 = f → ∃ w, (injectTag X Y f).app n w = t := by
      rintro ⟨g, t⟩ h
      change g = f at h
      subst g
      exact ⟨t, rfl⟩
    exact e _ (rim_label a b sq p h)
  let part {n} (p : Ch.{u} 0 (last r) n) (h : Rim p) := (ex p h).choose
  have hu {n d} (θ : n ⟶ d) (p : Ch.{u} 0 (last r) n) (h : Rim p)
      (h' : Rim (reindex θ p)) :
      part (reindex θ p) h' = (space X Y f).map θ (part p h) := by
    apply (mono_iff_injective ((injectTag X Y f).app d)).mp inferInstance
    rw [(injectTag X Y f).naturality_apply]
    exact (ex _ h').choose_spec.trans ((rim_natural a θ p h h').trans
      (congrArg ((tagged X Y).map θ) (ex _ h).choose_spec.symm))
  obtain ⟨v, hv⟩ := extend_rim (@part) (@hu)
  exact ⟨v, fun p h => by rw [hv p h]; exact (ex _ h).choose_spec⟩

end Splitting

section RecoveryOfFaces

variable {r : ℕ}

private abbrev seg (r : ℕ) (n : SimplexCategoryᵒᵖ) : Ch.{u} 0 (1 : Fin (r + 3)) n :=
  fullPath (Fin.zero_le _) n

/-- Use `Path.subsingleton_of_forall_not_lt` for adjacent vertices. -/
private theorem seg_unique (p : Ch.{u} 0 (1 : Fin (r + 3)) n) : p = seg r n := by
  have hs : Subsingleton (SimplicialThickening.Path (ULift.up.{u} (0 : Fin (r + 3)))
      (ULift.up 1)) := Path.subsingleton_of_forall_not_lt (by
    rintro ⟨x⟩ hx hy
    simp only [ULift.up_lt, Fin.lt_def, Fin.val_zero, Fin.val_one] at hx hy
    omega)
  exact nerve.ext_of_isThin (funext fun _ => hs.elim _ _)

private def addFirst (r : ℕ) : Cube.{u} 1 (last r) ⟶ Cube 0 (last r) where
  app n := ↾fun q => times (seg r n) q
  naturality i j θ := by
    apply ConcreteCategory.hom_ext
    intro p
    exact congrArg (fun c => times c (reindex θ p)) (seg_unique (reindex θ (seg r i))).symm

private theorem given_prefix (p : Ch.{u} 1 (last r) n) (h : Given p) :
    Given (times (seg r n) p) := by
  obtain ⟨z, hz, hp⟩ := h
  have h₁ : (1 : Fin (r + 3)) ≠ z := miss_left p hp
  refine ⟨z, hz, fun b hb => ?_⟩
  rcases hb with h | h
  · have e := ch_right (b := b) (seg r n) h
    rw [Fin.le_def, Fin.val_one] at e
    simp only [Ne, Fin.ext_iff, Fin.val_zero, Fin.val_one] at hz h₁
    omega
  · exact hp b h

section Universal

variable {U V T : Total S}

private abbrev incl (U V : Total S) (f : (pt U).base ⟶ (pt V).base) :
    space (pt U) (pt V) f ⟶ (U ⟶[SSet] V) :=
  injectTag (pt U) (pt V) f

/-- Precomposition identifies each prescribed outgoing summand with the composite
summand, even when distinct base arrows have the same composite. -/
private def Universal (e : ∀ n, At U V n) : Prop :=
  ∀ (T : Total S) (g : (pt V).base ⟶ (pt T).base),
    ∃ i : space (pt V) (pt T) g ≅ space (pt U) (pt T) (label (e (op ⦋0⦌)) ≫ g),
      ∀ {n} (p : (space (pt V) (pt T) g).obj n),
        (incl U T _).app n (i.hom.app n p) = mul (e n) ((incl V T g).app n p)

private theorem universal_cross (S : AffineScalarSystem N) (f : A ⟶ B) (U : Fibre N A) :
    Universal (U := over S U) (V := dest S f U) (fun n => (cross S f U U).app n (one U n)) :=
  fun Z g => ⟨unitIso S f U Z g, unitIso_comp S f U Z g⟩

private theorem in_label (v : At U V n) (g : (pt U).base ⟶ (pt V).base)
    (h : label v = g) : ∃ p, (incl U V g).app n p = v := by
  subst g
  exact ⟨(show (tagged (pt U) (pt V)).obj n from v).2, rfl⟩

private theorem cancel_step {e : ∀ n, At U V n} (he : Universal e)
    (p q : At V T n) (h : label p = label q) (eq : mul (e n) p = mul (e n) q) : p = q := by
  generalize hg : label q = g at h
  obtain ⟨p, rfl⟩ := in_label p g h
  obtain ⟨q, rfl⟩ := in_label q g hg
  obtain ⟨i, hi⟩ := he T g
  rw [← hi, ← hi] at eq
  have e' := (mono_iff_injective ((injectTag (pt U) (pt T)
    (label (e (op ⦋0⦌)) ≫ g)).app n)).mp inferInstance eq
  rw [(mono_iff_injective (i.hom.app n)).mp inferInstance e']

end Universal

variable (a : Diagram S r) (b : ComposableArrows (SAlg k) (r + 2))
  (sq : a ≫ projection S = Λ[r + 2, 0].ι ≫ SSet.yonedaEquiv.symm b)

private abbrev firstVal (n : SimplexCategoryᵒᵖ) :=
  get a (seg r n) (before _ (Fin.one_lt_last (n := r + 1)))

private structure Recovery
    (sq : a ≫ projection S = Λ[r + 2, 0].ι ≫ SSet.yonedaEquiv.symm b) where
  front : Cube 0 (last r) ⟶ (obj a 0 ⟶[SSet] obj a (last r))
  tail : Cube 1 (last r) ⟶ (obj a 1 ⟶[SSet] obj a (last r))
  front_label : ∀ {n} (p : Ch.{u} 0 (last r) n),
    label (X := obj a 0) (Y := obj a (last r)) (front.app n p) =
      route a b sq (Fin.zero_le (last r))
  tail_label : ∀ {n} (p : Ch.{u} 1 (last r) n),
    label (X := obj a 1) (Y := obj a (last r)) (tail.app n p) =
      route a b sq (Fin.one_lt_last (n := r + 1)).le
  rim : ∀ {n} (p : Ch.{u} 0 (last r) n) (h : Rim p), front.app n p = rimVal a p h
  glue : ∀ {n} (p : Ch.{u} 1 (last r) n), front.app n (times (seg r n) p) =
    mul (firstVal a n) (Z := obj a (last r)) (tail.app n p)

/-- The missing tail cube is the inverse image of the one face of the filled
front cube under the specified summand isomorphism. -/
private theorem recover (he : Universal (firstVal a)) : Nonempty (Recovery a b sq) := by
  let g := route a b sq (Fin.one_lt_last (n := r + 1)).le
  obtain ⟨i, hi⟩ := he (obj a (last r)) g
  have hp : route a b sq (Fin.zero_le (last r)) = label (firstVal a (op ⦋0⦌)) ≫ g := by
    unfold firstVal g
    rw [get_label a b sq, route_comp]
  have h := fill_front a b sq
  rw [hp] at h
  obtain ⟨v, hv⟩ := h
  let s := addFirst r ≫ v ≫ i.inv
  refine ⟨⟨v ≫ incl _ _ _, s ≫ incl _ _ g, ?_, ?_, ?_, ?_⟩⟩
  · intro n p
    exact hp.symm
  · intro n p
    rfl
  · exact hv
  · intro n p
    have h₁ : s ≫ i.hom = addFirst r ≫ v := by simp [s]
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app h₁ n) p
    exact (congrArg ((incl (obj a 0) (obj a (last r)) _).app n) e.symm).trans (hi (s.app n p))

variable {a b sq}

private theorem Recovery.tail_get (R : Recovery a b sq) (he : Universal (firstVal a))
    (p : Ch.{u} 1 (last r) n) (h : Given p) :
    R.tail.app n p = get a p h := by
  refine cancel_step he (T := obj a (last r)) _ _ ?_ ?_
  · exact (R.tail_label p).trans (get_label a b sq p h).symm
  · have hg := given_prefix p h
    rw [← R.glue p, R.rim _ (Or.inl hg), rim_get _ _ _ hg, get_mul _ _ _ _
      (before _ (Fin.one_lt_last (n := r + 1))) h]

private theorem Recovery.front_mul (R : Recovery a b sq) {x : Fin (r + 3)}
    (p : Ch.{u} 0 x n) (q : Ch.{u} x (last r) n) (hi : 1 < x) (hj : x < last r) :
    R.front.app n (times p q) = mul (get a p (before _ hj)) (get a q (after _ hi)) := by
  have h : Rim (times p q) := Or.inr ⟨x, hi, hj, fun t => Or.inl (p.obj t).right⟩
  rw [R.rim _ h, rim_times _ _ _ _ hi hj]

private theorem Recovery.tail_mul (R : Recovery a b sq) (he : Universal (firstVal a))
    {x : Fin (r + 3)} (p : Ch.{u} 1 x n) (q : Ch.{u} x (last r) n)
    (hi : 1 < x) (hj : x < last r) :
    R.tail.app n (times p q) = mul (get a p (before _ hj)) (get a q (after _ hi)) := by
  refine cancel_step he (T := obj a (last r)) _ _ ?_ ?_
  · refine (R.tail_label _).trans ?_
    change _ = label (get a p (before _ hj)) ≫ label (get a q (after _ hi))
    rw [get_label a b sq, get_label a b sq, route_comp]
  · rw [← R.glue (times p q), ← times_assoc, R.front_mul _ _ hi hj,
      get_mul _ _ _ _ (before _ (Fin.one_lt_last (n := r + 1))) (before _ hj), mul_assoc]

namespace Recovery

variable {x y z : Fin (r + 3)}

private theorem big (h₀ : x ≠ 0) (h₁ : x ≠ 1) : 1 < x := by
  simp only [Ne, Fin.ext_iff, Fin.val_zero, Fin.val_one] at h₀ h₁
  rw [Fin.lt_def, Fin.val_one]
  omega

private theorem regular (h : y = last r → x ≠ 0 ∧ x ≠ 1) (p : Ch.{u} x y n) : Given p := by
  rcases (show y ≤ last r from Fin.le_last y).eq_or_lt with e | e
  · exact after p (big (h e).1 (h e).2)
  · exact before p e

private def piece (R : Recovery a b sq) (x y : Fin (r + 3)) :
    Cube.{u} x y ⟶ (obj a x ⟶[SSet] obj a y) := by
  by_cases h : y = last r ∧ x = 0
  · obtain ⟨rfl, rfl⟩ := h
    exact R.front
  by_cases g : y = last r ∧ x = 1
  · obtain ⟨rfl, rfl⟩ := g
    exact R.tail
  have hh : y = last r → x ≠ 0 ∧ x ≠ 1 :=
    fun e => ⟨fun z => h ⟨e, z⟩, fun z => g ⟨e, z⟩⟩
  exact {
    app n := ↾fun p => get a p (regular hh p)
    naturality n d θ := by
      apply ConcreteCategory.hom_ext
      intro p
      exact get_natural a θ p (regular hh p) (regular hh (reindex θ p)) }

private theorem piece_front (R : Recovery a b sq) : R.piece 0 (last r) = R.front := by
  simp [piece]

private theorem piece_tail (R : Recovery a b sq) : R.piece 1 (last r) = R.tail := by
  simp [piece]

private abbrev eval (R : Recovery a b sq) (p : Ch.{u} x y n) : At (obj a x) (obj a y) n :=
  (R.piece x y).app n p

private theorem eval_get (R : Recovery a b sq) (he : Universal (firstVal a))
    (p : Ch.{u} x y n) (h : Given p) : R.eval p = get a p h := by
  unfold eval
  by_cases e : y = last r ∧ x = 0
  · obtain ⟨rfl, rfl⟩ := e
    rw [piece_front, R.rim p (Or.inl h), rim_get a p _ h]
  by_cases g : y = last r ∧ x = 1
  · obtain ⟨rfl, rfl⟩ := g
    rw [piece_tail, R.tail_get he p h]
  simp only [piece, dite_eq_right e, dite_eq_right g]
  rfl

private theorem eval_label (R : Recovery a b sq) (he : Universal (firstVal a))
    (p : Ch.{u} x y n) : label (R.eval p) = route a b sq (ch_le p) := by
  by_cases e : y = last r ∧ x = 0
  · obtain ⟨rfl, rfl⟩ := e
    unfold eval
    rw [piece_front]
    exact R.front_label p
  by_cases g : y = last r ∧ x = 1
  · obtain ⟨rfl, rfl⟩ := g
    unfold eval
    rw [piece_tail]
    exact R.tail_label p
  have hh : y = last r → x ≠ 0 ∧ x ≠ 1 :=
    fun h => ⟨fun z => e ⟨h, z⟩, fun z => g ⟨h, z⟩⟩
  rw [R.eval_get he p (regular hh p), get_label a b sq]

private theorem eval_id (R : Recovery a b sq) (he : Universal (firstVal a)) (x : Fin (r + 3))
    (n : SimplexCategoryᵒᵖ) : R.eval (ident x n) = one (obj a x) n := by
  have h : x = last r → x ≠ 0 ∧ x ≠ 1 := by
    rintro rfl
    have h := Fin.one_lt_last (n := r + 1)
    exact ⟨(Fin.zero_lt_one.trans h).ne', h.ne'⟩
  rw [R.eval_get he _ (regular h _), get_id]

private theorem eval_mul (R : Recovery a b sq) (he : Universal (firstVal a))
    (p : Ch.{u} x y n) (q : Ch.{u} y z n) :
    R.eval (times p q) = mul (R.eval p) (R.eval q) := by
  rcases (ch_le p).eq_or_lt with rfl | hxy
  · have e : p = ident x n := ch_ext fun t r => by
      rw [Subsingleton.elim (p.obj t) ((ident.{u} x n).obj t)]
    have h : times p q = q := by
      rw [e]
      exact one_mul (X := vx x) (Y := vx z) q
    rw [h, e, R.eval_id he, one_mul]
  rcases (ch_le q).eq_or_lt with rfl | hyz
  · have e : q = ident y n := ch_ext fun t r => by
      rw [Subsingleton.elim (q.obj t) ((ident.{u} y n).obj t)]
    have h : times p q = p := by
      rw [e]
      exact mul_one (X := vx x) (Y := vx y) p
    rw [h, e, R.eval_id he, mul_one]
  by_cases h : Given (times p q)
  · have hp : Given p := by
      obtain ⟨l, hl, e⟩ := h
      exact ⟨l, hl, fun b hb => e b (Or.inl hb)⟩
    have hq : Given q := by
      obtain ⟨l, hl, e⟩ := h
      exact ⟨l, hl, fun b hb => e b (Or.inr hb)⟩
    rw [R.eval_get he _ h, get_mul _ _ _ _ hp hq, R.eval_get he _ hp, R.eval_get he _ hq]
  obtain rfl : z = last r := (Fin.le_last z).eq_or_lt.resolve_right
    (fun e => h (before _ e))
  rw [R.eval_get he p (before _ hyz)]
  by_cases hy : y = 1
  · subst y
    have hx : x = 0 := by
      rw [Fin.lt_def, Fin.val_one] at hxy
      exact Fin.ext (by rw [Fin.val_zero]; omega)
    subst x
    rw [seg_unique p]
    unfold eval
    rw [piece_front, piece_tail]
    exact R.glue q
  have hi := big (lt_of_le_of_lt (Fin.zero_le _) hxy).ne' hy
  rw [R.eval_get he q (after _ hi)]
  unfold eval
  by_cases hx : x = 0
  · subst x
    rw [piece_front]
    exact R.front_mul p q hi hyz
  by_cases hx' : x = 1
  · subst x
    rw [piece_tail]
    exact R.tail_mul he p q hi hyz
  exact (h (after _ (big hx hx'))).elim

end Recovery

/-- Assemble the long cube, recovered tail, and given shorter cubes into a simplex. -/
private def fill (R : Recovery a b sq) (he : Universal (firstVal a)) : Simplex S (r + 2) where
  obj x := obj a x.as.down
  map x y := R.piece x.as.down y.as.down
  map_id x := by
    ext n u
    exact R.eval_id he x.as.down n
  map_comp x y z := by
    ext n ⟨p, q⟩
    exact R.eval_mul he (x := x.as.down) (y := y.as.down) (z := z.as.down) p q

private theorem fill_base (R : Recovery a b sq) (he : Universal (firstVal a)) :
    project (fill R he) = b := by
  refine CategoryTheory.Functor.ext (obj_base a b sq) ?_
  intro x y h
  exact R.eval_label he (fullPath (leOfHom h) (op ⦋0⦌))

private theorem filler (he : Universal (firstVal a))
    (sq : a ≫ projection S = Λ[r + 2, 0].ι ≫ SSet.yonedaEquiv.symm b) :
    ∃ c : Δ[r + 2] ⟶ SimplicialNerve (Total S), Λ[r + 2, 0].ι ≫ c = a ∧
      c ≫ projection S = SSet.yonedaEquiv.symm b := by
  obtain ⟨R⟩ := recover a b sq he
  refine ⟨SSet.yonedaEquiv.symm (fill R he), on_horn a _ (fun _ => rfl) ?_, ?_⟩
  · intro x y n p h
    exact heq_of_eq (R.eval_get he p h)
  · rw [SSet.yonedaEquiv_symm_comp]
    exact congrArg SSet.yonedaEquiv.symm (fill_base R he)

end RecoveryOfFaces

open SSet SimplicialThickening

private abbrev straight (n : SimplexCategoryᵒᵖ) : Ch.{u} 0 (1 : Fin 2) n :=
  fullPath (Fin.zero_le _) n

private theorem universal_congr {U V U' V' : Total S} (hU : U = U') (hV : V = V')
    {e : ∀ n, At U V n} {e' : ∀ n, At U' V' n} (h : ∀ n, HEq (e n) (e' n))
    (he : Universal e) : Universal e' := by
  subst U' V'
  rwa [← show e = e' from funext fun n => eq_of_heq (h n)]

private theorem edge_universal {e : Simplex S 1}
    (he : Universal (U := e.obj (vx 0)) (V := e.obj (vx 1)) (fun n => value e (straight n)))
    {r : ℕ} (a : Diagram S r) (j : Δ[1] ⟶ (Λ[r + 2, 0] : SSet.{u + 1}))
    (hj : j ≫ Λ[r + 2, 0].ι = firstEdge r)
    (ha : j ≫ a = SSet.yonedaEquiv.symm e) : Universal (firstVal a) := by
  let s := SSet.yonedaEquiv j
  have hs : sample a s = e := by
    have h := congrArg SSet.yonedaEquiv ha
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h
    exact h
  have hι : s.val = SSet.yonedaEquiv (firstEdge r) := by
    have h := congrArg SSet.yonedaEquiv hj
    rw [SSet.yonedaEquiv_comp] at h
    exact h
  have hx : shapeMap s 0 = 0 := by
    unfold shapeMap
    rw [hι]
    rfl
  have hy : shapeMap s 1 = 1 := by
    unfold shapeMap
    rw [hι]
    rfl
  subst e
  refine universal_congr ((sample_obj a s 0).trans (congrArg (obj a) hx))
    ((sample_obj a s 1).trans (congrArg (obj a) hy)) ?_ he
  intro n
  have h := get_img a s (straight n)
  suffices hh : ∀ (x y : Fin (r + 3)) (_ : x = 0) (_ : y = 1)
      (p : Ch.{u} x y n) (hp : Given p), HEq (get a p hp) (firstVal a n) from
    h.symm.trans (hh _ _ hx hy _ _)
  rintro _ _ rfl rfl p hp
  obtain rfl : p = seg r n := seg_unique p
  rfl

private theorem cocartesian {e : Simplex S 1}
    (he : Universal (U := e.obj (vx 0)) (V := e.obj (vx 1)) (fun n => value e (straight n))) :
    IsCocartesianEdge (projection S) e := by
  intro r a b j hj ha sq
  obtain ⟨b, rfl⟩ := SSet.yonedaEquiv.symm.surjective b
  exact filler (edge_universal he a j hj ha) sq

section Edges

variable (S) (f : A ⟶ B)

private abbrev edge (a : (native N A) _⦋0⦌) : Simplex S 1 :=
  (transport S f).app (op ⦋1⦌)
    ((native N A).σ 0 a, SSet.stdSimplex.edge 1 0 1 (by decide))

private theorem edge_value (a : (native N A) _⦋0⦌) (n : SimplexCategoryᵒᵖ) :
    value (edge S f a) (straight n) =
      (cross S f (a.obj (vx 0)) (a.obj (vx 0))).app n (one (a.obj (vx 0)) n) := by
  let α := (SimplexCategory.σ (0 : Fin 1)).toOrderHom
  have h : img α (straight.{u} n) = ident (0 : Fin 1) n := by
    suffices ∀ p : Ch.{u} (0 : Fin 1) 0 n, p = ident 0 n from this _
    intro p
    exact nerve.ext_of_isThin (funext fun _ => Subsingleton.elim _ _)
  change (cross S f (a.obj (vx 0)) (a.obj (vx 0))).app n
    (act a (X := vx 0) (Y := vx 0) (img α (straight n))) = _
  rw [h]
  exact congrArg ((cross S f (a.obj (vx 0)) (a.obj (vx 0))).app n) (act_one a (vx 0) n)

private theorem edge_cocartesian (a : (native N A) _⦋0⦌) :
    IsCocartesianEdge (projection S) (edge S f a) := by
  apply cocartesian (e := edge S f a)
  exact universal_congr rfl rfl (fun n => heq_of_eq (edge_value S f a n).symm)
    (universal_cross S f (a.obj (vx 0)))

/-- Apply `ComposableArrows.ext₁` to the algebra label of the mixed edge. -/
private theorem edge_base (a : (native N A) _⦋0⦌) :
    project (edge S f a) = ComposableArrows.mk₁ f := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

/-- Compute the vertex of the zero stage using `SimplicialNerve.vertexEquiv_apply`. -/
private theorem edge_source (a : (native N A) _⦋0⦌) :
    (SimplicialNerve (Total S)).δ 1 (edge S f a) =
      (SimplicialNerve.vertexEquiv (Total S)).symm (over S (a.obj (vx 0))) := by
  apply (SimplicialNerve.vertexEquiv _).injective
  rw [Equiv.apply_symm_apply, SimplicialNerve.vertexEquiv_apply]
  rfl

end Edges

private theorem lift_edge (S : AffineScalarSystem N) (b : (nerve (SAlg k)) _⦋1⦌)
    (x : (SimplicialNerve (Total S)) _⦋0⦌)
    (hx : (projection S).app _ x = (nerve (SAlg k)).δ 1 b) :
    ∃ e : (SimplicialNerve (Total S)) _⦋1⦌, (SimplicialNerve (Total S)).δ 1 e = x ∧
      (projection S).app _ e = b ∧ IsCocartesianEdge (projection S) e := by
  obtain ⟨A, B, f, rfl⟩ := ComposableArrows.mk₁_surjective b
  let X := SimplicialNerve.vertexEquiv (Total S) x
  have hb : (pt X).base = A := by
    unfold X
    rw [SimplicialNerve.vertexEquiv_apply]
    exact CategoryTheory.Functor.congr_obj hx 0
  obtain ⟨U, hU⟩ := over_surj A X hb
  let a := (SimplicialNerve.vertexEquiv (Fibre N A)).symm U
  refine ⟨edge S f a, ?_, edge_base S f a, edge_cocartesian S f a⟩
  rw [edge_source]
  have ha : a.obj (vx 0) = U := by
    have h := (SimplicialNerve.vertexEquiv (Fibre N A)).apply_symm_apply U
    rw [SimplicialNerve.vertexEquiv_apply] at h
    exact h
  rw [ha, hU]
  exact (SimplicialNerve.vertexEquiv _).symm_apply_apply x

end MathlibExt.AlgebraicGeometry.AffineDGModuleFibration

open MathlibExt.AlgebraicGeometry.AffineDGModuleFibration
open CategoryTheory Opposite
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.AlgebraicTopology.CategoricalCocartesianSections
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.DerivedPrestackMapping
open MathlibExt.AlgebraicGeometry.DerivedEtaleStackModels
open MathlibExt.AlgebraicGeometry.DerivedAffineFamilies
open MathlibExt.AlgebraicGeometry.DerivedQCohModuleFamilies

universe u

public section

/-- Construct the cocartesian module family with every actual native transport fixed. -/
def affine_dg_module_fibration (k : Type u) [CommRing k]
    (N : ShuffleAlgebraFunctor k) (S : AffineScalarSystem N) : AffineModuleFibration N S where
  total := SimplicialNerve (Total S)
  projection := projection S
  quasicategory := inferInstance
  cocartesian := ⟨projection_inner S, lift_edge S⟩
  realization := realize S
  fibre_weak := realize_weak S
  transport _ _ f := transport S f
  transport_base _ _ f := transport_base S f
  transport_source _ _ f := transport_source S f
  transport_target _ _ f := transport_target S f
  transport_cocartesian _ _ f := edge_cocartesian S f

end

end
