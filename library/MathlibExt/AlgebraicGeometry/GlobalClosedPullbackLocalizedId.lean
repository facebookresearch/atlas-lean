/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DerivedGlobalClosedForms
import MathlibExt.AlgebraicGeometry.DerivedPullbackCylinder
import MathlibExt.AlgebraicGeometry.SimplicialWeakCobase
import MathlibExt.Topology.Homotopy.BasepointChange

/-!
# Identity pullback on global closed forms

The chosen lift of the identity fixes the image of the augmentation. Extend its two
endpoint values, keeping that image fixed, to obtain a homotopy on the limit.
-/

namespace WantedExt.AlgebraicGeometry.DerivedPullbackFunctorialityWanted

open _root_.CategoryTheory _root_.CategoryTheory.Limits MonoidalCategory
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.DerivedPrestackMapping
open MathlibExt.AlgebraicGeometry.DerivedAffineFamilies
open MathlibExt.AlgebraicGeometry.DerivedGlobalClosedForms
open MathlibExt.AlgebraicGeometry.SimplicialDerivedModels
open MathlibExt.Algebra.Homology.WeightedNegativeCyclicDiagrams
open scoped Simplicial

universe u v

set_option backward.isDefEq.respectTransparency false

noncomputable section

private theorem mono_glue {A B C P T : SSet.{v}} {i : A ⟶ B} {j : A ⟶ C}
    {l : B ⟶ P} {r : C ⟶ P} (sq : IsPushout i j l r) (k : P ⟶ T)
    {f : B ⟶ T} {g : C ⟶ T} (hf : l ≫ k = f) (hg : r ≫ k = g)
    [Mono i] [Mono f] [Mono g]
    (h : ∀ n (b : B.obj n) (c : C.obj n), f.app n b = g.app n c → ∃ a, i.app n a = b) :
    Mono k := by
  have w : i ≫ f = j ≫ g := by rw [← hf, ← hg, ← Category.assoc, sq.w, Category.assoc]
  rw [NatTrans.mono_iff_mono_app]
  intro n
  have hi := (mono_iff_injective (i.app n)).1 inferInstance
  have hginj := (mono_iff_injective (g.app n)).1 inferInstance
  refine Types.mono_of_isPushout_of_isPullback (sq.map ((evaluation _ _).obj n)) ?_
    (NatTrans.congr_app hf n) (NatTrans.congr_app hg n) (fun _ _ _ _ e ↦ hginj e)
  refine (Types.isPullback_iff _ _ _ _).2 ⟨NatTrans.congr_app w n, fun _ _ e ↦ hi e.1, ?_⟩
  intro b c e
  obtain ⟨a, rfl⟩ := h n b c e
  exact ⟨a, rfl, hginj ((ConcreteCategory.congr_hom (NatTrans.congr_app w n) a).symm.trans e)⟩

private theorem mono_start (A : SSet.{v}) : Mono (SSet.ι₀ (X := A)) :=
  mono_of_mono_fac (SSet.ι₀_fst A)

private theorem corner_mono {A B P R : SSet.{v}} {i : A ⟶ B}
    {l : B ⟶ P} {r : A ⊗ Δ[1] ⟶ P} {s : B ⟶ R} {t : P ⟶ R}
    (a : IsPushout i SSet.ι₀ l r) (b : IsPushout i (SSet.ι₁ ≫ r) s t)
    (k : R ⟶ B ⊗ Δ[1]) (h₀ : l ≫ t ≫ k = SSet.ι₀) (h₁ : s ≫ k = SSet.ι₁)
    (h : r ≫ t ≫ k = i ▷ Δ[1]) [Mono i] : Mono k := by
  have := mono_start B
  have : Mono (SSet.ι₁ (X := B)) := mono_of_mono_fac (SSet.ι₁_fst B)
  have : Mono (i ▷ (Δ[1] : SSet.{v})) := by
    rw [NatTrans.mono_iff_mono_app]
    intro n
    rw [mono_iff_injective]
    intro x y e
    exact Prod.ext ((mono_iff_injective (i.app n)).1 inferInstance (congrArg Prod.fst e))
      (congrArg (fun z : (B ⊗ Δ[1]).obj n ↦ z.2) e)
  have : Mono (t ≫ k) := by
    refine mono_glue a (t ≫ k) h₀ h ?_
    intro n x y e
    exact ⟨y.1, (congrArg Prod.fst e).symm⟩
  refine mono_glue b k h₁ rfl ?_
  intro n x y e
  obtain ⟨z, rfl⟩ | ⟨z, rfl⟩ := Types.eq_or_eq_of_isPushout (a.map ((evaluation _ _).obj n)) y
  · change SSet.ι₁.app n x = (l ≫ t ≫ k).app n z at e
    rw [h₀] at e
    have bad : (1 : Fin 2) = 0 :=
      congrArg (fun p : (B ⊗ Δ[1]).obj n ↦ SSet.stdSimplex.asOrderHom p.2 0) e
    exact (one_ne_zero bad).elim
  · change SSet.ι₁.app n x = (r ≫ t ≫ k).app n z at e
    rw [h] at e
    exact ⟨z.1, (congrArg Prod.fst e).symm⟩

private def realizesEquiv {A B : SSet.{v}} (i : A ⟶ B) : Prop :=
  ∃ e : ContinuousMap.HomotopyEquiv (SSet.toTop.obj A) (SSet.toTop.obj B),
    e.toFun = (SSet.toTop.map i).hom

private theorem realizesEquiv.weak {A B : SSet.{v}} {i : A ⟶ B}
    (h : realizesEquiv i) : WeakEquivalence i := by
  obtain ⟨e, he⟩ := h
  rw [WeakEquivalence, isWeakHomotopyEquivalence_iff_bijective]
  constructor
  · constructor
    · rintro ⟨x⟩ ⟨y⟩ h
      apply Quotient.sound
      have hxy : Joined (e x) (e y) := by
        rw [he]
        exact Quotient.exact h
      have hj (a : SSet.toTop.obj A) : Joined (e.invFun (e a)) a :=
        ⟨e.left_inv.some.evalAt a⟩
      exact (hj x).symm.trans ((hxy.map e.invFun.continuous).trans (hj y))
    · rintro ⟨y⟩
      refine ⟨Quotient.mk _ (e.invFun y), Quotient.sound ?_⟩
      change Joined ((SSet.toTop.map i).hom (e.invFun y)) y
      rw [← he]
      exact ⟨e.right_inv.some.evalAt y⟩
  · intro x n
    rw [← he]
    exact HomotopyGroup.mapOfEqMonoidHom_bijective_of_homotopyEquiv e n x

private theorem cylinder_weak (A : SSet.{v}) : WeakEquivalence (SSet.ι₀ (X := A)) :=
  realizesEquiv.weak (cylinder_equiv A)

private theorem equiv_cancel {X Y Z : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (e : ContinuousMap.HomotopyEquiv X Y)
    (d : ContinuousMap.HomotopyEquiv X Z) (g : C(Y, Z)) (h : g.comp e.toFun = d.toFun) :
    ∃ c : ContinuousMap.HomotopyEquiv Y Z, c.toFun = g := by
  let c := e.symm.trans d
  have hc : c.toFun.Homotopic g := by
    change (d.toFun.comp e.invFun).Homotopic g
    rw [← h]
    exact (ContinuousMap.Homotopic.refl g).comp e.right_inv
  exact ⟨⟨g, c.invFun, ((ContinuousMap.Homotopic.refl c.invFun).comp hc.symm).trans c.left_inv,
    (hc.symm.comp (ContinuousMap.Homotopic.refl c.invFun)).trans c.right_inv⟩, rfl⟩

private theorem corner_weak {A B P R : SSet.{v}} {i : A ⟶ B}
    {l : B ⟶ P} {r : A ⊗ Δ[1] ⟶ P} {s : B ⟶ R} {t : P ⟶ R}
    (a : IsPushout i SSet.ι₀ l r) (b : IsPushout i (SSet.ι₁ ≫ r) s t)
    (k : R ⟶ B ⊗ Δ[1]) (h₀ : l ≫ t ≫ k = SSet.ι₀) [Mono i]
    (hi : WeakEquivalence i) : WeakEquivalence k := by
  have := mono_start A
  obtain ⟨e, he⟩ := realizesEquiv_of_pushout a.flip (cylinder_weak A)
  obtain ⟨d, hd⟩ := realizesEquiv_of_pushout b hi
  obtain ⟨c, hc⟩ := cylinder_equiv B
  apply realizesEquiv.weak
  apply equiv_cancel (e.trans d) c
  change (SSet.toTop.map k).hom.comp (d.toFun.comp e.toFun) = c.toFun
  rw [he, hd, hc, ← h₀, SSet.toTop.map_comp, SSet.toTop.map_comp]
  rfl

section Diagrams

variable {J : Type (u + 1)} [Category.{u} J] (B : J ⥤ SSet.{u + 1})

private abbrev cyl := B ⋙ tensorRight Δ[1]
private def start : B ⟶ cyl B where app _ := SSet.ι₀
private def finish : B ⟶ cyl B where app _ := SSet.ι₁
private def proj : cyl B ⟶ B where app _ := CartesianMonoidalCategory.fst _ _

private theorem homotopy_of_fixed {A : J ⥤ SSet.{u + 1}} (i : A ⟶ B)
    (hi : ∀ j, Mono (i.app j) ∧ WeakEquivalence (i.app j))
    (hB : IsSpaceInjectivelyFibrant.{u, u + 1, u} B) (f : B ⟶ B) (hf : i ≫ f = i) :
    ∃ H : cyl B ⟶ B, start B ≫ H = f ∧ finish B ≫ H = 𝟙 B := by
  let l := pushout.inl i (start A)
  let r := pushout.inr i (start A)
  let s := pushout.inl i (finish A ≫ r)
  let t := pushout.inr i (finish A ≫ r)
  let j : cyl A ⟶ cyl B := Functor.whiskerRight i (tensorRight Δ[1])
  let m := pushout.desc (start B) j (show i ≫ start B = start A ≫ j by rfl)
  have hr : r ≫ m = j := pushout.inr_desc _ _ _
  let k := pushout.desc (finish B) m (show i ≫ finish B = (finish A ≫ r) ≫ m by
    rw [Category.assoc, hr]; rfl)
  have hs : s ≫ k = finish B := pushout.inl_desc _ _ _
  have ht : t ≫ k = m := pushout.inr_desc _ _ _
  have hl : l ≫ t ≫ k = start B := by rw [ht]; exact pushout.inl_desc _ _ _
  have hk (x : J) : Mono (k.app x) ∧ WeakEquivalence (k.app x) := by
    have : Mono (((evaluation _ _).obj x).map i) := (hi x).1
    have a := (IsPushout.of_hasPushout i (start A)).map ((evaluation _ _).obj x)
    have b := (IsPushout.of_hasPushout i (finish A ≫ r)).map ((evaluation _ _).obj x)
    exact ⟨corner_mono a b (k.app x) (NatTrans.congr_app hl x) (NatTrans.congr_app hs x)
      (NatTrans.congr_app (show r ≫ t ≫ k = j by rw [ht, hr]) x),
      corner_weak a b (k.app x) (NatTrans.congr_app hl x) (hi x).2⟩
  let g := pushout.desc f (proj A ≫ i) (show i ≫ f = start A ≫ proj A ≫ i by rw [hf]; rfl)
  have hrg : r ≫ g = proj A ≫ i := pushout.inr_desc _ _ _
  let q := pushout.desc (𝟙 B) g (show i ≫ 𝟙 B = (finish A ≫ r) ≫ g by
    rw [Category.assoc, hrg]; rfl)
  obtain ⟨H, hH⟩ := hB _ _ k hk q
  refine ⟨H, ?_, ?_⟩
  · rw [← hl, Category.assoc, Category.assoc, hH, show t ≫ q = g from pushout.inr_desc _ _ _]
    exact pushout.inl_desc _ _ _
  · rw [← hs, Category.assoc, hH]; exact pushout.inl_desc _ _ _

/- Let i be an objectwise monomorphism and weak equivalence into an injectively fibrant
space-valued diagram. Any endomorphism f of that diagram with i ≫ f = i induces the identity
on its limit after inverting weak equivalences. -/
public theorem localized_limit_id {A : J ⥤ SSet.{u + 1}} (i : A ⟶ B)
    (hi : ∀ j, Mono (i.app j) ∧ WeakEquivalence (i.app j))
    (hB : IsSpaceInjectivelyFibrant.{u, u + 1, u} B) (f : B ⟶ B) (hf : i ≫ f = i) :
    (spaceQ.{u}).map (lim.map f) = 𝟙 _ := by
  obtain ⟨H, h₀, h₁⟩ := homotopy_of_fixed B i hi hB f hf
  let c : Cone B := ⟨limit B ⊗ Δ[1], Functor.whiskerRight (limit.cone B).π
    (tensorRight Δ[1]) ≫ H⟩
  let h := limit.lift B c
  have e₀ : SSet.ι₀ ≫ h = lim.map f := by
    apply limit.hom_ext
    intro j
    rw [Category.assoc, limit.lift_π, limit.map_π]
    change SSet.ι₀ ≫ limit.π B j ▷ Δ[1] ≫ H.app j = _
    rw [SSet.ι₀_comp_assoc, show SSet.ι₀ ≫ H.app j = f.app j from NatTrans.congr_app h₀ j]
  have e₁ : SSet.ι₁ ≫ h = 𝟙 (limit B) := by
    apply limit.hom_ext
    intro j
    rw [Category.assoc, limit.lift_π, Category.id_comp]
    change SSet.ι₁ ≫ limit.π B j ▷ Δ[1] ≫ H.app j = _
    rw [SSet.ι₁_comp_assoc, show SSet.ι₁ ≫ H.app j = 𝟙 _ from NatTrans.congr_app h₁ j,
      Category.comp_id]
  have : IsIso (spaceQ.{u}.map (SSet.ι₀ (X := limit B))) :=
    spaceWeakEquivalences.Q_inverts _ (cylinder_weak _)
  have eq : spaceQ.{u}.map (SSet.ι₀ (X := limit B)) = spaceQ.{u}.map SSet.ι₁ := by
    have his : IsIso (spaceQ.{u}.map (CartesianMonoidalCategory.fst (limit B) Δ[1])) := by
      rw [← isIso_comp_left_iff (spaceQ.{u}.map (SSet.ι₀ (X := limit B))),
        ← Functor.map_comp, SSet.ι₀_fst, spaceQ.map_id]
      infer_instance
    rw [← cancel_mono (spaceQ.{u}.map (CartesianMonoidalCategory.fst (limit B) Δ[1])),
      ← Functor.map_comp, ← Functor.map_comp, SSet.ι₀_fst, SSet.ι₁_fst]
  rw [← e₀, Functor.map_comp, eq, ← Functor.map_comp, e₁]
  exact spaceQ.map_id _

end Diagrams

variable {k : Type u} [CommRing k]
variable {Q : AlgebraReplacementFunctor k} {D : AffineDRSystem Q} {p : ℕ} {n : ℤ}
  {NC : NegativeCyclicDiagram D.functor (p : ℤ)}

/-- After inverting weak equivalences, pullback along the identity is the identity. -/
public theorem globalClosedPullback_localized_id {X : Prestack k}
    (M : GlobalFormModel D p n NC X) :
    (spaceQ.{u}).map (globalClosedPullback (𝟙 X) M M) = 𝟙 _ := by
  exact localized_limit_id M.closed.diagram M.closed.map
    (fun j ↦ ⟨M.closed.mono j, M.closed.weak j⟩) M.closed.fibrant
    (closedPullbackLift (𝟙 X) M M) (closedPullbackLift_spec (𝟙 X) M M)

end

end WantedExt.AlgebraicGeometry.DerivedPullbackFunctorialityWanted
