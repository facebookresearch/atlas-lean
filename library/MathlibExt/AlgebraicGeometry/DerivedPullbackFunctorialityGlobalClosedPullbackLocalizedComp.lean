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
import MathlibExt.AlgebraicTopology.SimplicialSet.Realization.RealizationEquiv
import MathlibExt.Topology.Homotopy.WeakHomotopyEquivalenceLaws

/-!
# Global pullback of closed forms: independence of the lift, and composition

The global pullback of closed forms along a map of prestacks is the limit map defined by a lift
between injectively fibrant replacements. After inverting weak equivalences it does not depend
on the lift, and pullback along a composite is the composite of the pullbacks.

Both follow from a statement about diagrams of simplicial sets: two maps into an injectively
fibrant diagram that agree on an objectwise trivial monomorphism agree on limits after inverting
weak equivalences.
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

noncomputable section

section Cylinder

/-- A map that realizes to a homotopy equivalence is a weak equivalence. -/
private theorem weakEquivalence_of_realizationEquiv {X Y : SSet.{v}} {f : X ⟶ Y}
    (h : SSet.RealizationEquiv f) : WeakEquivalence f := by
  obtain ⟨e, he⟩ := h
  have hf := IsWeakHomotopyEquivalence.ofEquiv e
  rwa [he] at hf

/-- A functor that inverts the inclusion of one end of a cylinder identifies the two ends. -/
private theorem map_ι₀_eq_map_ι₁ {C : Type*} [Category* C] (Φ : SSet.{v} ⥤ C) (X : SSet.{v})
    [IsIso (Φ.map (SSet.ι₀ (X := X)))] : Φ.map (SSet.ι₀ (X := X)) = Φ.map SSet.ι₁ := by
  have h₀ : Φ.map (SSet.ι₀ (X := X)) ≫ Φ.map (CartesianMonoidalCategory.fst X Δ[1]) = 𝟙 _ := by
    rw [← Φ.map_comp, SSet.ι₀_fst, Φ.map_id]
  have h₁ : Φ.map (SSet.ι₁ (X := X)) ≫ Φ.map (CartesianMonoidalCategory.fst X Δ[1]) = 𝟙 _ := by
    rw [← Φ.map_comp, SSet.ι₁_fst, Φ.map_id]
  have := IsIso.of_isIso_fac_left h₀
  exact (cancel_mono _).1 (h₀.trans h₁.symm)

/-! Let `D` be two copies of `B` glued along `i : A ⟶ B`, with fold map `p : D ⟶ B`, and let `T`
be the mapping cylinder of `p`, in which the end `0` of the cylinder on `D` is glued to `B`. If
`i` is a trivial monomorphism, so is the map `D ⟶ T` at the end `1`. -/

variable {A B D T : SSet.{v}} {i : A ⟶ B} {l r : B ⟶ D} {p : D ⟶ B} {b : B ⟶ T}
  {c : D ⊗ Δ[1] ⟶ T}

private theorem mono_foldCylinder (sq : IsPushout p SSet.ι₀ b c) : Mono (SSet.ι₁ ≫ c) := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  -- in degree `n`, collapse the simplices whose first vertex lies over `0` to one point
  let q : (D ⊗ Δ[1]).obj n ⟶ Option (D.obj n) :=
    ↾fun z ↦ if SSet.stdSimplex.asOrderHom z.2 0 = 1 then some z.1 else none
  have sq' := sq.map ((evaluation _ _).obj n)
  let g := sq'.desc (↾fun _ ↦ none) q (ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)
  have hg : (SSet.ι₁ ≫ c).app n ≫ g = ↾some := by
    rw [NatTrans.comp_app, Category.assoc, show c.app n ≫ g = q from sq'.inr_desc _ _ _]
    exact ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
  have : Mono (↾(some : D.obj n → Option (D.obj n))) :=
    (mono_iff_injective _).2 (Option.some_injective _)
  exact mono_of_mono_fac hg

private theorem weak_foldCylinder [Mono i] (hi : WeakEquivalence i) (sq : IsPushout i i l r)
    (hr : r ≫ p = 𝟙 B) (sq' : IsPushout p SSet.ι₀ b c) : WeakEquivalence (SSet.ι₁ ≫ c) := by
  have h₀ : SSet.RealizationEquiv (SSet.ι₀ (X := D)) := cylinder_equiv D
  have : Mono (SSet.ι₀ (X := D)) := mono_of_mono_fac (SSet.ι₀_fst D)
  have hp : SSet.RealizationEquiv p :=
    .of_comp_left (realizesEquiv_of_pushout sq hi) (hr ▸ .of_isIso (𝟙 B))
  have hb : SSet.RealizationEquiv b :=
    realizesEquiv_of_pushout sq'.flip (weakEquivalence_of_realizationEquiv h₀)
  have hc : SSet.RealizationEquiv c := .of_comp_left h₀ (sq'.w ▸ hp.comp hb)
  -- the projection of the cylinder is a common retraction of its two ends
  have hq : SSet.RealizationEquiv (CartesianMonoidalCategory.fst D Δ[1]) :=
    .of_comp_left h₀ (.of_isIso (𝟙 D))
  have h₁ : SSet.RealizationEquiv (SSet.ι₁ (X := D)) := .of_comp_right hq (.of_isIso (𝟙 D))
  exact weakEquivalence_of_realizationEquiv (h₁.comp hc)

end Cylinder

section Diagrams

variable {J : Type (u + 1)} [Category.{u} J] {A B F : J ⥤ SSet.{u + 1}} {L : SSet.{u + 1}}

/-- The end at `0` of the objectwise cylinder on a diagram. -/
private def endZero (B : J ⥤ SSet.{u + 1}) : B ⟶ B ⋙ tensorRight Δ[1] where app _ := SSet.ι₀

/-- The end at `1` of the objectwise cylinder on a diagram. -/
private def endOne (B : J ⥤ SSet.{u + 1}) : B ⟶ B ⋙ tensorRight Δ[1] where app _ := SSet.ι₁

/-- Homotopic maps into a diagram agree on limits after inverting weak equivalences. -/
private theorem localized_lift_of_homotopy (H : B ⋙ tensorRight Δ[1] ⟶ F)
    (σ : (Functor.const J).obj L ⟶ B) {τ₀ τ₁ : (Functor.const J).obj L ⟶ F}
    (h₀ : σ ≫ endZero B ≫ H = τ₀) (h₁ : σ ≫ endOne B ≫ H = τ₁) :
    (spaceQ.{u}).map (limit.lift F ⟨L, τ₀⟩) = (spaceQ.{u}).map (limit.lift F ⟨L, τ₁⟩) := by
  let K : L ⊗ Δ[1] ⟶ limit F :=
    limit.lift F ⟨L ⊗ Δ[1], Functor.whiskerRight σ (tensorRight Δ[1]) ≫ H⟩
  have e₀ : limit.lift F ⟨L, τ₀⟩ = SSet.ι₀ ≫ K := by
    refine limit.hom_ext fun j ↦ ?_
    rw [Category.assoc, limit.lift_π, limit.lift_π, ← h₀]
    rfl
  have e₁ : limit.lift F ⟨L, τ₁⟩ = SSet.ι₁ ≫ K := by
    refine limit.hom_ext fun j ↦ ?_
    rw [Category.assoc, limit.lift_π, limit.lift_π, ← h₁]
    rfl
  have : IsIso ((spaceQ.{u}).map (SSet.ι₀ (X := L))) :=
    spaceWeakEquivalences.Q_inverts _ (weakEquivalence_of_realizationEquiv (cylinder_equiv L))
  rw [e₀, e₁, Functor.map_comp, Functor.map_comp, map_ι₀_eq_map_ι₁]

/-- Two maps into an injectively fibrant diagram that agree on an objectwise trivial
monomorphism agree on limits after inverting weak equivalences. -/
private theorem localized_lift_eq (i : A ⟶ B)
    (hi : ∀ j, Mono (i.app j) ∧ WeakEquivalence (i.app j))
    (hF : IsSpaceInjectivelyFibrant.{u, u + 1, u} F) {ℓ ℓ' : B ⟶ F} (h : i ≫ ℓ = i ≫ ℓ')
    (σ : (Functor.const J).obj L ⟶ B) :
    (spaceQ.{u}).map (limit.lift F ⟨L, σ ≫ ℓ⟩) = (spaceQ.{u}).map (limit.lift F ⟨L, σ ≫ ℓ'⟩) := by
  let p := pushout.codiagonal i
  let b := pushout.inl p (endZero _)
  let c := pushout.inr p (endZero _)
  have hk (j : J) : Mono ((endOne _ ≫ c).app j) ∧ WeakEquivalence ((endOne _ ≫ c).app j) := by
    have : Mono (i.app j) := (hi j).1
    have sq := (IsPushout.of_hasPushout i i).map ((evaluation _ _).obj j)
    have sq' := (IsPushout.of_hasPushout p (endZero _)).map ((evaluation _ _).obj j)
    exact ⟨mono_foldCylinder sq', weak_foldCylinder (hi j).2 sq
      (NatTrans.congr_app (pushout.inr_codiagonal i) j) sq'⟩
  obtain ⟨E, hE⟩ := hF _ _ (endOne _ ≫ c) hk (pushout.desc ℓ ℓ' h)
  -- both maps are homotopic to `b ≫ E`
  have key (s : B ⟶ pushout i i) (hs : s ≫ p = 𝟙 B) {m : B ⟶ F}
      (hm : s ≫ pushout.desc ℓ ℓ' h = m) :
      (spaceQ.{u}).map (limit.lift F ⟨L, σ ≫ b ≫ E⟩) =
        (spaceQ.{u}).map (limit.lift F ⟨L, σ ≫ m⟩) := by
    refine localized_lift_of_homotopy (c ≫ E) (σ ≫ s) ?_ ?_
    · rw [← Category.assoc (endZero _), ← pushout.condition]
      simp only [Category.assoc, reassoc_of% hs]
      rfl
    · rw [← hm, ← hE, Category.assoc, Category.assoc]
  exact (key _ (pushout.inl_codiagonal i) (pushout.inl_desc _ _ _)).symm.trans
    (key _ (pushout.inr_codiagonal i) (pushout.inr_desc _ _ _))

end Diagrams

variable {k : Type u} [CommRing k]

section Forms

variable {Q : AlgebraReplacementFunctor k} {D : AffineDRSystem Q} {p : ℕ} {n : ℤ}
  {NC : NegativeCyclicDiagram D.functor (p : ℤ)}

/-- Two lifts give the same global closed-form pullback after inverting weak equivalences. -/
public theorem globalClosedPullbackOf_localized {X Y : Prestack k} (f : X ⟶ Y)
    (MY : GlobalFormModel D p n NC Y) (MX : GlobalFormModel D p n NC X)
    {ℓ ℓ' : reindex f ⋙ MY.closed.diagram ⟶ MX.closed.diagram}
    (hℓ : IsClosedPullbackLift f MY MX ℓ) (hℓ' : IsClosedPullbackLift f MY MX ℓ') :
    (spaceQ.{u}).map (globalClosedPullbackOf f MY MX ℓ) =
      (spaceQ.{u}).map (globalClosedPullbackOf f MY MX ℓ') :=
  localized_lift_eq (Functor.whiskerLeft (reindex f) MY.closed.map)
    (fun j ↦ ⟨MY.closed.mono ((reindex f).obj j), MY.closed.weak ((reindex f).obj j)⟩)
    MX.closed.fibrant (hℓ.trans hℓ'.symm) (restrictedClosedCone f MY).π

/-- The components of the map of limits defined by `ℓ`. -/
@[reassoc]
private theorem globalClosedPullbackOf_π {X Y : Prestack k} (f : X ⟶ Y)
    (MY : GlobalFormModel D p n NC Y) (MX : GlobalFormModel D p n NC X)
    (ℓ : reindex f ⋙ MY.closed.diagram ⟶ MX.closed.diagram) (j : Families X) :
    globalClosedPullbackOf f MY MX ℓ ≫ limit.π MX.closed.diagram j =
      limit.π MY.closed.diagram ((reindex f).obj j) ≫ ℓ.app j :=
  limit.lift_π _ j

/-- The composite of the maps defined by `ℓg` and `ℓf` is the map defined by their composite. -/
private theorem globalClosedPullbackOf_comp {X Y Z : Prestack k} (f : X ⟶ Y) (g : Y ⟶ Z)
    (MX : GlobalFormModel D p n NC X) (MY : GlobalFormModel D p n NC Y)
    (MZ : GlobalFormModel D p n NC Z)
    (ℓg : reindex g ⋙ MZ.closed.diagram ⟶ MY.closed.diagram)
    (ℓf : reindex f ⋙ MY.closed.diagram ⟶ MX.closed.diagram) :
    globalClosedPullbackOf (f ≫ g) MZ MX (Functor.whiskerLeft (reindex f) ℓg ≫ ℓf) =
      globalClosedPullbackOf g MZ MY ℓg ≫ globalClosedPullbackOf f MY MX ℓf :=
  limit.hom_ext fun j ↦ (globalClosedPullbackOf_π (f ≫ g) MZ MX _ j).trans <|
    (globalClosedPullbackOf_π_assoc g MZ MY ℓg ((reindex f).obj j) (ℓf.app j)).symm.trans <|
      (congrArg (globalClosedPullbackOf g MZ MY ℓg ≫ ·)
        (globalClosedPullbackOf_π f MY MX ℓf j)).symm.trans (Category.assoc _ _ _).symm

/-- After inverting weak equivalences, pullback along a composite is the composite of the
pullbacks. -/
public theorem globalClosedPullback_localized_comp {X Y Z : Prestack k} (f : X ⟶ Y) (g : Y ⟶ Z)
    (MX : GlobalFormModel D p n NC X) (MY : GlobalFormModel D p n NC Y)
    (MZ : GlobalFormModel D p n NC Z) :
    (spaceQ.{u}).map (globalClosedPullback (f ≫ g) MZ MX) =
      (spaceQ.{u}).map (globalClosedPullback g MZ MY) ≫
        (spaceQ.{u}).map (globalClosedPullback f MY MX) := by
  have hg : Functor.whiskerLeft (reindex g) MZ.closed.map ≫ closedPullbackLift g MZ MY =
    MY.closed.map := closedPullbackLift_spec g MZ MY
  have hf : Functor.whiskerLeft (reindex f) MY.closed.map ≫ closedPullbackLift f MY MX =
    MX.closed.map := closedPullbackLift_spec f MY MX
  -- a composite of lifts is a lift of the composite
  have h : IsClosedPullbackLift (f ≫ g) MZ MX
      (Functor.whiskerLeft (reindex f) (closedPullbackLift g MZ MY) ≫
        closedPullbackLift f MY MX) := by
    rw [← hg] at hf
    exact hf
  exact (globalClosedPullbackOf_localized (f ≫ g) MZ MX (closedPullbackLift_spec _ _ _) h).trans
    ((congrArg _ (globalClosedPullbackOf_comp f g MX MY MZ _ _)).trans (Functor.map_comp _ _ _))

end Forms

end

end WantedExt.AlgebraicGeometry.DerivedPullbackFunctorialityWanted
