/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Etale
import MathlibExt.AlgebraicGeometry.SmallEtaleStructureSheaf
import Mathlib.Algebra.Category.Ring.Adjunctions

/-!
# Descent of regular functions on étale charts

A value specified on sufficiently many test schemes descends if it is unique where defined
and stable under restriction. This allows a test to include a choice of lifts to several charts.
-/

set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry.Scheme

universe u

variable {X : Scheme.{u}}

private def freeTest :
    (CategoryTheory.forget CommRingCat.{u}).CorepresentableBy
      (CommRingCat.free.obj PUnit.{u+1}) where
  homEquiv {R} := (CommRingCat.adj.homEquiv PUnit R).trans
    (TypeCat.homEquiv.trans (Equiv.funUnique PUnit _))
  homEquiv_comp g f := by
    simp only [Equiv.trans_apply, CommRingCat.adj.homEquiv_naturality_right]
    rfl

private theorem glue {I : Type u} {Y : I → Scheme.{u}} (p : ∀ i, Y i ⟶ X)
    (hp : ∀ i, Etale (p i)) (hc : ∀ x : X, ∃ i, x ∈ Set.range (p i))
    (s : ∀ i, Γ(Y i, ⊤)) (h : ∀ i j (Z : Scheme.{u}) (a : Z ⟶ Y i) (b : Z ⟶ Y j),
      a ≫ p i = b ≫ p j → a.appTop (s i) = b.appTop (s j)) :
    ∃! t : Γ(X, ⊤), ∀ i, (p i).appTop t = s i := by
  have hs : Presieve.IsSheaf fppfTopology (Scheme.Γ ⋙ CategoryTheory.forget CommRingCat) :=
    Presieve.isSheaf_iso _
      (Functor.isoWhiskerLeft Scheme.Γ (Functor.corepresentableByEquiv freeTest))
      (isSheaf_globalSections fppfTopology _)
  have hm : Presieve.ofArrows Y p ∈ fppfPrecoverage X := by
    apply (ofArrows_mem_precoverage_iff _).mpr
    exact ⟨hc, fun i => ⟨inferInstance, inferInstance⟩⟩
  exact (Presieve.isSheafFor_arrows_iff _ p).mp
    (hs.isSheafFor _ (Precoverage.generate_mem_toGrothendieck hm)) s h

/-- Equality of global functions can be tested on étale neighborhoods of all points. -/
theorem eq_of_etale_local {s t : Γ(X, ⊤)}
    (h : ∀ x : X, ∃ (Y : Scheme.{u}) (p : Y ⟶ X),
      Etale p ∧ x ∈ Set.range p ∧ p.appTop s = p.appTop t) : s = t := by
  choose Y p hp hx he using h
  have hg := glue p hp (fun x => ⟨x, hx x⟩) (fun x => (p x).appTop s) (by
    intro i j Z a b e
    simp only [← ConcreteCategory.comp_apply, ← Hom.comp_appTop, e])
  exact hg.unique (fun _ => rfl) (fun i => (he i).symm)

/-- Specify a regular function by a relation to test maps. It is enough that admissible
values exist étale locally and are unique and stable under change of test. -/
theorem exists_etale_function (P : ∀ {Y : Scheme.{u}}, (Y ⟶ X) → Γ(Y, ⊤) → Prop)
    (cov : ∀ x : X, ∃ (Y : Scheme.{u}) (p : Y ⟶ X), Etale p ∧ x ∈ Set.range p ∧ ∃ s, P p s)
    (res : ∀ {Y Z : Scheme.{u}} {p : Y ⟶ X} {s}, P p s → ∀ a : Z ⟶ Y,
      P (a ≫ p) (a.appTop s))
    (uniq : ∀ {Y : Scheme.{u}} {p : Y ⟶ X} {s t}, P p s → P p t → s = t) :
    ∃ f : Γ(X, ⊤), ∀ {Y : Scheme.{u}} (p : Y ⟶ X) (s), P p s → p.appTop f = s := by
  choose W q hq hx h using cov
  choose t ht using h
  obtain ⟨f, hf, _⟩ := glue q hq (fun x => ⟨x, hx x⟩) t (by
    intro i j Z a b e
    exact uniq (res (ht i) a) (e.symm ▸ res (ht j) b))
  refine ⟨f, fun {Y} p s hs => eq_of_etale_local fun y => ?_⟩
  obtain ⟨w, hw⟩ := hx (p y)
  obtain ⟨z, hz, _⟩ := Pullback.exists_preimage_pullback y w hw.symm
  let a := pullback.fst p (q (p y))
  let b := pullback.snd p (q (p y))
  have e : a ≫ p = b ≫ q (p y) := pullback.condition
  refine ⟨_, a, inferInstance, ⟨z, hz⟩, ?_⟩
  rw [← ConcreteCategory.comp_apply, ← Hom.comp_appTop, e, Hom.comp_appTop,
    ConcreteCategory.comp_apply, hf]
  exact uniq (res (ht _) b) (e ▸ res hs a)

variable {U : X.Opens} {Y Z : Scheme.{u}}

/-- Test a regular function on an open set against a map whose image it contains. -/
abbrev Hom.evalOn (p : Y ⟶ X) (U : X.Opens) (h : ⊤ ≤ p ⁻¹ᵁ U) :=
  (p.appLE U ⊤ h).hom

/-- Evaluation of a function from an open commutes with further pullback on the test,
by `Hom.appLE_comp_appLE` at the top opens. -/
private theorem Hom.evalOn_comp (p : Y ⟶ X) (a : Z ⟶ Y) (h : ⊤ ≤ p ⁻¹ᵁ U) (s : Γ(X, U)) :
    a.appTop (p.evalOn U h s) = (a ≫ p).evalOn U (by
      intro z _
      exact h (show a z ∈ (⊤ : Y.Opens) from trivial)) s := by
  have ea : a.appTop = a.appLE ⊤ ⊤ (by simp) := by
    change a.appTop = a.appTop ≫ Z.presheaf.map (𝟙 _)
    rw [Z.presheaf.map_id, Category.comp_id]
  rw [ea]
  change a.appLE ⊤ ⊤ _ (p.appLE U ⊤ h s) = _
  rw [← ConcreteCategory.comp_apply, Hom.appLE_comp_appLE]

/-- Restricting a function to a smaller open containing the test image leaves evaluation
unchanged by `Hom.map_appLE`. -/
theorem Hom.evalOn_res (p : Y ⟶ X) {V : X.Opens} (h : ⊤ ≤ p ⁻¹ᵁ V) (e : V ≤ U)
    (s : Γ(X, U)) : p.evalOn V h (X.presheaf.map (homOfLE e).op s) =
      p.evalOn U (fun _ hx => e (h hx)) s := by
  unfold Hom.evalOn
  rw [← CommRingCat.comp_apply, Hom.map_appLE]

/-- For a map `p` to the open subscheme `U`, evaluating a function on `U` along `p ≫ U.ι`
amounts to pulling back the corresponding global function along `p`. -/
theorem Opens.evalOn_ι (p : Y ⟶ U.toScheme) (s : Γ(X, U)) :
    (p ≫ U.ι).evalOn U (fun y _ => (p y).2) s = p.appTop (U.topIso.inv s) := by
  rw [← Hom.evalOn_comp U.ι p (fun y _ => y.2)]
  unfold Hom.evalOn
  rw [Opens.ι_appLE, Opens.topIso_inv]
  rfl

/-- Equality on an open can be tested on étale neighborhoods inside that open. -/
theorem eq_of_evalOn {s t : Γ(X, U)}
    (h : ∀ x : U, ∃ (Y : Scheme.{u}) (p : Y ⟶ U.toScheme), Etale p ∧ x ∈ Set.range p ∧
      (p ≫ U.ι).evalOn U (fun y _ => (p y).2) s =
      (p ≫ U.ι).evalOn U (fun y _ => (p y).2) t) : s = t := by
  apply (ConcreteCategory.bijective_of_isIso U.topIso.inv).1
  apply eq_of_etale_local
  intro x
  obtain ⟨Y, p, hp, hx, e⟩ := h x
  rw [Opens.evalOn_ι, Opens.evalOn_ι] at e
  exact ⟨Y, p, hp, hx, e⟩

/-- A single-valued relation stable under pullback and solvable étale locally over an open
defines a section there, agreeing with each prescribed value on tests landing in the open. -/
theorem exists_etale_functionOn (U : X.Opens)
    (P : ∀ {Y : Scheme.{u}}, (Y ⟶ X) → Γ(Y, ⊤) → Prop)
    (cov : ∀ x : U, ∃ (Y : Scheme.{u}) (p : Y ⟶ U.toScheme),
      Etale p ∧ x ∈ Set.range p ∧ ∃ s, P (p ≫ U.ι) s)
    (res : ∀ {Y Z : Scheme.{u}} {p : Y ⟶ X} {s}, P p s → ∀ a : Z ⟶ Y,
      P (a ≫ p) (a.appTop s))
    (uniq : ∀ {Y : Scheme.{u}} {p : Y ⟶ X} {s t}, P p s → P p t → s = t) :
    ∃ f : Γ(X, U), ∀ {Y : Scheme.{u}} (p : Y ⟶ X) (h : ⊤ ≤ p ⁻¹ᵁ U) (s),
      P p s → p.evalOn U h f = s := by
  obtain ⟨f, hf⟩ := exists_etale_function (fun p s => P (p ≫ U.ι) s) cov
    (fun hs a => by rw [Category.assoc]; exact res hs a) (fun hs ht => uniq hs ht)
  refine ⟨U.topIso.hom f, fun {Y} p h s hs => ?_⟩
  have hr : Set.range p ⊆ Set.range U.ι := by
    rw [U.range_ι]
    rintro _ ⟨y, rfl⟩
    exact h (show y ∈ (⊤ : Y.Opens) from trivial)
  let a := IsOpenImmersion.lift U.ι p hr
  have ha : a ≫ U.ι = p := IsOpenImmersion.lift_fac _ _ _
  have e := hf a s (by rw [ha]; exact hs)
  have eq := Opens.evalOn_ι a (U.topIso.hom f)
  have ee : U.topIso.inv (U.topIso.hom f) = f := by
    rw [← ConcreteCategory.comp_apply, Iso.hom_inv_id, ConcreteCategory.id_apply]
  rw [ee, e] at eq
  revert h
  rw [← ha]
  exact fun _ => eq

end AlgebraicGeometry.Scheme
