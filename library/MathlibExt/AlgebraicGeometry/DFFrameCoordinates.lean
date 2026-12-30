/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DFEtaleFunctions
import MathlibExt.AlgebraicGeometry.DFAffineFrame
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-!
# Local coordinates for an étale frame cocycle

Shrink one chart around a point until its self-overlap has a compatible unit. On the
open image of the shrunken chart, transport this unit to every other chart. Independence
of the lift to the shrunken chart is precisely the self-overlap equation.
-/

set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry.Scheme

universe u v

variable {X Z W : Scheme.{u}}

/-- Apply `Pullback.exists_preimage_pullback` to lift a point in the image of an étale
map after étale base change. -/
theorem Hom.etale_lift (q : W ⟶ X) [Etale q] (p : Z ⟶ X) (z : Z)
    (h : p z ∈ Set.range q) :
    ∃ (T : Scheme.{u}) (a : T ⟶ Z), Etale a ∧ z ∈ Set.range a ∧
      ∃ b : T ⟶ W, a ≫ p = b ≫ q := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨t, ht, _⟩ := Pullback.exists_preimage_pullback z w hw.symm
  exact ⟨_, pullback.fst p q, inferInstance, ⟨t, ht⟩, pullback.snd p q, pullback.condition⟩

/-- A global function is a unit if its pullback along some map through each point is a unit. -/
private theorem isUnit_of_local_maps {s : Γ(X, ⊤)}
    (h : ∀ x : X, ∃ (Y : Scheme.{u}) (p : Y ⟶ X), x ∈ Set.range p ∧ IsUnit (p.appTop s)) :
    IsUnit s := by
  have htop : ⊤ ≤ X.basicOpen s := by
    intro x _
    obtain ⟨Y, p, ⟨y, rfl⟩, hu⟩ := h x
    change y ∈ p ⁻¹ᵁ X.basicOpen s
    rw [preimage_basicOpen_top, Y.basicOpen_of_isUnit hu]
    trivial
  let m := X.presheaf.map (homOfLE htop).op
  have hu := (X.toRingedSpace.isUnit_res_basicOpen s).map m.hom
  change IsUnit (m (X.presheaf.map (homOfLE (X.basicOpen_le s)).op s)) at hu
  rw [← ConcreteCategory.comp_apply, ← X.presheaf.map_comp] at hu
  change IsUnit (X.presheaf.map (𝟙 _) s) at hu
  rwa [X.presheaf.map_id, ConcreteCategory.id_apply] at hu

variable {I : Type v} {Y : I → Scheme.{u}} {p : ∀ i, Y i ⟶ X}

/-- Changes of frame on a family of maps whose étale members cover the base,
evaluated on arbitrary pairs of lifts. -/
structure FrameCocycle (p : ∀ i, Y i ⟶ X) where
  cover : ∀ x : X, ∃ i, Etale (p i) ∧ x ∈ Set.range (p i)
  coeff : ∀ {Z : Scheme.{u}} {i j} (a : Z ⟶ Y i) (b : Z ⟶ Y j), a ≫ p i = b ≫ p j → Γ(Z, ⊤)
  naturality : ∀ {Z W : Scheme.{u}} {i j} (a : Z ⟶ Y i) (b : Z ⟶ Y j)
    (h : a ≫ p i = b ≫ p j) (l : W ⟶ Z),
    l.appTop (coeff a b h) = coeff (l ≫ a) (l ≫ b) (by simp [h])
  diagonal : ∀ {Z : Scheme.{u}} {i} (a : Z ⟶ Y i), coeff a a rfl = 1
  trans : ∀ {Z : Scheme.{u}} {i j k} (a : Z ⟶ Y i) (b : Z ⟶ Y j) (c : Z ⟶ Y k)
    (h : a ≫ p i = b ≫ p j) (e : b ≫ p j = c ≫ p k),
    coeff a b h * coeff b c e = coeff a c (h.trans e)

namespace FrameCocycle

variable (g : FrameCocycle p) {i j : I}

private theorem isUnit_coeff (a : Z ⟶ Y i) (b : Z ⟶ Y j) (h : a ≫ p i = b ≫ p j) :
    IsUnit (g.coeff a b h) :=
  ⟨⟨_, g.coeff b a h.symm, (g.trans a b a h h.symm).trans (g.diagonal a),
    (g.trans b a b h.symm h).trans (g.diagonal b)⟩, rfl⟩

/-- A common frame on a base open, expressed in each chart on each test over that open. -/
structure Coordinates (U : X.Opens) where
  val : ∀ {Z : Scheme.{u}} {i} (a : Z ⟶ Y i), (∀ z : Z, (a ≫ p i) z ∈ U) → Γ(Z, ⊤)
  unit : ∀ {Z : Scheme.{u}} {i} (a : Z ⟶ Y i) (h), IsUnit (val a h)
  res : ∀ {Z W : Scheme.{u}} {i} (a : Z ⟶ Y i) (h) (l : W ⟶ Z),
    l.appTop (val a h) = val (l ≫ a) (fun z => h (l z))
  compat : ∀ {Z : Scheme.{u}} {i j} (a : Z ⟶ Y i) (b : Z ⟶ Y j)
    (e : a ≫ p i = b ≫ p j) (ha hb), val a ha = g.coeff a b e * val b hb

private def selfCocycle (i : I) : ScalarCocycle (p i) where
  coeff := g.coeff
  naturality := g.naturality
  diagonal := g.diagonal
  trans := g.trans

section Transport

variable (k : W ⟶ Y i) (r : Γ(W, ⊤))
  (hr : ∀ {T : Scheme.{u}} (b c : T ⟶ W) (e : (b ≫ k) ≫ p i = (c ≫ k) ≫ p i),
    b.appTop r = g.coeff (b ≫ k) (c ≫ k) e * c.appTop r)
  [Etale (k ≫ p i)]

include hr in
private lemma transport (a : Z ⟶ Y j) (ha : ∀ z : Z, (a ≫ p j) z ∈ Set.range (k ≫ p i)) :
    ∃ s : Γ(Z, ⊤), ∀ {T : Scheme.{u}} (l : T ⟶ Z) (b : T ⟶ W)
      (e : (l ≫ a) ≫ p j = (b ≫ k) ≫ p i),
      l.appTop s = g.coeff (l ≫ a) (b ≫ k) e * b.appTop r := by
  let P {T : Scheme.{u}} (l : T ⟶ Z) (s : Γ(T, ⊤)) :=
    ∃ (b : T ⟶ W) (e : (l ≫ a) ≫ p j = (b ≫ k) ≫ p i),
      s = g.coeff (l ≫ a) (b ≫ k) e * b.appTop r
  suffices ∃ f : Γ(Z, ⊤), ∀ {T : Scheme.{u}} (l : T ⟶ Z) (s), P l s → l.appTop f = s by
    obtain ⟨f, hf⟩ := this
    exact ⟨f, fun l b e => hf l _ ⟨b, e, rfl⟩⟩
  apply exists_etale_function P
  · intro z
    obtain ⟨T, l, hl, hz, b, hb⟩ := (k ≫ p i).etale_lift _ _ (ha z)
    exact ⟨T, l, hl, hz, _, b, by simpa only [Category.assoc] using hb, rfl⟩
  · rintro T S l _ ⟨b, e, rfl⟩ d
    refine ⟨d ≫ b, by simp only [Category.assoc] at e ⊢; rw [e], ?_⟩
    rw [map_mul, g.naturality, Hom.comp_appTop, ConcreteCategory.comp_apply]
    simp only [Category.assoc]
  · rintro T l _ _ ⟨b, e, rfl⟩ ⟨c, e', rfl⟩
    rw [hr b c (e.symm.trans e'), ← mul_assoc, g.trans]

include hr in
private theorem coordinates (hu : IsUnit r) :
    Nonempty (g.Coordinates ⟨Set.range (k ≫ p i), (k ≫ p i).isOpenMap.isOpen_range⟩) := by
  choose s hs using fun {Z : Scheme.{u}} {j} (a : Z ⟶ Y j) ha => g.transport k r hr a ha
  refine ⟨⟨fun a ha => s a ha, ?_, ?_, ?_⟩⟩
  · intro Z j a ha
    apply isUnit_of_local_maps
    intro z
    obtain ⟨T, l, _, hz, b, hb⟩ := (k ≫ p i).etale_lift (a ≫ p j) z (ha z)
    refine ⟨T, l, hz, ?_⟩
    rw [hs a ha l b (by simpa only [Category.assoc] using hb)]
    exact (g.isUnit_coeff _ _ _).mul (hu.map b.appTop.hom)
  · intro Z S j a ha d
    apply eq_of_etale_local
    intro z
    obtain ⟨T, l, hl, hz, b, hb⟩ := (k ≫ p i).etale_lift (d ≫ a ≫ p j) z (ha (d z))
    refine ⟨T, l, hl, hz, ?_⟩
    rw [← ConcreteCategory.comp_apply, ← Hom.comp_appTop,
      hs a ha (l ≫ d) b (by simpa only [Category.assoc] using hb),
      hs (d ≫ a) _ l b (by simpa only [Category.assoc] using hb)]
    simp only [Category.assoc]
  · intro Z j m a c e ha hc
    apply eq_of_etale_local
    intro z
    obtain ⟨T, l, hl, hz, b, hb⟩ := (k ≫ p i).etale_lift (a ≫ p j) z (ha z)
    refine ⟨T, l, hl, hz, ?_⟩
    rw [map_mul, g.naturality, hs a ha l b (by simpa only [Category.assoc] using hb),
      hs c hc l b (by simpa only [Category.assoc, e] using hb), ← mul_assoc, g.trans]

end Transport

/-- Every base point has an open neighborhood with a single frame compatible with all
the original charts. The construction starts with one étale chart through that point. -/
theorem exists_coordinates (x : X) :
    ∃ U : X.Opens, x ∈ U ∧ Nonempty (g.Coordinates U) := by
  obtain ⟨i, hi, y, hy⟩ := g.cover x
  obtain ⟨W, k, hk, ⟨w, hw⟩, r, hu, hr⟩ := (g.selfCocycle i).exists_compatible_unit y
  refine ⟨_, ?_, g.coordinates k r hr hu⟩
  exact ⟨w, by rw [Hom.comp_apply, hw, hy]⟩

end FrameCocycle
end AlgebraicGeometry.Scheme
