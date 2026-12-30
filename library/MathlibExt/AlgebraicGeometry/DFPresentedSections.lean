/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DFPresentedLines

/-!
# The distinguished section on an inverse-image line

The coordinate of the original section in a frame changes inversely to the frame.
Their product is therefore a well-defined section after descent.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open MathlibExt.AlgebraicGeometry.ModuleTensorPullbackSections

namespace MathlibExt.AlgebraicGeometry.DeligneFaltingsSheaves.Structure

open EtaleMonoidInverseImage

universe u

open LineBundleTaskContracts LineSectionScalars

variable {X T Y Z R : Scheme.{u}} {A : MonoidSheaf X} {D : Structure A}
  {f : T ⟶ X} [HasInverseImage f] {V : T.Etale}
  {b : Label ((monoidPullback f).obj A) V} {p : Y ⟶ V.left} {q : Z ⟶ V.left}

namespace Framed

variable {r : Y ⟶ X} {s t : D.Framed r}

/-- Coordinate of the distinguished section on the source chart. -/
def coord (s : D.Framed r) : Γ(s.chart.1.left, ⊤) :=
  (s.frame.bijective_self.2 (value ((D.chart s.chart.1).sectionMap s.label))).choose

/-- Multiplying the frame on the source chart by the coordinate of its distinguished section
recovers the global value of that section. -/
theorem coord_spec (s : D.Framed r) :
    s.coord • s.vec = value ((D.chart s.chart.1).sectionMap s.label) :=
  (s.frame.bijective_self.2 _).choose_spec

/-- Coordinate evaluated on the test. -/
def weight (s : D.Framed r) : Γ(Y, ⊤) := s.chart.base.appTop s.coord

/-- The weight of a framed representative pulled back along a map of tests is the pullback of
its weight. -/
theorem weight_pull (s : D.Framed r) (a : Z ⟶ Y) {q : Z ⟶ X} (e : a ≫ r = q) :
    (s.pull a e).weight = a.appTop s.weight :=
  ConcreteCategory.congr_hom (Scheme.Hom.comp_appTop a s.chart.base) _

private theorem weight_ratio {x : Γ(Y, ⊤)} (e : s.Ratio t x) : s.weight = t.weight * x := by
  obtain ⟨P, i, j, b, hi, hj, z, hz, rfl⟩ := e
  have h : i.1.left.appTop s.coord = j.1.left.appTop t.coord * z := by
    apply (D.move_frame i.1 hi s.frame).bijective_self.1
    change _ • D.move i.1 hi s.vec = _ • D.move i.1 hi s.vec
    rw [mul_smul, ← hz, ← move_smul, ← move_smul, coord_spec, coord_spec,
      move_section, move_section]
  have k := congrArg P.base.appTop h
  rw [map_mul, ← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop, Neighborhood.fac,
    ← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop, Neighborhood.fac] at k
  exact k

private theorem weight_scalar (h : s.Comparable t) :
    s.weight = t.weight * s.scalar t h := by
  apply Scheme.eq_of_etale_local
  intro y
  obtain ⟨Z, a, ha, hy, x, hx⟩ := h y
  refine ⟨Z, a, ha, hy, ?_⟩
  rw [map_mul, Framed.scalar_spec h a rfl hx, ← s.weight_pull a rfl, ← t.weight_pull a rfl]
  exact weight_ratio hx

end Framed

private theorem Basis.section_eq (s t : D.Basis f b p) :
    s.src.weight • s.vec = t.src.weight • t.vec := by
  rw [s.vec_change t, ← mul_smul, Framed.weight_scalar (s.valid.comparable t.valid)]
  rfl

open TestSection

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. For each inverse-image label there is a global
section of its line whose evaluation at every test with a basis is the basis vector multiplied
by the weight of its source frame. -/
theorem exists_inverse_section (D : Structure A) (f : T ⟶ X) [HasInverseImage f]
    (b : Label ((monoidPullback f).obj A) V) :
    ∃ x : Γ(D.inverseLine f b, ⊤), ∀ {Y : Scheme.{u}} {p : Y ⟶ V.left}
      (s : D.Basis f b p), eval p le_rfl x = s.src.weight • s.vec := by
  let P {Y : Scheme.{u}} (p : Y ⟶ V.left) (x : TestSection (D.inverseLine f b) p) :=
    ∃ s : D.Basis f b p, x = s.src.weight • s.vec
  suffices ∃ x : Γ(D.inverseLine f b, ⊤), ∀ {Y : Scheme.{u}} (p : Y ⟶ V.left)
      (_ : ⊤ ≤ p ⁻¹ᵁ ⊤) (t : TestSection (D.inverseLine f b) p), P p t → eval p le_rfl x = t by
    obtain ⟨x, hx⟩ := this
    exact ⟨x, fun s => hx _ le_rfl _ ⟨s, rfl⟩⟩
  refine TestSection.glue (V := ⊤) P ?_ ?_ ?_ (D.isLine_inverseLine f b)
  · intro Y p _ y
    obtain ⟨Z, a, ha, hy, s, h⟩ := D.local_presentation f b p y
    exact ⟨Z, a, ha, hy, _, ⟨s, h⟩, rfl⟩
  · rintro Y Z p _ ⟨s, rfl⟩ a
    refine ⟨s.pull a rfl, ?_⟩
    rw [res_smul, Basis.vec_pull]
    exact congrArg (· • (s.pull a rfl).vec) (s.src.weight_pull a _).symm
  · rintro Y p _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
    exact s.section_eq t

/-- For `f : T ⟶ X` with `[HasInverseImage f]`, the section morphism of the inverse-image line
obtained by descending the basis vectors multiplied by their source weights. -/
def inverseSection (D : Structure A) (f : T ⟶ X) [HasInverseImage f]
    (b : Label ((monoidPullback f).obj A) V) : Section (D.inverseLine f b) :=
  fromTop _ (D.exists_inverse_section f b).choose

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. On any test with a basis for `b`, the
distinguished section of the inverse-image line at `b` evaluates to the vector of that basis
scaled by its source weight. -/
theorem Basis.eval_section (s : D.Basis f b p) :
    eval p le_rfl (value (D.inverseSection f b)) = s.src.weight • s.vec := by
  rw [inverseSection, value_fromTop]
  exact (D.exists_inverse_section f b).choose_spec s

/-- Assume `[HasInverseImage f]` for `f : T ⟶ X`. If the distinguished section morphism of the
inverse-image line at `b` is an isomorphism, the source weight of every basis for `b` is a unit
on its test scheme. -/
theorem Basis.isUnit_weight (s : D.Basis f b p) [IsIso (D.inverseSection f b)] :
    IsUnit s.src.weight := by
  let φ := pullbackSection p (D.inverseSection f b)
  have : IsIso φ := by unfold φ pullbackSection; infer_instance
  have e : value φ = s.src.weight • s.vec :=
    (value_pullbackSection p (D.inverseSection f b)).trans s.eval_section
  obtain ⟨r, hr⟩ := (ConcreteCategory.bijective_of_isIso (φ.app ⊤)).2 s.vec
  change Γ(Y, ⊤) at r
  have he : r * s.src.weight = 1 := by
    apply s.frame.bijective_self.1
    change (r * s.src.weight) • s.vec = (1 : Γ(Y, ⊤)) • s.vec
    rw [mul_smul, ← e, value, ← Hom.app_smul, one_smul]
    exact (congrArg (φ.app ⊤) (mul_one r)).trans hr
  exact ⟨⟨_, r, (mul_comm _ _).trans he, he⟩, rfl⟩

end MathlibExt.AlgebraicGeometry.DeligneFaltingsSheaves.Structure
