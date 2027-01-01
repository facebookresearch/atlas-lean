/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DFChartFrames

/-!
# Effective descent of étale frame data

The frame on any test is characterized on the inverse images of the base opens. This
characterization determines how frames transform under pullback and recovers the given
cocycle on every pair of lifts.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
@[expose] public noncomputable section

open CategoryTheory Opposite
open MathlibExt.AlgebraicGeometry.ModuleTensorPullbackSections
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.LineSectionScalars

namespace AlgebraicGeometry.Scheme

universe u v

variable {X Z T : Scheme.{u}}

open Modules

/-- The morphism from the structure module defined by a global frame is an isomorphism. -/
theorem Modules.IsFrameOn.isIso_fromTop {L : X.Modules} {s : Γ(L, ⊤)} (hs : IsFrameOn s ⊤) :
    IsIso (fromTop L s) := by
  rw [Modules.Hom.isIso_iff_isIso_app]
  intro U
  rw [ConcreteCategory.isIso_iff_bijective]
  let φ := fromTop L s
  have eq : (fun a : Γ(X, U) => φ.app U a) = fun a : Γ(X, U) =>
      a • L.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op s := by
    funext a
    have e := res_value φ U
    rw [show value φ = s from value_fromTop s] at e
    rw [e, ← Modules.Hom.app_smul]
    exact congrArg (φ.app U) (mul_one a).symm
  change Function.Bijective (fun a : Γ(X, U) => φ.app U a)
  rw [eq]
  exact hs.bijective le_top le_top

namespace FrameCocycle

variable {I : Type v} {Y : I → Scheme.{u}} {p : ∀ i, Y i ⟶ X}
  {g : FrameCocycle p} {i j : I} {q : Z ⟶ X}

private theorem Coordinates.scalar_compat {U : X.Opens} (c : g.Coordinates U)
    (a : Z ⟶ Y i) (b : Z ⟶ Y j) (e : a ≫ p i = b ≫ p j) {V : Z.Opens}
    (h : V ≤ (a ≫ p i) ⁻¹ᵁ U) (k : V ≤ (b ≫ p j) ⁻¹ᵁ U) :
    c.scalar a V h =
      Z.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op (g.coeff a b e) * c.scalar b V k := by
  apply V.evalOn_injective
  rw [map_mul, c.eval_scalar, c.eval_scalar]
  have ht : V.ι.evalOn V (fun z _ => z.2)
      (Z.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op (g.coeff a b e)) =
        V.ι.appTop (g.coeff a b e) := by
    rw [Hom.evalOn_res, Hom.evalOn]
    exact ConcreteCategory.congr_hom (V.ι.appLE_eq_app (U := ⊤)) _
  rw [ht, g.naturality]
  exact c.compat _ _ _ _ _

namespace LineModel

variable (m : g.LineModel)

/-- The frame associated with a lift to the chart indexed by `i`. -/
def chartFrame (a : Z ⟶ Y i) (e : a ≫ p i = q) : Γ((pullback q).obj m.line, ⊤) :=
  (m.exists_frame a e).choose

/-- A lift of a test map through a chart gives a frame over the entire test scheme for the
pulled-back line. -/
theorem isFrame_chartFrame (a : Z ⟶ Y i) (e : a ≫ p i = q) :
    IsFrameOn (m.chartFrame a e) ⊤ := (m.exists_frame a e).choose_spec.1

private theorem character (a : Z ⟶ Y i) (e : a ≫ p i = q)
    (x : X) (V : Z.Opens) (h : V ≤ q ⁻¹ᵁ m.openSet x) :
    (m.coord x).scalar a V (e.symm ▸ h) •
        ((pullback q).obj m.line).presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op
          (m.chartFrame a e) =
      localPullbackOn q m.line (m.openSet x) V h (m.basis x) :=
  (m.exists_frame a e).choose_spec.2 x V h

private theorem unique (a : Z ⟶ Y i) (e : a ≫ p i = q) {s : Γ((pullback q).obj m.line, ⊤)}
    (hs : ∀ x (V : Z.Opens) (h : V ≤ q ⁻¹ᵁ m.openSet x),
      (m.coord x).scalar a V (e.symm ▸ h) •
          ((pullback q).obj m.line).presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op s =
        localPullbackOn q m.line (m.openSet x) V h (m.basis x)) : s = m.chartFrame a e := by
  apply eq_of_cover (fun x => q ⁻¹ᵁ m.openSet x) (fun z => m.atlas.cover (q z))
  intro x V _ h
  exact MulAction.injective ((m.coord x).unit_scalar a (e.symm ▸ h)).unit
    ((hs x V h).trans (m.character a e x V h).symm)

/-- The prescribed cocycle is the change of frame on an arbitrary pair of lifts. -/
theorem chartFrame_change (a : Z ⟶ Y i) (b : Z ⟶ Y j) (ha : a ≫ p i = q) (hb : b ≫ p j = q) :
    m.chartFrame b hb = g.coeff a b (ha.trans hb.symm) • m.chartFrame a ha := by
  symm
  apply m.unique b hb
  intro x V h
  rw [Modules.map_smul, smul_comm, ← mul_smul,
    ← (m.coord x).scalar_compat a b (ha.trans hb.symm) (ha.symm ▸ h)]
  exact m.character a ha x V h

/-- Pulling back a chart frame along a further map of tests gives the frame of the
composite lift, through the native pullback composition isomorphism. -/
theorem chartFrame_comp (a : Z ⟶ Y i) (ha : a ≫ p i = q) (f : T ⟶ Z) :
    ((pullbackComp f q).hom.app m.line).app ⊤
      (localPullbackOn f _ ⊤ ⊤ le_rfl (m.chartFrame a ha)) =
        m.chartFrame (f ≫ a) (by rw [Category.assoc, ha] : (f ≫ a) ≫ p i = f ≫ q) := by
  apply m.unique
  intro x W h
  let V := q ⁻¹ᵁ m.openSet x
  have k : W ≤ f ⁻¹ᵁ V := h
  have H := m.character a ha x V le_rfl
  have E := congrArg (localPullbackOn f _ V W k) H
  rw [localPullbackOn_smul, Coordinates.pull_scalar, localPullbackOn_res] at E
  rw [← app_res, ← Modules.Hom.app_smul]
  erw [res_localPullbackOn f (V := ⊤) (U := ⊤) le_rfl (V' := W) le_top (m.chartFrame a ha)]
  rw [E]
  exact comp_hom_localPullbackOn q le_rfl f k (m.basis x)

/-- The frame is an actual trivialization on the test scheme. -/
def chartIso (a : Z ⟶ Y i) (ha : a ≫ p i = q) :
    structureModule Z ≅ (pullback q).obj m.line :=
  have := (m.isFrame_chartFrame a ha).isIso_fromTop
  asIso (fromTop _ (m.chartFrame a ha))

/-- The chart trivialization associated to a lift sends the global unit to the frame of that
lift. -/
theorem chartIso_value (a : Z ⟶ Y i) (ha : a ≫ p i = q) :
    value (m.chartIso a ha).hom = m.chartFrame a ha := value_fromTop _

end LineModel
end FrameCocycle
end AlgebraicGeometry.Scheme
