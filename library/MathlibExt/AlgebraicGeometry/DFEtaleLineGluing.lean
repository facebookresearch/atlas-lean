/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DFFrameCoordinates
public import MathlibExt.AlgebraicGeometry.DFZariskiFrames

/-!
# The line bundle of an étale frame cocycle

Ratios of two compatible coordinates are independent of the chart. Descend these ratios to
regular functions on the base and glue a Zariski line bundle using the descended ratios.
-/

set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

open CategoryTheory Opposite
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries

namespace AlgebraicGeometry.Scheme.FrameCocycle

universe u v

variable {X : Scheme.{u}} {I : Type v} {Y : I → Scheme.{u}} {p : ∀ i, Y i ⟶ X}
  (g : FrameCocycle p) {V : X.Opens}

include g in
private lemma lift_point (x : V) :
    ∃ (Z : Scheme.{u}) (l : Z ⟶ V.toScheme), Etale l ∧ x ∈ Set.range l ∧
      ∃ (i : I) (a : Z ⟶ Y i), a ≫ p i = l ≫ V.ι := by
  obtain ⟨i, hi, e⟩ := g.cover (V.ι x)
  obtain ⟨Z, l, hl, hx, a, ha⟩ := (p i).etale_lift V.ι x e
  exact ⟨Z, l, hl, hx, i, a, ha.symm⟩

include g in
private theorem ext {s t : Γ(X, V)}
    (h : ∀ {Z : Scheme.{u}} {i} (a : Z ⟶ Y i) (ha : ⊤ ≤ (a ≫ p i) ⁻¹ᵁ V),
      (a ≫ p i).evalOn V ha s = (a ≫ p i).evalOn V ha t) : s = t := by
  apply eq_of_evalOn
  intro x
  obtain ⟨Z, l, hl, hx, i, a, e⟩ := g.lift_point x
  refine ⟨Z, l, hl, hx, ?_⟩
  have ha := h a
  rw [e] at ha
  exact ha _

variable {g} {U W : X.Opens} (c : g.Coordinates U) (d : g.Coordinates W)

private theorem ratio (hc : V ≤ U) (hd : V ≤ W) :
    ∃ s : Γ(X, V), ∀ {Z : Scheme.{u}} {i} (a : Z ⟶ Y i) (h : ⊤ ≤ (a ≫ p i) ⁻¹ᵁ V),
      c.val a (fun _ => hc (h trivial)) * (a ≫ p i).evalOn V h s =
        d.val a (fun _ => hd (h trivial)) := by
  let P {Z : Scheme.{u}} (l : Z ⟶ X) (s : Γ(Z, ⊤)) :=
    ∃ (i : I) (a : Z ⟶ Y i) (_ : a ≫ p i = l), ∃ ha hb, c.val a ha * s = d.val a hb
  suffices ∃ s : Γ(X, V), ∀ {Z : Scheme.{u}} (l : Z ⟶ X) (h : ⊤ ≤ l ⁻¹ᵁ V) (t),
      P l t → l.evalOn V h s = t by
    obtain ⟨s, hs⟩ := this
    refine ⟨s, fun {Z} {i} a h => ?_⟩
    have e := c.unit a (fun _ => hc (h trivial))
    let v := d.val a (fun _ => hd (h trivial))
    obtain ⟨t, ht⟩ := e.dvd (a := v)
    rw [hs _ h t ⟨i, a, rfl, _, _, ht.symm⟩]
    exact ht.symm
  apply exists_etale_functionOn V P
  · intro x
    obtain ⟨Z, l, hl, hx, i, a, e⟩ := g.lift_point x
    have h : ∀ z : Z, (a ≫ p i) z ∈ V := by rw [e]; exact fun z => (l z).2
    have hu := c.unit a (fun z => hc (h z))
    let v := d.val a (fun z => hd (h z))
    obtain ⟨t, ht⟩ := hu.dvd (a := v)
    exact ⟨Z, l, hl, hx, t, i, a, e, fun z => hc (h z), fun z => hd (h z), ht.symm⟩
  · rintro Z T _ s ⟨i, a, rfl, ha, hb, e⟩ l
    refine ⟨i, l ≫ a, Category.assoc _ _ _, fun z => ha (l z), fun z => hb (l z), ?_⟩
    rw [← c.res a ha l, ← d.res a hb l, ← map_mul, e]
  · rintro Z _ s t ⟨i, a, rfl, ha, hb, es⟩ ⟨j, b, e, hc', hd', et⟩
    apply (c.unit a ha).mul_right_inj.mp
    rw [es, c.compat a b e.symm ha hc', d.compat a b e.symm hb hd', mul_assoc, et]

variable (g)

/-- A native line with local frames. The coordinates identify its frame changes with
the original cocycle, after evaluation on any test mapping to a chart. -/
structure LineModel where
  openSet : X → X.Opens
  coord : ∀ x, g.Coordinates (openSet x)
  atlas : FrameTransitions openSet
  eval : ∀ x y {V : X.Opens} (hx : V ≤ openSet x) (hy : V ≤ openSet y)
    {Z : Scheme.{u}} {i} (a : Z ⟶ Y i) (h : ⊤ ≤ (a ≫ p i) ⁻¹ᵁ V),
    (coord x).val a (fun _ => hx (h trivial)) *
      (a ≫ p i).evalOn V h (atlas.change x y hx hy) = (coord y).val a (fun _ => hy (h trivial))
  line : X.Modules
  isLine : IsLineBundle line
  basis : ∀ x, Γ(line, openSet x)
  frame : ∀ x, Modules.IsFrameOn (basis x) (openSet x)
  transition : ∀ x y (V : X.Opens) (hx : V ≤ openSet x) (hy : V ≤ openSet y),
    line.presheaf.map (homOfLE hy).op (basis y) =
      atlas.change x y hx hy • line.presheaf.map (homOfLE hx).op (basis x)

/-- An étale frame cocycle has a Zariski realization, with the original transition
functions recovered in compatible coordinates. -/
theorem nonempty_lineModel : Nonempty g.LineModel := by
  choose U hx hc using g.exists_coordinates
  let c := fun x => (hc x).some
  choose t ht using fun (x y : X) {V : X.Opens} (h : V ≤ U x) (k : V ≤ U y) =>
    ratio (c x) (c y) h k
  let atlas : FrameTransitions U :=
    { cover := fun x => ⟨x, hx x⟩
      change := t
      res := by
        intro x y V W hv hw h
        apply g.ext
        intro Z i a ha
        rw [Hom.evalOn_res]
        apply ((c x).unit a (fun _ => hv (h (ha trivial)))).mul_right_inj.mp
        exact (ht x y hv hw a (fun _ e => h (ha e))).trans
          (ht x y (h.trans hv) (h.trans hw) a ha).symm
      diag := by
        intro x V hv
        apply g.ext
        intro Z i a ha
        apply ((c x).unit a (fun _ => hv (ha trivial))).mul_right_inj.mp
        rw [ht, map_one, mul_one]
      trans := by
        intro x y z V h k l
        apply g.ext
        intro Z i a ha
        apply ((c x).unit a (fun _ => h (ha trivial))).mul_right_inj.mp
        rw [map_mul, ← mul_assoc, ht, ht, ht] }
  obtain ⟨L, hL, s, hs, he⟩ := atlas.exists_line
  exact ⟨⟨U, c, atlas, ht, L, hL, s, hs, he⟩⟩

end AlgebraicGeometry.Scheme.FrameCocycle
