/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.Chart
public import Mathlib.Data.Finset.Sort

/-!
# Changing the coordinate scale

Strict monotonicity on just the coordinates appearing at edge endpoints
suffices to transport a chart. The corners used in the intersection
test are formed by minima and maxima of those coordinates.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

variable {A X Y : Type*} [LinearOrder X] [LinearOrder Y] {E : A → A → Prop}
  {p : A → X × X} {S : Set X} {f : X → Y}

private def Within (S : Set X) (x : X × X) := x.1 ∈ S ∧ x.2 ∈ S

private theorem lower (hf : MonotoneOn f S) {x y : X × X}
    (hx : Within S x) (hy : Within S y) :
    Within S (x ⊓ y) ∧ Prod.map f f (x ⊓ y) = Prod.map f f x ⊓ Prod.map f f y := by
  refine ⟨⟨?_, ?_⟩, Prod.ext (hf.map_min hx.1 hy.1) (hf.map_min hx.2 hy.2)⟩
  · change min x.1 y.1 ∈ S
    exact (min_choice x.1 y.1).elim (fun h => h.symm ▸ hx.1) (fun h => h.symm ▸ hy.1)
  · change min x.2 y.2 ∈ S
    exact (min_choice x.2 y.2).elim (fun h => h.symm ▸ hx.2) (fun h => h.symm ▸ hy.2)

private theorem upper (hf : MonotoneOn f S) {x y : X × X}
    (hx : Within S x) (hy : Within S y) :
    Within S (x ⊔ y) ∧ Prod.map f f (x ⊔ y) = Prod.map f f x ⊔ Prod.map f f y := by
  refine ⟨⟨?_, ?_⟩, Prod.ext (hf.map_max hx.1 hy.1) (hf.map_max hx.2 hy.2)⟩
  · change max x.1 y.1 ∈ S
    exact (max_choice x.1 y.1).elim (fun h => h.symm ▸ hx.1) (fun h => h.symm ▸ hy.1)
  · change max x.2 y.2 ∈ S
    exact (max_choice x.2 y.2).elim (fun h => h.symm ▸ hx.2) (fun h => h.symm ▸ hy.2)

/-- Apply one strictly increasing map to both coordinates of a chart.
Strict increase is only required on a set containing both coordinates
of both endpoints of every edge. -/
theorem Chart.map (h : Chart E p) (hf : StrictMonoOn f S)
    (hs : ∀ ⦃a b⦄, E a b →
      ((p a).1 ∈ S ∧ (p a).2 ∈ S) ∧ ((p b).1 ∈ S ∧ (p b).2 ∈ S)) :
    Chart E (Prod.map f f ∘ p) := by
  have hh := hf.monotoneOn
  constructor
  · intro a b he
    obtain ⟨ha, hb⟩ := hs he
    refine ⟨fun hg => (h.axis he).1 ?_, (h.axis he).2.imp (congrArg f) (congrArg f)⟩
    exact Prod.ext (hf.injOn ha.1 hb.1 (congrArg Prod.fst hg))
      (hf.injOn ha.2 hb.2 (congrArg Prod.snd hg))
  · intro a b c d he hg
    obtain ⟨ha, hb⟩ := hs he
    obtain ⟨hc, hd⟩ := hs hg
    have ab := lower hh (x := p a) (y := p b) ha hb
    have cd := lower hh (x := p c) (y := p d) hc hd
    have ab' := upper hh (x := p a) (y := p b) ha hb
    have cd' := upper hh (x := p c) (y := p d) hc hd
    have hl := upper hh ab.1 cd.1
    have hu := lower hh ab'.1 cd'.1
    rw [compatible_iff]
    simp only [Function.comp_apply, ← ab.2, ← cd.2, ← ab'.2, ← cd'.2, ← hl.2, ← hu.2]
    intro hn hle
    obtain ⟨heq, hw⟩ := compatible_iff.mp (h.meet he hg) hn
      ⟨(hf.le_iff_le hl.1.1 hu.1.1).mp hle.1, (hf.le_iff_le hl.1.2 hu.1.2).mp hle.2⟩
    exact ⟨congrArg _ heq, hw⟩

/-- The position of a member of a finite ordered set in its increasing
enumeration by `Finset.orderIsoOfFin`, defaulting to zero off the set. -/
def position (s : Finset X) (x : X) : ℕ :=
  if h : x ∈ s then ((s.orderIsoOfFin rfl).symm ⟨x,h⟩).val else 0

/-- The position is strictly increasing on the finite set. -/
theorem position_strict (s : Finset X) : StrictMonoOn (position s) s := by
  intro a ha b hb hab
  change a ∈ s at ha
  change b ∈ s at hb
  rw [position, position, dite_eq_left ha, dite_eq_left hb]
  exact (s.orderIsoOfFin rfl).symm.strictMono (show (⟨a,ha⟩ : s) < ⟨b,hb⟩ from hab)

/-- A member's position is strictly less than the set cardinality. -/
theorem position_lt {s : Finset X} {x : X} (hx : x ∈ s) : position s x < s.card := by
  rw [position, dite_eq_left hx]
  exact Fin.isLt _

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
