/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.WiegoldNormalRank.NeutralContraction

/-!
# Neutral turns through sewn colored pieces

A step of a piece perimeter first follows the polygon successor, then switches dart at a sewn
edge. That switch is around a *vertex* of the full ribbon map, not across the labelled edge.
An unsewn interior interface, on the other hand, is crossed using its identity label. These two
moves give paths in the very ribbon map used by the shortening theorem, for any number of steps.
-/

namespace MathlibExt.GroupTheory.WiegoldNormalRank.Ribbon

open Equiv Equiv.Perm

variable {D G : Type*} [DecidableEq D] [Group G]

private theorem pairing_agrees {es seams : List (Band D)} (hd : Separate es) (hs : Separate seams)
    (incl : seams ⊆ es) {d : D} {a : Band D} (ha : a ∈ seams) (hm : d ∈ ends a) :
    pairing seams d = pairing es d := by
  have x := pairing_pair hs ha
  have y := pairing_pair hd (incl ha)
  simp only [ends, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact x.1.trans y.1.symm
  · exact x.2.trans y.2.symm

private theorem cross_neutral (p : Perm D) (es : List (Band D)) (hd : Separate es) (lab : D → G)
    (hpair : ∀ e ∈ es, lab e.val.1 * lab e.val.2 = 1) (d : D) (h : lab d = 1) :
    NeutralPath p es lab (pairing es d) d := by
  by_cases paired : ∃ a ∈ es, d ∈ ends a
  · obtain ⟨a, ha, hm⟩ := paired
    have hv := pairing_pair hd ha
    simp only [ends, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · rw [hv.1]
      exact (NeutralPath.edge a ha h).symm
    · rw [hv.2]
      exact .edge _ ha (by simpa [h] using hpair a ha)
  · rw [pairing_outside es (fun a ha hm ↦ paired ⟨a, ha, hm⟩)]
    exact .vertex (SameCycle.refl _ _)

private theorem vertex_step (p : Perm D) (es : List (Band D)) (lab : D → G) (d : D) :
    NeutralPath p es lab d (pairing es (p d)) :=
  .vertex ((SameCycle.refl (pairing es * p) d).apply_right)

/-- A step of the piece boundary is neutral upstairs if it is a seam jump or it traverses a
neutral interface. A seam jump does not require that the seam syllable itself be the identity. -/
public theorem neutral_piece_step (p : Perm D) (es seams : List (Band D)) (hd : Separate es)
    (hs : Separate seams) (incl : seams ⊆ es) (lab : D → G)
    (hpair : ∀ e ∈ es, lab e.1.1 * lab e.1.2 = 1) (d : D)
    (h : (∃ a ∈ seams, p d ∈ ends a) ∨ lab (p d) = 1) :
    NeutralPath p es lab d ((pairing seams * p) d) := by
  by_cases here : ∃ a ∈ seams, p d ∈ ends a
  · obtain ⟨a, ha, hm⟩ := here
    rw [mul_apply, pairing_agrees hd hs incl ha hm]
    exact vertex_step p es lab d
  · rw [mul_apply, pairing_outside seams (fun a ha hm ↦ here ⟨a, ha, hm⟩)]
    exact (vertex_step p es lab d).trans (cross_neutral p es hd lab hpair _ (h.resolve_left here))

/-- Same-color edges with two interior sides are sewn; `none` indicates an exterior side. -/
@[expose] public def colorSeams (es : List (Band D)) (color : D → Option Bool) : List (Band D) :=
  es.filter (fun a ↦ (color a.val.1).isSome && decide (color a.val.1 = color a.val.2))

/-- Between two exterior segments, a run of interior steps on the colored piece gives an actual
identity-edge path in the full ribbon graph. The input about labels is local: on a two-colored
interior edge the first dart has label one. -/
public theorem neutral_color_turn (p : Perm D) (es : List (Band D)) (hd : Separate es)
    (color : D → Option Bool) (lab : D → G) (hpair : ∀ e ∈ es, lab e.val.1 * lab e.val.2 = 1)
    (hfree : ∀ d, (∀ e ∈ es, d ∉ ends e) → lab d = 1)
    (hinterface : ∀ e ∈ es, (color e.val.1).isSome → (color e.val.2).isSome →
      color e.val.1 ≠ color e.val.2 → lab e.val.1 = 1) (d : D) (n : ℕ)
    (hinside : ∀ i < n, ∀ e ∈ es, p (((pairing (colorSeams es color) * p) ^ i) d) ∈ ends e →
      (color e.val.1).isSome ∧ (color e.val.2).isSome) :
    NeutralPath p es lab d (((pairing (colorSeams es color) * p) ^ n) d) := by
  let seams := colorSeams es color
  let q := pairing seams * p
  have hs : Separate seams := List.Pairwise.filter _ hd
  have incl : seams ⊆ es := fun _ h ↦ (List.mem_filter.mp h).1
  change NeutralPath p es lab d ((q ^ n) d)
  induction n with
  | zero => exact .vertex (SameCycle.refl _ _)
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply]
    refine (ih (fun i hi ↦ hinside i (by omega))).trans
      (neutral_piece_step p es seams hd hs incl lab hpair _ ?_)
    let z := p ((q ^ n) d)
    by_cases h : ∃ e ∈ es, z ∈ ends e
    · obtain ⟨e, he, hz⟩ := h
      obtain ⟨h₁, h₂⟩ := hinside n (Nat.lt_succ_self _) e he hz
      by_cases eq : color e.val.1 = color e.val.2
      · exact Or.inl ⟨e, List.mem_filter.mpr ⟨he, by simp [eq, h₂]⟩, hz⟩
      · have hl := hinterface e he h₁ h₂ eq
        have hr : lab e.val.2 = 1 := by simpa only [hl, one_mul] using hpair e he
        have alt : z = e.val.1 ∨ z = e.val.2 := by simpa [ends] using hz
        exact Or.inr (show lab z = 1 from alt.elim (fun h ↦ h ▸ hl) (fun h ↦ h ▸ hr))
    · exact Or.inr (hfree z (fun e he hz ↦ h ⟨e, he, hz⟩))

end MathlibExt.GroupTheory.WiegoldNormalRank.Ribbon
