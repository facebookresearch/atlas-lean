/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Card
public import MathlibExt.Combinatorics.SimpleGraph.EvenHoleFree.Internal.Leaves

/-!
# Regions cut off by a vertex, an edge or a pyramid

A *region* cut off by a vertex or by an edge is a connected component of what is left of the graph
after deleting the closed neighbourhood of this vertex or edge (`IsCapped`).

A pyramid also cuts off regions, by the closed neighbourhoods of its apex and of a triangle vertex
(`IsPyramidRegion`). This file defines the inclusion-minimal regions (`IsInclMinRegion`) and shows
how the legs of a pyramid with apex in such a region leave it (`IsInclMinRegion.exists_escape`).
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/- `v` lies in the closed neighbourhood of `{a, b}`. -/
def NearPair (G : SimpleGraph V) (a b v : V) : Prop :=
  v = a ∨ v = b ∨ G.Adj a v ∨ G.Adj b v

/- `Z` is a connected component of the graph left after deleting the closed neighbourhood of
`{a, b}`. -/
structure IsCapped (G : SimpleGraph V) (a b : V) (Z : Set V) : Prop where
  nonempty : Z.Nonempty
  conn : ∀ x ∈ Z, ∀ y ∈ Z, G.ReachIn Z x y
  far : ∀ z ∈ Z, ¬ G.NearPair a b z
  boundary : ∀ z ∈ Z, ∀ v, G.Adj z v → v ∈ Z ∨ G.NearPair a b v

/- The component of a vertex outside the closed neighbourhood of `{a, b}` is a set as in
`IsCapped`. -/
theorem isCapped_component {a b u : V} (hu : ¬ G.NearPair a b u) :
    G.IsCapped a b {w | G.ReachIn {v | ¬ G.NearPair a b v} u w} where
  nonempty := ⟨u, .refl⟩
  conn x hx y hy := (ReachIn.symm (reachIn_component hx) (.refl : G.ReachIn _ u u)).trans
    (reachIn_component hy)
  far z hz := ReachIn.mem hz hu
  boundary z hz v hv := by
    by_cases h : G.NearPair a b v
    · exact .inr h
    · exact .inl (.tail hz ⟨hv, h⟩)

/- `Y` is a connected component of what is left of `G` after deleting the closed neighbourhoods of
the apex `p` of a pyramid and of the triangle vertex `q` of its first leg; it is next to the first
vertex of the second leg, and apart from the third leg and from the vertices of the first leg other
than its two ends. -/
def IsPyramidRegion (G : SimpleGraph V) (p q : V) (Y : Set V) : Prop :=
  G.IsCapped p q Y ∧ ∃ (x₁ x₂ x₃ t₂ t₃ : V) (E₁ E₂ E₃ : List V),
    G.IsPyramid p (x₁ :: E₁ ++ [q]) (x₂ :: E₂ ++ [t₂]) (x₃ :: E₃ ++ [t₃]) ∧ G.Attached Y x₂ ∧
      (∀ u ∈ Y, G.Apart [u] E₁) ∧ ∀ u ∈ Y, G.Apart [u] (x₃ :: E₃ ++ [t₃])

/- The regions used in the induction: those cut off by a vertex or an edge, and those cut off by
the apex and a triangle vertex of a pyramid. -/
def IsRegion (G : SimpleGraph V) (Y : Set V) : Prop :=
  ∃ p q, ((p = q ∨ G.Adj p q) ∧ G.IsCapped p q Y) ∨ G.IsPyramidRegion p q Y

/- A region with no smaller region inside it. -/
def IsInclMinRegion (G : SimpleGraph V) (Y : Set V) : Prop :=
  G.IsRegion Y ∧ ∀ Y', Y' ⊂ Y → ¬ G.IsRegion Y'

/- **Escape.** Let `Y` be an inclusion-minimal region and `z ∈ Y` the apex of a pyramid, where `W`
contains the vertices of `Y` outside the closed neighbourhood of `z`. If the first leg is clear, one
can leave `Y` from every neighbour `v` of the first vertex of the second leg, avoiding the closed
neighbourhoods of `z` and `t₁`, if `v` is outside them. -/
theorem IsInclMinRegion.exists_escape (hG : G.EvenHoleFree) {W Y : Set V} (hY : G.IsInclMinRegion Y)
    {z x₁ x₂ x₃ t₁ t₂ t₃ v : V} {E₁ E₂ E₃ : List V} (hz : z ∈ Y)
    (S : G.IsPyramidIn W z (x₁ :: E₁) t₁ (x₂ :: E₂) t₂ (x₃ :: E₃) t₃)
    (C : G.IsClearLeg W (x₁ :: E₁) t₁ (x₂ :: E₂) t₂ (x₃ :: E₃) t₃)
    (hYW : ∀ v ∈ Y, v ≠ z → ¬ G.Adj z v → v ∈ W) (hv : G.Adj x₂ v) (hvn : ¬ G.NearPair z t₁ v) :
    ∃ w ∉ Y, G.ReachIn {u | ¬ G.NearPair z t₁ u} v w := by
  by_contra! hc
  have hcap := isCapped_component hvn
  have hsub : ∀ w ∈ {w | G.ReachIn {u | ¬ G.NearPair z t₁ u} v w}, w ∈ Y := fun w hw ↦ by
    by_contra hwY; exact hc w hwY hw
  have hW : ∀ w ∈ {w | G.ReachIn {u | ¬ G.NearPair z t₁ u} v w}, w ∈ W := fun w hw ↦
    hYW w (hsub w hw) (fun h ↦ hcap.far w hw (.inl h)) fun h ↦ hcap.far w hw (.inr (.inr (.inl h)))
  have hf : ∀ w ∈ {w | G.ReachIn {u | ¬ G.NearPair z t₁ u} v w}, w ≠ t₁ ∧ ¬ G.Adj t₁ w := fun w hw ↦
    ⟨fun h ↦ hcap.far w hw (.inr (.inl h)), fun h ↦ hcap.far w hw (.inr (.inr (.inr h)))⟩
  have m₂ : G.MeetsList {w | G.ReachIn {u | ¬ G.NearPair z t₁ u} v w} (x₂ :: E₂) :=
    ⟨x₂, by simp, .inr ⟨v, .refl, hv⟩⟩
  have m₃ : ¬ G.MeetsList {w | G.ReachIn {u | ¬ G.NearPair z t₁ u} v w} (x₃ :: E₃) := fun h ↦
    C.hJ ⟨_, connOn_component v, hW, hf, m₂, h⟩
  refine hY.2 {w | G.ReachIn {u | ¬ G.NearPair z t₁ u} v w} ⟨hsub, fun h ↦ ?_⟩ ⟨z, t₁, .inr ⟨hcap,
    x₁, x₂, x₃, t₂, t₃, E₁, E₂, E₃, S.pyr, ⟨v, .refl, hv⟩, ?_, ?_⟩⟩
  · exact hcap.far z (h hz) (.inl rfl)
  · exact fun u hu ↦ MeetsList.apart (S.untouched hG C.h₂ (connOn_component v) hW hf m₂ m₃) u hu
  · intro u hu
    have hE := S.untouched hG C.h₂ (connOn_component v) hW hf m₂ m₃
    refine Apart.append_right.2 ⟨MeetsList.apart m₃ u hu, ?_⟩
    obtain ⟨x, E, hxE, zx₂, -⟩ := S.swap.leg
    obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 hxE
    have tip : ∀ l : List V, G.IndList (x₂ :: l) →
        (∀ w ∈ l, w ∈ {w | G.ReachIn {u | ¬ G.NearPair z t₁ u} v w}) → G.Apart l [t₃] := by
      intro l il hl
      refine S.tip' hG il (fun w hw ↦ hW w (hl w hw)) (Apart.append_right.2
        ⟨fun w hw ↦ MeetsList.apart hE w (hl w hw) w (by simp), fun w hw y hy ↦ ?_⟩)
        fun w hw ↦ MeetsList.apart m₃ w (hl w hw) w (by simp)
      obtain rfl := List.mem_singleton.1 hy
      exact ⟨(hf w (hl w hw)).1, fun h ↦ (hf w (hl w hw)).2 h.symm⟩
    by_cases hxu : G.Adj x₂ u
    · exact tip [u] ⟨hxu, by simp, trivial⟩ (by simpa using hu)
    · by_cases huv : u = v
      · exact absurd (huv ▸ hv) hxu
      obtain ⟨l, il, -, hl⟩ := exists_indList (connOn_component v) (x := x₂) (y := u)
        (by rintro rfl; exact (S.hzW _ (hW _ hu)).2 zx₂) hxu ⟨v, .refl, hv⟩ (by
          rcases (connOn_component v u hu v .refl).cases_head with h | ⟨c, h, -⟩
          exacts [absurd h huv, ⟨c, h.2, h.1⟩])
      exact (tip (l ++ [u]) il fun w hw ↦ by
        rcases List.mem_append.1 hw with h | h
        exacts [hl w h, List.mem_singleton.1 h ▸ hu]).mono (by simp) fun _ h ↦ h

end SimpleGraph
