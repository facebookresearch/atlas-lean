/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.JointOverlap
public import MathlibExt.Combinatorics.FourFiveColouring.OldColouring
import Mathlib.Tactic.FinCases

/-!
# The alternating-square conflict system and its single blockers

Four support-disjoint labels realize a conflict by colouring the edges of a four-vertex cycle
alternately. If a two-element residual conflict remains, its two omitted labels are old owners.
Checking the opposite placements and the adjacent placements shows that every actual single
blocker lies in the geometric blocker cover.
-/

@[expose] public section

namespace FourFiveColouring

namespace AlternatingSquare

open Finset FiniteNibble MarkedTriangleIncidence RequestRows OldColouring JointOverlap

/-- **Alternating square of marked triangles.** Four distinct labels with pairwise disjoint
supports paint the four successive edges of a simple four-cycle in colours $i,j,i,j$, where $i\ne
j$. The specified label set is exactly the set of these four labels.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
def IsSquare {V C : Type*} [DecidableEq V] [DecidableEq C] (S : Finset (Label V C)) : Prop :=
  ∃ (v : Fin 4 ↪ V) (g : Fin 4 ↪ Label V C) (i j : C), i ≠ j ∧ S = univ.image g ∧
    Matching (chart V C).support S ∧ paints (g 0) (v 0) (v 1) i ∧ paints (g 1) (v 1) (v 2) j ∧
    paints (g 2) (v 2) (v 3) i ∧ paints (g 3) (v 3) (v 0) j

/-- **Conflict system of a triangle catalogue.** From all four-element subsets of a catalogue $H$,
take those forming an alternating square.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
noncomputable def system {V C : Type*} [DecidableEq V] [DecidableEq C] (H : Finset (Label V C)) :
    Finset (Finset (Label V C)) := by
  classical
  exact (H.powersetCard 4).filter IsSquare

/-- **Uniformity of square conflicts.** Every conflict in the alternating-square system of $H$ has
cardinality four.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem uniform {V C : Type*} [DecidableEq V] [DecidableEq C] (H : Finset (Label V C))
    {S : Finset (Label V C)} (h : S ∈ system H) : S.card = 4 := by
  classical
  simp only [system, mem_filter] at h
  exact (mem_powersetCard.mp h.1).2

private def bidirectional {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (F : V → V → Option C) (e f : Label V C) := sends F e f ∧ sends F f e

private theorem adjacent {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    {M : Finset (Label V C)} (hm : Matching (chart V C).support M) {a b v z : V} {i j : C}
    {e f h k : Label V C} (he : paints e a b i) (hf : paints f a v j) (hh : paints h b z j)
    (hk : paints k z v i) (ho : h ∈ M) (ho' : k ∈ M) : bidirectional (colour M) e f := by
  have h := adjacent_via (symmetric hm) (H := {f}) (mem_singleton_self _) he hf
    (of_paints hm ho hh) (of_paints hm ho' hk)
  classical
  simp only [via,mem_filter] at h
  exact h.2

private theorem opposite {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    {M : Finset (Label V C)} (hm : Matching (chart V C).support M) {a b u v : V} {i j : C}
    {e f h k : Label V C} (he : paints e a b i) (hf : paints f u v i) (hh : paints h a u j)
    (hk : paints k b v j) (ho : h ∈ M) (ho' : k ∈ M) : bidirectional (colour M) e f := by
  have h := opposite_via (symmetric hm) (H := {f}) (mem_singleton_self _) he hf
    (of_paints hm ho hh) (of_paints hm ho' hk)
  classical
  simp only [via,mem_filter] at h
  exact h.2

private theorem two_remaining {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    {M S : Finset (Label V C)} (hm : Matching (chart V C).support M) (hc : IsSquare S)
    {e f : Label V C} (hef : e ≠ f) (hr : S \ M = {e,f}) : bidirectional (colour M) e f := by
  classical
  obtain ⟨v,g,i,j,_,hS,_,h₀,h₁,h₂,h₃⟩ := hc
  have hmem (t : Fin 4) : g t ∈ S := hS ▸ mem_image.mpr ⟨t,mem_univ _,rfl⟩
  have labels (p : Label V C) (hp : p ∈ ({e,f} : Finset _)) : ∃ t, g t = p := by
    rw [← hr] at hp
    obtain ⟨t,_,ht⟩ := mem_image.mp (hS ▸ (mem_sdiff.mp hp).1)
    exact ⟨t,ht⟩
  obtain ⟨s,rfl⟩ := labels e (by simp)
  obtain ⟨t,rfl⟩ := labels f (by simp)
  have old (u : Fin 4) (hu : u ≠ s) (hv : u ≠ t) : g u ∈ M := by
    by_contra hh
    have hx : g u ∈ S \ M := mem_sdiff.mpr ⟨hmem u,hh⟩
    rw [hr] at hx
    exact ((mem_insert.mp hx).resolve_left (g.injective.ne hu) |> mem_singleton.mp |>
      g.injective.ne hv)
  have p01 := adjacent hm (paints_symm h₀) h₁ (paints_symm h₃) (paints_symm h₂)
  have p02 := opposite hm h₀ (paints_symm h₂) (paints_symm h₃) h₁
  have p03 := adjacent hm h₀ (paints_symm h₃) h₁ h₂
  have p12 := adjacent hm (paints_symm h₁) h₂ (paints_symm h₀) (paints_symm h₃)
  have p13 := opposite hm h₁ (paints_symm h₃) (paints_symm h₀) h₂
  have p23 := adjacent hm (paints_symm h₂) h₃ (paints_symm h₁) (paints_symm h₀)
  fin_cases s <;> fin_cases t
  · exact (hef rfl).elim
  · exact p01 (old 3 (by decide) (by decide)) (old 2 (by decide) (by decide))
  · exact p02 (old 3 (by decide) (by decide)) (old 1 (by decide) (by decide))
  · exact p03 (old 1 (by decide) (by decide)) (old 2 (by decide) (by decide))
  · exact (p01 (old 3 (by decide) (by decide)) (old 2 (by decide) (by decide))).symm
  · exact (hef rfl).elim
  · exact p12 (old 0 (by decide) (by decide)) (old 3 (by decide) (by decide))
  · exact p13 (old 0 (by decide) (by decide)) (old 2 (by decide) (by decide))
  · exact (p02 (old 3 (by decide) (by decide)) (old 1 (by decide) (by decide))).symm
  · exact (p12 (old 0 (by decide) (by decide)) (old 3 (by decide) (by decide))).symm
  · exact (hef rfl).elim
  · exact p23 (old 1 (by decide) (by decide)) (old 0 (by decide) (by decide))
  · exact (p03 (old 1 (by decide) (by decide)) (old 2 (by decide) (by decide))).symm
  · exact (p13 (old 0 (by decide) (by decide)) (old 2 (by decide) (by decide))).symm
  · exact (p23 (old 1 (by decide) (by decide)) (old 0 (by decide) (by decide))).symm
  · exact (hef rfl).elim

/-- **Covering single blockers by support and request neighbours.** For an old matching $M$, every
single blocker of a root $e$ in the available labels belongs either to its direct support-blocker
family or to its bidirectional request neighbourhood under the colours of $M$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem killers_subset {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (base H M : Finset (Label V C)) (hm : Matching (chart V C).support M) (e : Label V C) :
    killers (chart V C).support (system base) M H e ⊆ blockers (colour M) H e := by
  classical
  intro f hf
  simp only [killers,mem_filter] at hf
  obtain ⟨hH,heq | hov | hp⟩ := hf
  · subst f
    apply mem_union_left _ (mem_filter.mpr ⟨hH,?_⟩)
    have hs : ((chart V C).support e).Nonempty := card_pos.mp (by
      rw [support_eq,MarkedTriangleDegrees.card_gadgetSupport e.three e.inside e.different]; decide)
    obtain ⟨p,hp⟩ := hs
    exact not_disjoint_iff.mpr ⟨p,hp,hp⟩
  · exact mem_union_left _ (mem_filter.mpr ⟨hH,hov⟩)
  · obtain ⟨hC,_,hcard⟩ := mem_filter.mp hp
    obtain ⟨S,hS,hSM⟩ := mem_image.mp hC
    have hne : e ≠ f := by rintro rfl; simp at hcard
    have hc : IsSquare S := by
      simp only [system,mem_filter] at hS
      exact hS.2
    have h := two_remaining hm hc hne hSM
    apply mem_union_right _
    simp only [via,mem_filter]
    exact ⟨hH,h⟩

end AlternatingSquare

attribute [inherit_doc AlternatingSquare.system] AlternatingSquare.system.eq_1

end FourFiveColouring
