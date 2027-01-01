/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.AlternatingSquare
import Mathlib.Tactic.FinCases

/-! Necessary local conditions for a marked triangle to take part in an alternating square. -/

@[expose] public section

namespace FourFiveColouring

namespace SquareWitness

open Finset MarkedTriangleIncidence RequestRows AlternatingSquare

/-- **Colours of a marked label.** For a label with primary and secondary colours $i,j$, its ink
set is $\{i,j\}$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
def inks {V C : Type*} [DecidableEq C] (e : Label V C) : Finset C := {e.primary, e.secondary}

private theorem ink {V C : Type*} [DecidableEq V] [DecidableEq C] {e : Label V C} {x y : V}
    {i : C} (h : paints e x y i) : i ∈ inks e := by
  rw [← h.2.2.2]
  simp only [chart, inks]
  split <;> simp

/-- **Vertex and colour incidences of an alternating square.** In an alternating square $S$, at
least two vertices of any participating triangle $e$ lie in the union of the other carriers, and
some label in $S\setminus\{e\}$ shares a colour with $e$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem necessary {V C : Type*} [DecidableEq V] [DecidableEq C] {S : Finset (Label V C)}
    (hS : IsSquare S) {e : Label V C} (he : e ∈ S) :
    2 ≤ (e.triangle ∩ (S.erase e).biUnion Label.triangle).card ∧
      ∃ f ∈ S.erase e, ¬ Disjoint (inks e) (inks f) := by
  obtain ⟨v, g, i, j, _, hSet, _, h₀, h₁, h₂, h₃⟩ := hS
  have mem (a : Fin 4) : g a ∈ S := hSet ▸ mem_image.mpr ⟨a,mem_univ _,rfl⟩
  have aux (a b c d : Fin 4) {k l : C} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
      (h : paints (g a) (v a) (v b) k) (hb : paints (g b) (v b) (v c) l)
      (hc : paints (g c) (v c) (v d) k) (hd : paints (g d) (v d) (v a) l) :
      2 ≤ ((g a).triangle ∩ (S.erase (g a)).biUnion Label.triangle).card ∧
        ∃ f ∈ S.erase (g a), ¬ Disjoint (inks (g a)) (inks f) := by
    have other (t : Fin 4) (ht : a ≠ t) : g t ∈ S.erase (g a) :=
      mem_erase.mpr ⟨g.injective.ne ht.symm, mem t⟩
    constructor
    · rw [← card_pair (v.injective.ne hab)]
      apply card_le_card
      exact insert_subset (mem_inter.mpr ⟨h.2.1, mem_biUnion.mpr ⟨g d,other d had,hd.2.2.1⟩⟩)
        (singleton_subset_iff.mpr
          (mem_inter.mpr ⟨h.2.2.1, mem_biUnion.mpr ⟨g b,other b hab,hb.2.1⟩⟩))
    · exact ⟨g c,other c hac,not_disjoint_iff.mpr ⟨k,ink h,ink hc⟩⟩
  obtain ⟨a, _, rfl⟩ := mem_image.mp (hSet ▸ he)
  fin_cases a
  · exact aux 0 1 2 3 (by decide) (by decide) (by decide) h₀ h₁ h₂ h₃
  · exact aux 1 2 3 0 (by decide) (by decide) (by decide) h₁ h₂ h₃ h₀
  · exact aux 2 3 0 1 (by decide) (by decide) (by decide) h₂ h₃ h₀ h₁
  · exact aux 3 0 1 2 (by decide) (by decide) (by decide) h₃ h₀ h₁ h₂

end SquareWitness

attribute [inherit_doc SquareWitness.inks] SquareWitness.inks.eq_1

end FourFiveColouring
