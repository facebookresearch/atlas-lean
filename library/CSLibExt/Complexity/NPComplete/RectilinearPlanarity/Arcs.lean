/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.LatticeWalk
public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.StraightRuns
import Mathlib.Tactic.FinCases

/-!
# Subdivision into unit steps

Keep the initial step separate, so the list of turns records exactly
the interior sites. At a join the shared endpoint contributes one turn.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

open StatMech.Onsager StatMech.Onsager.BaseCase

/-- An arc from `x` to `y` leaves in direction `i`, arrives in direction
`j`, and turns through `t` signed quarter turns internally. Its interior
steps start at distinct sites in `U`. The endpoints need not avoid `U`. -/
def Arc (x y : ℤ × ℤ) (i j : Fin 4) (t : ℤ) (U : Set (ℤ × ℤ)) : Prop :=
  ∃ l : List Foot, Follow l (x + stepOf i, i) (y, j) ∧ (l.map Foot.angle).sum = t ∧
    (l.map Foot.site).Nodup ∧ ∀ z ∈ l.map Foot.site, z ∈ U

variable {x y z : ℤ × ℤ} {i j k r : Fin 4} {s t : ℤ} {U V W : Set (ℤ × ℤ)}

/-- Enlarge the allowed interior of an arc. -/
theorem Arc.mono (a : Arc x y i j t U) (h : U ⊆ V) : Arc x y i j t V := by
  obtain ⟨l, hf, ha, hn, hu⟩ := a
  exact ⟨l, hf, ha, hn, fun p hp => h (hu p hp)⟩

/-- Join two arcs whose allowed interiors are disjoint, exclude the common endpoint, and
lie with that endpoint in `W`. The turn sum adds the joining turn to the two internal
sums. -/
theorem Arc.join (a : Arc x y i j s U) (b : Arc y z k r t V)
    (hu : y ∉ U) (hv : y ∉ V) (hd : Disjoint U V)
    (hw : insert y (U ∪ V) ⊆ W) :
    Arc x z i r (s + ons_turnPow j k + t) W := by
  obtain ⟨l, hf, ha, hn, hl⟩ := a
  obtain ⟨m, hg, hb, ho, hm⟩ := b
  refine ⟨l ++ ⟨y, j, k⟩ :: m, hf.join (by exact ⟨rfl, hg⟩), ?_, ?_, ?_⟩
  · simp [ha, hb, Foot.angle, add_assoc]
  · rw [List.map_append, List.map_cons, List.nodup_append']
    refine ⟨hn, List.nodup_cons.mpr ⟨fun h => hv (hm _ h), ho⟩, ?_⟩
    intro p hp hq
    rcases List.mem_cons.mp hq with rfl | h
    · exact hu (hl _ hp)
    · exact Set.disjoint_left.mp hd (hl _ hp) (hm _ h)
  · intro p hp
    apply hw
    simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons] at hp
    rcases hp with h | h | h
    · exact .inr (.inl (hl _ h))
    · exact .inl h
    · exact .inr (.inr (hm _ h))

private def distance (x y : ℤ × ℤ) :=
  (x.1 - y.1).natAbs + (x.2 - y.2).natAbs

/-- Subdivide any positive axis segment, retaining only its strict
interior as possible starting sites after the first unit step. -/
theorem Goes.arc {x : ℤ × ℤ} (h : Goes x y i) : Arc x y i i 0 {p | Between x y p i} := by
  by_cases he : x + stepOf i = y
  · exact ⟨[], by rw [Follow, he], rfl, .nil, by simp⟩
  have hstep : Goes x (x + stepOf i) i ∧ Goes (x + stepOf i) y i ∧
      distance (x + stepOf i) y < distance x y := by
    fin_cases i <;> simp [stepOf, Goes, distance, Prod.ext_iff] at * <;> omega
  obtain ⟨hx, hy, hm⟩ := hstep
  obtain ⟨l, hf, ha, hn, hl⟩ := hy.arc
  refine ⟨⟨x + stepOf i, i, i⟩ :: l, ⟨rfl, hf⟩, ?_, ?_, ?_⟩
  · simp [Foot.angle, ha, show ∀ j : Fin 4, ons_turnPow j j = 0 by decide]
  · rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hh => ?_, hn⟩
    have hb : Goes (x + stepOf i) (x + stepOf i) i := (hl _ hh).1
    fin_cases i <;> simp [Goes] at hb
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | h'
    · exact ⟨hx, hy⟩
    · exact ⟨hx.trans (hl _ h').1, (hl _ h').2⟩
termination_by distance x y

variable {m : List Foot} {f : ℤ × ℤ → ZMod 2}

private theorem Stable.along (h : Stable m f) {l : List Foot}
    (hf : Follow l (x, i) (y, j)) (hy : y ∉ m.map Foot.site)
    (hl : ∀ p ∈ l.map Foot.site, p ∉ m.map Foot.site) :
    x ∉ m.map Foot.site ∧ f x = f y := by
  induction l generalizing x i with
  | nil =>
    rw [Follow, Prod.mk.injEq] at hf
    rw [hf.1]
    exact ⟨hy, rfl⟩
  | cons a l ih =>
    rw [Follow, Foot.start, Foot.stop, Prod.mk.injEq] at hf
    obtain ⟨⟨rfl, rfl⟩, hg⟩ := hf
    obtain ⟨hz, he⟩ := ih hg (fun p hp => hl _ (List.mem_cons_of_mem _ hp))
    have hx := hl a.site (by simp)
    exact ⟨hx, (h _ _ hx hz).trans he⟩

/-- If an arc's allowed interior and target avoid the listed walk,
a stable coloring agrees at the first neighbor and the target.
The first neighbor also avoids the walk. -/
theorem Arc.color (a : Arc x y i j t U) (h : Stable m f) (hy : y ∉ m.map Foot.site)
    (hu : ∀ p ∈ U, p ∉ m.map Foot.site) :
    x + stepOf i ∉ m.map Foot.site ∧ f (x + stepOf i) = f y := by
  obtain ⟨l, hf, _, _, hl⟩ := a
  exact h.along hf hy fun p hp => hu p (hl _ hp)

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
