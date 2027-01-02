/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.Drawing
import Mathlib.Tactic.FinCases

/-!
# Refining the lattice by a factor of three

Each fine site rounds to one coarse site. Near a shared endpoint a reserved fine site
must point toward a second coarse site of the same route. Thus two routes sharing at
most one site can use disjoint tubes when each interior avoids the entire other route.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

/-- Map a coarse site to the fine lattice. -/
def triple (x : ℤ × ℤ) : ℤ × ℤ := (3 * x.1, 3 * x.2)

/-- The fine site `z` lies within one unit in both coordinates of the
scaled image of the coarse site `x`. -/
def Near (z x : ℤ × ℤ) : Prop :=
  3 * x.1 - 1 ≤ z.1 ∧ z.1 ≤ 3 * x.1 + 1 ∧ 3 * x.2 - 1 ≤ z.2 ∧ z.2 ≤ 3 * x.2 + 1

/-- Fine sites near the coarse interior `I`, or near a site `x` of the
whole route `S` with the displacement from `triple x` pointing to
another site of `S` from `x`. -/
def Tube (I S : Set (ℤ × ℤ)) : Set (ℤ × ℤ) :=
  {z | ∃ x, Near z x ∧ (x ∈ I ∨ x ∈ S ∧ z ≠ triple x ∧ z - x - x ∈ S)}

/-- Closed directed segment, including both endpoints. -/
def Span (x y : ℤ × ℤ) (i : Fin 4) : Set (ℤ × ℤ) :=
  {z | z = x ∨ z = y ∨ Between x y z i}

variable {x y z : ℤ × ℤ} {i : Fin 4} {I J S T : Set (ℤ × ℤ)}

/-- Scaling by three preserves positive travel in each direction. -/
theorem Goes.triple (h : Goes x y i) : Goes (triple x) (triple y) i := by
  fin_cases i <;> simp [Goes, RectilinearPlanarity.triple] at * <;> omega

/-- A fine site cannot be near two coarse sites. -/
theorem Near.unique (h : Near z x) (g : Near z y) : x = y := by
  simp only [Near, Prod.ext_iff] at *
  omega

/-- The scaled image of a site belongs to a tube exactly when that
site belongs to the specified interior. -/
theorem triple_mem_tube : triple x ∈ Tube I S ↔ x ∈ I := by
  have hx : Near (triple x) x := by simp [Near, triple]
  constructor
  · rintro ⟨y, hy, h⟩
    rw [hy.unique hx] at h
    exact h.resolve_right fun k => k.2.1 rfl
  · exact fun h => ⟨_, hx, .inl h⟩

/-- Tubes are disjoint if the interiors lie inside their respective
routes and avoid the other route, and the routes share at most one site. -/
theorem Tube.disjoint (hi : I ⊆ S) (hj : J ⊆ T) (hd : Disjoint I T) (he : Disjoint J S)
    (hu : ∀ a ∈ S, a ∈ T → ∀ b ∈ S, b ∈ T → a = b) :
    Disjoint (Tube I S) (Tube J T) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨x, hx, ha⟩ ⟨y, hy, hb⟩
  rw [hy.unique hx] at hb
  have hs : x ∈ S := ha.elim (fun h => hi h) And.left
  have ht : x ∈ T := hb.elim (fun h => hj h) And.left
  have h₁ := ha.resolve_left fun h => Set.disjoint_left.mp hd h ht
  have h₂ := hb.resolve_left fun h => Set.disjoint_left.mp he h hs
  have h := hu _ hs ht _ h₁.2.2 h₂.2.2
  apply h₁.2.1
  simp [Prod.ext_iff, triple] at h ⊢
  omega

private def rounded (z : ℤ × ℤ) := ((z.1 + 1) / 3, (z.2 + 1) / 3)

private theorem near_rounded (z) : Near z (rounded z) := by
  simp [Near, rounded]
  omega

/-- The open scaled segment lies in the tube when the open coarse
segment is in `I` and both endpoints are in `S`, with `I ⊆ S`. -/
theorem Tube.segment (hx : x ∈ S) (hy : y ∈ S) (hs : I ⊆ S)
    (h : ∀ w, Between x y w i → w ∈ I) (hz : Between (triple x) (triple y) z i) :
    z ∈ Tube I S := by
  have ha := near_rounded z
  generalize rounded z = r at ha
  refine ⟨_, ha, ?_⟩
  have hb : r ∈ Span x y i ∧ z ≠ triple r ∨ Between x y r i := by
    fin_cases i <;> simp [Span, Between, Goes, Near, triple, Prod.ext_iff] at ha hz ⊢ <;> omega
  have full : Span x y i ⊆ S := by
    rintro w (rfl | rfl | hw)
    · exact hx
    · exact hy
    · exact hs (h _ hw)
  rcases hb with ⟨hr, hn⟩ | hr
  · refine .inr ⟨full hr, hn, full ?_⟩
    fin_cases i <;> simp [Span, Between, Goes, Near, triple, Prod.ext_iff] at ha hz ⊢ <;> omega
  · exact .inl (h _ hr)

/-- If a segment with heading `i`, including both endpoints, lies in `I`, then `Tube I
S` contains every fine site in the coordinate box of its scaled endpoints enlarged by
one on all sides. -/
theorem Tube.strip (hg : Goes x y i) (h : Span x y i ⊆ I)
    (hx : min (triple x).1 (triple y).1 - 1 ≤ z.1 ∧ z.1 ≤ max (triple x).1 (triple y).1 + 1)
    (hy : min (triple x).2 (triple y).2 - 1 ≤ z.2 ∧ z.2 ≤ max (triple x).2 (triple y).2 + 1) :
    z ∈ Tube I S := by
  have ha := near_rounded z
  generalize rounded z = r at ha
  refine ⟨_, ha, .inl (h ?_)⟩
  fin_cases i <;> simp [Span, Between, Goes, Near, triple, Prod.ext_iff] at ha hx hy hg ⊢ <;> omega

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
