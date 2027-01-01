/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.PlanarSites
import Mathlib.Tactic.FinCases

/-!
# Directions at a shared side of two rectangles

In a four-cycle, a displacement along one coordinate requires a
displacement of the opposite sign. With no reversals there must be
one edge of each heading. At an endpoint of a side shared by two
such rectangles the fourth edge extends the shared side.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

open scoped Fin.CommRing

private theorem signs {x y : ℤ × ℤ} {i : Fin 4} (h : Goes x y i) :
    (i = 0 ↔ x.1 < y.1) ∧ (i = 1 ↔ x.2 < y.2) ∧ (i = 2 ↔ y.1 < x.1) ∧
    (i = 3 ↔ y.2 < x.2) := by
  fin_cases i <;> simp [Goes] at * <;> omega

private def occurs (i j k r a : Fin 4) := i = a ∨ j = a ∨ k = a ∨ r = a

private theorem directions (i j k r : Fin 4) (h₁ : j ≠ i + 2) (h₂ : k ≠ j + 2)
    (h₃ : r ≠ k + 2) (h₄ : i ≠ r + 2) (hx : occurs i j k r 0 ↔ occurs i j k r 2)
    (hy : occurs i j k r 1 ↔ occurs i j k r 3) :
    k = i + 2 ∧ r = j + 2 ∧ i ≠ j := by
  revert i j k r
  unfold occurs
  decide

namespace Plot

variable {α : Type*} {p : Plot α} {a b c d u v w : α} {i j : Fin 4}

/-- Reverse a marked edge without choosing a heading. -/
theorem Edge.rev (h : p.Edge a b) : p.Edge b a := by
  obtain ⟨_, h⟩ := h
  exact ⟨_, h.rev⟩

/-- Four marked sides with distinct opposite labels form a rectangle.
Across from the initial corner the headings are preserved and the two
departures at that corner are perpendicular. -/
theorem Line.box (ab : p.Line a b i) (ad : p.Line a d j)
    (bc : p.Edge b c) (dc : p.Edge d c) (hac : a ≠ c) (hbd : b ≠ d) :
    p.Line b c j ∧ p.Line d c i ∧ i ≠ j ∧ i ≠ j + 2 := by
  obtain ⟨k, hk⟩ := bc
  obtain ⟨r, hr⟩ := dc
  have h₁ := signs ab.goes
  have h₂ := signs hk.goes
  have h₃ := signs hr.rev.goes
  have h₄ := signs ad.rev.goes
  obtain ⟨ha, hb, hc⟩ := directions _ _ _ _ (ab.next hk hac) (hk.next hr.rev hbd)
    (hr.rev.next ad.rev hac.symm) (ad.rev.next ab hbd.symm)
    (by simp only [occurs, h₁, h₂, h₃, h₄]; omega)
    (by simp only [occurs, h₁, h₂, h₃, h₄]; omega)
  have he := add_right_cancel ha
  have hf := add_right_cancel hb
  subst r k
  have hn := hr.rev.next ad.rev hac.symm
  rw [show ∀ i : Fin 4, i + 2 + 2 = i by decide] at hn
  exact ⟨hk, hr, hc, Ne.symm hn⟩

/-- Suppose an edge from `a` to `d` has another edge to `b` at right
angles and belongs to a four-cycle `a,u,v,d` with distinct opposite
labels. If `b ≠ u`, `b ≠ d` and the fourth neighbor `w` differs from `b,d,u`,
the edge to `w` leaves opposite to the direction toward `d`. -/
theorem Line.lead (ab : p.Line a b i) (ad : p.Line a d j) (hn : i ≠ j + 2) (hbd : b ≠ d)
    (au : p.Edge a u) (uv : p.Edge u v) (dv : p.Edge d v) (aw : p.Edge a w)
    (hav : a ≠ v) (hud : u ≠ d) (hbu : b ≠ u) (hwb : w ≠ b) (hwd : w ≠ d)
    (hwu : w ≠ u) : p.Line a w (j + 2) := by
  obtain ⟨k, hk⟩ := au
  obtain ⟨r, hr⟩ := aw
  have hku := (hk.box ad uv dv hav hud).2.2.2
  have he : r = j + 2 :=
    (by decide : ∀ a b c d : Fin 4, a ≠ b + 2 → c ≠ b + 2 → a ≠ c →
      d ≠ a → d ≠ b → d ≠ c → a ≠ b → c ≠ b → d = b + 2)
      _ _ _ _ hn hku (ab.distinct hk hbu) (hr.distinct ab hwb)
        (hr.distinct ad hwd) (hr.distinct hk hwu)
        (ab.distinct ad hbd) (hk.distinct ad hud)
  exact he ▸ hr

end Plot

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
