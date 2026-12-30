/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.CornerRays

/-!
# Orientation of cells in the drawing

Apply the four-arc turn test to a strictly interior square. Its
corner turns have a common sign and the link circulation either
vanishes or offsets the four corners by two full turns.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

open StatMech.Onsager
open scoped Fin.CommRing

namespace Tracks

variable {m : Mesh} {q : Link → ℤ} (g : Tracks m q) {x y : ℕ}

/-- Turn from the reversed western side to the bottom side of the square. -/
def sense (g : Tracks m q) (x y : ℕ) : ℤ :=
  ons_turnPow (g.first (north x y) + 2) (g.first (east x y))

/-- At a strictly interior square the southwest corner turns by one
quarter turn in either sense. The southeast and northwest turns agree
with it, and the circulation plus four such turns is a full revolution
in one of the two senses. -/
theorem turns (hx : 0 < x) (hw : x + 1 < m.w) (hy : 0 < y) (hh : y + 1 < m.h) :
    (g.sense x y = 1 ∨ g.sense x y = -1) ∧
    ons_turnPow (g.last (east x y)) (g.first (north (x + 1) y)) = g.sense x y ∧
    ons_turnPow (g.first (east x (y + 1)) + 2) (g.last (north x y) + 2) = g.sense x y ∧
    (curl q x y + 4 * g.sense x y = 4 ∨ curl q x y + 4 * g.sense x y = -4) := by
  have a : east x y ∈ m.links := Mesh.mem_east.mpr ⟨by omega, by omega⟩
  have b : north (x+1) y ∈ m.links := Mesh.mem_north.mpr ⟨hw.le, by omega⟩
  have c : east x (y+1) ∈ m.links := Mesh.mem_east.mpr ⟨by omega, hh.le⟩
  have d : north x y ∈ m.links := Mesh.mem_north.mpr ⟨by omega, by omega⟩
  have p : (x,y) ∈ m.points := by simp [Mesh.points]; omega
  have r : (x+1,y) ∈ m.points := by simp [Mesh.points]; omega
  have s : (x+1,y+1) ∈ m.points := by simp [Mesh.points]; omega
  have t : (x,y+1) ∈ m.points := by simp [Mesh.points]; omega
  obtain ⟨l, f, hf, hl, ht⟩ := Arc.square (g.pos (east x y) a)
    (g.pos (north (x+1) y) b) (g.neg (east x (y+1)) c) (g.neg (north x y) d)
    (g.clear _ p _ a) (g.clear _ r _ b) (g.clear _ s _ c) (g.clear _ t _ d)
    (g.apart p r a b (by simp [tip, east]) (by simp [east, north]))
    (g.apart p s a c (by simp [tip, east, north]) (by simp [east]))
    (g.apart p t a d (by simp [east]) (by simp [east, north]))
    (g.apart r s b c (by simp [tip, east, north]) (by simp [east, north]))
    (g.apart r t b d (by simp [tip, east]) (by simp [north]))
    (g.apart s t c d (by simp [tip, east, north]) (by simp [east, north]))
  have hc : g.Confined l x y := by
    intro z hz
    rcases hl z hz with ((ha | hb) | hd) | he
    · exact ⟨_, p, by simp [Away], _, a, by simp [Away, east], by simp [Away, tip, east], ha⟩
    · exact ⟨_, r, by simp [Away], _, b, by simp [Away, north], by simp [Away, tip, north], hb⟩
    · exact ⟨_, s, by simp [Away], _, c, by simp [Away, east], by simp [Away, tip, east], hd⟩
    · exact ⟨_, t, by simp [Away], _, d, by simp [Away, north], by simp [Away, tip, north], he⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hc.corners hf hx hw hy hh
  obtain ⟨ho, hr, _, hu, he⟩ := ht _ h₁ h₂ h₃ h₄
  exact ⟨ho, hr, hu, by simpa only [curl, sense, sub_eq_add_neg] using he⟩

private theorem same {a b c d : Fin 4} (hf : Fan a b (c + 2) d)
    (ha : ons_turnPow (b + 2) a ≠ 0) (hc : ons_turnPow c b ≠ 0) :
    ons_turnPow (b + 2) a = ons_turnPow c b := by
  have hn : a ≠ c + 2 := by
    rintro rfl
    exact (by unfold Fan; decide : ∀ x y z : Fin 4, ¬Fan x y x z) _ _ _ hf
  exact (by decide : ∀ x y z : Fin 4, x ≠ z + 2 → ons_turnPow (y+2) x ≠ 0 →
    ons_turnPow z y ≠ 0 → ons_turnPow (y+2) x = ons_turnPow z y) _ _ _ hn ha hc

/-- All strictly interior squares have the orientation at `(1,1)`. -/
theorem orientation (hx : 0 < x) (hw : x + 1 < m.w) (hy : 0 < y) (hh : y + 1 < m.h) :
    g.sense x y = g.sense 1 1 := by
  induction x, hx using Nat.le_induction with
  | succ x hx ih =>
    obtain ⟨ho, hr, _, _⟩ := g.turns hx (by omega) hy hh
    have hn := (g.turns (by omega) hw hy hh).1
    refine Eq.trans ?_ (ih (by omega))
    rw [← hr]
    unfold sense
    apply same (g.fan (x := x+1) (by omega) (by omega) hy (by omega))
    · unfold sense at hn; rcases hn with h | h <;> rw [h] <;> decide
    · rw [Nat.add_sub_cancel, hr]; rcases ho with h | h <;> rw [h] <;> decide
  | base =>
    induction y, hy using Nat.le_induction with
    | base => rfl
    | succ y hy ih =>
      obtain ⟨ho, _, hu, _⟩ := g.turns (by decide) hw hy (by omega)
      have hn := (g.turns (by decide) hw (by omega) hh).1
      refine Eq.trans ?_ (ih (by omega))
      rw [← hu]
      have hf := g.fan (x := 1) (y := y+1) (by decide) (by omega) (by omega) (by omega)
      have ne : g.first (north 1 (y+1)) ≠ g.last (north 1 y) + 2 := by
        exact (by unfold Fan; decide : ∀ a b c d : Fin 4, Fan a b c d → b ≠ d) _ _ _ _ hf
      unfold sense at hn ⊢
      exact (by decide : ∀ i j k : Fin 4, j ≠ k + 2 → ons_turnPow (j+2) i ≠ 0 →
        ons_turnPow (i+2) (k+2) ≠ 0 → ons_turnPow (j+2) i = ons_turnPow (i+2) (k+2))
        _ _ _ ne (by rcases hn with h | h <;> rw [h] <;> decide)
          (by rw [hu]; rcases ho with h | h <;> rw [h] <;> decide)

end Tracks

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
