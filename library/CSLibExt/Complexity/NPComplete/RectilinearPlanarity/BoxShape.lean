/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.BoxTracks
public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.Frame
import Mathlib.Tactic.FinCases

/-!
# Checking a local drawing inside a reserved region

It suffices to check the endpoint marks, the marks at intermediate
coordinates and the containment of these intermediate sites. The
local drawing keeps the prescribed positions at both primary vertices.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

/-- A marked segment whose open part lies in `T`. -/
def Stroke (p : Plot Label) (T : Set (ℤ × ℤ)) (a b : Label) : Prop :=
  ∃ i, p.Line a b i ∧ ∀ z, Between (p.atSite a) (p.atSite b) z i → z ∈ T

/-- A drawing of a single link device with endpoints at `x,y`, all
active private vertices in `T` and all edge interiors in `T`. -/
structure Patch (e : Link) (k : ℕ) (x y : ℤ × ℤ) (T : Set (ℤ × ℤ)) (p : Plot Label) :
    Prop where
  /-- Initial site. -/
  left : p.atSite (baseLabel e.1) = x
  /-- Final site. -/
  right : p.atSite (baseLabel (tip e)) = y
  /-- All eight private sites lie in the region for a nonzero weight. -/
  posts : k ≠ 0 → ∀ i, p.atSite (post e i) ∈ T
  /-- Marking and containment on every segment. -/
  strokes : ∀ d ∈ pieces e k, Stroke p T d.1 d.2

variable {T : Set (ℤ × ℤ)} {a b : Label} {p : Plot Label}

/-- Reverse a stroke in the same region. -/
theorem Stroke.rev (h : Stroke p T a b) : Stroke p T b a := by
  obtain ⟨i, h, hs⟩ := h
  refine ⟨_, h.rev, fun z hz => hs z ?_⟩
  have hr := hz.rev
  rwa [show ∀ i : Fin 4, i + 2 + 2 = i by decide] at hr

namespace Axes

/-- A local plot in the frame. The first primary label of `e` goes
to coordinates `u`, other primary labels to `v`, and every private
label to the coordinates specified by its local address. -/
def paint (F : Axes) (e : Link) (u v : ℤ × ℤ) (w : Fin 8 → ℤ × ℤ)
    (ink : ℤ → ℤ → Sym2 Label) : Plot Label where
  atSite
    | .inl a => if a = e.1 then F.point u.1 u.2 else F.point v.1 v.2
    | .inr (_, i) => F.point (w i).1 (w i).2
  mark z := ink (F.read z).1 (F.read z).2

variable {F : Axes} {x y t : ℤ}

/-- Verify a horizontal stroke in the positive direction from the
two marked positions and the interior coordinate tests. -/
theorem horizontal (ha : p.atSite a = F.point x y) (hb : p.atSite b = F.point t y)
    (pa : p.Pin a) (pb : p.Pin b) (ht : x < t)
    (hi : ∀ r, x < r → r < t → p.mark (F.point r y) = s(a, b) ∧ F.point r y ∈ T) :
    Stroke p T a b := by
  have aux (z) (hz : Between (p.atSite a) (p.atSite b) z F.i) :
      p.mark z = s(a, b) ∧ z ∈ T := by
    rw [ha, hb] at hz
    obtain ⟨r, hr, hs, rfl⟩ := F.across hz
    exact hi r hr hs
  exact ⟨_, ⟨pa, pb, by rw [ha, hb]; exact F.right ht _, fun z h => (aux z h).1⟩,
    fun z h => (aux z h).2⟩

/-- Verify a vertical stroke in the positive direction from the
two marked positions and the interior coordinate tests. -/
theorem vertical (ha : p.atSite a = F.point x y) (hb : p.atSite b = F.point x t)
    (pa : p.Pin a) (pb : p.Pin b) (ht : y < t)
    (hi : ∀ r, y < r → r < t → p.mark (F.point x r) = s(a, b) ∧ F.point x r ∈ T) :
    Stroke p T a b := by
  have aux (z) (hz : Between (p.atSite a) (p.atSite b) z F.j) :
      p.mark z = s(a, b) ∧ z ∈ T := by
    rw [ha, hb] at hz
    obtain ⟨r, hr, hs, rfl⟩ := F.along hz
    exact hi r hr hs
  exact ⟨_, ⟨pa, pb, by rw [ha, hb]; exact F.up ht _, fun z h => (aux z h).1⟩,
    fun z h => (aux z h).2⟩

end Axes

/-- A straight segment fits a plain link whenever its open
part lies in the reserved region. -/
theorem Patch.plain {x y : ℤ × ℤ} {i : Fin 4} (e : Link) (hg : Goes x y i)
    (ht : ∀ z, Between x y z i → z ∈ T) : ∃ p, Patch e 0 x y T p := by
  let a := baseLabel e.1
  let b := baseLabel (tip e)
  let p : Plot Label := ⟨fun v => if v = a then x else y,
    fun z => if z = x then s(a, a) else if z = y then s(b, b) else s(a, b)⟩
  have hx : p.atSite a = x := by simp [p]
  have hy : p.atSite b = y := by simp [p, a, b, baseLabel, LinkMark.tip_ne]
  have hn : y ≠ x := by rintro rfl; fin_cases i <;> simp [Goes] at hg
  refine ⟨p, hx, hy, by simp, ?_⟩
  simp only [pieces, ↓reduceIte, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  change Stroke p T a b
  refine ⟨i, ⟨?_, ?_, by rwa [hx, hy], ?_⟩, by rwa [hx, hy]⟩
  · simp [Plot.Pin, p]
  · rw [Plot.Pin, hy]; simp [p, hn]
  · rw [hx, hy]
    intro z hz
    have h : z ≠ x ∧ z ≠ y := by
      fin_cases i <;> simp [Between, Goes, Prod.ext_iff] at hz ⊢ <;> omega
    simp [p, h.1, h.2]

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
