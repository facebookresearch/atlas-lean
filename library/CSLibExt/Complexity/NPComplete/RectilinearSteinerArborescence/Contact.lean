/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Circuit
public import CSLibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Wires

/-!
# Contact between neighboring gates

Translated copies of the gate region at distinct anchors are disjoint. For two footprints
satisfying `Border`, suppose equal grid indices give the same footprint and the facing ports
agree for the relevant east and north neighbors. If a site's west and south neighbors are
translated holes, one of the two footprints supplies a hole at the site itself.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Layout

open Logic

/-- A horizontal displacement paired with a vertical drop. -/
abbrev Move := ℕ × ℕ

/-- Send the two grid directions to the lattice vectors `(192, -96)` and `(-96, 192)`. -/
def anchor (v : Site) : Site := (192 * v.1 - 96 * v.2, 192 * v.2 - 96 * v.1)

/-- The two sites differ by at most one in each coordinate. -/
def Near (p q : Site) : Prop := (p.1 - q.1).natAbs ≤ 1 ∧ (p.2 - q.2).natAbs ≤ 1

/-- Increase the first coordinate by one. -/
def east (u : Site) : Site := (u.1 + 1, u.2)

/-- Increase the second coordinate by one. -/
def north (u : Site) : Site := (u.1, u.2 + 1)

/-- Sites in the square from `-96` through `95` where both `|2x + y|` and `|x + 2y|` are at most
`145` and at least one of them is at most `12`. -/
def region (p : Site) : Prop :=
  (-96 ≤ p.1 ∧ p.1 ≤ 95) ∧ (-96 ≤ p.2 ∧ p.2 ≤ 95) ∧
  (2 * p.1 + p.2).natAbs ≤ 145 ∧ (p.1 + 2 * p.2).natAbs ≤ 145 ∧
  ((2 * p.1 + p.2).natAbs ≤ 12 ∨ (p.1 + 2 * p.2).natAbs ≤ 12)

/-- The footprint is sound, all its sites are in the gate region, and every hole is a listed
site. A hole on the east or north edge has transverse coordinate `-46` or `-47` and requires a
false output there. A false input requires both corresponding boundary holes at offsets `49` and
`50`. -/
structure Border (F : Footprint) (p : Pins) : Prop where
  contains : ∀ t ∈ F.sites, region t
  holes : F.holes ⊆ F.sites
  closed : F.Sound
  east : ∀ t ∈ F.holes, t.1 = 95 → p.e = some false ∧ (t.2 = -46 ∨ t.2 = -47)
  north : ∀ t ∈ F.holes, t.2 = 95 → p.n = some false ∧ (t.1 = -46 ∨ t.1 = -47)
  west : p.w = some false → (-96, 49) ∈ F.holes ∧ (-96, 50) ∈ F.holes
  south : p.s = some false → (49, -96) ∈ F.holes ∧ (50, -96) ∈ F.holes

variable {p q u v : Site}

/-- If two sites in the local region coincide after translation by their respective anchors, the
two grid indices are equal. -/
theorem same_origin (hp : region p) (hq : region q)
    (h : anchor u + p = anchor v + q) : u = v := by
  simp only [region, Prod.add_def, anchor, Prod.mk.injEq] at hp hq h
  have hor : u.1 = v.1 ∨ u.2 = v.2 := by
    rcases hp.2.2.2.2 with hu | hu
    · left; omega
    · right; omega
  apply Prod.ext <;> omega

private theorem contact (hp : region p) (hq : region q)
    (h : anchor v + q = anchor u + p + (1, -1)) :
    u = v ∨ (v = east u ∧ p.1 = 95 ∧ q.1 = -96) ∨
      (u = north v ∧ p.2 = -96 ∧ q.2 = 95) := by
  simp only [region, Prod.add_def, anchor, Prod.mk.injEq] at hp hq h
  rcases hp.2.2.2.2 with hu | hu
  · have hx : u.1 = v.1 := by omega
    by_cases hy : u.2 = v.2
    · exact .inl (Prod.ext hx hy)
    · exact .inr (.inr ⟨Prod.ext hx (show u.2 = v.2 + 1 by omega), by omega, by omega⟩)
  · have hy : u.2 = v.2 := by omega
    by_cases hx : u.1 = v.1
    · exact .inl (Prod.ext hx hy)
    · exact .inr (.inl ⟨Prod.ext (show v.1 = u.1 + 1 by omega) hy.symm, by omega, by omega⟩)

/-- Two holes west and south of a site force a hole there if the two regions satisfy
`Border`, equal anchors use the same filling, and adjacent ports agree. -/
theorem support_glue {F G : Footprint} {a b : Pins}
    (hf : Border F a) (hg : Border G b) (hp : p ∈ F.holes) (hq : q ∈ G.holes)
    (he : v = east u → a.e = b.w) (hn : u = north v → b.n = a.s)
    (hid : u = v → F = G) (hz : anchor v + q = anchor u + p + (1, -1)) :
    (p.1 + 1, p.2) ∈ F.holes ∨ (q.1, q.2 + 1) ∈ G.holes := by
  rcases contact (hf.contains _ (hf.holes hp)) (hg.contains _ (hg.holes hq)) hz with
    h | ⟨h, hx, hy⟩ | ⟨h, hx, hy⟩
  · have eq := hid h
    subst G v
    simp only [Prod.add_def, Prod.mk.injEq] at hz
    refine Or.inl (hf.closed.2 _ ?_ ?_)
    · simpa only [left, add_sub_cancel_right, Prod.mk.eta] using hp
    · have hq' : below (p.1 + 1, p.2) = q := by
        apply Prod.ext <;> simp only [below] <;> omega
      rwa [hq']
  · obtain ⟨ha, hc⟩ := hf.east p hp hx
    have ht := hg.west ((he h).symm.trans ha)
    subst v
    simp only [Prod.add_def, anchor, east, Prod.mk.injEq] at hz
    have heq : q.2 + 1 = 49 ∨ q.2 + 1 = 50 := by omega
    right
    rw [hy]
    exact heq.elim (fun h => by rw [h]; exact ht.1) (fun h => by rw [h]; exact ht.2)
  · obtain ⟨ha, hc⟩ := hg.north q hq hy
    have ht := hf.south ((hn h).symm.trans ha)
    subst u
    simp only [Prod.add_def, anchor, north, Prod.mk.injEq] at hz
    have heq : p.1 + 1 = 49 ∨ p.1 + 1 = 50 := by omega
    left
    rw [hx]
    exact heq.elim (fun h => by rw [h]; exact ht.1) (fun h => by rw [h]; exact ht.2)

end MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Layout
