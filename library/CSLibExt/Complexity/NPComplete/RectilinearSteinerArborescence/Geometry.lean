/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearSteinerArborescence.WireRun

/-!
# Local support along a complete wire

For either initial bit, the wire filling is sound when every move is one of `(1, 1)`, `(2, 1)`,
`(3, 1)` and `(2, 2)` and every double drop is followed immediately by `(1, 1)`. The rectangles
occupy successive disjoint column ranges. A site's two predecessors have consecutive first
coordinates, so only neighboring rectangles can both contain them.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Layout

open Footprint

variable {p : Site} {m m' : Move} {ms : List Move}

/-- The frame translating by `p` without exchanging coordinates. -/
def shift (p : Site) : Frame := ⟨p, false⟩

private theorem ink_leg (p : Site) (m : Move) (b : Bool) :
    ink p m b = (leg m.1 m.2 (!b)).place (shift p).atSite := by
  have masks : (if (!b) = true then List.replicate (m.1 - 1) 0 ++ [2 ^ (m.1 + 1) - 1]
      else List.replicate m.1 (2 ^ m.1)) = marks m b := by cases b <;> rfl
  have he : (fun q : Site => (shift p).atSite (q.1 + 1, q.2 - m.1)) =
      (box p m).frame.atSite := by
    funext q
    simp only [shift, Frame.atSite, Prod.add_def, box, Bool.false_eq_true, ↓reduceIte,
      Prod.mk.injEq]
    omega
  unfold leg ink
  dsimp only
  rw [masks]
  simp only [place, List.map_map, Function.comp_def, he]
  rfl

private theorem ink_sound (p : Site) (hm : m ∈ Moves) (b : Bool) : (ink p m b).Sound := by
  rw [ink_leg]
  exact Frame.place_sound _ (leg_sound _ _ _ hm)

private theorem pair_sound (p : Site) (hm : m ∈ Moves) (hm' : m' ∈ Moves)
    (hs : m.2 = 2 → m'.1 = 1) (b : Bool) :
    ((ink p m b).join (ink (advance p m) m' (!b))).Sound := by
  have he : (fun q : Site => (shift p).atSite (q.1 + m.1, q.2 - m.2)) =
      (shift (advance p m)).atSite := by
    funext q
    simp only [shift, Frame.atSite, Prod.add_def, advance, Bool.false_eq_true, ↓reduceIte,
      Prod.mk.injEq]
    omega
  have h := (shift p).place_sound (successive_sound _ _ _ _ (!b) hm hm' hs)
  rw [ink_leg, ink_leg]
  simpa only [successive, join, place, List.map_append, List.map_map, Function.comp_def, he] using h

private theorem right_of_start (h : Follows ms) (b : Bool) (z : Site)
    (hm : z ∈ (fill p ms b).sites) : p.1 < z.1 := by
  induction ms generalizing p b with
  | nil => contradiction
  | cons m ms ih =>
    rw [Follows] at h
    rw [fill] at hm
    rcases List.mem_append.mp hm with hl | hr
    · exact ((step_facts p h.1).2.2.2 z hl).1
    · have hh := ih h.2.2 _ hr
      simp only [advance] at hh
      omega

/-- For moves satisfying `Follows` and either initial bit, the full wire filling has distinct
sites and any point with two predecessor holes is also a hole. -/
theorem fill_sound (p : Site) (h : Follows ms) (b : Bool) : (fill p ms b).Sound := by
  induction ms generalizing p b with
  | nil => exact ⟨List.nodup_nil, fun _ h => by contradiction⟩
  | cons m ms ih =>
    rw [Follows] at h
    let a := advance p m
    have hL := ink_sound p h.1 b
    have hR := ih a h.2.2 (!b)
    have hx (z) (hz : z ∈ (ink p m b).sites) : z.1 ≤ a.1 :=
      ((step_facts p h.1).2.2.2 z hz).2
    have hl (z) (hz : z ∈ (ink p m b).holes) : z.1 ≤ a.1 :=
      hx z (List.map_subset _ (List.filter_subset_self _) hz)
    have hr (z) (hz : z ∈ (fill a ms (!b)).holes) : a.1 < z.1 :=
      right_of_start h.2.2 _ _ (fill_included _ _ _ hz)
    rw [fill]
    refine ⟨List.nodup_append'.mpr ⟨hL.1, hR.1, ?_⟩, ?_⟩
    · intro z hz hz'
      exact (right_of_start h.2.2 (!b) _ hz').not_ge (hx z hz)
    · intro z hw₀ hs₀
      rcases List.mem_append.mp hw₀ with hw | hw <;>
        rcases List.mem_append.mp hs₀ with hs | hs
      · exact List.mem_append_left _ (hL.2 z hw hs)
      · have he := hl _ hw
        cases ms with
        | nil => contradiction
        | cons t ts =>
          obtain ⟨hm, hd, hts⟩ := h
          rw [Follows] at hts
          have hpos : 0 < t.1 := by
            have ht := hts.1
            simp only [Moves, List.mem_cons, List.not_mem_nil, or_false] at ht
            rcases ht with rfl | rfl | rfl | rfl <;> decide
          have hnext : m.2 = 2 → t.1 = 1 := by
            intro h2
            have hv : t = (1, 1) := Option.some.inj (hd h2)
            rw [hv]
          rw [fill] at hs
          rcases List.mem_append.mp hs with h₁ | h₂
          · have hv := (pair_sound p hm hts.1 hnext b).2 z
              (List.mem_append_left _ hw) (List.mem_append_right _ h₁)
            rw [fill]
            exact (List.mem_append.mpr ((List.mem_append.mp hv).imp_right fun h' =>
              List.mem_append_left _ h'))
          · have hgt := right_of_start hts.2.2 (!(!b)) (below z) (fill_included _ _ _ h₂)
            simp only [a, advance, left, below] at he hgt
            omega
      · have hlt := hr _ hw
        have hle := hl _ hs
        simp only [left, below] at hlt hle
        omega
      · exact List.mem_append_right _ (hR.2 z hw hs)

end MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Layout
