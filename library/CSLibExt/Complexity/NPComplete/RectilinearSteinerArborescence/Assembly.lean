/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Positions

/-!
# Acceptance and occupancy for rectangular aligned sheets

For a rectangular, aligned sheet of width `w`, acceptance is equivalent to occupancy of the
square of side twice the margin for the terminals and budget constructed from its drawing.
Extraction reads signals at shared midpoints. Conversely, a permitted matching labeling supplies
fillings whose translated holes determine a supported signal.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Layout

open Footprint Diagram Logic

variable {A : Sheet} {w : ℕ} {p : Labels} {s : Signal}

private theorem agree {u v : Site} {b c : Port} {t : Signal}
    (h : b.isSome = c.isSome) (hb : ReadsAt s u b) (hc : ReadsAt t v c)
    (he : s u = t v) : b = c := by
  cases b with
  | none => cases c <;> simp_all
  | some x =>
    cases c with
    | none => contradiction
    | some y => exact congrArg some ((hb x rfl).symm.trans (he.trans (hc y rfl)))

private theorem match_of_read (ha : Aligned A) (hp : Permitted A p) (m : ℕ)
    (hr : ∀ i j, Receives (s ∘ (atIndex m (i, j)).atSite) (p i j) ∧
      Sends (s ∘ (atIndex m (i, j)).atSite) (p i j)) : Matches p := by
  have hf (i j) : Same (p i j) (Flat A i j) := same (hp i j)
  constructor
  · intro i
    by_contra hn
    have ht := (hf i 0).1.symm.trans (Option.isSome_iff_ne_none.mpr hn)
    rw [ha.west] at ht
    contradiction
  · intro j
    by_contra hn
    have ht := (hf 0 j).2.2.2.symm.trans (Option.isSome_iff_ne_none.mpr hn)
    rw [ha.north] at ht
    contradiction
  · intro i j
    exact agree ((hf i j).2.2.1.trans ((ha.horiz i j).trans (hf i (j+1)).1.symm))
      (hr i j).2.1 (hr i (j+1)).1.1 (congrArg s (touching_right m i j))
  · intro i j
    exact agree ((hf i j).2.1.trans ((ha.vert i j).trans (hf (i+1) j).2.2.2.symm))
      (hr i j).1.2 (hr (i+1) j).2.2 (congrArg s (touching_down m i j))

private theorem extract (h : Rect w A) (ha : Aligned A)
    (hok : Allowed s (draw w A)) : Accepts w A := by
  let m := margin w A.length
  have hw (i j : ℕ) : ∃ q ∈ choices (gate A i j),
      Receives (s ∘ (atIndex m (i, j)).atSite) q ∧ Sends (s ∘ (atIndex m (i, j)).atSite) q := by
    by_cases hi : i < A.length ∧ j < w
    · apply (unit_spec _).lower
      apply ((atIndex m (i, j)).carry_allowed _ _).mp
      intro b hb
      exact hok b (List.mem_flatMap.mpr ⟨(i,j), mem_indices.mpr hi, hb⟩)
    · rw [blank_at h (by omega : A.length ≤ i ∨ w ≤ j), blank_choices]
      exact ⟨_, List.mem_cons_self, by simp [Receives, Sends, ReadsAt, silent]⟩
  choose q hq hr using hw
  exact (matches_iff h).mpr ⟨q, hq, match_of_read ha hq m hr⟩

private abbrev Drawing := Index → Footprint

private def holes (w h m : ℕ) (F : Drawing) := (indices w h).flatMap fun ij =>
  (F ij).holes.map (atIndex m ij).atSite

private def occupation (w h m : ℕ) (F : Drawing) : Signal := fun z => !(holes w h m F).contains z

private theorem support {F : Drawing} (hm : Matches p)
    (hb : ∀ ij, Border (F ij) (p ij.1 ij.2)) (w h m : ℕ) :
    Supported (occupation w h m F) := by
  intro z hz
  simp only [occupation, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem] at hz ⊢
  by_contra! he
  obtain ⟨ij, hi, hl⟩ := List.mem_flatMap.mp he.1
  obtain ⟨kl, hk, hd⟩ := List.mem_flatMap.mp he.2
  obtain ⟨x, hx, hxe⟩ := List.mem_map.mp hl
  obtain ⟨y, hy, hye⟩ := List.mem_map.mp hd
  have hab : anchor (loc kl) + y = anchor (loc ij) + x + (1, -1) := by
    simp only [atIndex, shift, Frame.atSite, Bool.false_eq_true, ↓reduceIte, left, below,
      Prod.add_def, Prod.mk.injEq] at hxe hye ⊢
    omega
  have hw (ha : loc kl = east (loc ij)) : (p ij.1 ij.2).e = (p kl.1 kl.2).w := by
    have he : kl = (ij.1, ij.2 + 1) := by
      simp only [loc, east, Prod.mk.injEq] at ha
      apply Prod.ext <;> simp only <;> omega
    rw [he]
    exact hm.horiz _ _
  have hv (ha : loc ij = north (loc kl)) : (p kl.1 kl.2).n = (p ij.1 ij.2).s := by
    have he : kl = (ij.1 + 1, ij.2) := by
      simp only [loc, north, Prod.mk.injEq] at ha
      apply Prod.ext <;> simp only <;> omega
    rw [he]
    exact (hm.vert _ _).symm
  have hid (ha : loc ij = loc kl) : F ij = F kl := by
    apply congrArg F
    simp only [loc, Prod.mk.injEq] at ha
    apply Prod.ext <;> omega
  apply hz
  rcases support_glue (hb ij) (hb kl) hx hy hw hv hid hab with hl' | hr'
  · refine List.mem_flatMap.mpr ⟨ij, hi, List.mem_map.mpr ⟨_, hl', ?_⟩⟩
    simp only [atIndex, shift, Frame.atSite, Bool.false_eq_true, ↓reduceIte, left,
      Prod.add_def, Prod.mk.injEq] at hxe ⊢
    apply Prod.ext <;> simp only <;> omega
  · refine List.mem_flatMap.mpr ⟨kl, hk, List.mem_map.mpr ⟨_, hr', ?_⟩⟩
    simp only [atIndex, shift, Frame.atSite, Bool.false_eq_true, ↓reduceIte, below,
      Prod.add_def, Prod.mk.injEq] at hye ⊢
    apply Prod.ext <;> simp only <;> omega

private theorem read_occupation {F : Drawing} (hb : ∀ ij, Border (F ij) (p ij.1 ij.2))
    {ij : Index} {h : ℕ} (m : ℕ) (hi : ij ∈ indices w h) :
    Reads (occupation w h m F ∘ (atIndex m ij).atSite) (F ij) := by
  intro z hz
  simp only [Function.comp_apply, occupation, Bool.not_eq_true', ← Bool.not_eq_true,
    List.contains_iff_mem]
  apply not_congr
  constructor
  · intro hm
    obtain ⟨q, _, hq⟩ := List.mem_flatMap.mp hm
    obtain ⟨v, hv, he⟩ := List.mem_map.mp hq
    have hsame := uniquely_placed ((hb q).contains _ ((hb q).holes hv)) ((hb ij).contains _ hz) he
    subst q
    exact (atIndex m ij).inj he ▸ hv
  · intro hm
    exact List.mem_flatMap.mpr ⟨ij, hi, List.mem_map_of_mem hm⟩

private theorem exterior {F : Drawing} (hb : ∀ ij, Border (F ij) (p ij.1 ij.2))
    (he : ∀ ij, (F ij).sites = (cell A ij).flatMap Piece.cells) :
    Covers (occupation w A.length (margin w A.length) F)
      (ground (2 * margin w A.length) (draw w A)) := by
  intro z hz
  have hn := (List.mem_filter.mp hz).2
  rw [Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem, draw, List.flatMap_assoc] at hn
  simp only [occupation, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem]
  intro hm
  obtain ⟨ij, hi, hv⟩ := List.mem_flatMap.mp hm
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
  apply hn
  refine List.mem_flatMap.mpr ⟨ij, hi, ?_⟩
  rw [local_sites, ← he]
  exact List.mem_map_of_mem ((hb ij).holes hx)

private theorem supply (m : ℕ) (hm : Matches p)
    (ho : ∀ i j, Sends (s ∘ (atIndex m (i, j)).atSite) (p i j)) :
    ∀ i j, Receives (s ∘ (atIndex m (i, j)).atSite) (p i j) := by
  intro i j
  constructor
  · intro b he
    cases j with
    | zero => rw [hm.west] at he; contradiction
    | succ j =>
      rw [Function.comp_apply, ← touching_right]
      exact (ho i j).1 b ((hm.horiz i j).trans he)
  · intro b he
    exact (congrArg s (touching_down m i j)).trans ((ho (i+1) j).2 b ((hm.vert i j).symm.trans he))

/-- For a rectangular, aligned sheet of width `w`, acceptance at that width is equivalent to
occupancy within the budget of its drawing, with the drawing's terminals and side length twice
its margin. -/
theorem implementation (h : Rect w A) (ha : Aligned A) :
    let n := 2 * margin w A.length
    let L := draw w A
    Accepts w A ↔ Occupied n (terminals n L) (budget n L) := by
  have hd := placed h ha
  constructor
  · intro hs
    obtain ⟨q, hq, hm⟩ := (matches_iff h).mp hs
    have hw (ij : Index) := (unit_spec _).upper _ (hq ij.1 ij.2)
    choose F he hb hu using hw
    let d := margin w A.length
    let s := occupation w A.length d F
    have ho (i j : ℕ) : Sends (s ∘ (atIndex d (i,j)).atSite) (q i j) := by
      by_cases hi : i < A.length ∧ j < w
      · exact (hu (i,j) _ (read_occupation hb d (mem_indices.mpr hi))).1
      rw [outside h hq (by omega : A.length ≤ i ∨ w ≤ j)]
      simp [Sends, silent, ReadsAt]
    have hi := supply d hm ho
    have hf : Filled s (draw w A) := by
      intro b hmem
      obtain ⟨ij, hij, hb'⟩ := List.mem_flatMap.mp hmem
      have hh := (hu ij _ (read_occupation hb d hij)).2 (hi ij.1 ij.2)
      exact ((atIndex d ij).carry_filled _ _).mpr hh b hb'
    obtain ⟨hc, ht⟩ := (filled_iff s _).mp hf
    exact hd.realize s (support hm hb _ _ _) (exterior hb he) hc ht
  · intro ho
    obtain ⟨s, _, _, hok⟩ := hd.extract ho
    exact extract h ha hok

end MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerArborescence.Layout
