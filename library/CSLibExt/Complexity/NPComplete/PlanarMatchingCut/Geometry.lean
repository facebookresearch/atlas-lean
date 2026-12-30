/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.PlanarMatchingCut.Gadgets
import CSLibExt.Complexity.NPComplete.PlanarMatchingCut.Layout

/-!
# Straight-line drawing of the matching-cut graph

At a main column the rails have spacing three. In the intermediate column the
two auxiliary vertices lie one unit below and one unit above a rail. An exchange
uses the diagonals of height two, and only the changed rail is interrupted.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PlanarMatchingCut.Strips

open Slabs Piece MatchingCut

variable {m n i x y k : ℕ} {gs : List Gate} {p : Piece} {a b : Pt}

private def coord (n : ℕ) (d : Dot) : Pt :=
  let x := d.1
  let y := d.2
  if x ≤ width n then
    (2 * ((x / 3 : ℕ) : ℤ) + if x % 3 = 0 then 0 else 1,
     3 * (y : ℤ) + if x % 3 = 0 then 0 else if x % 3 = 1 then -1 else 1)
  else
    (if y / 2 % 2 = 0 then -1 - ((y % 2 : ℕ) : ℤ) else wall n + 1 + ((y % 2 : ℕ) : ℤ),
     12 * (((y / 2 : ℕ) : ℤ) + 1))

private theorem coord_inj {u v : Dot} (hu : Inside m n u) (hv : Inside m n v)
    (he : coord n u = coord n v) : u = v := by
  obtain ⟨ux, uy⟩ := u
  obtain ⟨vx, vy⟩ := v
  simp only [coord, width, wall] at he
  simp only [Inside, width] at hu hv
  split_ifs at he <;> simp only [Prod.mk.injEq] at he ⊢ <;> omega

private theorem coord_actual (n : ℕ) (u : Dot) : actual n (coord n u) := by
  obtain ⟨x, y⟩ := u
  simp only [coord, width, wall]
  have test (a b : ℤ) (h : (0 ≤ a ∧ a ≤ wall n → (a % 2 = 0 ↔ b % 3 = 0)))
      (h' : ¬(0 ≤ a ∧ a ≤ wall n) → b % 12 = 0) : actual n (a, b) := by
    unfold actual; split <;> first | apply h; assumption | apply h'; assumption
  split_ifs <;> apply test <;> unfold wall <;> omega

private def mark (gs : List Gate) : Marks := fun u v =>
  ∃ k, ∃ h : k < gs.length, ∃ i : ℕ, u = 4 * (k : ℤ) + 3 ∧ offset (mode gs[k] i) ≠ 0 ∧
    v = 3 * (4 * (i : ℤ) + (offset (mode gs[k] i) : ℤ))

private theorem mark_bounded {x y : ℤ} (h : mark gs x y) : 0 ≤ x ∧ x ≤ wall gs.length := by
  obtain ⟨k, hk, i, hx, _⟩ := h
  unfold wall; omega

private theorem no_idle {x y : ℤ} (hx : x % 4 = 1) : ¬mark gs x y := by
  rintro ⟨k, _, i, he, _⟩; omega

private theorem offset_le (o : Mode) : offset o ≤ 3 := by cases o <;> decide

private theorem mark_at (hk : k < gs.length) (j : ℕ) (hj : j ≤ 3) :
    mark gs (4 * (k : ℤ) + 3) (3 * ((4 * i + j : ℕ) : ℤ)) ↔ j ≠ 0 ∧ offset (mode gs[k] i) = j := by
  constructor
  · rintro ⟨l, hl, r, hx, ho, hy⟩
    obtain rfl : k = l := by omega
    have := offset_le (mode gs[k] r)
    obtain rfl : i = r := by omega
    omega
  · rintro ⟨hne, he⟩
    exact ⟨k, hk, i, rfl, by omega, by omega⟩

private abbrev ink (gs : List Gate) := layout gs.length (mark gs)
private abbrev Arc (gs : List Gate) (a b : Pt) := Span (ink gs) a b
private abbrev Seg (gs : List Gate) (u v : Dot) := Arc gs (coord gs.length u) (coord gs.length v)

private theorem basic_ray (ha : a.1 % 2 = 0) (hx : b.1 = a.1 + 1 ∨ b.1 = a.1 - 1)
    (hw : 0 ≤ b.1 ∧ b.1 ≤ wall gs.length) (hy : a.2 % 3 = 0)
    (hlo : a.2 - 2 ≤ b.2) (hhi : b.2 ≤ a.2 + 2) (hr : b.2 % 3 ≠ 0)
    (hp : b.2 = a.2 + 2 → mark gs b.1 a.2) (hn : b.2 = a.2 - 2 → ¬mark gs b.1 (a.2 - 3)) :
    Arc gs a b := by
  apply span_short
  change node _ _ ∧ node _ _ ∧ (bar _ _ _ ∨ ray _ _ _ _)
  refine ⟨⟨fun _ => hy, by omega⟩, ⟨by omega, by omega⟩, .inr ⟨ha, hx, ?_⟩⟩
  rw [ite_eq_left hw]
  exact ⟨hy, hlo, hhi, hp, hn⟩

private theorem horiz {r t : ℤ} (hx : r % 2 = 0) (hw : 0 ≤ r + 1 ∧ r + 1 ≤ wall gs.length)
    (hy : t % 3 = 0) (h : ¬mark gs (r + 1) t) : Arc gs (r, t) (r + 2, t) := by
  have h₁ : node (mark gs) (r, t) := by simp only [node]; omega
  have h₂ : node (mark gs) (r + 2, t) := by simp only [node]; omega
  have h₃ : node (mark gs) (r + 1, t) := ⟨fun _ => hy, fun _ _ => h⟩
  apply span_split (p := (r + 1, t))
  · change owns gs.length _ _ _
    simp [owns, hw]; omega
  · dsimp; omega
  · dsimp; omega
  · refine ⟨h₁, h₃, .inr ?_⟩
    change ray _ _ _ _
    simp [ray, innerRay, hw, hx, hy]; omega
  · refine ⟨h₂, h₃, .inr ?_⟩
    change ray _ _ _ _
    simp [ray, innerRay, hw, hx, hy]; omega

private theorem vert {r t : ℤ} (hx : r % 2 = 0) (hy : t % 3 = 0) : Arc gs (r, t) (r, t + 3) := by
  apply span_short
  change node _ _ ∧ node _ _ ∧ (bar _ _ _ ∨ ray _ _ _ _)
  simp [node, bar, hx, hy]

private theorem mid {r t : ℤ} (hx : r % 2 = 1) (hy : t % 3 = 0) (h : mark gs r t) :
    Arc gs (r, t - 1) (r, t + 1) := by
  apply span_short
  change node _ _ ∧ node _ _ ∧ (bar _ _ _ ∨ ray _ _ _ _)
  simp only [node, bar, sub_add_cancel]
  exact ⟨by omega, by omega, .inl ⟨trivial, .inr ⟨hx, by omega, by omega, h⟩⟩⟩

private def Draw (gs : List Gate) : Piece → Prop
  | tri a b c => Seg gs a b ∧ Seg gs b c ∧ Seg gs a c
  | path a b c => Seg gs a b ∧ Seg gs b c
  | quad a b c d => Seg gs b a ∧ Seg gs b c ∧ Seg gs d c ∧ Seg gs d a

private theorem wire {b : Bool} (hx : x % 3 = 0) (hw : x + 3 ≤ width gs.length)
    (h : mark gs (2 * ((x / 3 : ℕ) : ℤ) + 1) (3 * (y : ℤ)) ↔ b = true) (hp : p ∈ drawWire x y b) :
    Draw gs p := by
  let r : ℤ := 2 * ((x / 3 : ℕ) : ℤ)
  let t : ℤ := 3 * (y : ℤ)
  change mark gs (r + 1) t ↔ _ at h
  unfold width at hw
  have hr : r % 2 = 0 := by unfold r; omega
  have ht : t % 3 = 0 := by unfold t; omega
  have hs : 0 ≤ r + 1 ∧ r + 1 ≤ wall gs.length := by unfold wall r; omega
  have h0 : coord gs.length (x, y) = (r, t) := by
    simp only [coord, width, r, t]; split_ifs <;> apply Prod.ext <;> dsimp <;> omega
  have h1 : coord gs.length (x + 1, y) = (r + 1, t - 1) := by
    simp only [coord, width, r, t]; split_ifs <;> apply Prod.ext <;> dsimp <;> omega
  have h2 : coord gs.length (x + 2, y) = (r + 1, t + 1) := by
    simp only [coord, width, r, t]; split_ifs <;> apply Prod.ext <;> dsimp <;> omega
  have h3 : coord gs.length (x + 3, y) = (r + 2, t) := by
    simp only [coord, width, r, t]; split_ifs <;> apply Prod.ext <;> dsimp <;> omega
  cases b
  · simp only [drawWire, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
      List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp only [Draw, Seg, h0, h1, h2, h3] <;>
      refine ⟨?_, Span.flip ?_, horiz hr hs ht (by simp [h])⟩ <;>
      apply basic_ray <;> dsimp <;> omega
  · simp only [drawWire, ↓reduceIte, List.mem_singleton] at hp
    subst p
    simp only [Draw, Seg, h0, h1, h2]
    refine ⟨?_, mid (by omega) ht (h.mpr rfl), ?_⟩ <;> apply basic_ray <;> dsimp <;> omega

private theorem along (hx : x % 3 = 0) (hw : x ≤ width gs.length) (y : ℕ) :
    Seg gs (x, y) (x, y + 1) := by
  simp only [Seg, coord, ite_eq_left hw, hx, ↓reduceIte, add_zero]
  rw [show 3 * ((y + 1 : ℕ) : ℤ) = 3 * (y : ℤ) + 3 by omega]
  exact vert (by omega) (by omega)

private theorem switch_draw (hk : k < gs.length) (hy : 0 < y)
    (hm : mark gs (4 * (k : ℤ) + 3) (3 * (y : ℤ)))
    (hl : ¬mark gs (4 * (k : ℤ) + 3) (3 * (y : ℤ) - 3)) (b : Bool) :
    Draw gs (switchAt (6 * k + 3) y b) := by
  cases b
  · change Seg gs (6 * k + 6, y - 1) (6 * k + 6, y) ∧ Seg gs (6 * k + 6, y) (6 * k + 6, y + 1)
    have hv := along (gs := gs) (x := 6 * k + 6) (by omega) (by unfold width; omega)
    exact ⟨by simpa [Nat.sub_add_cancel hy] using hv (y - 1), hv y⟩
  · have h3 : coord gs.length (6 * k + 3, y) = (4 * (k : ℤ) + 2, 3 * (y : ℤ)) := by
      simp only [coord, width]; split_ifs <;> apply Prod.ext <;> dsimp <;> omega
    have h4 : coord gs.length (6 * k + 4, y + 1) = (4 * (k : ℤ) + 3, 3 * (y : ℤ) + 2) := by
      simp only [coord, width]; split_ifs <;> apply Prod.ext <;> dsimp <;> omega
    have h5 : coord gs.length (6 * k + 5, y - 1) = (4 * (k : ℤ) + 3, 3 * (y : ℤ) - 2) := by
      simp only [coord, width]; split_ifs <;> apply Prod.ext <;> dsimp <;> omega
    have h6 : coord gs.length (6 * k + 6, y) = (4 * (k : ℤ) + 4, 3 * (y : ℤ)) := by
      simp only [coord, width]; split_ifs <;> apply Prod.ext <;> dsimp <;> omega
    have := mark_bounded hm
    change Draw gs (.quad (6 * k + 5, y - 1) (6 * k + 3, y) (6 * k + 4, y + 1) (6 * k + 6, y))
    simp only [Draw, Seg, h3, h4, h5, h6]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> apply basic_ray <;> dsimp <;>
      first | omega | exact fun _ => hl | exact fun _ => hm

private theorem cell_draw (hk : k < gs.length) (hp : p ∈ cell (6 * k + 3) i (mode gs[k] i)) :
    Draw gs p := by
  have hw (j : ℕ) (hj : 0 < j) (hj' : j ≤ 3)
      (h : p ∈ drawWire (6 * k + 3) (4 * i + j) (offset (mode gs[k] i) == j)) : Draw gs p := by
    refine wire (by omega) (by unfold width; omega) ?_ h
    rw [show 2 * (((6 * k + 3) / 3 : ℕ) : ℤ) + 1 = 4 * (k : ℤ) + 3 by omega, mark_at hk j hj']
    simp [hj.ne']
  simp only [cell, List.mem_append] at hp
  rcases hp with ((h | h)|h)|h
  · exact hw 1 (by decide) (by decide) h
  · exact hw 2 (by decide) (by decide) h
  · exact hw 3 (by decide) (by decide) h
  · split at h
    · contradiction
    · rename_i he
      simp only [List.mem_singleton] at h
      subst p
      have ho : offset (mode gs[k] i) ≠ 0 := by
        generalize mode gs[k] i = o at *
        cases o <;> first | decide | contradiction
      have hle := offset_le (mode gs[k] i)
      refine switch_draw hk (by omega) ((mark_at hk _ hle).mpr ⟨ho, rfl⟩) ?_ _
      rw [show 3 * ((4 * i + offset (mode gs[k] i) : ℕ) : ℤ) - 3 =
          3 * ((4 * i + (offset (mode gs[k] i) - 1) : ℕ) : ℤ) by omega,
        mark_at hk _ (by omega)]
      omega

private theorem idle_draw (hx : x % 6 = 0) (hw : x + 3 ≤ width gs.length)
    (hp : p ∈ idle m x) : Draw gs p := by
  obtain ⟨y, _, hp⟩ := mem_idle.mp hp
  exact wire (by omega) hw ⟨fun h => (no_idle (by omega) h).elim, by simp⟩ hp

private theorem stage_draw (hk : k < gs.length) (hp : p ∈ stage m k gs[k]) : Draw gs p := by
  rcases mem_stage.mp hp with ⟨i, hi, h⟩ | ⟨i, hi, h⟩ | ⟨_, i, _, rfl⟩ | h
  · refine wire (by omega) (by unfold width; omega) ?_ h
    rw [show 2 * (((6 * k + 3) / 3 : ℕ) : ℤ) + 1 = 4 * (k : ℤ) + 3 by omega]
    simpa using (mark_at (i := i) hk 0 (by decide))
  · exact cell_draw hk h
  · exact ⟨along (by omega) (by unfold width; omega) _, along (by omega) (by unfold width; omega) _⟩
  · exact idle_draw (by omega) (by unfold width; omega) h

private theorem coord_end (n j : ℕ) : coord n (width n, j) = (wall n, 3 * (j : ℤ)) := by
  simp only [coord, le_refl, ↓reduceIte, width, wall]
  split_ifs <;> apply Prod.ext <;> dsimp <;> omega

private theorem coord_prev (n j : ℕ) :
    coord n (width n - 1, j) = (wall n - 1, 3 * (j : ℤ) + 1) := by
  simp only [coord, Nat.sub_le, ↓reduceIte, width, wall]
  split_ifs <;> apply Prod.ext <;> dsimp <;> omega

private theorem left_pin (gs : List Gate) (y : ℕ) : Draw gs (.tri (0, y) (2, y) (0, y + 1)) := by
    have hl (j : ℕ) : coord gs.length (0, j) = (0, 3 * (j : ℤ)) := by simp [coord]
    have hr : coord gs.length (2, y) = (1, 3 * (y : ℤ) + 1) := by
      simp [coord, width, show 2 ≤ 6 * gs.length + 3 by omega]
    refine ⟨?_, Span.flip ?_, along (by decide) (by omega) y⟩ <;>
      simp only [Seg, hl, hr] <;> apply basic_ray <;> dsimp <;>
      first | omega | unfold wall; omega | exact fun _ => no_idle (by omega)

private theorem right_pin (gs : List Gate) (y : ℕ) :
    Draw gs (.tri (width gs.length, y) (width gs.length - 1, y)
      (width gs.length, y + 1)) := by
    refine ⟨?_, Span.flip ?_, along (by unfold width; omega) le_rfl y⟩ <;>
      simp only [Seg, coord_end, coord_prev] <;> apply basic_ray <;> dsimp <;>
      first | omega | unfold wall; omega | exact fun _ => no_idle (by unfold wall; omega)

private theorem pin_draw (hp : p ∈ pins gs.length i) : Draw gs p := by
  simp only [pins, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact left_pin gs (4 * i + 1)
  · exact left_pin gs (4 * i + 2)
  · exact left_pin gs (4 * i + 3)
  · exact right_pin gs (4 * i)
  · exact right_pin gs (4 * i + 1)
  · exact right_pin gs (4 * i + 2)

private theorem outside {r t h : ℤ} (hc : centre gs.length r h) (hr : t = 0 ∨ t = wall gs.length)
    (ht : r = t + 1 ∨ r = t - 1) {y : ℤ} (hy : y = h - 12 ∨ y = h + 12) :
    Arc gs (t, y) (r, h) ∧ Arc gs (r, h) (2 * r - t, h) ∧ Arc gs (t, y) (2 * r - t, h) := by
  have hw : 0 < wall gs.length := by unfold wall; omega
  have h₀ : ¬(0 ≤ r ∧ r ≤ wall gs.length) := by unfold centre at hc; omega
  have h₁ : t % 2 = 0 := by unfold wall at hr; omega
  have h₂ : 2 * r - t = -2 ∨ 2 * r - t = wall gs.length + 2 := by omega
  have h₃ : h % 3 = 0 := by unfold centre at hc; omega
  have out (x v u : ℤ) (hx : x % 2 = 0) (hxu : r = x + 1 ∨ r = x - 1)
      (hv : v % 3 = 0) (ha : outerRay gs.length (x, v) (r, u)) :
      Short (ink gs).toRules (x, v) (r, u) := by
    change node _ _ ∧ node _ _ ∧ (bar _ _ _ ∨ ray _ _ _ _)
    refine ⟨⟨fun _ => hv, by dsimp; omega⟩,
      ⟨by dsimp; omega, fun _ _ hs => h₀ (mark_bounded hs)⟩, .inr ⟨hx, hxu, ?_⟩⟩
    simpa only [ite_eq_right h₀] using ha
  have ha := out t y h h₁ ht (by omega) ⟨h, hc, .inr ⟨hr, by dsimp; omega⟩⟩
  have hb := out (2 * r - t) h h (by omega) (by omega) h₃ ⟨h, hc, .inl ⟨h₂, rfl, by dsimp; omega⟩⟩
  refine ⟨span_short ha, (span_short hb).flip, ?_⟩
  let u := (y + h) / 2
  have hu : u = h - 6 ∧ y = h - 12 ∨ u = h + 6 ∧ y = h + 12 := by unfold u; omega
  refine span_split (p := (r, u)) ?_ (by dsimp; omega) (by dsimp; omega) ?_ ?_
  · change owns _ _ _ _
    simp only [owns, ite_eq_right h₀]
    exact ⟨hc, hr, by omega, by omega, by omega, by omega⟩
  · exact out t y u h₁ ht (by omega) ⟨h, hc, .inr ⟨hr, by dsimp; omega⟩⟩
  · exact out (2 * r - t) h u (by omega) (by omega) h₃ ⟨h, hc, .inl ⟨h₂, rfl, by dsimp; omega⟩⟩

private theorem cap_draw (hp : p ∈ cap gs.length i) : Draw gs p := by
  let r : ℤ := if i % 2 = 0 then -1 else wall gs.length + 1
  let t : ℤ := if i % 2 = 0 then 0 else wall gs.length
  let h : ℤ := 12 * ((i : ℤ) + 1)
  have hc : centre gs.length r h := by unfold centre r h; split <;> omega
  have hr : t = 0 ∨ t = wall gs.length := by unfold t; split <;> omega
  have ht : r = t + 1 ∨ r = t - 1 := by unfold r t; split <;> omega
  have hd (j : ℕ) : coord gs.length (capSide gs.length i, j) = (t, 3 * (j : ℤ)) := by
    by_cases he : i % 2 = 0
    · simp [capSide, he, t, coord]
    · simpa [capSide, he, t] using coord_end gs.length j
  have h₁ : coord gs.length (width gs.length + 1, 2 * i) = (r, h) := by
    simp only [coord, r, h]; split_ifs <;> apply Prod.ext <;> dsimp <;> omega
  have h₂ : coord gs.length (width gs.length + 1, 2 * i + 1) = (2 * r - t, h) := by
    simp only [coord, r, t, h]; split_ifs <;> apply Prod.ext <;> dsimp <;> omega
  simp only [cap, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> simp only [Draw, Seg, hd, h₁, h₂] <;>
    exact outside hc hr ht (by unfold h; omega)

private theorem draw (hp : p ∈ pieces m gs) : Draw gs p := by
  rcases mem_pieces.mp hp with hp|⟨k, hk, hp⟩|⟨i, _, hp⟩|⟨i, _, hp⟩
  · exact idle_draw (by decide) (by unfold width; omega) hp
  · exact stage_draw hk hp
  · exact pin_draw hp
  · exact cap_draw hp

private theorem drawn_edge {u v : Dot} (hd : Draw gs p) (he : (u, v) ∈ edges p) : Seg gs u v := by
  cases p with
  | tri a b c =>
    simp only [edges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at he
    rcases he with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
    · exact hd.1
    · exact hd.2.1
    · exact hd.2.2.flip
  | path a b c =>
    simp only [edges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at he
    rcases he with ⟨rfl, rfl⟩|⟨rfl, rfl⟩
    · exact hd.1
    · exact hd.2
  | quad a b c d =>
    simp only [edges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at he
    rcases he with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
    · exact hd.1.flip
    · exact hd.2.1
    · exact hd.2.2.1.flip
    · exact hd.2.2.2

public theorem boardGraph_planar (m : ℕ) (gs : List Gate) :
    (Graph (boardGraph m gs)).IsPlanar := by
  let pos := fun a : Idx m gs => coord gs.length (point m a)
  have inj : Function.Injective pos := by
    intro a b h
    have he := coord_inj (point_inside a.isLt) (point_inside b.isLt) h
    exact Fin.ext (by simpa only [number_point] using congrArg (number m) he)
  have arc {a b : Idx m gs} (h : (Graph (boardGraph m gs)).Adj a b) : Arc gs (pos a) (pos b) := by
    obtain ⟨_, p, hp, h | h⟩ := board_adj.mp h
    · exact drawn_edge (draw hp) h
    · exact (drawn_edge (draw hp) h).flip
  refine .inr ⟨realPt ∘ pos, realPt_inj.comp inj, fun _ _ h => (realPt_inj.comp inj).ne h.ne, ?_⟩
  intro a b c d hab hcd hne z hz
  have hn : ¬same (pos a) (pos b) (pos c) (pos d) := by
    rintro (⟨h, k⟩|⟨h, k⟩)
    · exact hne (by rw [inj h, inj k])
    · exact hne (by rw [inj h, inj k, Set.pair_comm])
  have act (u : Idx m gs) : (ink gs).actual (pos u) := coord_actual _ _
  obtain ⟨u, rfl, ha, hb⟩ := span_meet (arc hab) (arc hcd) (act a) (act b) (act c) (act d)
    hn hz.1 hz.2
  exact ⟨ha.imp (congrArg realPt) (congrArg realPt), hb.imp (congrArg realPt) (congrArg realPt)⟩

end MetaMathlibExt.Complexity.NPComplete.PlanarMatchingCut.Strips
