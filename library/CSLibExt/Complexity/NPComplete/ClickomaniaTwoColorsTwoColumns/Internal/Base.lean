/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumns.Internal.Groups

/-!
# The checkerboard base of a two-column board

Both columns start with a checkerboard, `alt w k hL` on the left (white at the bottom) and `alt k
w hR` on the right (red at the bottom), with `|hL - hR| ≤ 1`. A tile below the top of its prefix
touches no tile of its color, and when one top is higher than the other, the lower one can only
be reached through the tile above it.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumns.Internal

open MetaMathlibExt.Complexity.NPComplete.Clickomania

/- The checkerboard column of height `h`: `x` in the even rows, `y` in the odd rows. -/
def alt (x y h : ℕ) : List ℕ := (List.range h).map fun r => if r % 2 = 0 then x else y

theorem alt_length (x y h : ℕ) : (alt x y h).length = h := by simp [alt]

theorem alt_getElem? {x y h r : ℕ} (hr : r < h) :
    (alt x y h)[r]? = some (if r % 2 = 0 then x else y) := by
  simp [alt, hr]

theorem alt_succ (x y h : ℕ) : alt x y (h + 1) = alt x y h ++ [if h % 2 = 0 then x else y] := by
  simp [alt, List.range_succ]

theorem alt_append_getElem? {x y h r : ℕ} (X : List ℕ) (hr : r < h) :
    (alt x y h ++ X)[r]? = some (if r % 2 = 0 then x else y) := by
  rw [List.getElem?_append_left (by rw [alt_length]; exact hr), alt_getElem? hr]

section Step

variable {w k : ℕ} {hL hR : ℕ} {X Y : List ℕ}

/- In a base with heights differing by at most one, a tile of the left prefix below its top has
no neighbor of its color. -/
theorem left_isolated (hwk : w ≠ k) (hd : hL ≤ hR + 1) {r : ℕ} (hr : r + 1 < hL) (q : ℕ × ℕ) :
    ¬ SameColorAdj [alt w k hL ++ X, alt k w hR ++ Y] (0, r) q := by
  rintro ⟨-, he, hadj⟩
  obtain ⟨c, s⟩ := q
  rw [colorAt_two_zero, alt_append_getElem? X (by omega)] at he
  simp only at hadj
  rcases hadj with ⟨rfl, hs | hs⟩ | ⟨rfl, hc | hc⟩
  · rw [colorAt_two_zero, alt_append_getElem? X (by omega)] at he
    simp only [Option.some.injEq] at he
    split_ifs at he <;> omega
  · rw [colorAt_two_zero, alt_append_getElem? X (by omega)] at he
    simp only [Option.some.injEq] at he
    split_ifs at he <;> omega
  · obtain rfl : c = 1 := by omega
    rw [colorAt_two_one, alt_append_getElem? Y (by omega)] at he
    simp only [Option.some.injEq] at he
    split_ifs at he <;> first | exact hwk he | exact hwk he.symm
  · omega

/- In a base with heights differing by at most one, a tile of the right prefix below its top has
no neighbor of its color. -/
theorem right_isolated (hwk : w ≠ k) (hd : hR ≤ hL + 1) {r : ℕ} (hr : r + 1 < hR) (q : ℕ × ℕ) :
    ¬ SameColorAdj [alt w k hL ++ X, alt k w hR ++ Y] (1, r) q := by
  rintro ⟨-, he, hadj⟩
  obtain ⟨c, s⟩ := q
  rw [colorAt_two_one, alt_append_getElem? Y (by omega)] at he
  simp only at hadj
  rcases hadj with ⟨rfl, hs | hs⟩ | ⟨rfl, hc | hc⟩
  · rw [colorAt_two_one, alt_append_getElem? Y (by omega)] at he
    simp only [Option.some.injEq] at he
    split_ifs at he <;> omega
  · rw [colorAt_two_one, alt_append_getElem? Y (by omega)] at he
    simp only [Option.some.injEq] at he
    split_ifs at he <;> omega
  · rcases c with _ | _ | c
    · omega
    · omega
    · simp [colorAt] at he
  · obtain rfl : c = 0 := by omega
    rw [colorAt_two_zero, alt_append_getElem? X (by omega)] at he
    simp only [Option.some.injEq] at he
    split_ifs at he <;> first | exact hwk he | exact hwk he.symm

/- A tile with no neighbor of its color lies in no group with another tile. -/
theorem not_inGroup_of_isolated {B : Board} {p b : ℕ × ℕ} (hb : ∀ q, ¬ SameColorAdj B b q)
    (hp : ∃ q, q ≠ p ∧ InGroup B p q) : ¬ InGroup B p b := by
  intro h
  rcases Relation.ReflTransGen.cases_head (inGroup_symm h) with rfl | ⟨r, hr, -⟩
  · obtain ⟨q, hq, hpq⟩ := hp
    rcases Relation.ReflTransGen.cases_head hpq with rfl | ⟨r, hr, -⟩
    · exact hq rfl
    · exact hb r hr
  · exact hb r hr

/- A tile in the group of another tile, with a group of at least two tiles, has a neighbor of
its color. -/
theorem exists_adj_of_inGroup {B : Board} {p b : ℕ × ℕ} (hp : ∃ q, q ≠ p ∧ InGroup B p q)
    (h : InGroup B p b) : ∃ q, SameColorAdj B b q ∧ InGroup B p q := by
  by_contra hno
  push Not at hno
  rcases Relation.ReflTransGen.cases_head (inGroup_symm h) with rfl | ⟨r, hr, hrp⟩
  · obtain ⟨q, hq, hpq⟩ := hp
    rcases Relation.ReflTransGen.cases_head hpq with rfl | ⟨r, hr, hrq⟩
    · exact hq rfl
    · exact hno r hr (.single hr)
  · exact hno r hr (inGroup_symm hrp)

/- Two tiles in one group have the same color. -/
theorem colorAt_eq_of_inGroup {B : Board} {p q : ℕ × ℕ} (h : InGroup B p q) :
    colorAt B q = colorAt B p := by
  induction h with
  | refl => rfl
  | tail _ hbc ih => exact hbc.2.1.symm.trans ih

/- With the right prefix one higher, a neighbor of the left top with its color is the tile above
it. -/
theorem left_top_adj (hwk : w ≠ k) (hd : hR = hL + 1) (h0 : 0 < hL) {q : ℕ × ℕ}
    (h : SameColorAdj [alt w k hL ++ X, alt k w hR ++ Y] (0, hL - 1) q) : q = (0, hL) := by
  obtain ⟨c, s⟩ := q
  have hs := h
  obtain ⟨-, he, hadj⟩ := h
  simp only at hadj
  rcases hadj with ⟨rfl, hs' | hs'⟩ | ⟨rfl, hc | hc⟩
  · ext <;> simp; omega
  · rw [colorAt_two_zero, alt_append_getElem? X (by omega), colorAt_two_zero,
      alt_append_getElem? X (by omega)] at he
    simp only [Option.some.injEq] at he
    split_ifs at he <;> omega
  · obtain rfl : c = 1 := by omega
    exact absurd ((show InGroup _ (0, hL - 1) (1, hL - 1) from .single hs) |> fun _ =>
      (right_isolated (X := X) (Y := Y) (hL := hL) hwk (by omega) (r := hL - 1) (by omega)
        (0, hL - 1) ⟨by rw [← he]; exact hs.1, he.symm, .inr ⟨rfl, .inr rfl⟩⟩)) id
  · omega

/- With the left prefix one higher, a neighbor of the right top with its color is the tile above
it. -/
theorem right_top_adj (hwk : w ≠ k) (hd : hL = hR + 1) (h0 : 0 < hR) {q : ℕ × ℕ}
    (h : SameColorAdj [alt w k hL ++ X, alt k w hR ++ Y] (1, hR - 1) q) : q = (1, hR) := by
  obtain ⟨c, s⟩ := q
  obtain ⟨hs0, he, hadj⟩ := h
  simp only at hadj
  rcases hadj with ⟨rfl, hs' | hs'⟩ | ⟨rfl, hc | hc⟩
  · ext <;> simp; omega
  · rw [colorAt_two_one, alt_append_getElem? Y (by omega), colorAt_two_one,
      alt_append_getElem? Y (by omega)] at he
    simp only [Option.some.injEq] at he
    split_ifs at he <;> omega
  · exfalso
    obtain rfl : c = 0 + 2 := by omega
    rw [colorAt_two_ge] at he
    rw [he] at hs0
    exact absurd hs0 (by simp)
  · obtain rfl : c = 0 := by omega
    exact absurd (left_isolated (X := X) (Y := Y) (hR := hR) hwk (by omega) (r := hR - 1)
      (by omega) (1, hR - 1) ⟨by rw [← he]; exact hs0, he.symm, .inr ⟨rfl, .inl rfl⟩⟩) id

end Step

end MetaMathlibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumns.Internal
