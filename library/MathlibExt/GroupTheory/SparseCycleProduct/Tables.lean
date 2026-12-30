/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SparseCycleProduct.Port
import Mathlib.Tactic.IntervalCases

/-!
# Small permutation triples for synchronized changes of cycle lengths

Each entry gives three rooted words, their complementary words, and an output.
We check the words for repeated letters, the three starting equations, the position
of the output, and the product on every letter. The three switch families cover
one, two, or three consecutive counters beginning at one or two with gaps at most three.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.SparseCycleProduct

/-- A product-one triple on `m + 1` letters with starts `x, y, z` linked by the three
permutations and one output `o` realizing the three prescribed steps. -/
def Tile (m : ℕ) (a b c : Step) : Prop :=
  ∃ (A B C : Equiv.Perm (Fin (m + 1))) (x y z o : Fin (m + 1)),
    A * B * C = 1 ∧ A y = x ∧ B z = y ∧ C x = z ∧
    Piece A x o m a ∧ Piece B y o m b ∧ Piece C z o m c

private def cycles {m : ℕ} (x : Fin (m + 1)) (l k : List (Fin (m + 1))) :=
  (x :: l).formPerm * k.formPerm

private theorem entry {m : ℕ} {a b c : Step} (x y z o : Fin (m + 1))
    (l r s t u v : List (Fin (m + 1)))
    (h : ((x :: l) ++ r).Nodup ∧ ((y :: s) ++ t).Nodup ∧ ((z :: u) ++ v).Nodup ∧
      a.fits m x o l r ∧ b.fits m y o s t ∧ c.fits m z o u v ∧
      cycles x l r y = x ∧ cycles y s t z = y ∧ cycles z u v x = z ∧
      ∀ i, cycles x l r (cycles y s t (cycles z u v i)) = i) : Tile m a b c := by
  obtain ⟨ha, hb, hc, h₁, h₂, h₃, hx, hy, hz, hp⟩ := h
  exact ⟨_, _, _, x, y, z, o, Equiv.Perm.ext hp, hx, hy, hz,
    ⟨l, r, ha, rfl, h₁⟩, ⟨s, t, hb, rfl, h₂⟩, ⟨u, v, hc, rfl, h₃⟩⟩

set_option maxRecDepth 4000

/-- All three marked cycles can grow by two. -/
theorem filler : Tile 2 .grow .grow .grow := by
  refine entry 2 1 0 0 [0, 1] [] [2, 0] [] [1, 2] [] ?_
  unfold Step.fits
  decide +kernel

/-- For each length from one through thirteen there is a tile setting aside a
cycle of that length in the first color and growing the other two. The cost
`m` lies between the given length and thirteen, inclusive. -/
theorem loose {s : ℕ} (hs : 1 ≤ s) (ht : s ≤ 13) :
    ∃ m, s ≤ m ∧ m ≤ 13 ∧ Tile m (.loose s) .grow .grow := by
  interval_cases s
  · refine ⟨1, by decide, by decide, entry 0 0 1 0 [] [1]
      [1] [] [0] [] ?_⟩
    unfold Step.fits
    decide +kernel
  · refine ⟨3, by decide, by decide, entry 2 0 3 0 [0] [1, 3]
      [1, 2, 3] [] [0, 1, 2] [] ?_⟩
    unfold Step.fits
    decide +kernel
  · refine ⟨3, by decide, by decide, entry 0 0 3 0 [] [1, 2, 3]
      [1, 2, 3] [] [1, 2, 0] [] ?_⟩
    unfold Step.fits
    decide +kernel
  · refine ⟨5, by decide, by decide, entry 2 0 5 0 [0] [1, 3, 4, 5]
      [1, 2, 3, 4, 5] [] [3, 0, 1, 4, 2] [] ?_⟩
    unfold Step.fits
    decide +kernel
  · refine ⟨5, by decide, by decide, entry 0 0 5 0 [] [1, 2, 3, 4, 5]
      [1, 2, 3, 4, 5] [] [3, 1, 4, 2, 0] [] ?_⟩
    unfold Step.fits
    decide +kernel
  · refine ⟨7, by decide, by decide, entry 2 0 7 0 [0] [1, 3, 4, 5, 6, 7]
      [1, 2, 3, 4, 5, 6, 7] [] [5, 3, 0, 1, 6, 4, 2] [] ?_⟩
    unfold Step.fits
    decide +kernel
  · refine ⟨7, by decide, by decide, entry 0 0 7 0 [] [1, 2, 3, 4, 5, 6, 7]
      [1, 2, 3, 4, 5, 6, 7] [] [5, 3, 1, 6, 4, 2, 0] [] ?_⟩
    unfold Step.fits
    decide +kernel
  · refine ⟨9, by decide, by decide, entry 2 0 9 0 [0] [1, 3, 4, 5, 6, 7, 8, 9]
      [1, 2, 3, 4, 5, 6, 7, 8, 9] [] [7, 5, 3, 0, 1, 8, 6, 4, 2] [] ?_⟩
    unfold Step.fits
    decide +kernel
  · refine ⟨9, by decide, by decide, entry 0 0 9 0 [] [1, 2, 3, 4, 5, 6, 7, 8, 9]
      [1, 2, 3, 4, 5, 6, 7, 8, 9] [] [7, 5, 3, 1, 8, 6, 4, 2, 0] [] ?_⟩
    unfold Step.fits
    decide +kernel
  · refine ⟨11, by decide, by decide, entry 2 0 11 0 [0] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11]
      [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] [] [9, 7, 5, 3, 0, 1, 10, 8, 6, 4, 2] [] ?_⟩
    unfold Step.fits
    decide +kernel
  · refine ⟨11, by decide, by decide, entry 0 0 11 0 [] [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
      [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] [] [9, 7, 5, 3, 1, 10, 8, 6, 4, 2, 0] [] ?_⟩
    unfold Step.fits
    decide +kernel
  · refine ⟨13, by decide, by decide, entry 2 0 13 0 [0] [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]
      [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]
      [] [11, 9, 7, 5, 3, 0, 1, 12, 10, 8, 6, 4, 2] [] ?_⟩
    unfold Step.fits
    decide +kernel
  · refine ⟨13, by decide, by decide, entry 0 0 13 0 [] [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]
      [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]
      [] [11, 9, 7, 5, 3, 1, 12, 10, 8, 6, 4, 2, 0] [] ?_⟩
    unfold Step.fits
    decide +kernel

/-- For a first counter of one or two, there is a tile switching the first color
and growing the other two with cost two or three more than the counter. -/
theorem switchOne {a : ℕ} (ha : 1 ≤ a) (hb : a ≤ 2) :
    ∃ m, a + 2 ≤ m ∧ m ≤ a + 3 ∧ Tile m (.turn a) .grow .grow := by
  interval_cases a
  · refine ⟨3, by decide, by decide, entry 3 2 0 0 [2] [0, 1]
      [1, 3, 0] [] [2, 1, 3] [] ?_⟩
    unfold Step.fits
    decide +kernel
  · refine ⟨5, by decide, by decide, entry 5 4 0 0 [3, 4] [0, 1, 2]
      [1, 2, 5, 3, 0] [] [1, 3, 2, 4, 5] [] ?_⟩
    unfold Step.fits
    decide +kernel

/-- For two counters beginning at one or two with gap zero through three, there
is a tile switching both and growing the third color with cost two or three
more than the larger counter. -/
theorem switchTwo {a g : ℕ} (ha : 1 ≤ a) (hb : a ≤ 2) (hg : g ≤ 3) :
    ∃ m, a + g + 2 ≤ m ∧ m ≤ a + g + 3 ∧ Tile m (.turn a) (.turn (a + g)) .grow := by
  interval_cases a <;> interval_cases g
  · refine ⟨4, by decide, by decide, entry 0 1 2 3 [1] [3, 4, 2]
      [2] [3, 4, 0] [3, 1, 4, 0] [] ?_⟩
    unfold Step.fits
    decide +kernel
  · refine ⟨4, by decide, by decide, entry 1 0 4 2 [0] [2, 3, 4]
      [3, 4] [2, 1] [0, 2, 3, 1] [] ?_⟩
    unfold Step.fits
    decide +kernel
  · refine ⟨6, by decide, by decide, entry 1 0 5 2 [0] [2, 3, 4, 5, 6]
      [6, 1, 5] [2, 3, 4] [3, 4, 2, 0, 6, 1] [] ?_⟩
    unfold Step.fits
    decide +kernel
  · refine ⟨6, by decide, by decide, entry 0 1 6 3 [1] [3, 4, 5, 6, 2]
      [5, 2, 4, 6] [3, 0] [1, 3, 5, 2, 4, 0] [] ?_⟩
    unfold Step.fits
    decide +kernel
  · refine ⟨4, by decide, by decide, entry 0 2 1 3 [1, 2] [3, 4]
      [4, 1] [3, 0] [3, 2, 4, 0] [] ?_⟩
    unfold Step.fits
    decide +kernel
  · refine ⟨6, by decide, by decide, entry 2 1 0 3 [0, 1] [3, 4, 5, 6]
      [2, 4, 0] [3, 5, 6] [1, 4, 6, 3, 5, 2] [] ?_⟩
    unfold Step.fits
    decide +kernel
  · refine ⟨6, by decide, by decide, entry 2 1 0 6 [0, 1] [6, 3, 4, 5]
      [3, 4, 5, 0] [6, 2] [6, 4, 1, 5, 3, 2] [] ?_⟩
    unfold Step.fits
    decide +kernel
  · refine ⟨8, by decide, by decide, entry 1 0 8 4 [2, 0] [4, 5, 6, 7, 8, 3]
      [5, 6, 3, 7, 8] [4, 1, 2] [3, 7, 5, 2, 4, 6, 0, 1] [] ?_⟩
    unfold Step.fits
    decide +kernel

/-- For three counters beginning at one or two with successive gaps zero through
three, there is a tile switching all three with cost at least two more than
the last counter and at most eleven. -/
theorem switchThree {a g h : ℕ} (ha : 1 ≤ a) (hb : a ≤ 2) (hg : g ≤ 3) (hh : h ≤ 3) :
    ∃ m, a + g + h + 2 ≤ m ∧ m ≤ 11 ∧
      Tile m (.turn a) (.turn (a + g)) (.turn (a + g + h)) := by
  interval_cases a <;> interval_cases g <;> interval_cases h
  · refine ⟨3, by decide, by decide, entry 3 2 0 1 [2] [1, 0]
      [0] [1, 3] [3] [1, 2] ?_⟩
    unfold Step.fits
    decide +kernel
  · refine ⟨5, by decide, by decide, entry 0 1 4 3 [1] [3, 4, 5, 2]
      [4] [3, 0, 5, 2] [2, 0] [3, 5, 1] ?_⟩
    unfold Step.fits
    decide +kernel
  · refine ⟨5, by decide, by decide, entry 1 0 2 3 [0] [3, 4, 5, 2]
      [2] [3, 1, 4, 5] [4, 5, 1] [3, 0] ?_⟩
    unfold Step.fits
    decide +kernel
  · refine ⟨7, by decide, by decide, entry 1 0 4 2 [0] [2, 3, 4, 5, 6, 7]
      [4] [2, 1, 6, 3, 5, 7] [6, 3, 7, 1] [2, 5, 0] ?_⟩
    unfold Step.fits
    decide +kernel
  · refine ⟨7, by decide, by decide, entry 1 0 5 3 [0] [3, 4, 5, 6, 7, 2]
      [2, 5] [3, 7, 4, 1, 6] [7, 1] [3, 0, 4, 6, 2] ?_⟩
    unfold Step.fits
    decide +kernel
  · refine ⟨5, by decide, by decide, entry 1 0 2 5 [0] [5, 2, 3, 4]
      [4, 2] [5, 1, 3] [3, 4, 1] [5, 0] ?_⟩
    unfold Step.fits
    decide +kernel
  · refine ⟨7, by decide, by decide, entry 1 0 7 3 [0] [3, 4, 5, 6, 7, 2]
      [5, 7] [3, 1, 4, 6, 2] [4, 2, 5, 1] [3, 6, 0] ?_⟩
    unfold Step.fits
    decide +kernel
  · refine ⟨7, by decide, by decide, entry 1 0 6 7 [0] [7, 2, 3, 4, 5, 6]
      [5, 6] [7, 4, 1, 2, 3] [0, 4, 2, 3, 1] [7, 5] ?_⟩
    unfold Step.fits
    decide +kernel
  · refine ⟨5, by decide, by decide, entry 1 0 3 5 [0] [5, 2, 3, 4]
      [4, 2, 3] [5, 1] [4, 2, 1] [5, 0] ?_⟩
    unfold Step.fits
    decide +kernel
  · refine ⟨7, by decide, by decide, entry 1 0 5 6 [0] [6, 7, 2, 3, 4, 5]
      [7, 2, 5] [6, 1, 3, 4] [3, 7, 4, 1] [6, 2, 0] ?_⟩
    unfold Step.fits
    decide +kernel
  · refine ⟨7, by decide, by decide, entry 0 1 2 7 [1] [7, 2, 3, 4, 5, 6]
      [6, 4, 2] [7, 0, 5, 3] [3, 4, 5, 6, 0] [7, 1] ?_⟩
    unfold Step.fits
    decide +kernel
  · refine ⟨9, by decide, by decide, entry 0 1 9 5 [1] [5, 6, 7, 8, 9, 2, 3, 4]
      [3, 6, 9] [5, 2, 7, 4, 8, 0] [4, 1, 8, 2, 6, 0] [5, 7, 3] ?_⟩
    unfold Step.fits
    decide +kernel
  · refine ⟨7, by decide, by decide, entry 1 0 7 6 [0] [6, 7, 2, 3, 4, 5]
      [5, 3, 1, 7] [6, 2, 4] [4, 5, 2, 1] [6, 0, 3] ?_⟩
    unfold Step.fits
    decide +kernel
  · refine ⟨7, by decide, by decide, entry 0 1 4 6 [1] [6, 7, 2, 3, 4, 5]
      [3, 5, 7, 4] [6, 2, 0] [1, 2, 5, 7, 0] [6, 3] ?_⟩
    unfold Step.fits
    decide +kernel
  · refine ⟨9, by decide, by decide, entry 0 1 2 4 [1] [4, 5, 6, 7, 8, 9, 2, 3]
      [8, 3, 0, 2] [4, 5, 9, 6, 7] [5, 7, 9, 1, 3, 0] [4, 8, 6] ?_⟩
    unfold Step.fits
    decide +kernel
  · refine ⟨9, by decide, by decide, entry 0 1 6 7 [1] [7, 8, 9, 2, 3, 4, 5, 6]
      [9, 0, 4, 6] [7, 3, 8, 2, 5] [2, 1, 9, 3, 8, 5, 0] [7, 4] ?_⟩
    unfold Step.fits
    decide +kernel
  · refine ⟨5, by decide, by decide, entry 3 5 0 1 [4, 5] [1, 2, 0]
      [2, 0] [1, 3, 4] [5, 3] [1, 2, 4] ?_⟩
    unfold Step.fits
    decide +kernel
  · refine ⟨7, by decide, by decide, entry 2 1 5 4 [0, 1] [4, 5, 6, 7, 3]
      [7, 5] [4, 6, 2, 0, 3] [3, 1, 2] [4, 0, 6, 7] ?_⟩
    unfold Step.fits
    decide +kernel
  · refine ⟨7, by decide, by decide, entry 1 0 3 6 [2, 0] [6, 7, 3, 4, 5]
      [1, 3] [6, 2, 5, 7, 4] [5, 7, 4, 1] [6, 2, 0] ?_⟩
    unfold Step.fits
    decide +kernel
  · refine ⟨7, by decide, by decide, entry 1 0 7 6 [2, 0] [6, 7, 3, 4, 5]
      [4, 7] [6, 1, 3, 2, 5] [5, 0, 3, 4, 1] [6, 2] ?_⟩
    unfold Step.fits
    decide +kernel
  · refine ⟨5, by decide, by decide, entry 1 0 4 3 [2, 0] [3, 4, 5]
      [5, 1, 4] [3, 2] [2, 5, 1] [3, 0] ?_⟩
    unfold Step.fits
    decide +kernel
  · refine ⟨7, by decide, by decide, entry 0 2 3 7 [1, 2] [7, 3, 4, 5, 6]
      [0, 5, 3] [7, 1, 6, 4] [4, 5, 6, 0] [7, 1, 2] ?_⟩
    unfold Step.fits
    decide +kernel
  · refine ⟨7, by decide, by decide, entry 1 0 3 7 [2, 0] [7, 3, 4, 5, 6]
      [6, 1, 3] [7, 2, 4, 5] [5, 2, 6, 4, 1] [7, 0] ?_⟩
    unfold Step.fits
    decide +kernel
  · refine ⟨9, by decide, by decide, entry 2 1 4 3 [0, 1] [3, 4, 5, 6, 7, 8, 9]
      [9, 0, 4] [3, 8, 2, 6, 7, 5] [5, 0, 8, 6, 7, 2] [3, 1, 9] ?_⟩
    unfold Step.fits
    decide +kernel
  · refine ⟨7, by decide, by decide, entry 0 2 1 5 [1, 2] [5, 6, 7, 3, 4]
      [4, 6, 3, 1] [5, 7, 0] [7, 4, 6, 0] [5, 2, 3] ?_⟩
    unfold Step.fits
    decide +kernel
  · refine ⟨7, by decide, by decide, entry 2 1 0 4 [0, 1] [4, 5, 6, 7, 3]
      [6, 3, 2, 0] [4, 5, 7] [3, 5, 7, 1, 2] [4, 6] ?_⟩
    unfold Step.fits
    decide +kernel
  · refine ⟨9, by decide, by decide, entry 0 2 4 3 [1, 2] [3, 4, 5, 6, 7, 8, 9]
      [8, 6, 0, 4] [3, 5, 1, 9, 7] [7, 8, 9, 2, 5, 0] [3, 1, 6] ?_⟩
    unfold Step.fits
    decide +kernel
  · refine ⟨9, by decide, by decide, entry 2 1 3 7 [0, 1] [7, 8, 9, 3, 4, 5, 6]
      [6, 9, 5, 3] [7, 0, 8, 2, 4] [6, 9, 0, 8, 4, 5, 2] [7, 1] ?_⟩
    unfold Step.fits
    decide +kernel
  · refine ⟨7, by decide, by decide, entry 2 1 0 4 [0, 1] [4, 5, 6, 7, 3]
      [7, 3, 2, 5, 0] [4, 6] [3, 1, 5, 6, 2] [4, 7] ?_⟩
    unfold Step.fits
    decide +kernel
  · refine ⟨9, by decide, by decide, entry 1 0 5 8 [2, 0] [8, 9, 3, 4, 5, 6, 7]
      [6, 9, 4, 7, 5] [8, 1, 2, 3] [9, 3, 6, 7, 0, 1] [8, 4, 2] ?_⟩
    unfold Step.fits
    decide +kernel
  · refine ⟨9, by decide, by decide, entry 0 2 4 6 [1, 2] [6, 7, 8, 9, 3, 4, 5]
      [8, 5, 1, 3, 4] [6, 7, 0, 9] [1, 7, 9, 2, 5, 3, 0] [6, 8] ?_⟩
    unfold Step.fits
    decide +kernel
  · refine ⟨11, by decide, by decide, entry 2 1 9 7 [0, 1] [7, 8, 9, 10, 11, 3, 4, 5, 6]
      [5, 8, 4, 6, 9] [7, 2, 10, 11, 0, 3] [5, 8, 3, 10, 6, 1, 11, 2] [7, 4, 0] ?_⟩
    unfold Step.fits
    decide +kernel

end MathlibExt.GroupTheory.SparseCycleProduct
