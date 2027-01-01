/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CubicTile.Fan
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Spine order and attachment slots

Each site has three consecutive slots in spine order. Splitting a common site
among its incidences must preserve the nesting of lower edges. Two neighbors on
one side give nested edges in reverse neighbor order. A neighbor on each side
gives disjoint edges because the earlier neighbor gets the earlier slot.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CubicTile

namespace Book

variable {odd neg : Bool} {v w u t : ℕ}

private theorem fan_piece (hw : w ∈ fan odd neg v) :
    v ∈ fan odd neg w ∧ ∃ p ∈ (lower odd).map Prod.snd, p = (v, w) ∨ p = (w, v) := by
  simp only [fan, List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq] at hw ⊢
  obtain ⟨⟨a, b⟩, ⟨hm, rfl⟩, rfl⟩ := hw
  obtain ⟨⟨e, p⟩, hp, he⟩ := List.mem_flatMap.mp hm
  have hh : p ∈ (lower odd).map Prod.snd :=
    List.mem_map.mpr ⟨(e, p), (List.mem_filter.mp hp).1, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  refine ⟨⟨(b, a), ⟨List.mem_flatMap.mpr ⟨(e, p), hp, ?_⟩, rfl⟩, rfl⟩,
    p, List.mem_map.mp hh, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rcases he with h | h
    · exact .inr (congrArg Prod.swap h)
    · exact .inl (congrArg Prod.swap h)
  · rcases he with h | h
    · exact .inl h.symm
    · exact .inr (congrArg Prod.swap h).symm

/-- Membership in the lower fan is symmetric. The two spine positions are
distinct and strictly below 469, for either parity and sign. -/
theorem fan_ends (hw : w ∈ fan odd neg v) :
    v ∈ fan odd neg w ∧ pos odd v < 469 ∧ pos odd w < 469 ∧ pos odd v ≠ pos odd w := by
  obtain ⟨hv, p, hp, hd⟩ := fan_piece hw
  have h := (lower_page odd).1 p hp
  refine ⟨hv, ?_⟩
  rcases hd with rfl | rfl <;> simp only [interval] at h <;> omega

/-- Position of a lower attachment within the list of triples of slots. -/
def anchor (odd neg : Bool) (v w : ℕ) := 3 * pos odd v + slot odd neg v w

/-- Every lower incidence lies in its site's triple of slots. -/
theorem anchor_bounds (hw : w ∈ fan odd neg v) :
    3 * pos odd v ≤ anchor odd neg v w ∧ anchor odd neg v w < 3 * pos odd v + 3 := by
  have h := slot_lt hw
  unfold capacity at h
  unfold anchor
  split at h <;> omega

private theorem anchor_before (hw : w ∈ fan odd neg v)
    (h : fanKey (pos odd v) (pos odd w) < fanKey (pos odd v) (pos odd u)) :
    anchor odd neg v w < anchor odd neg v u :=
  Nat.add_lt_add_left (slot_lt_slot hw h) _

/-- Among lower incidences of one book and sign, the position within the list of
triples determines both the site and its neighbor. -/
theorem anchor_inj (hw : w ∈ fan odd neg v) (ht : t ∈ fan odd neg u)
    (h : anchor odd neg v w = anchor odd neg u t) : v = u ∧ w = t := by
  have hvu := (pos_injective odd) (show pos odd v = pos odd u by
    have := anchor_bounds hw
    have := anchor_bounds ht
    omega)
  subst u
  have h₁ := (fan_ends hw).2.2.1
  have h₂ := (fan_ends ht).2.2.1
  refine ⟨rfl, pos_injective odd ?_⟩
  rcases lt_trichotomy (fanKey (pos odd v) (pos odd w)) (fanKey (pos odd v) (pos odd t))
    with hl | he | hl
  · exact ((anchor_before hw hl).ne h).elim
  · unfold fanKey at he
    split_ifs at he <;> omega
  · exact ((anchor_before ht hl).ne h.symm).elim

private theorem fan_interval (hw : w ∈ fan odd neg v) (h : pos odd v < pos odd w) :
    ∃ p ∈ (lower odd).map Prod.snd, interval odd p = (pos odd v, pos odd w) := by
  obtain ⟨_, p, hp, hd⟩ := fan_piece hw
  refine ⟨p, hp, ?_⟩
  rcases hd with rfl | rfl <;> simp [interval, h.le]

/-- Two lower pieces of the same book and sign, each oriented toward increasing
spine positions, cannot alternate after moving their ends to individual slots. -/
theorem anchor_nested (hw : w ∈ fan odd neg v) (ht : t ∈ fan odd neg u)
    (hp : pos odd v < pos odd w) (hq : pos odd u < pos odd t)
    (hl : anchor odd neg v w < anchor odd neg u t)
    (hm : anchor odd neg u t < anchor odd neg w v) :
    anchor odd neg t u ≤ anchor odd neg w v := by
  by_contra! hr
  obtain ⟨hv, _, hw', _⟩ := fan_ends hw
  obtain ⟨hu, _, ht', _⟩ := fan_ends ht
  have hvb := anchor_bounds hw
  have hwb := anchor_bounds hv
  have hub := anchor_bounds ht
  have htb := anchor_bounds hu
  by_cases he : pos odd v = pos odd u
  · obtain rfl := pos_injective odd he
    have hne : pos odd w ≠ pos odd t := fun h => hl.ne (by rw [pos_injective odd h])
    exact hl.not_ge (anchor_before ht (by unfold fanKey; split_ifs <;> omega)).le
  by_cases he' : pos odd u = pos odd w
  · obtain rfl := pos_injective odd he'
    exact hm.not_ge (anchor_before hv (by unfold fanKey; split_ifs <;> omega)).le
  by_cases he'' : pos odd w = pos odd t
  · obtain rfl := pos_injective odd he''
    exact hr.not_ge (anchor_before hu (by unfold fanKey; split_ifs; omega)).le
  obtain ⟨p, h₁, ep⟩ := fan_interval hw hp
  obtain ⟨q, h₂, eq⟩ := fan_interval ht hq
  have hh := (lower_page odd).2 p h₁ q h₂
  simp only [ep, eq] at hh
  omega

end Book

variable {m n : ℕ} {x y u v : Coord m n}

/-- Reverse the physical columns of the odd rows. -/
def reverseOdd (x : Coord m n) : Coord m n :=
  (x.1, if oddRow x then x.2.rev else x.2)

/-- Reversing columns in the odd rows twice restores the physical cell. -/
theorem reverseOdd_involutive :
    Function.Involutive (reverseOdd (m := m) (n := n)) := by
  intro x
  unfold reverseOdd oddRow
  dsimp
  split <;> simp

/-- The spine traverses each even row eastward and each odd row westward.
This composes column reversal with `finProdFinEquiv`. -/
def snake (m n : ℕ) : Coord m n ≃ Fin (m * n) :=
  (reverseOdd_involutive.toPerm reverseOdd).trans finProdFinEquiv

/-- Zero-based block number in spine order. -/
def rank (x : Coord m n) : ℕ := (snake m n x).val

/-- The block number from the physical row, column and parity, by
`finProdFinEquiv_apply_val` and `Fin.val_rev`. -/
theorem rank_eq (x : Coord m n) :
    rank x = n * x.1.val + if oddRow x then n - (x.2.val + 1) else x.2.val := by
  change (finProdFinEquiv (reverseOdd x)).val = _
  rw [finProdFinEquiv_apply_val, add_comm]
  unfold reverseOdd
  split <;> rfl

/-- Spine order puts a block in the half-open interval for its row. -/
theorem rank_bounds (x : Coord m n) :
    n * x.1.val ≤ rank x ∧ rank x < n * (x.1.val + 1) := by
  rw [rank_eq, Nat.mul_succ]
  split <;> omega

/-- The position determines the physical cell, by injectivity of `snake`. -/
theorem rank_injective : Function.Injective (rank (m := m) (n := n)) :=
  fun _ _ he => (snake m n).injective (Fin.ext he)

/-- The blocks on a horizontal seam are consecutive, with the western block
first exactly on even rows. -/
theorem East.ranks (he : East x y) :
    oddRow x = oddRow y ∧
    (if oddRow x then rank y + 1 = rank x else rank x + 1 = rank y) := by
  have h : oddRow x = oddRow y := by simp [oddRow, he.1]
  refine ⟨h, ?_⟩
  rw [rank_eq, rank_eq, h, he.1]
  have := he.2
  split <;> omega

/-- A lower row follows every block of the higher row. -/
theorem rank_lt_of_row_lt (h : x.1.val < y.1.val) : rank x < rank y :=
  (rank_bounds x).2.trans_le ((Nat.mul_le_mul_left n h).trans (rank_bounds y).1)

/-- Successive blocks down a column add to twice the row boundary minus one.
Their two rows have opposite parity. -/
theorem South.ranks (h : South x y) :
    rank x < rank y ∧ rank x + rank y + 1 = 2 * (n * y.1.val) ∧
      oddRow x = !oddRow y := by
  obtain ⟨hr, hc⟩ := h
  refine ⟨rank_lt_of_row_lt (by omega), ?_, ?_⟩
  · rw [rank_eq, rank_eq, ← hr, hc, Nat.mul_succ]
    unfold oddRow
    simp only [← hr, decide_eq_true_eq]
    split_ifs <;> omega
  · cases hx : oddRow x <;> cases hy : oddRow y <;> try rfl
    all_goals simp [oddRow] at hx hy; omega

/-- Vertical seams starting on rows of equal parity nest whenever a second
starting block lies strictly between the two blocks of the first seam. -/
theorem South.nested (h : South x y) (h' : South u v) (ho : oddRow x = oddRow u)
    (hl : rank x < rank u) (hm : rank u < rank y) : rank v < rank y := by
  have h₀ : x.1.val ≤ u.1.val := le_of_not_gt fun hg => hl.asymm (rank_lt_of_row_lt hg)
  have h₁ : u.1.val ≤ y.1.val := le_of_not_gt fun hg => hm.asymm (rank_lt_of_row_lt hg)
  have hr := h.1
  have hr' := h'.1
  have he : v.1.val = y.1.val := by
    simp only [oddRow, decide_eq_decide] at ho
    omega
  have := h.ranks.2.1
  have hsum := h'.ranks.2.1
  rw [he] at hsum
  omega

/-- Number a slot in the spine by placing 471 triples in each successive block. -/
def seat (x : Coord m n) (a : ℕ) := 1413 * rank x + a

/-- The first of two vertical slots on a page. Upper seams use the third slots
of sites at positions two and three. Lower seams use the first slots of the tails. -/
def vertical (upper : Bool) : ℕ := if upper then 8 else 1407

/-- Directed intercell links in increasing spine order. The two slots are reversed
at the destination of each seam. The upper page links horizontal neighbors and
the vertical pairs beginning in even rows. The lower page links the other pairs. -/
inductive Link : Bool → Coord m n → ℕ → Coord m n → ℕ → Prop
  | across {x y : Coord m n} {i : ℕ} (hr : x.1 = y.1) (h : rank x + 1 = rank y)
      (hi : i ≤ 1) : Link true x (14 + 3 * i) y (5 - 3 * i)
  | down {p : Bool} {x y : Coord m n} {i : ℕ} (h : South x y) (ho : oddRow x = !p)
      (hi : i ≤ 1) : Link p x (vertical p + 3 * i) y (vertical p + 3 - 3 * i)

variable {a b c d : ℕ} {p q : Bool}

/-- A slot number below 1413 and its cell are determined by the global seat. -/
theorem seat_inj (ha : a < 1413) (hb : b < 1413) (h : seat x a = seat y b) :
    x = y ∧ a = b := by
  unfold seat at h
  exact ⟨rank_injective (by omega), by omega⟩

/-- Every intercell link runs from a strictly earlier block to a later one
and has both slots below the block size. -/
theorem Link.bounds (h : Link p x a y b) : rank x < rank y ∧ a < 1413 ∧ b < 1413 := by
  cases h with
  | across => omega
  | down h => exact ⟨h.ranks.1, by unfold vertical; split <;> omega⟩

private theorem South.same_origin (h : South x y) (h' : South x v) : y = v := by
  obtain ⟨h₁, h₂⟩ := h
  obtain ⟨h₃, h₄⟩ := h'
  exact Prod.ext (Fin.ext (h₁.symm.trans h₃)) (h₂.symm.trans h₄)

private theorem South.same_target (h : South x y) (h' : South u y) : x = u := by
  obtain ⟨h₁, h₂⟩ := h
  obtain ⟨h₃, h₄⟩ := h'
  exact Prod.ext (Fin.ext (by omega)) (h₂.trans h₄.symm)

/-- A starting slot determines the page, destination and slot at the destination. -/
theorem Link.start_inj (h : Link p x a y b) (h' : Link q x a v d) :
    p = q ∧ y = v ∧ b = d := by
  generalize he : a = c at h'
  cases h with
  | across =>
    cases h' with
    | across => exact ⟨rfl, rank_injective (by omega), by omega⟩
    | down => unfold vertical at he; split at he <;> omega
  | down hs ho =>
    cases h' with
    | across => unfold vertical at he; split at he <;> omega
    | down hs' ho' =>
      have heq : p = q := by grind
      subst q
      exact ⟨rfl, hs.same_origin hs', by omega⟩

/-- An ending slot determines the page, origin and slot at the origin. -/
theorem Link.end_inj (h : Link p x a y b) (h' : Link q u c y b) :
    p = q ∧ x = u ∧ a = c := by
  generalize he : b = d at h'
  cases h with
  | across =>
    cases h' with
    | across => exact ⟨rfl, rank_injective (by omega), by omega⟩
    | down => unfold vertical at he; split at he <;> omega
  | down hs ho =>
    cases h' with
    | across => unfold vertical at he; split at he <;> omega
    | down hs' ho' =>
      have heq : p = q := by rw [hs.same_target hs'] at ho; grind
      subst q
      exact ⟨rfl, hs.same_target hs', by omega⟩

/-- No ending slot starts a link, even on the other page. -/
theorem Link.end_ne_start (h : Link p x a y b) (h' : Link q y c v d) : b ≠ c := by
  cases h with
  | across =>
    cases h' with
    | across => omega
    | down => unfold vertical; split <;> omega
  | down h ho =>
    have := h.ranks.2.2
    cases h' with
    | across => unfold vertical; split <;> omega
    | down h' ho' =>
      unfold vertical
      split_ifs <;> first | omega | grind

/-- Intercell links on the same page are disjoint or nested, including links
in the same pair of blocks. -/
theorem Link.nested (h : Link p x a y b) (h' : Link p u c v d)
    (hl : seat x a < seat u c) (hm : seat u c < seat y b) : seat v d ≤ seat y b := by
  unfold seat at *
  cases h with
  | across =>
    cases h' with
    | across => omega
    | down => simp only [vertical, ite_true] at *; omega
  | down h ho =>
    cases h' with
    | across => simp only [vertical, ite_true] at *; omega
    | down h' ho' =>
      have hb := h.ranks.1
      have hne : rank u ≠ rank y := by
        intro he
        have he' := rank_injective he
        have := h.ranks.2.2
        grind
      by_cases he : rank x = rank u
      · obtain rfl := rank_injective he
        obtain rfl := h.same_origin h'
        unfold vertical at *
        split_ifs at * <;> omega
      have hs := h.nested h' (ho.trans ho'.symm)
      unfold vertical at *
      split_ifs at * <;> have := hs (by omega) (by omega) <;> omega

/-- Allowed internal slot numbers on a page, from 20 through 1412 on the upper page and from
0 through 1406 on the lower page. -/
def InternalSlot (p : Bool) (i : ℕ) : Prop :=
  if p then 20 ≤ i ∧ i < 1413 else i < 1407

/-- On either page, both ends of a link lie outside every closed interval
whose ends are internal slots of a single block on that page. -/
theorem Link.outside (h : Link p x a y b) (u : Coord m n)
    (hc : InternalSlot p c) (hd : InternalSlot p d) :
    (seat x a < seat u c ∨ seat u d < seat x a) ∧
    (seat y b < seat u c ∨ seat u d < seat y b) := by
  unfold seat
  cases h with
  | across =>
    simp only [InternalSlot, ite_true] at hc hd
    omega
  | down =>
    cases p <;> simp [InternalSlot, vertical] at * <;> omega

end MetaMathlibExt.Complexity.NPComplete.CubicTile
