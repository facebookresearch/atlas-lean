/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.FiveCellsDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.PadDense
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import CSLibExt.Computability.Complexity.SatVerifierTM
import Mathlib.Data.Nat.Pairing

/-!
# SAT reduces to FIVE CELLS

This module proves `satDec_polyManyOneRed_fiveCells`: SAT has a polynomial-time many-one reduction
to FIVE CELLS. The reduction is derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FiveCells

-- Reduction overview (derived here). SAT first reduces to dense CNF-SAT, and `padDense` turns a
-- dense formula with `m` clauses into a table of `m × 2 n` bits, where `n` bounds the number of
-- variables: the literal `2 j` is the variable `j`, the literal `2 j + 1` is its negation, and a
-- bit tells whether a literal occurs in a clause. The table becomes a grid of
-- `(m + 2) × (2 n + 2)` squares of `10 × 10` cells, one for each clause and literal and a border of
-- squares around them.
--
-- * Sites. The cells `(r, c)` with `r + 2 c ≡ 1 (mod 5)` are the centres of plus shapes that tile
--   the plane. Call such a plus, a centre with its four arms, a site. A site touches the four sites
--   whose centres differ from its own by `(1, 2)`, `(2, -1)`, `(-1, -2)` and `(-2, 1)`. If the clue
--   at the centre is `k`, then its block contains `4 - k` of the arms, so the site gives `k` arms
--   away and takes `k` cells of other sites. A site with the clue `0` is a wall.
-- * Wires. On a path of sites with the clue `1` between walls each site gives one arm and takes one
--   cell. So either consecutive sites swap arms in pairs, or all sites pass an arm on in the same
--   direction; clues on the arms select one of the two. Each clause has a wire of the first kind
--   from left to right through its row of squares. The two ways to pair its sites are called "not
--   yet satisfied" and "satisfied". Each variable has a closed wire of the second kind through the
--   columns of its two literals, which turns around above the first and below the last clause. In
--   the column of a true literal it runs up, in the column of a false literal it runs down.
-- * Tiles. In the square of a clause and a literal the two wires cross at a site with the clue `2`.
--   After the crossing the literal wire makes a bend next to the clause wire. The site on the inner
--   side of this bend is a wall unless the literal occurs in the clause. If it does, this site has
--   no clue at its centre, and a literal wire that runs up can take a short cut through it. The
--   site in the bend is then free to swap arms with a site of the clause wire, and from there on
--   the pairing on the clause wire is "satisfied".
-- * Border. The pairing on a clause wire has to be "not yet satisfied" at its left end and
--   "satisfied" at its right end.
--
-- A division into blocks gives a satisfying assignment (`exists_assignment`) because of what can
-- happen in four windows of the grid: a tile, a turn of a literal wire above the first clause and
-- the two ends of a clause wire. For each window the kernel checks an exhaustive search over the
-- blocks that can cover it (`search`, on bit masks). The search assumes the states of the wires
-- that enter the window and nothing else about the cells beyond it. Conversely, a satisfying
-- assignment gives a division into blocks (`feasible_grid`), written down in tables for the 22
-- states of a square; the kernel checks that neighbouring tables fit together (`fit_all`). The
-- masks, the order of the search and the tables are data: everything used about them is proved.

/-! ### Cells of a window as bits

A window has width `20`. Its cell `(i, j)` has the index `20 i + j`, and a set of cells is a number
with the corresponding bits. -/

/-- Two indices of cells that share a side; no cell on the border of a window is ever used. -/
private def Near (a b : ℕ) : Prop := b = a + 1 ∨ a = b + 1 ∨ b = a + 20 ∨ a = b + 20

private theorem Near.symm {a b : ℕ} (h : Near a b) : Near b a := by
  unfold Near at *; omega

-- The search below uses the functions on `ℕ` that the kernel evaluates natively, by name.

/-- the cell `a` is in `t` -/
private def has (t a : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight t a) 1) 1

/-- the set with the cell `a` only -/
private def bit (a : ℕ) : ℕ := Nat.shiftLeft 1 a

/-- the cells of `x` that are not in `y` -/
private def minus (x y : ℕ) : ℕ := Nat.xor x (Nat.land x y)

/-- all cells of `x` are in `y` -/
private def subset (x y : ℕ) : Bool := Nat.beq (Nat.land x y) x

/-- the neighbours of the cells of `t` -/
private def nbrs (t : ℕ) : ℕ :=
  Nat.lor (Nat.lor (Nat.shiftLeft t 1) (Nat.shiftRight t 1))
    (Nat.lor (Nat.shiftLeft t 20) (Nat.shiftRight t 20))

private theorem has_eq (t a : ℕ) : has t a = t.testBit a := by
  have h : Nat.land (Nat.shiftRight t a) 1 = t / 2 ^ a % 2 := by
    change (t >>> a) &&& 1 = _
    rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  rw [has, h, Nat.testBit_eq_decide_div_mod_eq, Bool.eq_iff_iff, Nat.beq_eq, decide_eq_true_eq]

private theorem lor_testBit (x y a : ℕ) :
    (Nat.lor x y).testBit a = (x.testBit a || y.testBit a) := Nat.testBit_or x y a

private theorem land_testBit (x y a : ℕ) :
    (Nat.land x y).testBit a = (x.testBit a && y.testBit a) := Nat.testBit_and x y a

private theorem xor_testBit (x y a : ℕ) :
    (Nat.xor x y).testBit a = (x.testBit a ^^ y.testBit a) := Nat.testBit_xor x y a

private theorem shl_testBit (x i a : ℕ) :
    (Nat.shiftLeft x i).testBit a = (decide (i ≤ a) && x.testBit (a - i)) :=
  Nat.testBit_shiftLeft x

private theorem shr_testBit (x i a : ℕ) :
    (Nat.shiftRight x i).testBit a = x.testBit (a + i) := by
  rw [Nat.add_comm]; exact Nat.testBit_shiftRight x

private theorem bit_testBit (a b : ℕ) : (bit a).testBit b = decide (a = b) := by
  change (1 <<< a).testBit b = _
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow]

private theorem minus_testBit (x y a : ℕ) :
    (minus x y).testBit a = (x.testBit a && !y.testBit a) := by
  rw [minus, xor_testBit, land_testBit]
  cases x.testBit a <;> cases y.testBit a <;> rfl

private theorem nbrs_testBit (t b : ℕ) :
    (nbrs t).testBit b = true ↔ ∃ a, t.testBit a = true ∧ Near a b := by
  simp only [nbrs, lor_testBit, shl_testBit, shr_testBit, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ((⟨h, h'⟩ | h) | (⟨h, h'⟩ | h))
    · exact ⟨_, h', by unfold Near; omega⟩
    · exact ⟨_, h, by unfold Near; omega⟩
    · exact ⟨_, h', by unfold Near; omega⟩
    · exact ⟨_, h, by unfold Near; omega⟩
  · rintro ⟨a, h, rfl | rfl | rfl | rfl⟩
    · exact .inl (.inl ⟨by omega, by simpa using h⟩)
    · exact .inl (.inr h)
    · exact .inr (.inl ⟨by omega, by simpa using h⟩)
    · exact .inr (.inr h)

private theorem subset_iff (x y : ℕ) :
    subset x y = true ↔ ∀ a, x.testBit a = true → y.testBit a = true := by
  rw [subset, Nat.beq_eq]
  constructor
  · intro h a ha
    rw [← h, land_testBit] at ha
    exact (Bool.and_eq_true_iff.mp ha).2
  · intro h
    refine Nat.eq_of_testBit_eq fun a => ?_
    rw [land_testBit]
    cases hx : x.testBit a
    · rfl
    · rw [h a hx]; rfl

/-! ### Exhaustive search in a window -/

/-- The search covers the cells `must`. The cells `exits` lie just beyond its cuts, and nothing is
known about their blocks outside the window. The cells of `must` in `k1`, `k2`, `k3` have the clue
`1`, `2`, `3`. A triple `(a, b, v)` in `inp` is an assumption on the neighbours `a` in `must` and
`b`: they share a block if `v` is true and do not if `v` is false. For each pair in `out` the search
finds out whether the two neighbours share a block. -/
private structure Window where
  must : ℕ
  exits : ℕ
  k1 : ℕ
  k2 : ℕ
  k3 : ℕ
  /-- the cells of `must`, in the order in which the search covers them -/
  ord : List ℕ
  inp : List (ℕ × ℕ × Bool)
  out : List (ℕ × ℕ)

private def Window.free (w : Window) : ℕ := Nat.lor w.must w.exits

/-- The block `t` agrees with the clues, where the cells of `t` with a neighbour in `t` above,
below, to the left and to the right are given as `a`, `b`, `c` and `d`. -/
private def fits (w : Window) (t a b c d : ℕ) : Bool :=
  -- cells with an odd number of neighbours, with at least two and with four
  go (Nat.xor (Nat.xor a b) (Nat.xor c d))
    (Nat.lor (Nat.lor (Nat.land a b) (Nat.land c d)) (Nat.land (Nat.lor a b) (Nat.lor c d)))
    (Nat.land (Nat.land a b) (Nat.land c d))
where
  go (p q r : ℕ) : Bool :=
    subset (Nat.land t w.k3) (minus p q) &&
    (subset (Nat.land t w.k2) (minus q (Nat.lor p r)) &&
      subset (Nat.land t w.k1) (Nat.land p q))

/-- the block `t` agrees with the assumptions in the list -/
private def agrees (t : ℕ) : List (ℕ × ℕ × Bool) → Bool
  | [] => true
  | (a, b, v) :: l => (!has t a || (has t b == v)) && agrees t l

/-- the first cell of the list that is not in `used` -/
private def next (used : ℕ) : List ℕ → Option ℕ
  | [] => none
  | a :: l => bif has used a then next used l else some a

/-- The search with at most `n` steps. The blocks in `done` are finished and cover `used`. If
`k = 0`, the search turns to the next uncovered cell of `must`. Otherwise the current block contains
the `k` cells of `t` and can still grow by the cells `av`: a neighbour of `t` in `av` belongs to the
block or not. At the end `f` is applied to the list of answers for `w.out`. -/
private def search (w : Window) (f : List Bool → Bool) :
    ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _, _ => false
  | n + 1, t, av, k, used, done =>
    match k with
    | 0 =>
      match next used w.ord with
      | none => f (w.out.map fun x => done.any fun t => has t x.1 && has t x.2)
      | some a => search w f n (bit a) (minus w.free (Nat.lor used (bit a))) 1 used done
    | k + 1 =>
      bif Nat.beq k 4 || Nat.beq (Nat.land (nbrs t) av) 0 then
        bif (Nat.beq k 4 || !Nat.beq (Nat.land t w.exits) 0) &&
            (fits w t (Nat.land t (Nat.shiftLeft t 20)) (Nat.land t (Nat.shiftRight t 20))
              (Nat.land t (Nat.shiftLeft t 1)) (Nat.land t (Nat.shiftRight t 1)) &&
            agrees t w.inp) then
          search w f n 0 0 0 (Nat.lor used t) (t :: done)
        else true
      else
        search w f n (Nat.lor t (bit (Nat.log2 (Nat.land (nbrs t) av))))
          (minus av (bit (Nat.log2 (Nat.land (nbrs t) av)))) (k + 2) used done &&
        search w f n t (minus av (bit (Nat.log2 (Nat.land (nbrs t) av)))) (k + 1) used done

/-- the number of neighbours of the cell `a` with the same label -/
private def count (L : ℕ → ℕ) (a : ℕ) : ℕ :=
  (if L (a - 20) = L a then 1 else 0) + (if L (a + 20) = L a then 1 else 0) +
  ((if L (a - 1) = L a then 1 else 0) + (if L (a + 1) = L a then 1 else 0))

/-- What the search uses about the labels `L` of the blocks. -/
private structure Obeys (w : Window) (L : ℕ → ℕ) : Prop where
  small : ∀ S : Finset ℕ, (∀ a ∈ S, w.free.testBit a = true) →
    (∀ a ∈ S, ∀ b ∈ S, L a = L b) → S.card ≤ 5
  full : ∀ S : Finset ℕ, S.Nonempty → (∀ a ∈ S, w.must.testBit a = true) →
    (∀ a ∈ S, ∀ b ∈ S, L a = L b) → (∀ a ∈ S, ∀ b, Near a b → L b = L a → b ∈ S) → S.card = 5
  wall : ∀ a b, w.must.testBit a = true → Near a b → w.free.testBit b = false → L b ≠ L a
  deep : ∀ a, w.must.testBit a = true → 20 ≤ a
  clue1 : ∀ a, w.k1.testBit a = true → w.must.testBit a = true ∧ count L a = 3
  clue2 : ∀ a, w.k2.testBit a = true → w.must.testBit a = true ∧ count L a = 2
  clue3 : ∀ a, w.k3.testBit a = true → w.must.testBit a = true ∧ count L a = 1
  inp : ∀ x ∈ w.inp, w.must.testBit x.1 = true ∧ Near x.1 x.2.1 ∧ w.free.testBit x.2.1 = true ∧
    (L x.1 = L x.2.1 ↔ x.2.2 = true)
  out : ∀ x ∈ w.out, w.must.testBit x.1 = true ∧ Near x.1 x.2 ∧ w.free.testBit x.2 = true
  ord : ∀ a, a ∈ w.ord ↔ w.must.testBit a = true

/-- `t` is a connected component of a block in the window. -/
private structure Piece (w : Window) (L : ℕ → ℕ) (t : ℕ) : Prop where
  free : ∀ a, t.testBit a = true → w.free.testBit a = true
  same : ∀ a b, t.testBit a = true → t.testBit b = true → L a = L b
  closed : ∀ a b, t.testBit a = true → Near a b → w.free.testBit b = true → L b = L a →
    t.testBit b = true

private theorem next_none {used : ℕ} {l : List ℕ} (h : next used l = none) :
    ∀ a ∈ l, used.testBit a = true := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [next, has_eq] at h
    cases hb : used.testBit b <;> rw [hb] at h
    · simp at h
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hb
      · exact ih h a ha

private theorem next_some {used a : ℕ} {l : List ℕ} (h : next used l = some a) :
    a ∈ l ∧ used.testBit a = false := by
  induction l with
  | nil => simp [next] at h
  | cons b l ih =>
    rw [next, has_eq] at h
    cases hb : used.testBit b <;> rw [hb] at h
    · obtain rfl : b = a := by simpa using h
      exact ⟨List.mem_cons_self, hb⟩
    · exact ⟨List.mem_cons_of_mem _ (ih h).1, (ih h).2⟩

private theorem Window.must_free {w : Window} {a : ℕ} (h : w.must.testBit a = true) :
    w.free.testBit a = true := by
  rw [Window.free, lor_testBit, h]; rfl

private theorem fits_true {w : Window} {L : ℕ → ℕ} (h : Obeys w L) {t : ℕ} (ht : Piece w L t) :
    fits w t (Nat.land t (Nat.shiftLeft t 20)) (Nat.land t (Nat.shiftRight t 20))
      (Nat.land t (Nat.shiftLeft t 1)) (Nat.land t (Nat.shiftRight t 1)) = true := by
  have key : ∀ a b, w.must.testBit a = true → t.testBit a = true → Near a b →
      (L b = L a ↔ t.testBit b = true) := by
    intro a b ha hta hab
    refine ⟨fun hL => ?_, fun hb => ht.same b a hb hta⟩
    cases hf : w.free.testBit b
    · exact absurd hL (h.wall a b ha hab hf)
    · exact ht.closed a b hta hab hf hL
  have val : ∀ a k, w.must.testBit a = true ∧ count L a = k → t.testBit a = true →
      20 ≤ a ∧ (if t.testBit (a - 20) = true then 1 else 0) +
        (if t.testBit (a + 20) = true then 1 else 0) +
        ((if t.testBit (a - 1) = true then 1 else 0) +
          (if t.testBit (a + 1) = true then 1 else 0)) = k := by
    rintro a k ⟨ha, rfl⟩ hta
    have := h.deep a ha
    simp only [count, key a (a - 20) ha hta (by unfold Near; omega),
      key a (a + 20) ha hta (by unfold Near; omega), key a (a - 1) ha hta (by unfold Near; omega),
      key a (a + 1) ha hta (by unfold Near; omega), this, true_and]
  simp only [fits, fits.go, Bool.and_eq_true, subset_iff, land_testBit, minus_testBit, lor_testBit,
    xor_testBit, shl_testBit, shr_testBit]
  refine ⟨?_, ?_, ?_⟩ <;> rintro a ⟨hta, hk⟩ <;> obtain ⟨h20, hv⟩ := val a _ (by
    first | exact h.clue3 a hk | exact h.clue2 a hk | exact h.clue1 a hk) hta <;>
    rw [decide_eq_true h20, decide_eq_true (show 1 ≤ a by omega), hta] <;> revert hv <;>
    cases t.testBit (a - 20) <;> cases t.testBit (a + 20) <;> cases t.testBit (a - 1) <;>
    cases t.testBit (a + 1) <;> simp

private theorem agrees_true {L : ℕ → ℕ} {w : Window} {t : ℕ} (ht : Piece w L t) :
    ∀ l : List (ℕ × ℕ × Bool), (∀ x ∈ l, w.must.testBit x.1 = true ∧ Near x.1 x.2.1 ∧
      w.free.testBit x.2.1 = true ∧ (L x.1 = L x.2.1 ↔ x.2.2 = true)) → agrees t l = true
  | [], _ => rfl
  | (a, b, v) :: l, h => by
    obtain ⟨-, h2, h3, h4⟩ := h (a, b, v) List.mem_cons_self
    simp only at h2 h3 h4
    rw [agrees, agrees_true ht l fun x hx => h x (List.mem_cons_of_mem _ hx), has_eq, has_eq,
      Bool.and_true]
    cases ha : t.testBit a
    · rfl
    · cases hb : t.testBit b
      · cases v
        · rfl
        · exact absurd (ht.closed a b ha h2 h3 (h4.mpr rfl).symm) (by simp [hb])
      · rw [h4.mp (ht.same a b ha hb)]; rfl

/-- **The search is exhaustive.** If it succeeds, then `f` holds for the answers given by any labels
with the properties `Obeys`. -/
private theorem search_sound {w : Window} {L : ℕ → ℕ} (h : Obeys w L) (f : List Bool → Bool) :
    ∀ (n t av k used : ℕ) (done : List ℕ), search w f n t av k used done = true →
      (∀ s ∈ done, Piece w L s) →
      (∀ a, used.testBit a = true ↔ ∃ s ∈ done, s.testBit a = true) →
      (k ≠ 0 → ∃ S : Finset ℕ, (∀ a, a ∈ S ↔ t.testBit a = true) ∧ S.card = k ∧ S.Nonempty ∧
        (∀ a ∈ S, w.free.testBit a = true ∧ used.testBit a = false) ∧
        (∀ a ∈ S, ∀ b ∈ S, L a = L b) ∧
        (∀ b, av.testBit b = true → w.free.testBit b = true ∧ used.testBit b = false ∧ b ∉ S) ∧
        (∀ a ∈ S, ∀ b, w.free.testBit b = true → used.testBit b = false → b ∉ S →
          av.testBit b = false → L b ≠ L a)) →
      f (w.out.map fun x => decide (L x.1 = L x.2)) = true := by
  intro n
  induction n with
  | zero => intro t av k used done hs; simp [search] at hs
  | succ n ih =>
    intro t av k used done hs hdone hused hgrow
    match k with
    | 0 =>
      rw [search] at hs
      cases hn : next used w.ord with
      | none =>
        rw [hn] at hs
        have he : (w.out.map fun x => done.any fun t => has t x.1 && has t x.2) =
            w.out.map fun x => decide (L x.1 = L x.2) := by
          refine List.map_congr_left fun x hx => ?_
          obtain ⟨h1, h2, h3⟩ := h.out x hx
          rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_eq]
          simp only [has_eq, Bool.and_eq_true]
          constructor
          · rintro ⟨s, hsd, ha, hb⟩
            exact (hdone s hsd).same _ _ ha hb
          · intro hL
            obtain ⟨s, hsd, ha⟩ := (hused x.1).mp (next_none hn _ ((h.ord _).mpr h1))
            exact ⟨s, hsd, ha, (hdone s hsd).closed _ _ ha h2 h3 hL.symm⟩
        rw [← he]; exact hs
      | some a =>
        rw [hn] at hs
        obtain ⟨ha, hu⟩ := next_some hn
        refine ih _ _ _ _ _ hs hdone hused fun _ => ⟨{a}, ?_, by simp, by simp, ?_, ?_, ?_, ?_⟩
        · intro b; rw [bit_testBit, Finset.mem_singleton, decide_eq_true_eq, eq_comm]
        · intro b hb
          rw [Finset.mem_singleton.mp hb]
          exact ⟨Window.must_free ((h.ord a).mp ha), hu⟩
        · intro b hb c hc
          rw [Finset.mem_singleton.mp hb, Finset.mem_singleton.mp hc]
        · intro b hb
          rw [minus_testBit, lor_testBit, bit_testBit] at hb
          simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
            decide_eq_false_iff_not] at hb
          exact ⟨hb.1, hb.2.1, by rw [Finset.mem_singleton]; exact fun e => hb.2.2 e.symm⟩
        · intro b _ c hc huc hcS hcav
          rw [minus_testBit, lor_testBit, bit_testBit, hc, huc] at hcav
          rw [Finset.mem_singleton] at hcS
          simp [Ne.symm hcS] at hcav
    | k + 1 =>
      obtain ⟨S, hSt, hcard, hne, hSf, hSL, hav, hex⟩ := hgrow (Nat.succ_ne_zero k)
      rw [search] at hs
      cases hstop : (Nat.beq k 4 || Nat.beq (Nat.land (nbrs t) av) 0)
      · -- a cell of the frontier either joins the block or not
        rw [hstop] at hs
        rw [Bool.or_eq_false_iff] at hstop
        have hx : Nat.land (nbrs t) av ≠ 0 := fun e => by rw [e] at hstop; simp at hstop
        have hb := Nat.testBit_log2 hx
        generalize Nat.log2 (Nat.land (nbrs t) av) = b at hb hs
        rw [land_testBit, Bool.and_eq_true, nbrs_testBit] at hb
        obtain ⟨⟨a, hat, hab⟩, hbav⟩ := hb
        have haS := (hSt a).mpr hat
        obtain ⟨hbf, hbu, hbS⟩ := hav b hbav
        rw [Bool.cond_false, Bool.and_eq_true] at hs
        by_cases hL : L b = L a
        · refine ih _ _ _ _ _ hs.1 hdone hused fun _ => ⟨insert b S, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro c
            rw [Finset.mem_insert, hSt, lor_testBit, bit_testBit, Bool.or_eq_true,
              decide_eq_true_eq, or_comm, @eq_comm _ c b]
          · rw [Finset.card_insert_of_notMem hbS, hcard]
          · exact ⟨b, Finset.mem_insert_self _ _⟩
          · intro c hc
            rcases Finset.mem_insert.mp hc with rfl | hc
            · exact ⟨hbf, hbu⟩
            · exact hSf c hc
          · intro c hc d hd
            have h' : ∀ e ∈ insert b S, L e = L a := by
              intro e he
              rcases Finset.mem_insert.mp he with rfl | he
              · exact hL
              · exact hSL e he a haS
            rw [h' c hc, h' d hd]
          · intro c hc
            rw [minus_testBit, bit_testBit] at hc
            simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hc
            obtain ⟨h1, h2, h3⟩ := hav c hc.1
            exact ⟨h1, h2, by rw [Finset.mem_insert, not_or]; exact ⟨fun e => hc.2 e.symm, h3⟩⟩
          · intro c hc d hdf hdu hdS hdav
            rw [Finset.mem_insert, not_or] at hdS
            rw [minus_testBit, bit_testBit, decide_eq_false (Ne.symm hdS.1)] at hdav
            have hd := hex a haS d hdf hdu hdS.2 (by simpa using hdav)
            rcases Finset.mem_insert.mp hc with rfl | hc
            · rwa [hL]
            · rwa [hSL c hc a haS]
        · refine ih _ _ _ _ _ hs.2 hdone hused fun _ => ⟨S, hSt, hcard, hne, hSf, hSL, ?_, ?_⟩
          · intro c hc
            rw [minus_testBit] at hc
            exact hav c (Bool.and_eq_true_iff.mp hc).1
          · intro c hc d hdf hdu hdS hdav
            by_cases hdb : d = b
            · rw [hdb, hSL c hc a haS]; exact hL
            · rw [minus_testBit, bit_testBit, decide_eq_false (Ne.symm hdb)] at hdav
              exact hex c hc d hdf hdu hdS (by simpa using hdav)
      · -- the block is finished
        rw [hstop, Bool.cond_true] at hs
        have hpiece : Piece w L t := by
          refine ⟨fun a ha => (hSf a ((hSt a).mpr ha)).1,
            fun a b ha hb => hSL a ((hSt a).mpr ha) b ((hSt b).mpr hb), ?_⟩
          intro a b ha hab hbf hL
          have haS := (hSt a).mpr ha
          rw [← hSt]
          by_contra hbS
          cases hbu : used.testBit b
          · rw [Bool.or_eq_true, Nat.beq_eq, Nat.beq_eq] at hstop
            rcases hstop with rfl | hstop
            · have := h.small (insert b S) (fun c hc => by
                rcases Finset.mem_insert.mp hc with rfl | hc
                · exact hbf
                · exact (hSf c hc).1) (fun c hc d hd => by
                have h' : ∀ e ∈ insert b S, L e = L a := by
                  intro e he
                  rcases Finset.mem_insert.mp he with rfl | he
                  · exact hL
                  · exact hSL e he a haS
                rw [h' c hc, h' d hd])
              rw [Finset.card_insert_of_notMem hbS, hcard] at this
              omega
            · cases hbav : av.testBit b
              · exact hex a haS b hbf hbu hbS hbav hL
              · have : (Nat.land (nbrs t) av).testBit b = true := by
                  rw [land_testBit, hbav, (nbrs_testBit t b).mpr ⟨a, ha, hab⟩]; rfl
                rw [hstop] at this
                simp at this
          · obtain ⟨s, hsd, hbs⟩ := (hused b).mp hbu
            have := (hused a).mpr ⟨s, hsd, (hdone s hsd).closed b a hbs hab.symm
              (hSf a haS).1 hL.symm⟩
            rw [(hSf a haS).2] at this
            exact Bool.false_ne_true this
        have hsize : (Nat.beq k 4 || !Nat.beq (Nat.land t w.exits) 0) = true := by
          rw [Bool.or_eq_true, Nat.beq_eq, Bool.not_eq_true']
          by_contra hcon
          rw [not_or, Bool.not_eq_false, Nat.beq_eq] at hcon
          have hm : ∀ a ∈ S, w.must.testBit a = true := by
            intro a ha
            have h1 := (hSf a ha).1
            rw [Window.free, lor_testBit, Bool.or_eq_true] at h1
            rcases h1 with h1 | h1
            · exact h1
            · have : (Nat.land t w.exits).testBit a = true := by
                rw [land_testBit, h1, (hSt a).mp ha]; rfl
              rw [hcon.2] at this
              simp at this
          have := h.full S hne hm hSL fun a ha b hab hL => by
            rw [hSt]
            refine hpiece.closed a b ((hSt a).mp ha) hab ?_ hL
            cases hbf : w.free.testBit b
            · exact absurd hL (h.wall a b (hm a ha) hab hbf)
            · rfl
          omega
        rw [hsize, fits_true h hpiece, agrees_true hpiece w.inp h.inp] at hs
        refine ih _ _ _ _ _ hs ?_ ?_ fun h0 => absurd rfl h0
        · intro s hsd
          rcases List.mem_cons.mp hsd with rfl | hsd
          · exact hpiece
          · exact hdone s hsd
        · intro a
          rw [lor_testBit, Bool.or_eq_true, hused]
          simp only [List.mem_cons, exists_eq_or_imp, or_comm]

/-! ### Labels of a division into blocks -/

/-- two cells that share a side -/
private def Side (x y : ℕ × ℕ) : Prop :=
  (x.2 = y.2 ∧ (y.1 = x.1 + 1 ∨ x.1 = y.1 + 1)) ∨ (x.1 = y.1 ∧ (y.2 = x.2 + 1 ∨ x.2 = y.2 + 1))

/-- the number of neighbours of the inner cell `(r, c)` with the same label -/
private def around (l : ℕ × ℕ → ℕ) (r c : ℕ) : ℕ :=
  (if l (r - 1, c) = l (r, c) then 1 else 0) + (if l (r + 1, c) = l (r, c) then 1 else 0) +
  ((if l (r, c - 1) = l (r, c) then 1 else 0) + (if l (r, c + 1) = l (r, c) then 1 else 0))

/-- What a division into blocks says about the labels of its cells, where `code r c` is the entry of
the grid at `(r, c)`. -/
private structure Labels (R C : ℕ) (code : ℕ → ℕ → ℕ) (l : ℕ × ℕ → ℕ) : Prop where
  small : ∀ S : Finset (ℕ × ℕ), (∀ x ∈ S, x.1 < R ∧ x.2 < C) →
    (∀ x ∈ S, ∀ y ∈ S, l x = l y) → S.card ≤ 5
  full : ∀ S : Finset (ℕ × ℕ), S.Nonempty → (∀ x ∈ S, x.1 < R ∧ x.2 < C) →
    (∀ x ∈ S, ∀ y ∈ S, l x = l y) → (∀ x ∈ S, ∀ y, Side x y → l y = l x → y ∈ S) → S.card = 5
  deg : ∀ r c, 1 ≤ r → 1 ≤ c → r + 1 < R → c + 1 < C → code r c ≠ 0 →
    around l r c + (code r c - 1) = 4

private theorem grid_adj {i : FiveCellsInstance} (x y : Fin (rows i) × Fin (cols i)) :
    (Grid i).Adj x y ↔ Side (x.1.val, x.2.val) (y.1.val, y.2.val) := by
  rw [SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, SimpleGraph.pathGraph_adj, Side,
    Fin.ext_iff, Fin.ext_iff]
  constructor
  · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
    · exact .inl ⟨h', by omega⟩
    · exact .inr ⟨h', by omega⟩
  · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
    · exact .inl ⟨by simp only at h'; omega, h⟩
    · exact .inr ⟨by simp only at h'; omega, h⟩

private theorem exists_labels {i : FiveCellsInstance} (h : FiveCellsFeasible i) :
    ∃ l, Labels (rows i) (cols i) (fun r c => (i.getD r []).getD c 0) l := by
  classical
  obtain ⟨block, hcard, hconn, hclue⟩ := h
  let l : ℕ × ℕ → ℕ := fun x =>
    if h : x.1 < rows i ∧ x.2 < cols i then block (⟨x.1, h.1⟩, ⟨x.2, h.2⟩) + 1 else 0
  have hl : ∀ x : Fin (rows i) × Fin (cols i), l (x.1.val, x.2.val) = block x + 1 := by
    intro x
    simp only [l]
    rw [dite_eq_left ⟨x.1.isLt, x.2.isLt⟩]
  let e : Fin (rows i) × Fin (cols i) ↪ ℕ × ℕ :=
    ⟨fun x => (x.1.val, x.2.val), fun x y h => by
      simpa [Prod.ext_iff, Fin.ext_iff] using h⟩
  -- a set of cells with one label lies in the block of each of its cells
  have hsub : ∀ S : Finset (ℕ × ℕ), (∀ x ∈ S, x.1 < rows i ∧ x.2 < cols i) →
      (∀ x ∈ S, ∀ y ∈ S, l x = l y) → ∀ x : Fin (rows i) × Fin (cols i), e x ∈ S →
      S ⊆ (Finset.univ.filter fun y => block y = block x).map e := by
    intro S hin hsame x hx y hy
    obtain ⟨h1, h2⟩ := hin y hy
    refine Finset.mem_map.mpr ⟨(⟨y.1, h1⟩, ⟨y.2, h2⟩), ?_, rfl⟩
    have := hsame y hy (e x) hx
    rw [show y = e (⟨y.1, h1⟩, ⟨y.2, h2⟩) from rfl] at this
    have h3 := (hl (⟨y.1, h1⟩, ⟨y.2, h2⟩)).symm.trans (this.trans (hl x))
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  refine ⟨l, ⟨fun S hin hsame => ?_, fun S hne hin hsame hclosed => ?_, ?_⟩⟩
  · rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · obtain ⟨h1, h2⟩ := hin x hx
      have := Finset.card_le_card (hsub S hin hsame (⟨x.1, h1⟩, ⟨x.2, h2⟩) hx)
      rwa [Finset.card_map, hcard] at this
  · obtain ⟨x, hx⟩ := hne
    obtain ⟨h1, h2⟩ := hin x hx
    let x' : Fin (rows i) × Fin (cols i) := (⟨x.1, h1⟩, ⟨x.2, h2⟩)
    have hx' : e x' ∈ S := hx
    have hall : ∀ y : {y | block y = block x'}, e y.1 ∈ S := by
      intro y
      obtain ⟨p⟩ := (hconn x').preconnected ⟨x', rfl⟩ y
      have : ∀ {u v : {y | block y = block x'}}
          (_ : ((Grid i).induce {y | block y = block x'}).Walk u v), e u.1 ∈ S → e v.1 ∈ S := by
        intro u v p
        induction p with
        | nil => exact id
        | @cons a b c hab _ ih =>
          intro ha
          refine ih (hclosed _ ha _ ((grid_adj _ _).mp hab) ?_)
          exact (hl b.1).trans ((congrArg (· + 1) (b.2.trans a.2.symm)).trans (hl a.1).symm)
      exact this p hx'
    have heq : S = (Finset.univ.filter fun y => block y = block x').map e := by
      refine Finset.Subset.antisymm (hsub S hin hsame x' hx') fun y hy => ?_
      obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hy
      exact hall ⟨z, (Finset.mem_filter.mp hz).2⟩
    rw [heq, Finset.card_map, hcard]
  · intro r c hr hc hR hC hcode
    have h := hclue (⟨r, by omega⟩, ⟨c, by omega⟩) hcode
    have hset : ((Finset.univ.filter fun y => (Grid i).Adj (⟨r, by omega⟩, ⟨c, by omega⟩) y ∧
        block y = block (⟨r, by omega⟩, ⟨c, by omega⟩)).map e) =
        ({(r - 1, c), (r + 1, c), (r, c - 1), (r, c + 1)} : Finset (ℕ × ℕ)).filter
          fun y => l y = l (r, c) := by
      have hlx : l (r, c) = block (⟨r, by omega⟩, ⟨c, by omega⟩) + 1 :=
        hl (⟨r, by omega⟩, ⟨c, by omega⟩)
      ext y
      rw [Finset.mem_map, Finset.mem_filter, hlx]
      constructor
      · rintro ⟨z, hz, rfl⟩
        obtain ⟨-, hz1, hz2⟩ := Finset.mem_filter.mp hz
        rw [grid_adj] at hz1
        refine ⟨?_, (hl z).trans (by rw [hz2])⟩
        change (z.1.val, z.2.val) ∈ _
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        simp only [Side] at hz1
        omega
      · rintro ⟨hy, hy'⟩
        have hin : y.1 < rows i ∧ y.2 < cols i := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl | rfl <;> constructor <;> simp only <;> omega
        refine ⟨(⟨y.1, hin.1⟩, ⟨y.2, hin.2⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, rfl⟩
        · refine (grid_adj _ _).mpr ?_
          change Side (r, c) y
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl | rfl <;> unfold Side <;> dsimp only <;> omega
        · have := (hl (⟨y.1, hin.1⟩, ⟨y.2, hin.2⟩)).symm.trans hy'
          omega
    rw [← Finset.card_map e, hset, Finset.card_filter, Finset.sum_insert, Finset.sum_insert,
      Finset.sum_insert, Finset.sum_singleton] at h
    · rw [around]
      change _ + (cell i (⟨r, by omega⟩, ⟨c, by omega⟩) - 1) = 4
      omega
    all_goals simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega

/-! ### Windows on a grid -/

/-- the labels seen through a window of width 20 with upper left corner `(r, c)` -/
private def view (l : ℕ × ℕ → ℕ) (r c a : ℕ) : ℕ := l (r + a / 20, c + a % 20)

/-- Conditions on the masks of a window of height `H`, where `z` marks centres with the clue `0`:
all of them lie off its border, and every cell next to `must` is free or in a plus around `z`. -/
private def static (w : Window) (z H : ℕ) : Bool :=
  Nat.beq (Nat.shiftRight (Nat.lor w.free z) (20 * H)) 0 &&
  ((List.range (20 * H)).all fun a => !has (Nat.lor w.free z) a ||
    (Nat.ble 20 a && Nat.blt a (20 * (H - 1)) && Nat.ble 1 (a % 20) && Nat.ble (a % 20) 18)) &&
  subset (minus (nbrs w.must) w.free) (Nat.lor z (nbrs z)) &&
  Nat.beq (Nat.land w.must (Nat.lor z (nbrs z))) 0 &&
  (subset w.k1 w.must && subset w.k2 w.must && subset w.k3 w.must) &&
  (w.inp.all fun x => has w.must x.1 && has (nbrs (bit x.1)) x.2.1 && has w.free x.2.1) &&
  (w.out.all fun x => has w.must x.1 && has (nbrs (bit x.1)) x.2 && has w.free x.2) &&
  Nat.beq w.must (w.ord.foldr (fun a m => Nat.lor (bit a) m) 0)

private theorem nbrs_bit (a b : ℕ) : has (nbrs (bit a)) b = true ↔ Near a b := by
  rw [has_eq, nbrs_testBit]
  simp only [bit_testBit, decide_eq_true_eq, exists_eq_left']

private theorem foldr_testBit (l : List ℕ) (a : ℕ) :
    (l.foldr (fun a m => Nat.lor (bit a) m) 0).testBit a = true ↔ a ∈ l := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.foldr_cons, lor_testBit, bit_testBit, Bool.or_eq_true, ih, decide_eq_true_eq,
      List.mem_cons, @eq_comm _ a b]

private theorem view_inj {r c a b : ℕ}
    (h : ((r + a / 20, c + a % 20) : ℕ × ℕ) = (r + b / 20, c + b % 20)) :
    a = b := by
  rw [Prod.mk.injEq] at h
  omega

private theorem obeys {R C : ℕ} {code : ℕ → ℕ → ℕ} {l : ℕ × ℕ → ℕ} (h : Labels R C code l)
    {w : Window} {z H r c : ℕ} (hs : static w z H = true) (hR : r + H ≤ R) (hC : c + 20 ≤ C)
    (hz : ∀ a, z.testBit a = true → code (r + a / 20) (c + a % 20) = 1)
    (h1 : ∀ a, w.k1.testBit a = true → code (r + a / 20) (c + a % 20) = 2)
    (h2 : ∀ a, w.k2.testBit a = true → code (r + a / 20) (c + a % 20) = 3)
    (h3 : ∀ a, w.k3.testBit a = true → code (r + a / 20) (c + a % 20) = 4)
    (hinp : ∀ x ∈ w.inp, (view l r c x.1 = view l r c x.2.1 ↔ x.2.2 = true)) :
    Obeys w (view l r c) := by
  simp only [static, Bool.and_eq_true, List.all_eq_true, Nat.beq_eq] at hs
  obtain ⟨⟨⟨⟨⟨⟨⟨hlt, hin⟩, hwall⟩, hoff⟩, ⟨hk1, hk2⟩, hk3⟩, hi⟩, ho⟩, hord⟩ := hs
  rw [subset_iff] at hwall hk1 hk2 hk3
  have inner : ∀ a, (Nat.lor w.free z).testBit a = true →
      20 ≤ a ∧ a / 20 + 1 < H ∧ 1 ≤ a % 20 ∧ a % 20 ≤ 18 := by
    intro a ha
    have ha' : a < 20 * H := by
      by_contra hc
      have h4 := shr_testBit (Nat.lor w.free z) (20 * H) (a - 20 * H)
      rw [hlt, Nat.sub_add_cancel (by omega), ha] at h4
      simp at h4
    have := hin a (List.mem_range.mpr ha')
    rw [has_eq, ha] at this
    simp at this
    omega
  have free_in : ∀ a, w.free.testBit a = true → 20 ≤ a ∧ a / 20 + 1 < H ∧ 1 ≤ a % 20 ∧
      a % 20 ≤ 18 := fun a ha => inner a (by rw [lor_testBit, ha]; rfl)
  let φ : ℕ ↪ ℕ × ℕ := ⟨fun a => (r + a / 20, c + a % 20), fun a b h => view_inj h⟩
  have side : ∀ a, 20 ≤ a → 1 ≤ a % 20 → a % 20 ≤ 18 → ∀ y, Side (φ a) y ↔
      ∃ b, Near a b ∧ φ b = y := by
    intro a h1 h2 h3 y
    change Side (r + a / 20, c + a % 20) y ↔ ∃ b, Near a b ∧ (r + b / 20, c + b % 20) = y
    constructor
    · intro hy
      have mk : ∀ b, Near a b → r + b / 20 = y.1 → c + b % 20 = y.2 →
          ∃ b, Near a b ∧ (r + b / 20, c + b % 20) = y :=
        fun b h4 h5 h6 => ⟨b, h4, Prod.ext h5 h6⟩
      unfold Side at hy
      dsimp only at hy
      rcases hy with ⟨h4, h5 | h5⟩ | ⟨h4, h5 | h5⟩
      · exact mk (a + 20) (by unfold Near; omega) (by omega) (by omega)
      · exact mk (a - 20) (by unfold Near; omega) (by omega) (by omega)
      · exact mk (a + 1) (by unfold Near; omega) (by omega) (by omega)
      · exact mk (a - 1) (by unfold Near; omega) (by omega) (by omega)
    · rintro ⟨b, hb, rfl⟩
      unfold Side
      dsimp only
      unfold Near at hb
      omega
  have count_eq : ∀ a, 20 ≤ a → 1 ≤ a % 20 → a % 20 ≤ 18 →
      count (view l r c) a = around l (r + a / 20) (c + a % 20) := by
    intro a h1 h2 h3
    unfold count around view
    rw [show r + (a - 20) / 20 = r + a / 20 - 1 by omega, show (a - 20) % 20 = a % 20 by omega,
      show r + (a + 20) / 20 = r + a / 20 + 1 by omega, show (a + 20) % 20 = a % 20 by omega,
      show (a - 1) / 20 = a / 20 by omega, show c + (a - 1) % 20 = c + a % 20 - 1 by omega,
      show (a + 1) / 20 = a / 20 by omega, show c + (a + 1) % 20 = c + a % 20 + 1 by omega]
  have deg : ∀ a k, (Nat.lor w.free z).testBit a = true →
      code (r + a / 20) (c + a % 20) = k + 1 → count (view l r c) a + k = 4 := by
    intro a k ha hk
    obtain ⟨h4, h5, h6, h7⟩ := inner a ha
    have := h.deg (r + a / 20) (c + a % 20) (by omega) (by omega) (by omega) (by omega)
      (by rw [hk]; omega)
    rw [count_eq a h4 h6 h7]
    rw [hk] at this
    omega
  have small : ∀ S : Finset ℕ, (∀ a ∈ S, (Nat.lor w.free z).testBit a = true ∨
      ∃ b, z.testBit b = true ∧ Near b a) →
      (∀ a ∈ S, ∀ b ∈ S, view l r c a = view l r c b) → S.card ≤ 5 := by
    intro S hS hL
    have := h.small (S.map φ) (fun x hx => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
      change r + a / 20 < R ∧ c + a % 20 < C
      have : a / 20 < H := by
        rcases hS a ha with h4 | ⟨b, h4, h5⟩
        · have := inner a h4; omega
        · have := inner b (by rw [lor_testBit, h4, Bool.or_true])
          unfold Near at h5; omega
      omega) (fun x hx y hy => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
      exact hL a ha b hb)
    rwa [Finset.card_map] at this
  have mfree : ∀ a, w.must.testBit a = true → (Nat.lor w.free z).testBit a = true := fun a ha => by
    rw [lor_testBit, Window.must_free ha]; rfl
  refine ⟨fun S hS => small S fun a ha => .inl (by rw [lor_testBit, hS a ha]; rfl), ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro S hne hm hL hcl
    have := h.full (S.map φ) (hne.map) (fun x hx => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
      change r + a / 20 < R ∧ c + a % 20 < C
      have := inner a (mfree a (hm a ha))
      omega) (fun x hx y hy => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
      exact hL a ha b hb) (fun x hx y hy hly => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨h4, h5, h6, h7⟩ := inner a (mfree a (hm a ha))
      obtain ⟨b, hab, rfl⟩ := (side a h4 h6 h7 y).mp hy
      exact Finset.mem_map_of_mem φ (hcl a ha b hab hly))
    rwa [Finset.card_map] at this
  · intro a b ha hab hb hL
    have hbw : (Nat.lor z (nbrs z)).testBit b = true := by
      apply hwall
      rw [minus_testBit, hb, (nbrs_testBit _ _).mpr ⟨a, ha, hab⟩]
      rfl
    have haw : ∀ d, z.testBit d = true → a ≠ d ∧ ¬ Near d a := by
      intro d hd
      constructor
      · rintro rfl
        have : (Nat.land w.must (Nat.lor z (nbrs z))).testBit a = true := by
          rw [land_testBit, lor_testBit, ha, hd]; rfl
        rw [hoff] at this
        simp at this
      · intro hda
        have : (Nat.land w.must (Nat.lor z (nbrs z))).testBit a = true := by
          rw [land_testBit, lor_testBit, ha, (nbrs_testBit _ _).mpr ⟨d, hd, hda⟩, Bool.or_true]; rfl
        rw [hoff] at this
        simp at this
    rw [lor_testBit, Bool.or_eq_true, nbrs_testBit] at hbw
    obtain ⟨d, hd, hbd⟩ : ∃ d, z.testBit d = true ∧ (b = d ∨ Near d b) := by
      rcases hbw with h4 | ⟨d, h4, h5⟩
      · exact ⟨b, h4, .inl rfl⟩
      · exact ⟨d, h4, .inr h5⟩
    have hd' : (Nat.lor w.free z).testBit d = true := by rw [lor_testBit, hd, Bool.or_true]
    have hdeg := deg d 0 hd' (hz d hd)
    obtain ⟨h4, h5, h6, h7⟩ := inner d hd'
    have hall : ∀ e, Near d e → view l r c e = view l r c d := by
      intro e he
      unfold count at hdeg
      split_ifs at hdeg <;> first | omega | (unfold Near at he; rcases he with rfl | h8 | rfl | h8)
      · assumption
      · rwa [show e = d - 1 by omega]
      · assumption
      · rwa [show e = d - 20 by omega]
    have hbL : view l r c b = view l r c d := by
      rcases hbd with rfl | hbd
      · rfl
      · exact hall b hbd
    obtain ⟨hne, hnn⟩ := haw d hd
    have := small ({a, d, d + 1, d - 1, d + 20, d - 20} : Finset ℕ) (by
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl
      · exact .inl (mfree _ ha)
      · exact .inl hd'
      all_goals exact .inr ⟨d, hd, by unfold Near; omega⟩) (by
      have h8 : ∀ e ∈ ({a, d, d + 1, d - 1, d + 20, d - 20} : Finset ℕ),
          view l r c e = view l r c d := by
        intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hL.symm.trans hbL
        · rfl
        all_goals exact hall _ (by unfold Near; omega)
      intro e he f hf
      rw [h8 e he, h8 f hf])
    unfold Near at hnn
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] at this
    · omega
    all_goals simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  · exact fun a ha => (inner a (mfree a ha)).1
  · intro a ha
    have := deg a 1 (mfree a (hk1 a ha)) (h1 a ha)
    exact ⟨hk1 a ha, by omega⟩
  · intro a ha
    have := deg a 2 (mfree a (hk2 a ha)) (h2 a ha)
    exact ⟨hk2 a ha, by omega⟩
  · intro a ha
    have := deg a 3 (mfree a (hk3 a ha)) (h3 a ha)
    exact ⟨hk3 a ha, by omega⟩
  · intro x hx
    have := hi x hx
    rw [nbrs_bit, has_eq, has_eq] at this
    exact ⟨this.1.1, this.1.2, this.2, hinp x hx⟩
  · intro x hx
    have := ho x hx
    rw [nbrs_bit, has_eq, has_eq] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  · intro a
    rw [hord, foldr_testBit]

/-! ### The grid -/

/-- The clue tables of the twelve kinds of squares, with one hexadecimal number per row. The digit
`0` stands for no clue and the digit `k + 1` for the clue `k`. -/
private def clueRows : List (List ℕ) := [
  -- top left corner
  [0x0000000000, 0x0000010000, 0x0010000100, 0x0000100001, 0x0100001000, 0x0001000010,
    0x0000010000, 0x0010000100, 0x0000100001, 0x0100001000],
  -- top, above a positive literal
  [0x0000000000, 0x1000010000, 0x0010000100, 0x0000104001, 0x0100002300, 0x0001033323,
    0x1000024040, 0x0010330100, 0x0004234001, 0x0100432400],
  -- top, above a negative literal
  [0x0000000000, 0x1000010000, 0x0010000100, 0x0000100001, 0x0100001000, 0x0001000010,
    0x2300010000, 0x4023000100, 0x0040204001, 0x0100432400],
  -- top right corner
  [0x0000000000, 0x1000010000, 0x0010000100, 0x0000100000, 0x0100001000, 0x0001000010,
    0x1000010000, 0x0010000100, 0x0000100000, 0x0100001000],
  -- left
  [0x0001000010, 0x0000010000, 0x0010000104, 0x0000100002, 0x0100001004, 0x0001000010,
    0x0000010000, 0x0010000100, 0x0000100001, 0x0100001000],
  -- tile of a literal that is not in the clause
  [0x4001033010, 0x2400420000, 0x0424000104, 0x0004340002, 0x0100042404, 0x0002040420,
    0x1044324040, 0x0414330100, 0x0044234001, 0x0100432400],
  -- tile of a literal in the clause
  [0x4001033010, 0x2400420000, 0x0424000104, 0x0004340002, 0x0100042404, 0x0002040420,
    0x1044324040, 0x0400330100, 0x0044234001, 0x0100432400],
  -- right
  [0x4001000010, 0x2400010000, 0x0424000100, 0x0000100000, 0x0100001000, 0x0001000010,
    0x1000010000, 0x0010000100, 0x0000100000, 0x0100001000],
  -- bottom left corner
  [0x0001000010, 0x0000010000, 0x0010000100, 0x0000100001, 0x0100001000, 0x0001000010,
    0x0000010000, 0x0010000100, 0x0000100001, 0x0000000000],
  -- bottom, below a positive literal
  [0x0001003010, 0x1000020000, 0x0010000200, 0x0000100002, 0x0100001000, 0x0001000010,
    0x1000010000, 0x0010000100, 0x0000100001, 0x0000000000],
  -- bottom, below a negative literal
  [0x0001003010, 0x1000020000, 0x0010000100, 0x0000200001, 0x0200001000, 0x0002000010,
    0x1000010000, 0x0010000100, 0x0000100001, 0x0000000000],
  -- bottom right corner
  [0x0001000010, 0x1000010000, 0x0010000100, 0x0000100000, 0x0100001000, 0x0001000010,
    0x1000010000, 0x0010000100, 0x0000100000, 0x0000000000]]

/-- the entry `(i, j)` of the table of the kind `k` -/
private def clue (k i j : ℕ) : ℕ := (clueRows.getD k []).getD i 0 / 16 ^ (9 - j) % 16

/-- The kind of the square `(I, J)`, where `b i k` tells whether the literal `k` occurs in the
clause `i`. The square `(i + 1, k + 1)` belongs to this clause and this literal. -/
private def kind (m n : ℕ) (b : ℕ → ℕ → Bool) (I J : ℕ) : ℕ :=
  if I = 0 then
    if J = 0 then 0 else if J = 2 * n + 1 then 3 else if J % 2 = 1 then 1 else 2
  else if I = m + 1 then
    if J = 0 then 8 else if J = 2 * n + 1 then 11 else if J % 2 = 1 then 9 else 10
  else if J = 0 then 4 else if J = 2 * n + 1 then 7 else if b (I - 1) (J - 1) then 6 else 5

/-- the entry of the grid in row `r` and column `c` -/
private def code (m n : ℕ) (b : ℕ → ℕ → Bool) (r c : ℕ) : ℕ :=
  clue (kind m n b (r / 10) (c / 10)) (r % 10) (c % 10)

/-- All cells in `x` have the entry `v`, whichever kinds the squares around them have. The window
has the height `H`, and its corner lies at `(ρ, σ)` in some square. A triple `(I, J, l)` in `K` says
that the square `I` squares further down and `J` squares further right has a kind in `l`. -/
private def fixed (K : List (ℕ × ℕ × List ℕ)) (ρ σ H x v : ℕ) : Bool :=
  (List.range (20 * H)).all fun a => !has x a ||
    K.any fun y => Nat.beq y.1 ((ρ + a / 20) / 10) && Nat.beq y.2.1 ((σ + a % 20) / 10) &&
      y.2.2.all fun k => Nat.beq (clue k ((ρ + a / 20) % 10) ((σ + a % 20) % 10)) v

private theorem fixed_code {m n : ℕ} {b : ℕ → ℕ → Bool} {K : List (ℕ × ℕ × List ℕ)}
    {ρ σ H x v I J : ℕ} (h : fixed K ρ σ H x v = true)
    (hK : ∀ y ∈ K, kind m n b (I + y.1) (J + y.2.1) ∈ y.2.2) {a : ℕ} (ha : a < 20 * H)
    (hx : x.testBit a = true) : code m n b (10 * I + ρ + a / 20) (10 * J + σ + a % 20) = v := by
  have := List.all_eq_true.mp h a (List.mem_range.mpr ha)
  rw [has_eq, hx, Bool.not_true, Bool.false_or, List.any_eq_true] at this
  obtain ⟨y, hy, h1⟩ := this
  rw [Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq, List.all_eq_true] at h1
  obtain ⟨⟨h2, h3⟩, h4⟩ := h1
  have h5 := h4 _ (hK y hy)
  rw [Nat.beq_eq, h2, h3] at h5
  rw [code, show (10 * I + ρ + a / 20) / 10 = I + (ρ + a / 20) / 10 by omega,
    show (10 * I + ρ + a / 20) % 10 = (ρ + a / 20) % 10 by omega,
    show (10 * J + σ + a % 20) / 10 = J + (σ + a % 20) / 10 by omega,
    show (10 * J + σ + a % 20) % 10 = (σ + a % 20) % 10 by omega]
  exact h5

/-- all conditions on a window that do not depend on its place in the grid -/
private def sound (w : Window) (z H ρ σ : ℕ) (K : List (ℕ × ℕ × List ℕ))
    (f : List Bool → Bool) : Bool :=
  static w z H && (fixed K ρ σ H z 1 && fixed K ρ σ H w.k1 2 && fixed K ρ σ H w.k2 3 &&
    fixed K ρ σ H w.k3 4) && search w f 400 0 0 0 0 []

private theorem window_sound {m n : ℕ} {b : ℕ → ℕ → Bool} {l : ℕ × ℕ → ℕ} {R C : ℕ}
    (h : Labels R C (code m n b) l) {w : Window} {z H ρ σ : ℕ} {K : List (ℕ × ℕ × List ℕ)}
    {f : List Bool → Bool} (hs : sound w z H ρ σ K f = true) (I J : ℕ)
    (hK : ∀ y ∈ K, kind m n b (I + y.1) (J + y.2.1) ∈ y.2.2) (hR : 10 * I + ρ + H ≤ R)
    (hC : 10 * J + σ + 20 ≤ C)
    (hinp : ∀ x ∈ w.inp, (view l (10 * I + ρ) (10 * J + σ) x.1 =
      view l (10 * I + ρ) (10 * J + σ) x.2.1 ↔ x.2.2 = true)) :
    f (w.out.map fun x => decide (view l (10 * I + ρ) (10 * J + σ) x.1 =
      view l (10 * I + ρ) (10 * J + σ) x.2)) = true := by
  simp only [sound, Bool.and_eq_true] at hs
  obtain ⟨⟨h1, ⟨⟨hz, hk1⟩, hk2⟩, hk3⟩, h2⟩ := hs
  have small : ∀ a, (Nat.lor w.free z).testBit a = true → a < 20 * H := by
    intro a ha
    simp only [static, Bool.and_eq_true, Nat.beq_eq] at h1
    by_contra hc
    have h4 := shr_testBit (Nat.lor w.free z) (20 * H) (a - 20 * H)
    rw [h1.1.1.1.1.1.1.1, Nat.sub_add_cancel (by omega), ha] at h4
    simp at h4
  have hk : ∀ x, subset x w.must = true → ∀ a, x.testBit a = true → a < 20 * H := by
    intro x hx a ha
    exact small a (by rw [lor_testBit, Window.must_free ((subset_iff x w.must).mp hx a ha)]; rfl)
  have h3 := h1
  simp only [static, Bool.and_eq_true] at h3
  obtain ⟨⟨⟨⟨-, ⟨s1, s2⟩, s3⟩, -⟩, -⟩, -⟩ := h3
  exact search_sound (obeys h h1 hR hC
    (fun a ha => fixed_code hz hK (small a (by rw [lor_testBit, ha, Bool.or_true])) ha)
    (fun a ha => fixed_code hk1 hK (hk _ s1 a ha) ha)
    (fun a ha => fixed_code hk2 hK (hk _ s2 a ha) ha)
    (fun a ha => fixed_code hk3 hK (hk _ s3 a ha) ha) hinp) f _ _ _ _ _ _ h2
    (fun _ hs => absurd hs List.not_mem_nil) (fun a => by simp) fun h0 => absurd rfl h0

/-! ### The four windows

The corner of a window lies at a fixed place relative to the square it belongs to. The masks, the
wall centres and the order in which the search covers the cells are data. -/

/-- The window of a tile. `t` tells whether the literal occurs in the clause, `s` whether the
pairing on the clause wire says "satisfied" in front of the tile, and `v` whether the literal is
true. The cuts are those of `clauseCut` and `literalCut` below. -/
private def tileWindow (t s v : Bool) : Window where
  must := 0x40000f0000f8005f000ff000fe001df0018f8039d00118000380001000000000000
  exits := 0x8000100000000000000000000000000002004040080000000040000800000000000
  k1 := 0x40000000008000420001000080000010010800000000100000000000000000
  k2 := 0x80000c00004000000000000004000000000000018000080000000000000000
  k3 := bif t then
      0x400003000008005300028000a80000a000828020400100000200001000000000000
    else 0x400003000028005300028000a80000a000828020400100000200001000000000000
  ord := [
    104, 124, 123, 69, 67, 48, 223, 244, 204, 88, 108, 125, 127, 107, 106, 126, 68, 224, 145,
    184, 165, 205, 146, 147, 166, 186, 148, 167, 187, 208, 207, 245, 227, 247, 185, 210, 169,
    226, 168, 170, 189, 191, 266, 171, 151, 150, 152, 92, 131, 132, 190, 111, 206, 225, 113, 144,
    112, 188, 246, 87]
  inp := [(104, 103, s), (123, 103, false), (123, 122, s), (48, 47, v), (67, 47, false),
    (67, 66, !v)]
  out := [(113, 114), (113, 133), (132, 133), (247, 248), (247, 267), (266, 267)]

/-- the centres of the walls next to a tile -/
private def tileWalls : ℕ :=
  0x200000800000002000100400000020080000000200000000042002000000000020000000

/-- What is claimed about the cuts behind and below a tile: the value of the literal is passed on,
and the pairing on the clause wire can only turn to "satisfied" if the literal occurs in the clause
and is true. -/
private def tileGood (t s v : Bool) : List Bool → Bool
  | [a, b, c, d, e, g] =>
    (!b && (a == c)) && (!e && (d == v) && (g == !v)) && (!a || s || (t && v))
  | _ => false

private theorem tile_sound (t s v : Bool) : sound (tileWindow t s v) tileWalls 16 6 8
    [(0, 1, [1, 2, 5, 6]), (0, 2, [1, 2, 3, 5, 6, 7]), (1, 1, [bif t then 6 else 5]),
      (1, 2, [5, 6, 7]), (2, 1, [5, 6, 9, 10])] (tileGood t s v) = true := by
  cases t <;> cases s <;> cases v <;> decide +kernel

/-- the turn of a literal wire above the first clause, with two sites of each of its ends -/
private def topWindow : Window where
  must := 0x40100e0380c0301e0780f83c03e1800fb8003f0000f0000200000000000
  exits := 0x4010020080000000000000000000000000000000000000000000000000000000
  k1 := 0x401000000080200200800800002100008000020000000000000000
  k2 := 0xc030040100001001018004000017000040000000000000000
  k3 := 0x200800000120480882400200000a00000000000000200000000000
  ord := [
    142, 123, 124, 103, 84, 144, 45, 66, 105, 67, 163, 88, 64, 166, 107, 86, 108, 143, 104, 110,
    109, 129, 130, 165, 132, 85, 152, 173, 176, 87, 154, 195, 215, 145, 185, 164, 153, 205, 151,
    133, 203, 214, 65, 234, 224, 131, 184, 174, 213, 111, 204, 175, 89, 194, 155]
  inp := []
  out := [(144, 145), (144, 164), (163, 164), (154, 155), (154, 174), (173, 174)]

/-- The two ends of the turn have opposite values. -/
private theorem top_sound : sound topWindow
    0x100400000021084004000010010042040000100400400001080004000000 15 1 1
    [(0, 0, [1]), (0, 1, [2]), (1, 0, [5, 6]), (1, 1, [5, 6])]
    (fun l => l == [true, false, false, false, false, true] ||
      l == [false, false, true, true, false, false]) = true := by
  decide +kernel

/-- the left end of a clause wire -/
private def leftWindow : Window where
  must := 0x200007000060000e000040000000000000000
  exits := 0x800010000000000000000000000
  k1 := 0x20000000004000000000000000000000
  k2 := 0
  k3 := 0x2000000000200008000040000000000000000
  ord := [125, 105, 126, 145, 124, 86, 66, 87, 106, 85]
  inp := []
  out := [(87, 88), (87, 107), (106, 107)]

private theorem left_sound : sound leftWindow 0x100008000000000080000000010000800000000000 12 7 4
    [(0, 1, [1, 5, 6]), (1, 0, [4]), (1, 1, [5, 6])]
    (fun l => l == [false, false, false]) = true := by
  decide +kernel

/-- the right end of a clause wire, if its pairing says "not yet satisfied" -/
private def rightWindow : Window where
  must := 0x1000038000100000000000000000000000
  exits := 0x4000080000000000000000000000
  k1 := 0x10000000000000000000000000000
  k2 := 0
  k3 := 0x28000000000000000000000000000
  ord := [112, 92, 113, 132, 111]
  inp := [(92, 91, false), (111, 91, false), (111, 110, false)]
  out := []

private theorem right_sound : sound rightWindow 0x80004000000000000002000000000000000000 12 7 0
    [(1, 1, [7])] (fun _ => false) = true := by
  decide +kernel

/-! ### Literals and clauses -/

/-- the value of the literal `J` -/
private def lit (α : ℕ → Bool) (J : ℕ) : Bool := α (J / 2) == decide (J % 2 = 0)

/-- one of the literals before `J` in the clause `I` is true -/
private def won (b : ℕ → ℕ → Bool) (α : ℕ → Bool) (I J : ℕ) : Bool :=
  (List.range J).any fun k => b I k && lit α k

private theorem lit_succ {α : ℕ → Bool} {J : ℕ} (hJ : J % 2 = 0) : lit α (J + 1) = !lit α J := by
  unfold lit
  rw [show (J + 1) / 2 = J / 2 by omega, show (J + 1) % 2 = 1 by omega, hJ]
  cases α (J / 2) <;> rfl

private theorem won_succ {b : ℕ → ℕ → Bool} {α : ℕ → Bool} (I J : ℕ) :
    won b α I (J + 1) = (won b α I J || (b I J && lit α J)) := by
  simp [won, List.range_succ]

private theorem won_iff {b : ℕ → ℕ → Bool} {α : ℕ → Bool} {I J : ℕ} :
    won b α I J = true ↔ ∃ k < J, b I k = true ∧ α (k / 2) = decide (k % 2 = 0) := by
  simp [won, lit]

/-! ### From a division into blocks to an assignment -/

/-- Three pairs of neighbours on the two sides of the cut of the clause wire in front of the square
`(I, J)`: does each of them share a block? This is `clauseState s`, where `s` tells whether the
pairing on the wire says "satisfied". -/
private def clauseCut (l : ℕ × ℕ → ℕ) (I J : ℕ) : List Bool :=
  [decide (l (10 * I + 1, 10 * J + 1) = l (10 * I + 1, 10 * J + 2)),
    decide (l (10 * I + 1, 10 * J + 1) = l (10 * I + 2, 10 * J + 1)),
    decide (l (10 * I + 2, 10 * J) = l (10 * I + 2, 10 * J + 1))]

private def clauseState (s : Bool) : List Bool := [s, false, s]

/-- The same for the cut of the literal wire above the square `(I + 1, J)`. This is `literalState v`
if the literal has the value `v`. -/
private def literalCut (l : ℕ × ℕ → ℕ) (I J : ℕ) : List Bool :=
  [decide (l (10 * I + 8, 10 * J + 5) = l (10 * I + 8, 10 * J + 6)),
    decide (l (10 * I + 8, 10 * J + 5) = l (10 * I + 9, 10 * J + 5)),
    decide (l (10 * I + 9, 10 * J + 4) = l (10 * I + 9, 10 * J + 5))]

private def literalState (v : Bool) : List Bool := [v, false, !v]

private theorem decide_eq_bool {p : Prop} [Decidable p] {v : Bool} :
    decide p = v ↔ (p ↔ v = true) := by
  cases v <;> simp

private theorem tileGood_spec : ∀ t s v x₁ x₂ x₃ y₁ y₂ y₃ : Bool,
    tileGood t s v [x₁, x₂, x₃, y₁, y₂, y₃] = true → [y₁, y₂, y₃] = literalState v ∧
      ∃ s', [x₁, x₂, x₃] = clauseState s' ∧ (s' = true → s = true ∨ (t = true ∧ v = true)) := by
  decide

section
variable {m n : ℕ} {b : ℕ → ℕ → Bool} {l : ℕ × ℕ → ℕ}

private theorem tile_step (h : Labels (10 * (m + 2)) (10 * (2 * n + 2)) (code m n b) l) {I J : ℕ}
    (hI : I < m) (hJ : J < 2 * n) {s v : Bool} (hA : clauseCut l (I + 1) (J + 1) = clauseState s)
    (hB : literalCut l I (J + 1) = literalState v) : literalCut l (I + 1) (J + 1) = literalState v ∧
      ∃ s', clauseCut l (I + 1) (J + 2) = clauseState s' ∧
        (s' = true → s = true ∨ (b I J = true ∧ v = true)) := by
  simp only [clauseCut, clauseState, List.cons.injEq, and_true, decide_eq_bool] at hA
  simp only [literalCut, literalState, List.cons.injEq, and_true, decide_eq_bool] at hB
  have hw := window_sound h (tile_sound (b I J) s v) I J (by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> unfold kind
    · split_ifs <;> simp <;> omega
    · split_ifs <;> simp <;> omega
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), Nat.add_sub_cancel, Nat.add_sub_cancel]
      cases b I J <;> simp
    · split_ifs <;> simp <;> omega
    · split_ifs <;> simp <;> omega) (by omega) (by omega) (by
    intro x hx
    simp only [tileWindow, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [view]
    · exact eq_comm.trans hA.1
    · exact eq_comm.trans hA.2.1
    · exact eq_comm.trans hA.2.2
    · exact eq_comm.trans hB.1
    · exact eq_comm.trans hB.2.1
    · exact eq_comm.trans hB.2.2)
  exact tileGood_spec _ _ _ _ _ _ _ _ _ hw

private theorem top_step (h : Labels (10 * (m + 2)) (10 * (2 * n + 2)) (code m n b) l) (hm : 0 < m)
    {j : ℕ} (hj : j < n) : ∃ v, literalCut l 0 (2 * j + 1) = literalState v ∧
      literalCut l 0 (2 * j + 2) = literalState (!v) := by
  have hw := window_sound h top_sound 0 (2 * j + 1) (by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> dsimp only <;> unfold kind <;> split_ifs <;> simp <;>
      omega) (by omega) (by omega) (by simp [topWindow])
  have key : ∀ x₁ x₂ x₃ y₁ y₂ y₃ : Bool,
      ([x₁, x₂, x₃, y₁, y₂, y₃] == [true, false, false, false, false, true] ||
        [x₁, x₂, x₃, y₁, y₂, y₃] == [false, false, true, true, false, false]) = true →
      ∃ v, [x₁, x₂, x₃] = literalState v ∧ [y₁, y₂, y₃] = literalState (!v) := by decide
  exact key _ _ _ _ _ _ hw

private theorem left_step (h : Labels (10 * (m + 2)) (10 * (2 * n + 2)) (code m n b) l) (hn : 0 < n)
    {I : ℕ} (hI : I < m) : clauseCut l (I + 1) 1 = clauseState false := by
  have hw := window_sound h left_sound I 0 (by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl <;> dsimp only <;> unfold kind <;> split_ifs <;> simp <;>
      omega) (by omega) (by omega) (by simp [leftWindow])
  exact eq_of_beq hw

private theorem right_step (h : Labels (10 * (m + 2)) (10 * (2 * n + 2)) (code m n b) l) {I : ℕ}
    (hI : I < m) : clauseCut l (I + 1) (2 * n + 1) ≠ clauseState false := by
  intro hA
  simp only [clauseCut, clauseState, List.cons.injEq, and_true, decide_eq_bool] at hA
  have hw := window_sound h right_sound I (2 * n) (by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl
    dsimp only
    unfold kind
    split_ifs <;> simp <;> omega) (by omega) (by omega) (by
    intro x hx
    simp only [rightWindow, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> dsimp only [view]
    · exact eq_comm.trans hA.1
    · exact eq_comm.trans hA.2.1
    · exact eq_comm.trans hA.2.2)
  exact Bool.false_ne_true hw

/-- A division into blocks makes at least one literal of each clause true, if the value of the
variable `j` is read off at the wire of its positive literal. -/
private theorem exists_assignment (h : Labels (10 * (m + 2)) (10 * (2 * n + 2)) (code m n b) l)
    (hn : 0 < n) : ∃ α : ℕ → Bool, ∀ I < m, won b α I (2 * n) = true := by
  let α : ℕ → Bool := fun j => decide (literalCut l 0 (2 * j + 1) = literalState true)
  have start : 0 < m → ∀ J < 2 * n, literalCut l 0 (J + 1) = literalState (lit α J) := by
    intro hm J hJ
    obtain ⟨x, hx, hx'⟩ := top_step h hm (show J / 2 < n by omega)
    have hα : α (J / 2) = x := by
      simp only [α, hx]
      cases x <;> decide
    rcases Nat.mod_two_eq_zero_or_one J with h0 | h0
    · rw [show J + 1 = 2 * (J / 2) + 1 by omega, hx]
      simp [lit, hα, h0]
    · rw [show J + 1 = 2 * (J / 2) + 2 by omega, hx']
      simp [lit, hα, h0]
  have row : ∀ I < m, (∀ J < 2 * n, literalCut l I (J + 1) = literalState (lit α J)) →
      ∀ J ≤ 2 * n, ∃ s, clauseCut l (I + 1) (J + 1) = clauseState s ∧
        (s = true → won b α I J = true) := by
    intro I hI hB J
    induction J with
    | zero => exact fun _ => ⟨false, left_step h hn hI, fun h0 => absurd h0 Bool.false_ne_true⟩
    | succ J ih =>
      intro hJ
      obtain ⟨s, hs, hs'⟩ := ih (by omega)
      obtain ⟨-, s', h1, h2⟩ := tile_step h hI (by omega) hs (hB J (by omega))
      refine ⟨s', h1, fun h3 => ?_⟩
      rw [won_succ, Bool.or_eq_true, Bool.and_eq_true]
      exact (h2 h3).imp_left hs'
  have col : ∀ I < m, ∀ J < 2 * n, literalCut l I (J + 1) = literalState (lit α J) := by
    intro I
    induction I with
    | zero => exact fun hm => start hm
    | succ I ih =>
      intro hI J hJ
      obtain ⟨s, hs, -⟩ := row I (by omega) (ih (by omega)) J (by omega)
      exact (tile_step h (by omega) hJ hs (ih (by omega) J hJ)).1
  refine ⟨α, fun I hI => ?_⟩
  obtain ⟨s, hs, hs'⟩ := row I hI (col I hI) (2 * n) le_rfl
  cases s
  · exact absurd hs (right_step h hI)
  · exact hs' rfl

end

/-! ### A division into blocks from a table of shapes -/

/-- the shapes of the blocks, listed so that every cell after the first touches an earlier one -/
private def shapes : List (List (ℕ × ℕ)) := [
  [(0, 1), (1, 1), (1, 0), (1, 2), (2, 1)],
  [(0, 1), (1, 1), (1, 0), (2, 1), (2, 2)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 1)],
  [(0, 0), (0, 1), (0, 2), (0, 3), (1, 2)],
  [(0, 1), (1, 1), (1, 0), (1, 2), (1, 3)],
  [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1)],
  [(0, 2), (1, 2), (1, 1), (1, 0), (2, 1)],
  [(0, 1), (0, 2), (1, 1), (1, 0), (1, 2)],
  [(0, 2), (1, 2), (1, 1), (1, 0), (1, 3)],
  [(0, 1), (1, 1), (1, 0), (1, 2), (2, 0)],
  [(0, 0), (0, 1), (1, 1), (1, 2), (2, 1)],
  [(0, 1), (1, 1), (2, 1), (2, 0), (3, 1)],
  [(0, 0), (1, 0), (1, 1), (2, 0), (3, 0)],
  [(0, 0), (0, 1), (0, 2), (1, 1), (2, 1)],
  [(0, 0), (0, 1), (1, 0), (1, 1), (2, 1)],
  [(0, 1), (1, 1), (2, 1), (2, 0), (2, 2)],
  [(0, 0), (0, 1), (1, 0), (1, 1), (2, 0)],
  [(0, 1), (1, 1), (1, 0), (2, 0), (2, 1)],
  [(0, 0), (0, 1), (1, 0), (1, 1), (1, 2)],
  [(0, 1), (1, 1), (1, 2), (2, 1), (2, 0)],
  [(0, 2), (1, 2), (1, 1), (1, 0), (2, 2)],
  [(0, 0), (1, 0), (2, 0), (2, 1), (3, 0)],
  [(0, 0), (0, 1), (1, 1), (2, 1), (2, 2)],
  [(0, 0), (0, 1), (1, 0), (2, 0), (2, 1)],
  [(0, 0), (1, 0), (2, 0), (3, 0), (3, 1)],
  [(0, 0), (1, 0), (1, 1), (2, 0), (2, 1)],
  [(0, 0), (1, 0), (1, 1), (1, 2), (2, 0)],
  [(0, 0), (0, 1), (1, 1), (2, 1), (2, 0)]]

/-- the cell with the code `p`: cell `p % 5` of the shape `p / 5` -/
private def spot (p : ℕ) : ℕ × ℕ := (shapes.getD (p / 5) []).getD (p % 5) (0, 0)

private instance instDecidableRelSide : DecidableRel Side := fun _ _ =>
  inferInstanceAs (Decidable (_ ∨ _))

/-- the number of neighbours of a cell in its shape -/
private def deg (p : ℕ) : ℕ :=
  (Finset.univ.filter fun k : Fin 5 => Side (spot p) (spot (5 * (p / 5) + k))).card

private theorem spot_lt : ∀ p < 140, (spot p).1 < 5 ∧ (spot p).2 < 5 := by decide +kernel

private theorem spot_grow : ∀ s < 28, ∀ k : Fin 5, k ≠ 0 → ∃ k' < k,
    Side (spot (5 * s + k')) (spot (5 * s + k)) := by
  decide +kernel

/-- Let `P r c` say which shape the block of the cell `(r, c)` has and which cell of the shape this
is. If the five cells of each of these blocks are where they should be and agree with their clues,
then the blocks are a division as FIVE CELLS asks for. -/
private theorem feasible_of_codes {i : FiveCellsInstance} {P : ℕ → ℕ → ℕ}
    (hP : ∀ r < rows i, ∀ c < cols i, P r c < 140)
    (hstep : ∀ r < rows i, ∀ c < cols i, ∀ k < 5, ∃ r' < rows i, ∃ c' < cols i,
      P r' c' = 5 * (P r c / 5) + k ∧
      r' + (spot (P r c)).1 = r + (spot (5 * (P r c / 5) + k)).1 ∧
      c' + (spot (P r c)).2 = c + (spot (5 * (P r c / 5) + k)).2)
    (hclue : ∀ r < rows i, ∀ c < cols i, (i.getD r []).getD c 0 ≠ 0 →
      deg (P r c) + ((i.getD r []).getD c 0 - 1) = 4) : FiveCellsFeasible i := by
  classical
  let p : Fin (rows i) × Fin (cols i) → ℕ := fun x => P x.1 x.2
  let block : Fin (rows i) × Fin (cols i) → ℕ := fun x =>
    Nat.pair (Nat.pair (x.1 + 10 - (spot (p x)).1) (x.2 + 10 - (spot (p x)).2)) (p x / 5)
  have hp : ∀ x, p x < 140 := fun x => hP _ x.1.isLt _ x.2.isLt
  have hblock : ∀ x y, block y = block x ↔ p y / 5 = p x / 5 ∧
      y.1.val + (spot (p x)).1 = x.1.val + (spot (p y)).1 ∧
      y.2.val + (spot (p x)).2 = x.2.val + (spot (p y)).2 := by
    intro x y
    have h1 := spot_lt _ (hp x)
    have h2 := spot_lt _ (hp y)
    simp only [block, Nat.pair_eq_pair]
    omega
  -- the cells of the block of `x`
  have hg : ∀ x, ∃ g : Fin 5 → Fin (rows i) × Fin (cols i), ∀ k : Fin 5,
      p (g k) = 5 * (p x / 5) + k ∧
      (g k).1.val + (spot (p x)).1 = x.1.val + (spot (5 * (p x / 5) + k)).1 ∧
      (g k).2.val + (spot (p x)).2 = x.2.val + (spot (5 * (p x / 5) + k)).2 := by
    intro x
    have h : ∀ k : Fin 5, ∃ y : Fin (rows i) × Fin (cols i), p y = 5 * (p x / 5) + k ∧
        y.1.val + (spot (p x)).1 = x.1.val + (spot (5 * (p x / 5) + k)).1 ∧
        y.2.val + (spot (p x)).2 = x.2.val + (spot (5 * (p x / 5) + k)).2 := by
      intro k
      obtain ⟨r, hr, c, hc, h1, h2, h3⟩ := hstep _ x.1.isLt _ x.2.isLt k k.isLt
      exact ⟨(⟨r, hr⟩, ⟨c, hc⟩), h1, h2, h3⟩
    exact ⟨fun k => (h k).choose, fun k => (h k).choose_spec⟩
  have hinj : ∀ x (g : Fin 5 → Fin (rows i) × Fin (cols i)), (∀ k : Fin 5,
      p (g k) = 5 * (p x / 5) + k ∧
      (g k).1.val + (spot (p x)).1 = x.1.val + (spot (5 * (p x / 5) + k)).1 ∧
      (g k).2.val + (spot (p x)).2 = x.2.val + (spot (5 * (p x / 5) + k)).2) →
      Function.Injective g := by
    intro x g h k k' hk
    have h1 := (h k).1
    have h2 := (h k').1
    rw [hk] at h1
    exact Fin.ext (by omega)
  have hmem : ∀ x (g : Fin 5 → Fin (rows i) × Fin (cols i)), (∀ k : Fin 5,
      p (g k) = 5 * (p x / 5) + k ∧
      (g k).1.val + (spot (p x)).1 = x.1.val + (spot (5 * (p x / 5) + k)).1 ∧
      (g k).2.val + (spot (p x)).2 = x.2.val + (spot (5 * (p x / 5) + k)).2) →
      ∀ y, block y = block x ↔ ∃ k, g k = y := by
    intro x g h y
    rw [hblock]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨p y % 5, Nat.mod_lt _ (by omega)⟩, ?_⟩
      obtain ⟨-, h5, h6⟩ := h ⟨p y % 5, Nat.mod_lt _ (by omega)⟩
      have h7 : 5 * (p x / 5) + p y % 5 = p y := by omega
      simp only [h7] at h5 h6
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    · rintro ⟨k, rfl⟩
      obtain ⟨h4, h5, h6⟩ := h k
      have := k.isLt
      rw [h4]
      exact ⟨by omega, h5, h6⟩
  refine ⟨block, fun x => ?_, fun x => ?_, fun x hx => ?_⟩
  · obtain ⟨g, h⟩ := hg x
    rw [show (Finset.univ.filter fun y => block y = block x) = Finset.univ.image g by
      ext y; simp [hmem x g h y], Finset.card_image_of_injective _ (hinj x g h)]
    rfl
  · obtain ⟨g, h⟩ := hg x
    have hs : p x / 5 < 28 := by have := hp x; omega
    have hgm : ∀ k, block (g k) = block x := fun k => (hmem x g h _).mpr ⟨k, rfl⟩
    have reach : ∀ k, ∀ hk : k < 5, ((Grid i).induce {y | block y = block x}).Reachable
        ⟨g 0, hgm 0⟩ ⟨g ⟨k, hk⟩, hgm _⟩ := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro hk
        by_cases h0 : k = 0
        · subst h0; exact SimpleGraph.Reachable.refl _
        · obtain ⟨k', hk', hside⟩ := spot_grow _ hs ⟨k, hk⟩ (by simpa [Fin.ext_iff] using h0)
          refine (ih k' hk' k'.isLt).trans (SimpleGraph.Adj.reachable ?_)
          refine (grid_adj (g k') (g ⟨k, hk⟩)).mpr ?_
          have h1 := (h k').2
          have h2 := (h ⟨k, hk⟩).2
          unfold Side at *
          dsimp only at *
          omega
    have conn : ∀ u : {y | block y = block x},
        ((Grid i).induce {y | block y = block x}).Reachable ⟨g 0, hgm 0⟩ u := by
      rintro ⟨u, hu⟩
      obtain ⟨k, rfl⟩ := (hmem x g h u).mp hu
      exact reach k k.isLt
    have : Nonempty {y | block y = block x} := ⟨⟨x, rfl⟩⟩
    exact ⟨fun u v => (conn u).symm.trans (conn v)⟩
  · obtain ⟨g, h⟩ := hg x
    have hset : (Finset.univ.filter fun y => (Grid i).Adj x y ∧ block y = block x) =
        (Finset.univ.filter fun k : Fin 5 =>
          Side (spot (p x)) (spot (5 * (p x / 5) + k))).image g := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hmem x g h y]
      constructor
      · rintro ⟨h1, k, rfl⟩
        refine ⟨k, ?_, rfl⟩
        rw [grid_adj] at h1
        have h2 := (h k).2
        unfold Side at *
        dsimp only at *
        omega
      · rintro ⟨k, h1, rfl⟩
        refine ⟨?_, k, rfl⟩
        rw [grid_adj]
        have h2 := (h k).2
        unfold Side at *
        dsimp only at *
        omega
    rw [hset, Finset.card_image_of_injective _ (hinj x g h)]
    exact hclue _ x.1.isLt _ x.2.isLt hx

/-! ### The canonical division into blocks -/

/-- The tables of the 22 states of a square, with one hexadecimal number per row and two digits per
cell: the code of the cell as in `spot`. -/
private def solRows : List (List ℕ) := [
  -- top left corner
  [0x3c0f101112000f101112, 0x3d3e0013020103001302, 0x3f020103000402010300, 0x40000402010300040201,
    0x02010300040201030004, 0x3c040201030004020103, 0x3d3e0004020103000402, 0x3f020103000402010300,
    0x40000402010300040201, 0x02010300040201030004],
  -- top, positive literal: false, true
  [0x000f101112000f101112, 0x01030013020103001302, 0x04020103000402010300, 0x0300040201037d040201,
    0x02010300044b7e7f8204, 0x00040201034c80818384, 0x010300044e4d4f00860a, 0x04020103232402010300,
    0x03000426252728040201, 0x020103002b2a292c0004],
  [0x000f101112000f101112, 0x01030013020103001302, 0x04020103000402010300, 0x03000402010355040201,
    0x02010300045756464704, 0x00040201035859484946, 0x01030004191a1b004a48, 0x040201031c1d02010300,
    0x0300040a0b0c0d040201, 0x020103000e191a1b0004],
  -- top, negative literal: false, true
  [0x000f101112000f101112, 0x01030013020103001302, 0x04020103000402010300, 0x03000402010300040201,
    0x02010300040201030004, 0x47040201030004020103, 0x49464704020103000402, 0x4a48495a5b0402010300,
    0x03004a5c5d5e28040201, 0x020103002b2a292c0004],
  [0x000f101112000f101112, 0x01030013020103001302, 0x04020103000402010300, 0x03000402010300040201,
    0x02010300040201030004, 0x85040201030004020103, 0x0b0c0d04020103000402, 0x0e0a0b0c0d0402010300,
    0x03000e0a0b0c0d040201, 0x020103000e191a1b0004],
  -- top right corner
  [0x000f101112000f101112, 0x01030013020103001337, 0x04020103000402010338, 0x03000402010300043a39,
    0x0201030004020103003b, 0x00040201030004020103, 0x01030004020103000437, 0x04020103000402010338,
    0x03000402010300043a39, 0x0201030004020103003b],
  -- left
  [0x3c040201030004020103, 0x3d3e000402010300042f, 0x3f020103000402010331, 0x40000402010300042120,
    0x02010300040201030022, 0x3c040201030004020103, 0x3d3e0004020103000402, 0x3f020103000402010300,
    0x40000402010300040201, 0x02010300040201030004],
  -- literal not in the clause: clause not yet satisfied and literal false or true, then satisfied
  [0x2d040201035051020103, 0x2e30050405525300042f, 0x1e070607065402010331, 0x1f000809080905042120,
    0x02010323240706323322, 0x00042625272808093435, 0x0103002b2a292c003602, 0x04020103232402010300,
    0x03000426252728040201, 0x020103002b2a292c0004],
  [0x2d040201031c1d020103, 0x2e30050441424300042f, 0x1e070687884402010331, 0x1f000809894505042120,
    0x0201038b8a0706323322, 0x00040a0b0c0d08093435, 0x0103000e191a1b003602, 0x040201031c1d02010300,
    0x0300040a0b0c0d040201, 0x020103000e191a1b0004],
  [0x05040201032324020103, 0x06323304262527000407, 0x0809343573740201032d, 0x3000364b753233042f2e,
    0x0201034c76773435311e, 0x00044e4d4f283621201f, 0x0103002b2a292c002202, 0x04020103232402010300,
    0x03000426252728040201, 0x020103002b2a292c0004],
  [0x05040201031c1d020103, 0x06323304414243000407, 0x0809343569440201032d, 0x300036376a455f042f2e,
    0x020103386b6c6061311e, 0x00043a396d636221201f, 0x0103003b191a1b002202, 0x040201031c1d02010300,
    0x0300040a0b0c0d040201, 0x020103000e191a1b0004],
  -- literal in the clause: not yet satisfied and literal false or true, then satisfied
  [0x2d040201035051020103, 0x2e30050405525300042f, 0x1e070607065402010331, 0x1f000809080905042120,
    0x02010323240706323322, 0x00042625272808093435, 0x0103002b2a292c003602, 0x04020103232402010300,
    0x03000426252728040201, 0x020103002b2a292c0004],
  [0x2d040201031c1d020103, 0x2e300504414243000407, 0x1e07066e6f440201032d, 0x1f00080970455f042f2e,
    0x0201032d71726061311e, 0x00042f2e30636221201f, 0x0103311e191a1b002202, 0x0421201f1c1d02010300,
    0x0300220a0b0c0d040201, 0x020103000e191a1b0004],
  [0x05040201035051020103, 0x06323304785253000407, 0x0809343579540201032d, 0x3000364b7a3233042f2e,
    0x0201034c7b7c3435311e, 0x00044e4d4f283621201f, 0x0103002b2a292c002202, 0x04020103232402010300,
    0x03000426252728040201, 0x020103002b2a292c0004],
  [0x05040201031c1d020103, 0x06323304414243000407, 0x0809343569440201032d, 0x300036376a453c042f2e,
    0x020103386b6c3d3e311e, 0x00043a396d553f21201f, 0x0103003b575640002202, 0x04020103585902010300,
    0x0300040a0b0c0d040201, 0x020103000e191a1b0004],
  -- right
  [0x05040201030004020103, 0x06323304020103000437, 0x08093435000402010338, 0x30003602010300043a39,
    0x0201030004020103003b, 0x00040201030004020103, 0x01030004020103000437, 0x04020103000402010338,
    0x03000402010300043a39, 0x0201030004020103003b],
  -- bottom left corner
  [0x3c040201030004020103, 0x3d3e0004020103000402, 0x3f020103000402010300, 0x40000402010300040201,
    0x02010300040201030004, 0x3c040201030004020103, 0x3d3e0004020103000402, 0x3f020103000402010300,
    0x40140402010314040201, 0x16151718041615171804],
  -- bottom, positive literal: false, true
  [0x00040201032324020103, 0x01030004262527640402, 0x04020103006766654647, 0x03000402010300684849,
    0x0201030004020103004a, 0x00040201030004020103, 0x01030004020103000402, 0x04020103000402010300,
    0x03140402010314040201, 0x16151718041615171804],
  [0x00040201031c1d020103, 0x010300040a0b0c0d0402, 0x04020103000e0a0b0c0d, 0x030004020103000e0a0b,
    0x0201030004020103000e, 0x00040201030004020103, 0x01030004020103000402, 0x04020103000402010300,
    0x03140402010314040201, 0x16151718041615171804],
  -- bottom, negative literal: false, true
  [0x00040201032324020103, 0x01030004262527000402, 0x04020103232402010300, 0x0c0d0426252700040201,
    0x0a0b0c0d1e0201030004, 0x000e21201f0004020103, 0x01030022020103000402, 0x04020103000402010300,
    0x03140402010314040201, 0x16151718041615171804],
  [0x00040201031c1d020103, 0x01030004191a1b000402, 0x040201031c1d02010300, 0x5a5b0441424300040201,
    0x5c5d5e64440201030004, 0x00676665450004020103, 0x01030068020103000402, 0x04020103000402010300,
    0x03140402010314040201, 0x16151718041615171804],
  -- bottom right corner
  [0x00040201030004020103, 0x01030004020103000437, 0x04020103000402010338, 0x03000402010300043a39,
    0x0201030004020103003b, 0x00040201030004020103, 0x01030004020103000437, 0x04020103000402010338,
    0x03140402010314043a39, 0x1615171804161517183b]]

private def sol (a i j : ℕ) : ℕ := (solRows.getD a []).getD i 0 / 256 ^ (9 - j) % 256

/-- the kind of a square in a given state -/
private def kindOf : List ℕ := [0, 1, 1, 2, 2, 3, 4, 5, 5, 5, 5, 6, 6, 6, 6, 7, 8, 9, 9, 10, 10, 11]

/-! Labels of the four sides of a square in a given state. Two squares fit together if the labels of
their common side agree; the labels `98` and `99` mark the border of the grid. -/

private def right : List ℕ :=
  [20, 30, 31, 20, 20, 99, 0, 0, 0, 1, 1, 0, 1, 1, 1, 99, 21, 32, 33, 21, 21, 99]
private def left : List ℕ :=
  [98, 20, 20, 31, 30, 20, 98, 0, 0, 1, 1, 0, 0, 1, 1, 1, 98, 21, 21, 33, 32, 21]
private def down : List ℕ :=
  [40, 50, 51, 50, 51, 41, 40, 50, 51, 50, 51, 50, 51, 50, 51, 41, 99, 99, 99, 99, 99, 99]
private def up : List ℕ :=
  [98, 98, 98, 98, 98, 98, 40, 50, 51, 50, 51, 50, 51, 50, 51, 41, 40, 50, 51, 50, 51, 41]

/-- `f n`; matching on `n` makes the kernel compute the number `n` only once -/
private def eval (n : ℕ) (f : ℕ → Bool) : Bool :=
  match n with
  | 0 => f 0
  | n + 1 => f (n + 1)

private theorem eval_eq (n : ℕ) (f : ℕ → Bool) : eval n f = f n := by
  cases n <;> rfl

/-- The code `q` stands at `(i, j)` in every square whose side in the list `u` fits the side of the
square `a` in the list `t`. -/
private def joins (t u : List ℕ) (a i j q : ℕ) : Bool :=
  Nat.blt (t.getD a 99) 90 &&
    (List.range 22).all fun c => !Nat.beq (t.getD a 99) (u.getD c 99) || Nat.beq (sol c i j) q

/-- The code `q` stands at `(i - 10, j - 10)`, in the square `a` or in the square on that side. -/
private def there (a i j q : ℕ) : Bool :=
  bif Nat.beq (i / 10) 1 then
    bif Nat.beq (j / 10) 1 then Nat.beq (sol a (i % 10) (j % 10)) q
    else bif Nat.beq (j / 10) 2 then joins right left a (i % 10) (j % 10) q
    else joins left right a (i % 10) (j % 10) q
  else Nat.beq (j / 10) 1 &&
    bif Nat.beq (i / 10) 2 then joins down up a (i % 10) (j % 10) q
    else Nat.beq (i / 10) 0 && joins up down a (i % 10) (j % 10) q

/-- The five cells of the block of the cell `(i, j)` with the code `p` are where they should be, and
the cell agrees with its clue. -/
private def fit (a i j p : ℕ) : Bool :=
  Nat.blt p 140 &&
  ((List.range 5).all fun k => eval (5 * (p / 5) + k) fun q =>
    eval (i + 10 + (spot q).1 - (spot p).1) fun i' =>
      eval (j + 10 + (spot q).2 - (spot p).2) fun j' => there a i' j' q) &&
  eval (clue (kindOf.getD a 0) i j) fun c => Nat.beq c 0 || Nat.beq (deg p + c) 5

private theorem fit_all : ((List.range 22).all fun a => (List.range 10).all fun i =>
    (List.range 10).all fun j => eval (sol a i j) (fit a i j)) = true := by
  decide +kernel

/-- the grid with `m + 2` rows of `2 n + 2` squares -/
private def grid (m n : ℕ) (b : ℕ → ℕ → Bool) : FiveCellsInstance :=
  (List.range (10 * (m + 2))).map fun r => (List.range (10 * (2 * n + 2))).map (code m n b r)

private theorem rows_grid (m n : ℕ) (b : ℕ → ℕ → Bool) : rows (grid m n b) = 10 * (m + 2) := by
  simp [grid]

private theorem cols_grid (m n : ℕ) (b : ℕ → ℕ → Bool) : cols (grid m n b) = 10 * (2 * n + 2) := by
  rw [cols, grid, show 10 * (m + 2) = (10 * m + 19) + 1 by omega, List.range_succ_eq_map]
  simp

private theorem getD_map_range {β : Type*} (N : ℕ) (f : ℕ → β) (d : β) {k : ℕ} (hk : k < N) :
    ((List.range N).map f).getD k d = f k := by
  simp [List.getD_eq_getElem?_getD, hk]

private theorem entry_grid {m n : ℕ} {b : ℕ → ℕ → Bool} {r c : ℕ} (hr : r < 10 * (m + 2))
    (hc : c < 10 * (2 * n + 2)) : ((grid m n b).getD r []).getD c 0 = code m n b r c := by
  rw [grid, getD_map_range _ _ _ hr, getD_map_range _ _ _ hc]

/-- the state of the square `(I, J)` in the canonical division -/
private def square (m n : ℕ) (b : ℕ → ℕ → Bool) (α : ℕ → Bool) (I J : ℕ) : ℕ :=
  if I = 0 then
    if J = 0 then 0 else if J = 2 * n + 1 then 5
    else (if J % 2 = 1 then 1 else 3) + (lit α (J - 1)).toNat
  else if I = m + 1 then
    if J = 0 then 16 else if J = 2 * n + 1 then 21
    else (if J % 2 = 1 then 17 else 19) + (lit α (J - 1)).toNat
  else if J = 0 then 6 else if J = 2 * n + 1 then 15
  else (if b (I - 1) (J - 1) then 11 else 7) + 2 * (won b α (I - 1) (J - 1)).toNat +
    (lit α (J - 1)).toNat

section
variable {m n : ℕ} {b : ℕ → ℕ → Bool} {α : ℕ → Bool}

private theorem square_lt (I J : ℕ) : square m n b α I J < 22 := by
  have h : ∀ x : Bool, x.toNat ≤ 1 := by decide
  have h1 := h (lit α (J - 1))
  have h2 := h (won b α (I - 1) (J - 1))
  unfold square
  split_ifs <;> omega

private theorem kind_square (I J : ℕ) :
    kind m n b I J = kindOf.getD (square m n b α I J) 0 := by
  unfold kind square
  generalize lit α (J - 1) = x
  generalize won b α (I - 1) (J - 1) = y
  split_ifs <;> cases x <;> cases y <;> rfl

private theorem square_top {J : ℕ} (h : 0 < J) (h' : J ≤ 2 * n) :
    square m n b α 0 J = (if J % 2 = 1 then 1 else 3) + (lit α (J - 1)).toNat := by
  rw [square, ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem square_bot {J : ℕ} (h : 0 < J) (h' : J ≤ 2 * n) :
    square m n b α (m + 1) J = (if J % 2 = 1 then 17 else 19) + (lit α (J - 1)).toNat := by
  rw [square, ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (by omega),
    ite_eq_right (by omega)]

private theorem square_mid {I J : ℕ} (hI : 0 < I) (hI' : I ≤ m) (h : 0 < J) (h' : J ≤ 2 * n) :
    square m n b α I J = (if b (I - 1) (J - 1) then 11 else 7) +
      2 * (won b α (I - 1) (J - 1)).toNat + (lit α (J - 1)).toNat := by
  rw [square, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega)]

private theorem square_left (I : ℕ) :
    square m n b α I 0 = if I = 0 then 0 else if I = m + 1 then 16 else 6 := by
  simp [square]

private theorem square_right (I : ℕ) :
    square m n b α I (2 * n + 1) = if I = 0 then 5 else if I = m + 1 then 21 else 15 := by
  simp [square]

private theorem right_left (h : ∀ I < m, won b α I (2 * n) = true) {I J : ℕ} (hI : I < m + 2)
    (hJ : J < 2 * n + 1) :
    right.getD (square m n b α I J) 99 = left.getD (square m n b α I (J + 1)) 99 := by
  have hI' : I = 0 ∨ I = m + 1 ∨ (0 < I ∧ I ≤ m) := by omega
  rcases Nat.eq_zero_or_pos J with rfl | hJ0
  · rw [square_left]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [show (0 : ℕ) + 1 = 2 * 0 + 1 by rfl, square_right]
      rcases hI' with rfl | rfl | ⟨h1, h2⟩
      · rfl
      · simp only [Nat.succ_ne_zero, ite_true, ite_false]; rfl
      · exact absurd (h (I - 1) (by omega)) (by simp [won])
    · rcases hI' with rfl | rfl | ⟨h1, h2⟩
      · rw [square_top (by omega) (by omega)]
        cases lit α (0 + 1 - 1) <;> rfl
      · rw [square_bot (by omega) (by omega)]
        simp only [Nat.succ_ne_zero, ite_true, ite_false]
        cases lit α (0 + 1 - 1) <;> rfl
      · rw [square_mid h1 h2 (by omega) (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), show won b α (I - 1) (0 + 1 - 1) = false from rfl]
        cases lit α (0 + 1 - 1) <;> cases b (I - 1) (0 + 1 - 1) <;> rfl
  · obtain ⟨K, rfl⟩ : ∃ K, J = K + 1 := ⟨J - 1, by omega⟩
    rcases Nat.lt_or_ge (K + 1) (2 * n) with hK | hK
    · rcases hI' with rfl | rfl | ⟨h1, h2⟩
      · rw [square_top (by omega) (by omega), square_top (by omega) (by omega),
          Nat.add_sub_cancel, Nat.add_sub_cancel]
        rcases Nat.mod_two_eq_zero_or_one K with h0 | h0
        · rw [lit_succ h0, ite_eq_left (by omega), ite_eq_right (by omega)]
          cases lit α K <;> rfl
        · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
          cases lit α K <;> cases lit α (K + 1) <;> rfl
      · rw [square_bot (by omega) (by omega), square_bot (by omega) (by omega),
          Nat.add_sub_cancel, Nat.add_sub_cancel]
        rcases Nat.mod_two_eq_zero_or_one K with h0 | h0
        · rw [lit_succ h0, ite_eq_left (by omega), ite_eq_right (by omega)]
          cases lit α K <;> rfl
        · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
          cases lit α K <;> cases lit α (K + 1) <;> rfl
      · rw [square_mid h1 h2 (by omega) (by omega), square_mid h1 h2 (by omega) (by omega),
          Nat.add_sub_cancel, Nat.add_sub_cancel, won_succ]
        cases b (I - 1) K <;> cases b (I - 1) (K + 1) <;> cases won b α (I - 1) K <;>
          cases lit α K <;> cases lit α (K + 1) <;> rfl
    · have hn : K + 1 = 2 * n := by omega
      rw [show K + 1 + 1 = 2 * n + 1 by omega, square_right]
      rcases hI' with rfl | rfl | ⟨h1, h2⟩
      · rw [square_top (by omega) (by omega), ite_eq_right (by omega), ite_eq_left rfl]
        cases lit α (K + 1 - 1) <;> rfl
      · rw [square_bot (by omega) (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_left rfl]
        cases lit α (K + 1 - 1) <;> rfl
      · have h3 := h (I - 1) (by omega)
        rw [← hn, won_succ] at h3
        rw [ite_eq_right (show ¬ I = 0 by omega), ite_eq_right (show ¬ I = m + 1 by omega),
          square_mid h1 h2 (by omega) (by omega), Nat.add_sub_cancel]
        revert h3
        cases b (I - 1) K <;> cases won b α (I - 1) K <;> cases lit α K <;> decide

private theorem down_up {I J : ℕ} (hI : I < m + 1) (hJ : J < 2 * n + 2) :
    down.getD (square m n b α I J) 99 = up.getD (square m n b α (I + 1) J) 99 := by
  have hJ' : J = 0 ∨ J = 2 * n + 1 ∨ (0 < J ∧ J ≤ 2 * n) := by omega
  rcases hJ' with rfl | rfl | ⟨h1, h2⟩
  · rw [square_left, square_left]
    split_ifs <;> first | contradiction | omega | rfl
  · rw [square_right, square_right]
    split_ifs <;> first | contradiction | omega | rfl
  · have key : ∀ x : Bool, ∀ k ∈ [1, 3, 7, 9, 11, 13],
        down.getD (k + x.toNat) 99 = 50 + x.toNat := by decide
    have key' : ∀ x : Bool, ∀ k ∈ [7, 9, 11, 13, 17, 19],
        up.getD (k + x.toNat) 99 = 50 + x.toNat := by decide
    have h3 : ∃ k ∈ [1, 3, 7, 9, 11, 13], square m n b α I J = k + (lit α (J - 1)).toNat := by
      rcases Nat.eq_zero_or_pos I with rfl | h3
      · exact ⟨_, by split_ifs <;> simp, square_top h1 h2⟩
      · exact ⟨_, by cases won b α (I - 1) (J - 1) <;> split_ifs <;> simp,
          square_mid h3 (by omega) h1 h2⟩
    have h4 : ∃ k ∈ [7, 9, 11, 13, 17, 19],
        square m n b α (I + 1) J = k + (lit α (J - 1)).toNat := by
      rcases Nat.lt_or_ge I m with h4 | h4
      · exact ⟨_, by cases won b α (I + 1 - 1) (J - 1) <;> split_ifs <;> simp,
          square_mid (by omega) h4 h1 h2⟩
      · obtain rfl : I = m := by omega
        exact ⟨_, by split_ifs <;> simp, square_bot h1 h2⟩
    obtain ⟨k, hk, e⟩ := h3
    obtain ⟨k', hk', e'⟩ := h4
    rw [e, e', key _ k hk, key' _ k' hk']

private theorem right_end (I : ℕ) : right.getD (square m n b α I (2 * n + 1)) 99 = 99 := by
  rw [square_right]
  split_ifs <;> rfl

private theorem left_end (I : ℕ) : left.getD (square m n b α I 0) 99 = 98 := by
  rw [square_left]
  split_ifs <;> rfl

private theorem up_end (J : ℕ) : up.getD (square m n b α 0 J) 99 = 98 := by
  rw [square, ite_eq_left rfl]
  split_ifs <;> first | rfl | (cases lit α (J - 1) <;> rfl)

private theorem down_end (J : ℕ) : down.getD (square m n b α (m + 1) J) 99 = 99 := by
  rw [square, ite_eq_right (by omega), ite_eq_left rfl]
  split_ifs <;> first | rfl | (cases lit α (J - 1) <;> rfl)

private theorem joins_spec {t u : List ℕ} {a i j q : ℕ} (h : joins t u a i j q = true) :
    t.getD a 99 < 90 ∧ ∀ c < 22, t.getD a 99 = u.getD c 99 → sol c i j = q := by
  rw [joins, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨by simpa using h.1, fun c hc he => ?_⟩
  have := h.2 c (List.mem_range.mpr hc)
  rw [he, Nat.beq_refl] at this
  simpa using this

private theorem there_spec {a i j q : ℕ} (h : there a i j q = true) :
    (i / 10 = 1 ∧ j / 10 = 1 ∧ sol a (i % 10) (j % 10) = q) ∨
    (i / 10 = 1 ∧ j / 10 = 2 ∧ joins right left a (i % 10) (j % 10) q = true) ∨
    (i / 10 = 1 ∧ j / 10 ≠ 1 ∧ j / 10 ≠ 2 ∧ joins left right a (i % 10) (j % 10) q = true) ∨
    (i / 10 = 2 ∧ j / 10 = 1 ∧ joins down up a (i % 10) (j % 10) q = true) ∨
    (i / 10 = 0 ∧ j / 10 = 1 ∧ joins up down a (i % 10) (j % 10) q = true) := by
  unfold there at h
  cases h1 : Nat.beq (i / 10) 1 <;> rw [h1] at h
  · rw [Bool.cond_false, Bool.and_eq_true, Nat.beq_eq] at h
    cases h2 : Nat.beq (i / 10) 2 <;> rw [h2] at h
    · rw [Bool.cond_false, Bool.and_eq_true, Nat.beq_eq] at h
      exact .inr (.inr (.inr (.inr ⟨h.2.1, h.1, h.2.2⟩)))
    · exact .inr (.inr (.inr (.inl ⟨Nat.eq_of_beq_eq_true h2, h.1, h.2⟩)))
  · have h1' := Nat.eq_of_beq_eq_true h1
    rw [Bool.cond_true] at h
    cases h2 : Nat.beq (j / 10) 1 <;> rw [h2] at h
    · rw [Bool.cond_false] at h
      have h2' := Nat.ne_of_beq_eq_false h2
      cases h3 : Nat.beq (j / 10) 2 <;> rw [h3] at h
      · exact .inr (.inr (.inl ⟨h1', h2', Nat.ne_of_beq_eq_false h3, h⟩))
      · exact .inr (.inl ⟨h1', Nat.eq_of_beq_eq_true h3, h⟩)
    · exact .inl ⟨h1', Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h⟩

/-- If every clause has a true literal, then the grid has a division into blocks. -/
private theorem feasible_grid (h : ∀ I < m, won b α I (2 * n) = true) :
    FiveCellsFeasible (grid m n b) := by
  let P : ℕ → ℕ → ℕ := fun r c => sol (square m n b α (r / 10) (c / 10)) (r % 10) (c % 10)
  have hfit : ∀ r c, fit (square m n b α (r / 10) (c / 10)) (r % 10) (c % 10) (P r c) = true := by
    intro r c
    have h1 := List.all_eq_true.mp fit_all _
      (List.mem_range.mpr (square_lt (m := m) (n := n) (b := b) (α := α) (r / 10) (c / 10)))
    have h2 := List.all_eq_true.mp h1 _ (List.mem_range.mpr (Nat.mod_lt r (by omega)))
    have h3 := List.all_eq_true.mp h2 _ (List.mem_range.mpr (Nat.mod_lt c (by omega)))
    rwa [eval_eq] at h3
  refine feasible_of_codes (P := P) ?_ ?_ ?_
  · intro r _ c _
    have := hfit r c
    simp only [fit, Bool.and_eq_true] at this
    simpa using this.1.1
  · intro r hr c hc k hk
    rw [rows_grid] at hr
    rw [cols_grid] at hc
    rw [rows_grid, cols_grid]
    have h1 := hfit r c
    simp only [fit, eval_eq, Bool.and_eq_true, List.all_eq_true] at h1
    have hp : P r c < 140 := by simpa using h1.1.1
    have h2 := there_spec (h1.1.2 k (List.mem_range.mpr hk))
    have h3 := spot_lt _ hp
    have h4 := spot_lt (5 * (P r c / 5) + k) (by omega)
    generalize spot (5 * (P r c / 5) + k) = y at h2 h4 ⊢
    generalize spot (P r c) = x at h2 h3 ⊢
    generalize 5 * (P r c / 5) + k = q at h2 ⊢
    have hr' : r = 10 * (r / 10) + r % 10 := by omega
    have hc' : c = 10 * (c / 10) + c % 10 := by omega
    have fin : ∀ I J i j, I < m + 2 → J < 2 * n + 2 → i < 10 → j < 10 →
        sol (square m n b α I J) i j = q →
        10 * I + i + x.1 = r + y.1 → 10 * J + j + x.2 = c + y.2 →
        ∃ r' < 10 * (m + 2), ∃ c' < 10 * (2 * n + 2), P r' c' = q ∧
          r' + x.1 = r + y.1 ∧ c' + x.2 = c + y.2 := by
      intro I J i j hI hJ hi hj he h5 h6
      refine ⟨10 * I + i, by omega, 10 * J + j, by omega, ?_, h5, h6⟩
      simp only [P]
      rw [show (10 * I + i) / 10 = I by omega, show (10 * I + i) % 10 = i by omega,
        show (10 * J + j) / 10 = J by omega, show (10 * J + j) % 10 = j by omega, he]
    have hI : r / 10 < m + 2 := by omega
    have hJ : c / 10 < 2 * n + 2 := by omega
    have lt := fun I J => square_lt (m := m) (n := n) (b := b) (α := α) I J
    rcases h2 with ⟨h5, h6, h7⟩ | ⟨h5, h6, h7⟩ | ⟨h5, h6, h6', h7⟩ | ⟨h5, h6, h7⟩ | ⟨h5, h6, h7⟩
    · exact fin _ _ _ _ hI hJ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) h7 (by omega)
        (by omega)
    · obtain ⟨h8, h9⟩ := joins_spec h7
      have h10 : c / 10 ≠ 2 * n + 1 := fun e => by rw [e, right_end] at h8; omega
      exact fin (r / 10) (c / 10 + 1) _ _ hI (by omega) (Nat.mod_lt _ (by omega))
        (Nat.mod_lt _ (by omega)) (h9 _ (lt _ _) (right_left h hI (by omega))) (by omega)
        (by omega)
    · obtain ⟨h8, h9⟩ := joins_spec h7
      have h10 : c / 10 ≠ 0 := fun e => by rw [e, left_end] at h8; omega
      obtain ⟨J, hJ'⟩ : ∃ J, c / 10 = J + 1 := ⟨c / 10 - 1, by omega⟩
      rw [hJ'] at h9
      exact fin (r / 10) J _ _ hI (by omega) (Nat.mod_lt _ (by omega))
        (Nat.mod_lt _ (by omega)) (h9 _ (lt _ _) (right_left h hI (by omega)).symm) (by omega)
        (by omega)
    · obtain ⟨h8, h9⟩ := joins_spec h7
      have h10 : r / 10 ≠ m + 1 := fun e => by rw [e, down_end] at h8; omega
      exact fin (r / 10 + 1) (c / 10) _ _ (by omega) hJ (Nat.mod_lt _ (by omega))
        (Nat.mod_lt _ (by omega)) (h9 _ (lt _ _) (down_up (by omega) hJ)) (by omega) (by omega)
    · obtain ⟨h8, h9⟩ := joins_spec h7
      have h10 : r / 10 ≠ 0 := fun e => by rw [e, up_end] at h8; omega
      obtain ⟨I, hI'⟩ : ∃ I, r / 10 = I + 1 := ⟨r / 10 - 1, by omega⟩
      rw [hI'] at h9
      exact fin I (c / 10) _ _ (by omega) hJ (Nat.mod_lt _ (by omega))
        (Nat.mod_lt _ (by omega)) (h9 _ (lt _ _) (down_up (by omega) hJ).symm) (by omega)
        (by omega)
  · intro r hr c hc hne
    rw [rows_grid] at hr
    rw [cols_grid] at hc
    rw [entry_grid hr hc] at hne ⊢
    have := hfit r c
    simp only [fit, eval_eq, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at this
    rw [← kind_square] at this
    change _ ∧ (code m n b r c = 0 ∨ deg (P r c) + code m n b r c = 5) at this
    rcases this.2 with h1 | h1
    · exact absurd h1 hne
    · omega

end

/-! ### Polynomial time -/

open MetaMathlibExt BitstringEncoding ComplexityTheory Cslib.Complexity
open Cslib.Complexity.PolynomialEncoding FrameLoop
open StreamScan (polyScan scan polyDelimit)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

private theorem count_ite {p : List Bool → Prop} [DecidablePred p] {k k' : List Bool → ℕ}
    (hp : IsPolyTime fun x => decide (p x)) (h : PolyCount k) (h' : PolyCount k') :
    PolyCount fun x => if p x then k x else k' x := by
  unfold PolyCount
  convert polyIte hp h h' using 2 with x
  by_cases hx : p x <;> simp [hx]

private theorem count_pred {k : List Bool → ℕ} (h : PolyCount k) : PolyCount fun x => k x - 1 := by
  simpa [PolyCount, Function.comp_def] using IsPolyTime.comp h polyTail

/-- a scan of a unary number that writes its quotient by `d + 1` -/
private def divStep (d : ℕ) (q : Fin (d + 1)) (_ : Bool) : Fin (d + 1) × List Bool :=
  if q = Fin.last d then (0, [false]) else (q + 1, [])

/-- a scan of a unary number that keeps its remainder modulo `d + 1` -/
private def modStep (d : ℕ) (q : Fin (d + 1)) (_ : Bool) : Fin (d + 1) × List Bool :=
  (if q = Fin.last d then 0 else q + 1, [])

private theorem scan_div (d k : ℕ) (q : Fin (d + 1)) : scan (divStep d) (fun _ => []) q
    (List.replicate k false) = List.replicate ((q + k) / (d + 1)) false := by
  induction k generalizing q with
  | zero => simp [scan, Nat.div_eq_of_lt q.isLt]
  | succ k ih =>
    rw [List.replicate_succ, scan, divStep]
    by_cases hq : q = Fin.last d
    · rw [ite_eq_left hq, ih, hq, Fin.val_last, Fin.val_zero, Nat.zero_add,
        show d + (k + 1) = k + (d + 1) by omega, Nat.add_div_right _ (by omega),
        List.replicate_succ]
      rfl
    · rw [ite_eq_right hq, ih, Fin.val_add_one_of_lt (Fin.lt_last_iff_ne_last.mpr hq)]
      simp [Nat.add_assoc, Nat.add_comm 1 k]

private theorem scan_mod (d k : ℕ) (q : Fin (d + 1)) :
    scan (modStep d) (fun q => List.replicate q.val false) q
      (List.replicate k false) = List.replicate ((q + k) % (d + 1)) false := by
  induction k generalizing q with
  | zero => simp [scan, Nat.mod_eq_of_lt q.isLt]
  | succ k ih =>
    rw [List.replicate_succ, scan, modStep]
    by_cases hq : q = Fin.last d
    · rw [ite_eq_left hq, ih, hq, Fin.val_last, Fin.val_zero, Nat.zero_add,
        show d + (k + 1) = k + (d + 1) by omega, Nat.add_mod_right]
      rfl
    · rw [ite_eq_right hq, ih, Fin.val_add_one_of_lt (Fin.lt_last_iff_ne_last.mpr hq)]
      simp [Nat.add_assoc, Nat.add_comm 1 k]

private theorem count_div {k : List Bool → ℕ} (h : PolyCount k) (d : ℕ) :
    PolyCount fun x => k x / (d + 1) := by
  have := IsPolyTime.comp h (polyScan (divStep d) (fun _ => []) 0)
  simp only [Function.comp_def, scan_div, Fin.val_zero, Nat.zero_add] at this
  exact this

private theorem count_mod {k : List Bool → ℕ} (h : PolyCount k) (d : ℕ) :
    PolyCount fun x => k x % (d + 1) := by
  have := IsPolyTime.comp h (polyScan (modStep d) (fun q => List.replicate q.val false) 0)
  simp only [Function.comp_def, scan_mod, Fin.val_zero, Nat.zero_add] at this
  exact this

private theorem poly_cases {k : List Bool → ℕ} (hk : PolyCount k) {f : ℕ → List Bool → List Bool}
    (hf : ∀ a, IsPolyTime (f a)) (B : ℕ) (h : ∀ x, k x < B) : IsPolyTime fun x => f (k x) x := by
  have key : ∀ B, IsPolyTime fun x => if k x < B then f (k x) x else [] := by
    intro B
    induction B with
    | zero => simpa using polyConst []
    | succ B ih =>
      convert polyIte (hk.eq (.const B)) (hf B) ih using 2 with x
      by_cases h1 : k x = B
      · simp [h1]
      · simp only [h1, decide_false, Bool.false_eq_true, ite_false,
          show (k x < B + 1) = (k x < B) from propext (by omega)]
  convert key B using 2 with x
  rw [ite_eq_left (h x)]

private theorem poly_getD {y : List Bool → List Bool} {k : List Bool → ℕ} (hy : IsPolyTime y)
    (hk : PolyCount k) : IsPolyTime fun x => (y x).getD (k x) false := by
  have h := polyHead (polyCountIterate polyTail (by simp) hk hy)
  simpa [List.tail_iterate, List.headD_eq_head?_getD, List.getD_eq_getElem?_getD] using h

private theorem count_kind {m n I J : List Bool → ℕ} {b : List Bool → ℕ → ℕ → Bool}
    (hm : PolyCount m) (hn : PolyCount n) (hI : PolyCount I) (hJ : PolyCount J)
    (hb : IsPolyTime fun x => b x (I x - 1) (J x - 1)) :
    PolyCount fun x => kind (m x) (n x) (b x) (I x) (J x) := by
  have hl : IsPolyTime fun x => decide (J x = 2 * n x + 1) :=
    hJ.eq (((PolyCount.const 2).mul hn).add (.const 1))
  have h0 : IsPolyTime fun x => decide (J x = 0) := hJ.eq (.const 0)
  have ho : IsPolyTime fun x => decide (J x % 2 = 1) := (count_mod hJ 1).eq (.const 1)
  have hb' : IsPolyTime fun x => decide (b x (I x - 1) (J x - 1) = true) := by simpa using hb
  unfold kind
  exact count_ite (hI.eq (.const 0))
    (count_ite h0 (.const _) (count_ite hl (.const _) (count_ite ho (.const _) (.const _))))
    (count_ite (hI.eq (hm.add (.const 1)))
      (count_ite h0 (.const _) (count_ite hl (.const _) (count_ite ho (.const _) (.const _))))
      (count_ite h0 (.const _) (count_ite hl (.const _) (count_ite hb' (.const _) (.const _)))))

private theorem kind_lt (m n : ℕ) (b : ℕ → ℕ → Bool) (I J : ℕ) : kind m n b I J < 12 := by
  unfold kind
  split_ifs <;> omega

/-- The grid can be written in polynomial time. -/
private theorem poly_grid {m n : List Bool → ℕ} {b : List Bool → ℕ → ℕ → Bool} (hm : PolyCount m)
    (hn : PolyCount n) (hb : ∀ {y : List Bool → List Bool} {I J : List Bool → ℕ}, IsPolyTime y →
      PolyCount I → PolyCount J → IsPolyTime fun x => b (y x) (I x) (J x)) :
    IsPolyTime fun x => bitEncode (grid (m x) (n x) (b x)) := by
  -- a string `delimit r ++ x` stands for the row `r.length` of the grid of `x`, and a string
  -- `delimit c ++ (delimit r ++ x)` for its entry in the column `c.length`
  have entry : IsPolyTime fun s => delimit (bitEncode
      (code (m (afterFrame (afterFrame s))) (n (afterFrame (afterFrame s)))
        (b (afterFrame (afterFrame s))) (firstFrame (afterFrame s)).length
        (firstFrame s).length)) := by
    have hy := polyAfterFrame.comp polyAfterFrame
    have hr := PolyCount.length (polyAfterFrame.comp polyFirstFrame)
    have hc := PolyCount.length polyFirstFrame
    have hk := count_kind (hy.comp hm) (hy.comp hn) (count_div hr 9) (count_div hc 9)
      (hb hy (count_pred (count_div hr 9)) (count_pred (count_div hc 9)))
    exact (poly_cases hk (f := fun k s => bitEncode (clue k
      ((firstFrame (afterFrame s)).length % 10) ((firstFrame s).length % 10))) (fun k =>
      poly_cases (count_mod hr 9) (f := fun i s => bitEncode (clue k i
        ((firstFrame s).length % 10))) (fun i =>
        poly_cases (count_mod hc 9) (f := fun j _ => bitEncode (clue k i j))
          (fun j => polyConst _) 10 fun s => Nat.mod_lt _ (by omega))
        10 fun s => Nat.mod_lt _ (by omega)) 12 fun s => kind_lt _ _ _ _ _).comp polyDelimit
  have row : IsPolyTime fun s => delimit ((List.range (10 * (2 * n (afterFrame s) + 2))).flatMap
      fun c => delimit (bitEncode (code (m (afterFrame s)) (n (afterFrame s)) (b (afterFrame s))
        (firstFrame s).length c))) :=
    (polyFlatMapRange ((PolyCount.const 10).mul (((PolyCount.const 2).mul
      (polyAfterFrame.comp hn)).add (.const 2))) entry).comp polyDelimit
  convert polyFlatMapRange (f := fun x r => delimit ((List.range (10 * (2 * n x + 2))).flatMap
    fun c => delimit (bitEncode (code (m x) (n x) (b x) r c))))
    ((PolyCount.const 10).mul (hm.add (.const 2))) row using 2 with x
  simp only [grid, DenseSAT.Converter.bitEncode_eq_flatMap, List.flatMap_map]

/-! ### The reduction -/

/-- the number of leading `true`s -/
private def lead (s : List Bool) : ℕ := (s.takeWhile id).length

/-- what follows the first `false` -/
private def rest (s : List Bool) : List Bool := (s.dropWhile id).tail

private def leadStep (q x : Bool) : Bool × List Bool := (q && x, bif q && x then [false] else [])

private def restStep (q x : Bool) : Bool × List Bool := (q && x, bif q then [] else [x])

private theorem scan_lead (s : List Bool) (q : Bool) : scan leadStep (fun _ => []) q s =
    bif q then List.replicate (lead s) false else [] := by
  induction s generalizing q with
  | nil => cases q <;> rfl
  | cons x s ih => rw [scan, ih]; cases q <;> cases x <;> rfl

private theorem scan_rest (s : List Bool) (q : Bool) : scan restStep (fun _ => []) q s =
    bif q then rest s else s := by
  induction s generalizing q with
  | nil => cases q <;> rfl
  | cons x s ih => rw [scan, ih]; cases q <;> cases x <;> rfl

private theorem count_lead {f : List Bool → List Bool} (hf : IsPolyTime f) :
    PolyCount fun x => lead (f x) := by
  have h := hf.comp (polyScan leadStep (fun _ => []) true)
  rw [show scan leadStep (fun _ => []) true ∘ f = fun x => List.replicate (lead (f x)) false from
    funext fun x => scan_lead (f x) true] at h
  exact h

private theorem poly_rest : IsPolyTime rest := by
  have h := polyScan restStep (fun _ => []) true
  rwa [show scan restStep (fun _ => []) true = rest from funext fun x => scan_rest x true] at h

private theorem lead_append (k : ℕ) (s : List Bool) :
    lead (List.replicate k true ++ false :: s) = k := by
  simp [lead]

private theorem rest_append (k : ℕ) (s : List Bool) :
    rest (List.replicate k true ++ false :: s) = s := by
  simp [rest]

/-- The instance for a padded formula `1ⁿ 0 1ᵐ 0 bits`, where the bit `2 n i + J` tells whether the
literal `J` occurs in the clause `i`. -/
private def instanceOf (s : List Bool) : FiveCellsInstance :=
  grid (lead (rest s)) (lead s) fun i J => (rest (rest s)).getD (i * (2 * lead s) + J) false

private theorem poly_instance : IsPolyTime fun s => bitEncode (instanceOf s) :=
  poly_grid (count_lead poly_rest) (count_lead ⟨Turing.idComputableInPolyTime _⟩)
    fun hy hI hJ => poly_getD (hy.comp (poly_rest.comp poly_rest))
      ((hI.mul ((PolyCount.const 2).mul (count_lead hy))).add hJ)

open DenseSAT
open MetaMathlibExt.Complexity.NPComplete.DominatingSetPartialGrid.Construction
  (paddedBits getD_paddedBits)
open MetaMathlibExt.Complexity.NPComplete.DominatingSetPartialGrid.PadDense

private theorem wellFormed_grid (m n : ℕ) (b : ℕ → ℕ → Bool) : WellFormed (grid m n b) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [rows_grid]; omega
  · rw [cols_grid]; omega
  · intro row hrow
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp hrow
    rw [cols_grid, List.length_map, List.length_range]
  · rw [rows_grid, cols_grid, Nat.mul_assoc, show 10 = 5 * 2 by rfl, Nat.mul_assoc,
      Nat.mul_mod_right]

private theorem feasible_iff {m n : ℕ} {b : ℕ → ℕ → Bool} (hn : 0 < n ∨ m = 0) :
    FiveCellsFeasible (grid m n b) ↔ ∃ α : ℕ → Bool, ∀ I < m, won b α I (2 * n) = true := by
  constructor
  · intro h
    rcases hn with hn | rfl
    · obtain ⟨l, hl⟩ := exists_labels h
      rw [rows_grid, cols_grid] at hl
      refine exists_assignment (l := l) ⟨hl.small, hl.full, fun r c h1 h2 h3 h4 h5 => ?_⟩ hn
      have := hl.deg r c h1 h2 h3 h4
      rw [entry_grid (by omega) (by omega)] at this
      exact this h5
    · exact ⟨fun _ => false, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  · rintro ⟨α, h⟩
    exact feasible_grid h

private theorem instanceOf_padDense (w : List Bool) :
    FiveCellsFeasible (instanceOf (padDense w)) ↔ ∃ a, cnfSat (decodeCNF w) a := by
  by_cases hφ : decodeCNF w = []
  · have hp : padDense w = [] := by simp [padDense, hφ]
    rw [hp, hφ]
    refine iff_of_true ?_ ⟨[], fun c hc => absurd hc List.not_mem_nil⟩
    exact feasible_grid (α := fun _ => false) fun i hi => absurd hi (Nat.not_lt_zero i)
  · obtain ⟨hm, hn⟩ := decodeCNF_nonempty_length (w := w) (by simp [hφ])
    have hcl := decodeCNF_clause_length_le w
    have hp : padDense w = List.replicate (w.length / 2) true ++ false ::
        (List.replicate (decodeCNF w).length true ++ false ::
          paddedBits (w.length / 2) (decodeCNF w)) := by
      simp [padDense, hφ]
    rw [instanceOf, hp, lead_append, rest_append, lead_append, rest_append, feasible_iff (.inl hn)]
    generalize decodeCNF w = φ at *
    generalize w.length / 2 = n at *
    simp only [won_iff]
    constructor
    · rintro ⟨α, h⟩
      refine ⟨(List.range n).map α, fun c hc => ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
      obtain ⟨J, hJ, h1, h2⟩ := h i hi
      rw [getD_paddedBits hcl hi hJ] at h1
      refine ⟨J / 2, decide (J % 2 = 0), h1, ?_⟩
      rw [List.getElem?_map, List.getElem?_range (by omega), Option.map_some, h2]
    · rintro ⟨a, h⟩
      refine ⟨fun j => a.getD j false, fun i hi => ?_⟩
      obtain ⟨j, x, h1, h2⟩ := h φ[i] (List.getElem_mem hi)
      have hj : j < n := by
        have := (List.getElem?_eq_some_iff.mp h1).1
        have := hcl φ[i] (List.getElem_mem hi)
        omega
      have hx : a.getD j false = x := by simp [List.getD_eq_getElem?_getD, h2]
      cases x
      · refine ⟨2 * j + 1, by omega, ?_, ?_⟩
        · rw [getD_paddedBits hcl hi (by omega), show (2 * j + 1) / 2 = j by omega, h1]
          simp
        · simp only [show (2 * j + 1) / 2 = j by omega, hx]
          simp
      · refine ⟨2 * j, by omega, ?_, ?_⟩
        · rw [getD_paddedBits hcl hi (by omega), show 2 * j / 2 = j by omega, h1]
          simp
        · simp only [show 2 * j / 2 = j by omega, hx]
          simp

private theorem denseSat_reduces : PolyManyOneRed denseSatDec fiveCellsDec := by
  classical
  refine ⟨fun w => bitEncode (instanceOf (padDense w)), isPolyTime_padDense.comp poly_instance,
    fun w => ?_⟩
  rw [Bool.eq_iff_iff, denseSatDec, fiveCellsDec, bitDecode_bitEncode, decide_eq_true_eq]
  simp only [decide_eq_true_eq]
  exact (instanceOf_padDense w).symm.trans
    ⟨fun h => ⟨wellFormed_grid _ _ _, h⟩, fun h => h.2⟩

/-- **SAT reduces to FIVE CELLS.** The reduction is polynomial-time and preserves the decision on
every bit string.

For the underlying NP-hardness result: Iwamoto and Ide (2022). -/
public theorem satDec_polyManyOneRed_fiveCells :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec fiveCellsDec :=
  PolyManyOneRed.trans
    (CookLevin.Hardness.denseSatDec_npHard _ SatVerifier.Machine.satDec_mem_NP) denseSat_reduces

end MetaMathlibExt.Complexity.NPComplete.FiveCells
