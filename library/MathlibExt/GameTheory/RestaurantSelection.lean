/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Restaurant selection by planar bisections

A legal move keeps all locations on one side of an affine line and discards the other side.
The two sides must have equal size. A fair coin selects which player chooses the move.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors’ version of 13 December 2016, Exercise 9.1(a), p. 176, and Theorem 9.2.1, p. 173: the
exercise poses the fair-turn game on $2^n$ distinct planar restaurants in which a line halves the
board, and asks to extend Theorem 9.2.1 to it; for this game the theorem's two conclusions are the
mean value and the correspondence of optimal sides. The existence of a strict bisecting line on
every positive even board is proved here; the book assumes such a line. -/

@[expose] public section

namespace MathlibExt.GameTheory.RestaurantSelection

open Finset

/-- **Feasible retained side of a restaurant cut.**
For finite sets $S,T$ of real coordinate pairs, the move retaining $T$ is legal if a straight
line meeting no point of $S$ has precisely $T$ on one of its open sides among the points of
$S$, and $2|T|=|S|$. The normal vector may point either way and cannot vanish.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors’ version of 13 December 2016, Exercise 9.1(a), p. 176, asks to extend the proof of
Theorem 9.2.1 to the fair-turn game on $2^n$ distinct planar restaurants in which a line halves
the board. The strict-side encoding for general finite sets is defined here; its geometric
feasibility on positive even boards is proved here. -/
def Legal (S T : Finset (ℝ × ℝ)) : Prop :=
  2 * T.card = S.card ∧ ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ (∀ p ∈ S, a * p.1 + b * p.2 ≠ c) ∧
    T = S.filter fun p => a * p.1 + b * p.2 < c

private theorem subset_of_legal {S T : Finset (ℝ × ℝ)} (h : Legal S T) : T ⊆ S := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := h; exact filter_subset ..

private theorem complementary {S T : Finset (ℝ × ℝ)} (h : Legal S T) : Legal S (S \ T) := by
  have hc := card_sdiff_of_subset (subset_of_legal h)
  obtain ⟨ht, a, b, c, hn, hz, rfl⟩ := h
  refine ⟨by omega, -a, -b, -c, by simpa using hn, ?_, ?_⟩
  · intro p hp he; apply hz p hp; linarith
  · ext p; simp only [mem_sdiff, mem_filter, neg_mul, ← neg_add, neg_lt_neg_iff]
    by_cases hp : p ∈ S
    · simp only [hp, true_and, not_lt]; exact ⟨fun h => lt_of_le_of_ne h (hz p hp).symm, le_of_lt⟩
    · simp [hp]

private theorem separating_projection (S : Finset (ℝ × ℝ)) :
    ∃ t : ℝ, Set.InjOn (fun p : ℝ × ℝ => p.1 + t * p.2) S := by
  classical
  let bad := S.biUnion fun p => S.image fun q => (q.1 - p.1) / (p.2 - q.2)
  obtain ⟨t, ht⟩ := bad.exists_notMem
  refine ⟨t, fun p hp q hq he => ?_⟩
  change p.1 + t * p.2 = q.1 + t * q.2 at he
  by_cases hy : p.2 = q.2
  · exact Prod.ext (by rw [hy] at he; linarith) hy
  · exfalso; apply ht; apply mem_biUnion.mpr; refine ⟨p, hp, mem_image.mpr ⟨q, hq, ?_⟩⟩
    apply (div_eq_iff (sub_ne_zero.mpr hy)).mpr; linarith

-- The interval between consecutive middle order statistics contains no projected location.
private theorem median_gap (V : Finset ℝ) (k : ℕ) (hc : V.card = 2 * (k + 1)) :
    ∃ c : ℝ, c ∉ V ∧ (V.filter (· < c)).card = k + 1 := by
  classical
  let e := V.orderIsoOfFin hc
  let l : Fin (2 * (k + 1)) := ⟨k, by omega⟩
  let u : Fin (2 * (k + 1)) := ⟨k + 1, by omega⟩
  let c := (((e l).val + (e u).val) / 2 : ℝ)
  have hlu : (e l).val < (e u).val := e.strictMono (show l < u by exact Nat.lt_succ_self k)
  have hl : (e l).val < c := by dsimp [c]; linarith
  have hu : c < (e u).val := by dsimp [c]; linarith
  have dich (j : Fin (2 * (k + 1))) : j ≤ l ∨ u ≤ j := by
    change j.val ≤ k ∨ k + 1 ≤ j.val; omega
  have below (j : Fin (2 * (k + 1))) : (e j).val < c ↔ j < u := by
    constructor
    · intro h; by_contra hn; have hh : (e u).val ≤ (e j).val := e.monotone (not_lt.mp hn); linarith
    · intro h; have hh : j ≤ l := (dich j).resolve_right (not_le.mpr h)
      exact lt_of_le_of_lt (e.monotone hh) hl
  refine ⟨c, ?_, ?_⟩
  · intro h; obtain ⟨j, hj⟩ := e.surjective ⟨c, h⟩
    have he : (e j).val = c := congrArg Subtype.val hj
    rcases dich j with h | h
    · have hh : (e j).val ≤ (e l).val := e.monotone h; linarith
    · have hh : (e u).val ≤ (e j).val := e.monotone h; linarith
  · let F := fun j : Fin (2 * (k + 1)) => (e j).val
    have hs : V.filter (· < c) = (Iio u).image F := by
      ext z; simp only [mem_filter, mem_image, mem_Iio]; constructor
      · rintro ⟨hz, hzc⟩; obtain ⟨j, hj⟩ := e.surjective ⟨z, hz⟩
        have he : F j = z := congrArg Subtype.val hj
        exact ⟨j, (below j).mp (show F j < c by rw [he]; exact hzc), he⟩
      · rintro ⟨j, hj, rfl⟩; exact ⟨(e j).prop, (below j).mpr hj⟩
    have inj : Function.Injective F := Subtype.val_injective.comp e.injective
    rw [hs, card_image_of_injective _ inj, Fin.card_Iio]

/-- **Every positive even planar roster admits a legal bisection.**
Let $k$ be natural and let $S$ contain $2(k+1)$ distinct points of the real plane. There is a
straight line avoiding all of them with $k+1$ locations on each side. In particular the move
exists without a general-position assumption, even for a collinear roster.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors’ version of 13 December 2016, Exercise 9.1(a), p. 176, asks to extend the proof of
Theorem 9.2.1 to the fair-turn game on $2^n$ distinct planar restaurants in which a line halves
the board. The bisection existence statement for every positive even cardinality, without a
general-position hypothesis, is proved here. -/
theorem exists_legal (S : Finset (ℝ × ℝ)) (k : ℕ) (h : S.card = 2 * (k + 1)) : ∃ T, Legal S T := by
  classical
  obtain ⟨t, ht⟩ := separating_projection S
  let g := fun p : ℝ × ℝ => p.1 + t * p.2
  have hg : (S.image g).card = 2 * (k + 1) := (card_image_of_injOn ht).trans h
  obtain ⟨c, hc, hn⟩ := median_gap (S.image g) k hg
  let T := S.filter fun p => g p < c
  have hT : T.card = k + 1 := by
    rw [filter_image] at hn
    exact (card_image_of_injOn (ht.mono (filter_subset _ _))).symm.trans hn
  refine ⟨T, by rw [hT, h], 1, t, c, Or.inl one_ne_zero, ?_, ?_⟩
  · intro p hp he; apply hc; apply mem_image.mpr; exact ⟨p, hp, by simpa [g] using he⟩
  · simp [T, g]

/-- **Available retained sets.**
For a finite board $S$ of distinct real coordinate pairs, list the subsets that can be retained
by a bisecting affine line, with every point strictly on one of its two sides. Different lines
that give the same retained set lead to one position.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors’ version of 13 December 2016, Exercise 9.1(a), p. 176, asks to extend the proof of
Theorem 9.2.1 to the fair-turn game on $2^n$ distinct planar restaurants in which a line halves
the board. The finite set of legal successors is defined here; its nonemptiness on playable
boards is proved here. -/
noncomputable def moves (S : Finset (ℝ × ℝ)) : Finset (Finset (ℝ × ℝ)) := by
  classical exact S.powerset.filter (Legal S)

private theorem mem_moves {S T : Finset (ℝ × ℝ)} : T ∈ moves S ↔ Legal S T := by
  classical simp [moves, and_iff_right_of_imp subset_of_legal]

private theorem can_move (S : Finset (ℝ × ℝ)) (n : ℕ) (h : S.card = 2 ^ (n + 1)) :
    (moves S).Nonempty := by
  have hp := Nat.two_pow_pos n
  obtain ⟨T, ht⟩ := exists_legal S (2 ^ n - 1) (by rw [pow_succ] at h; omega)
  exact ⟨T, mem_moves.mpr ht⟩

private theorem half_card {S T : Finset (ℝ × ℝ)} (n : ℕ) (h : S.card = 2 ^ (n + 1))
    (ht : T ∈ moves S) : T.card = 2 ^ n := by
  have := (mem_moves.mp ht).1; rw [pow_succ] at h; omega

/-- **A nonterminal halving round is playable and reduces the exponent by one.**
Given a natural $n$ and a finite set $S$ of $2^{n+1}$ distinct real planar locations, the
legal retained sides form a nonempty set and every one contains exactly $2^n$ locations.
Only strict sides of actual equal-size straight-line cuts of $S$ are allowed.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors’ version of 13 December 2016, Exercise 9.1(a), p. 176, asks to extend the proof of
Theorem 9.2.1 to the fair-turn game on $2^n$ distinct planar restaurants in which a line halves
the board. The nonemptiness and successor-size guarantees for this encoding are proved here. -/
theorem playable_round (S : Finset (ℝ × ℝ)) (n : ℕ) (h : S.card = 2 ^ (n + 1)) :
    (moves S).Nonempty ∧ ∀ T ∈ moves S, T.card = 2 ^ n :=
  ⟨can_move S n h, fun _ ht => half_card n h ht⟩

/-- **Fair-turn value of the restaurant game.**
Start with $2^n$ distinct locations in the real plane for natural $n$. A fresh fair toss on
each turn determines who chooses a line missing every remaining point and retains one of its
two equally populated sides. At the last location $z$ the first player receives the real
payoff $f(z)$, and the second its negative. The value is the first player's expected payoff
under optimal play, with each player optimizing after seeing the toss; for $n=0$ no move is made.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors’ version of 13 December 2016, Exercise 9.1(a), p. 176, and Theorem 9.2.1, p. 173: the
exercise poses the fair-turn game on $2^n$ distinct planar restaurants in which a line halves the
board, and asks to extend Theorem 9.2.1 to it. -/
noncomputable def value (f : ℝ × ℝ → ℝ) :
    (n : ℕ) → (S : Finset (ℝ × ℝ)) → S.card = 2 ^ n → ℝ
  | 0, S, _ => ∑ p ∈ S, f p
  | n + 1, S, h =>
    let opts := (moves S).attach
    let hn := attach_nonempty_iff.mpr (playable_round S n h).1
    let child (t : moves S) := value f n t.val ((playable_round S n h).2 _ t.prop)
    (opts.sup' hn child + opts.inf' hn child) / 2

/-- **The game value is the mean payoff on the initial locations.**
For every natural $n$, every set $S$ of $2^n$ distinct points in the real plane, and any real
payoff function $f$ on that plane, the fair-turn halving game's value equals the arithmetic
mean of $f$ over $S$. Each move retains one strict side of a legal bisecting line. A singleton
pays its own score; no tie-breaking rule or probability law on the final point is assumed.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors’ version of 13 December 2016, Exercise 9.1(a), p. 176, and Theorem 9.2.1, p. 173: the
exercise poses the fair-turn game on $2^n$ distinct planar restaurants in which a line halves the
board, and asks to extend Theorem 9.2.1 to it. -/
theorem value_eq_mean (f : ℝ × ℝ → ℝ) (n : ℕ) (S : Finset (ℝ × ℝ)) (h : S.card = 2 ^ n) :
    value f n S h = (∑ p ∈ S, f p) / 2 ^ n := by
  induction n generalizing S with
  | zero => simp [value]
  | succ n ih =>
    let child (t : moves S) := value f n t.val ((playable_round S n h).2 _ t.prop)
    let hn := attach_nonempty_iff.mpr (playable_round S n h).1
    let s := (moves S).attach
    have pair (t : moves S) : ∃ u : moves S, child t + child u = (∑ p ∈ S, f p) / 2 ^ n := by
      let u : moves S := ⟨S \ t.val, mem_moves.mpr (complementary (mem_moves.mp t.prop))⟩
      refine ⟨u, ?_⟩
      simp only [child, ih, ← add_div]; congr 1
      rw [add_comm]; exact sum_sdiff (subset_of_legal (mem_moves.mp t.prop))
    obtain ⟨i, _, hi⟩ := exists_mem_eq_sup' hn child
    obtain ⟨j, _, hj⟩ := exists_mem_eq_inf' hn child
    obtain ⟨u, hu⟩ := pair i
    obtain ⟨v, hv⟩ := pair j
    have hlow := inf'_le (s := s) child (mem_attach (moves S) u)
    have hhi := le_sup' (s := s) child (mem_attach (moves S) v)
    have he : s.sup' hn child + s.inf' hn child = (∑ p ∈ S, f p) / 2 ^ n := by linarith
    change (s.sup' hn child + s.inf' hn child) / 2 = _
    rw [he, pow_succ]; ring

/-- **Optimal cuts retain opposite sides for the two players.**
Let $S$ be a board of $2^{n+1}$ distinct planar locations with $n$ natural, and let $f$ be an
arbitrary real payoff to the maximizing player at the last location. For any legal retained
set $T$, its complement in $S$ is also legal. In the fair-turn restaurant game, $T$ maximizes
continuation value among legal retained sets if and only if that complement minimizes it.
The comparison includes ties. The players can thus use the same line and keep opposite sides;
it does not say that their optimal retained sets coincide.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors’ version of 13 December 2016, Exercise 9.1(a), p. 176, and Theorem 9.2.1, p. 173: the
exercise poses the fair-turn game on $2^n$ distinct planar restaurants in which a line halves the
board, and asks to extend Theorem 9.2.1 to it. -/
theorem optimal_opposite_sides (f : ℝ × ℝ → ℝ) (n : ℕ) (S : Finset (ℝ × ℝ))
    (hs : S.card = 2 ^ (n + 1)) (t : moves S) :
    let child (w : moves S) := value f n w.val ((playable_round S n hs).2 _ w.prop)
    ∃ u : moves S, u.val = S \ t.val ∧
      ((∀ w : moves S, child w ≤ child t) ↔ ∀ w : moves S, child u ≤ child w) := by
  dsimp only
  let opp (w : moves S) : moves S :=
    ⟨S \ w.val, mem_moves.mpr (complementary (mem_moves.mp w.prop))⟩
  let child (w : moves S) := value f n w.val ((playable_round S n hs).2 _ w.prop)
  have pair (w : moves S) : child (opp w) + child w = (∑ p ∈ S, f p) / 2 ^ n := by
    simp only [child, value_eq_mean, ← add_div]; congr 1
    exact sum_sdiff (subset_of_legal (mem_moves.mp w.prop))
  refine ⟨opp t, rfl, ?_⟩
  change (∀ w, child w ≤ child t) ↔ ∀ w, child (opp t) ≤ child w
  constructor <;> intro h w <;> linarith only [h (opp w), pair t, pair w]

end MathlibExt.GameTheory.RestaurantSelection
