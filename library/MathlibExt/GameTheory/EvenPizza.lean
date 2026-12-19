/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Algebra.Ring.Fin
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# Alternating slices on an even pizza

**The even case of the pizza game.** For any positive even number of cyclically indexed slices
with known nonnegative weights, Alice can secure at least half of the total weight. Her opening
is unrestricted, and each later move of hers is adjacent to Bob's immediately preceding move.
The half guarantee is sharp even if Alice is allowed to jump. No odd-length claim is made.

Source: J. Cibulka, J. Kynčl, V. Mészáros, R. Stolař and P. Valtr,
[*Solution of Peter Winkler's Pizza Problem*](https://arxiv.org/pdf/0812.4322v1), arXiv:0812.4322v1
(23 December 2008), introduction and Theorem 2, pp. 2–3, even branch only.
-/

@[expose] public section

namespace MathlibExt.GameTheory.EvenPizza

open Finset
open scoped Fin.NatCast NNReal

variable {n : ℕ} [NeZero n]

/-- **Endpoint play on a circular arc.** On an $n$-cycle, `ArcPlay s m xs` records a complete
legal order for consuming an arc of $m$ uneaten slices beginning at clockwise index $s$ (indices
wrap modulo $n$). Either endpoint can be taken, shortening the arc by one. In a pizza play the
arc has length at most $n-1$, since the opening slice has already been removed.

Source: J. Cibulka, J. Kynčl, V. Mészáros, R. Stolař and P. Valtr,
[*Solution of Peter Winkler's Pizza Problem*](https://arxiv.org/pdf/0812.4322v1), arXiv:0812.4322v1
(23 December 2008), p. 2, for the legal moves; the deque encoding is defined here. -/
inductive ArcPlay : ℕ → ℕ → List (Fin n) → Prop
  | nil (s) : ArcPlay s 0 []
  | left {s m xs} : ArcPlay (s + 1) m xs → ArcPlay s (m + 1) ((s : Fin n) :: xs)
  | right {s m xs} : ArcPlay s m xs → ArcPlay s (m + 1) (((s + m : ℕ) : Fin n) :: xs)

/-- **Complete pizza play.** Alice may open at any $f$ on the cycle. The remaining $n-1$
indices begin at $f+1$ and wrap around to $f-1$. Every subsequent turn can peel either end
of that arc; no direction is fixed for Bob or Alice in this legality predicate.

Source: J. Cibulka, J. Kynčl, V. Mészáros, R. Stolař and P. Valtr,
[*Solution of Peter Winkler's Pizza Problem*](https://arxiv.org/pdf/0812.4322v1), arXiv:0812.4322v1
(23 December 2008), p. 2; the rotated endpoint formulation is defined here. -/
def Legal (xs : List (Fin n)) : Prop :=
  ∃ f tail, xs = f :: tail ∧ ArcPlay (f.val + 1) (n - 1) tail

/-- **A shift after Bob's move.** On a tail beginning with Bob, every subsequent Alice move
must be a cyclic neighbor of the Bob move directly before it. The first slice of a whole play
is not checked: Alice is free to start anywhere.

Source: J. Cibulka, J. Kynčl, V. Mészáros, R. Stolař and P. Valtr,
[*Solution of Peter Winkler's Pizza Problem*](https://arxiv.org/pdf/0812.4322v1), arXiv:0812.4322v1
(23 December 2008), p. 2, distinction between shifts and jumps. -/
def Shifts : List (Fin n) → Prop
  | b :: a :: rest => (b + 1 = a ∨ a + 1 = b) ∧ Shifts rest
  | _ => True

/-- **Alice's reply slices.** On a tail starting with Bob, retain the second member of each
successive pair of moves. Alice's unrestricted opening is accounted for separately.

Source: J. Cibulka, J. Kynčl, V. Mészáros, R. Stolař and P. Valtr,
[*Solution of Peter Winkler's Pizza Problem*](https://arxiv.org/pdf/0812.4322v1), arXiv:0812.4322v1
(23 December 2008), p. 2, alternating turns; the list extraction is defined here. -/
def replies {α : Type*} : List α → List α
  | _ :: a :: rest => a :: replies rest
  | _ => []

/-- **Following Bob's endpoint.** Given $2k+1$ remaining slices starting at $s$, Bob's arbitrary
policy chooses an endpoint from the full chronological history (true means clockwise last).
Alice replies on the same side whenever a slice remains. The function returns the subsequent
move order; it never asks Bob to choose Alice's move.

Source: J. Cibulka, J. Kynčl, V. Mészáros, R. Stolař and P. Valtr,
[*Solution of Peter Winkler's Pizza Problem*](https://arxiv.org/pdf/0812.4322v1), arXiv:0812.4322v1
(23 December 2008), pp. 2–3, for the even-length parity strategy. -/
def follow (bob : List (Fin n) → Bool) : ℕ → ℕ → List (Fin n) → List (Fin n)
  | 0, s, _ => [(s : Fin n)]
  | k + 1, s, hist =>
    if bob hist then
      let a : Fin n := ((s + 2 * k + 1 : ℕ) : Fin n)
      let b : Fin n := ((s + 2 * k + 2 : ℕ) : Fin n)
      b :: a :: follow bob k s (hist ++ [b, a])
    else
      let b : Fin n := s
      let a : Fin n := ((s + 1 : ℕ) : Fin n)
      b :: a :: follow bob k (s + 2) (hist ++ [b, a])

private theorem legal_follow (bob : List (Fin n) → Bool) (k s : ℕ) (hist : List (Fin n)) :
    ArcPlay s (2 * k + 1) (follow bob k s hist) ∧ Shifts (follow bob k s hist) := by
  induction k generalizing s hist with
  | zero => exact ⟨.left (.nil _), trivial⟩
  | succ k ih =>
    rw [follow]
    split
    · obtain ⟨hp, hs⟩ := ih s (hist ++ [_, _])
      constructor
      · exact ArcPlay.right (ArcPlay.right hp)
      · exact ⟨Or.inr (by norm_cast), hs⟩
    · obtain ⟨hp, hs⟩ := ih (s + 2) (hist ++ [_, _])
      constructor
      · exact ArcPlay.left (ArcPlay.left hp)
      · exact ⟨Or.inl (by push_cast; rfl), hs⟩

private def arcSum (f : ℕ → ℝ) (s m : ℕ) := ∑ j ∈ range m, f (s + j)

private theorem front (f : ℕ → ℝ) (s m : ℕ) :
    arcSum f s (m + 1) = f s + arcSum f (s + 1) m := by
  unfold arcSum
  rw [sum_range_succ', Nat.add_zero, add_comm]
  congr 1
  exact sum_congr rfl fun i _ => congrArg f (by omega)

private theorem back (f : ℕ → ℝ) (s m : ℕ) :
    arcSum f s (m + 1) = arcSum f s m + f (s + m) := sum_range_succ ..

-- Exact score for any slice weighting, including indicators of individual labels.
private theorem reply_sum (w : Fin n → ℝ) (bob : List (Fin n) → Bool) (k s : ℕ)
    (hist : List (Fin n)) :
    ((replies (follow bob k s hist)).map w).sum =
      arcSum (fun j => if j % 2 = (s + 1) % 2 then w (j : Fin n) else 0) s (2 * k + 1) := by
  induction k generalizing s hist with
  | zero => simp [follow, replies, arcSum, show s % 2 ≠ (s + 1) % 2 by omega]
  | succ k ih =>
    rw [follow, show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by omega]
    split
    · rw [back, back]; simp only [replies, List.map_cons, List.sum_cons, ih]
      rw [ite_eq_left (by omega : (s + (2 * k + 1)) % 2 = (s + 1) % 2),
        ite_eq_right (by omega : (s + (2 * k + 1 + 1)) % 2 ≠ (s + 1) % 2), add_zero]
      simp only [← Nat.add_assoc]; ring
    · rw [front, front]; simp only [replies, List.map_cons, List.sum_cons, ih]
      simp [show s % 2 ≠ (s + 1) % 2 by omega, show (s + 2 + 1) % 2 = (s + 1) % 2 by omega]

private theorem cycle_sum (w : Fin n → ℝ) (f : Fin n) :
    arcSum (fun j => w (j : Fin n)) f.val n = ∑ i, w i := by
  rw [arcSum, ← Fin.sum_univ_eq_sum_range]
  simpa [Nat.cast_add] using Equiv.sum_comp (Equiv.addLeft f) w

/-- **The chosen parity class is forced.** Let $n=2(k+1)$ and choose any opening slice $f$.
For every history-dependent endpoint policy of Bob, this opening followed by same-side replies
is legal and Alice never jumps. For any real weighting $w$, her slices have total weight exactly
that of the indices congruent to $f$ modulo two. In particular one can use a single slice's
indicator as the weighting to test which individual slices she takes.

Source: J. Cibulka, J. Kynčl, V. Mészáros, R. Stolař and P. Valtr,
[*Solution of Peter Winkler's Pizza Problem*](https://arxiv.org/pdf/0812.4322v1), arXiv:0812.4322v1
(23 December 2008), introduction, pp. 2–3; the weighted identity for arbitrary rotations and
policies is proved here from the even-case strategy. -/
theorem opening_forces_parity (k : ℕ) (f : Fin (2 * (k + 1)))
    (bob : List (Fin (2 * (k + 1))) → Bool) (w : Fin (2 * (k + 1)) → ℝ) :
    let tail := follow bob k (f.val + 1) [f]
    Legal (f :: tail) ∧ Shifts tail ∧
      (w f + ((replies tail).map w).sum = ∑ i, if i.val % 2 = f.val % 2 then w i else 0) := by
  dsimp only
  have H := legal_follow bob k (f.val + 1) [f]
  refine ⟨⟨f, _, rfl, by simpa only [show 2 * (k + 1) - 1 = 2 * k + 1 by omega] using H.1⟩, H.2, ?_⟩
  rw [← cycle_sum (fun i => if i.val % 2 = f.val % 2 then w i else 0) f, reply_sum]
  have parity (j : ℕ) : (j : Fin (2 * (k + 1))).val % 2 = j % 2 :=
    (congrArg (· % 2) (Fin.val_natCast ..)).trans (Nat.mod_mod_of_dvd _ (dvd_mul_right ..))
  simp only [parity]
  conv_rhs => arg 3; rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
  conv_rhs => rw [front]
  simp [show (f.val + 1 + 1) % 2 = f.val % 2 by omega]

/-- **Half the pizza without a jump.** On $2(k+1)$ cyclic slices of known nonnegative weights
$w$, there is an opening $f$, chosen before Bob plays, such that following Bob's endpoint
thereafter guarantees at least half the total weight. For every policy of Bob, the entire
trace is legal and each Alice reply touches the slice Bob took immediately before it.

Source: J. Cibulka, J. Kynčl, V. Mészáros, R. Stolař and P. Valtr,
[*Solution of Peter Winkler's Pizza Problem*](https://arxiv.org/pdf/0812.4322v1), arXiv:0812.4322v1
(23 December 2008), introduction, pp. 2–3 and Theorem 2, even branch. -/
theorem exists_zero_jump_half (k : ℕ) (w : Fin (2 * (k + 1)) → ℝ≥0) :
    ∃ f : Fin (2 * (k + 1)), ∀ bob : List (Fin (2 * (k + 1))) → Bool,
      let tail := follow bob k (f.val + 1) [f]
      Legal (f :: tail) ∧ Shifts tail ∧ (∑ i, (w i : ℝ)) / 2 ≤
        (w f : ℝ) + ((replies tail).map (fun i => (w i : ℝ))).sum := by
  let S (p : ℕ) := ∑ i, if i.val % 2 = p then (w i : ℝ) else 0
  have split : (∑ i, (w i : ℝ)) = S 0 + S 1 := by
    rw [← sum_add_distrib]; apply sum_congr rfl; intro i _
    rcases (show i.val % 2 = 0 ∨ i.val % 2 = 1 by omega) with h | h <;> simp [h]
  have choose : ∃ f : Fin (2 * (k + 1)), (∑ i, (w i : ℝ)) / 2 ≤ S (f.val % 2) := by
    by_cases h : S 0 ≤ S 1
    · refine ⟨⟨1, by omega⟩, ?_⟩; change _ ≤ S 1; linarith
    · refine ⟨⟨0, by omega⟩, ?_⟩; change _ ≤ S 0; linarith
  obtain ⟨f, hf⟩ := choose
  refine ⟨f, fun bob => ?_⟩
  obtain ⟨legal, shifts, score⟩ := opening_forces_parity k f bob (fun i => (w i : ℝ))
  exact ⟨legal, shifts, score.symm ▸ hf⟩

private theorem arc_length {s m : ℕ} {xs : List (Fin n)} (h : ArcPlay s m xs) : xs.length = m := by
  induction h <;> simp_all

private theorem count_replies {α : Type*} (xs : List α) : (replies xs).length = xs.length / 2 := by
  match xs with
  | [] | [_] => simp [replies]
  | _ :: _ :: ys => simp only [replies, List.length_cons, count_replies ys]; omega

/-- **Equal slices make the half bound sharp.** On a circle of $2(k+1)$ unit-weight slices,
any legal complete play, with any opening or later choices by either player, gives Alice
exactly half of the total. In particular allowing her jumps cannot improve the guarantee
over all cuttings of this length.

Source: J. Cibulka, J. Kynčl, V. Mészáros, R. Stolař and P. Valtr,
[*Solution of Peter Winkler's Pizza Problem*](https://arxiv.org/pdf/0812.4322v1), arXiv:0812.4322v1
(23 December 2008), p. 2, equal-slice upper bound for even lengths. -/
theorem equal_slices_half (k : ℕ) {f : Fin (2 * (k + 1))} {tail : List (Fin (2 * (k + 1)))}
    (hl : Legal (f :: tail)) :
    1 + ((replies tail).map (fun _ => (1 : ℝ))).sum = (∑ _ : Fin (2 * (k + 1)), (1 : ℝ)) / 2 := by
  obtain ⟨a, xs, he, play⟩ := hl
  obtain ⟨rfl, rfl⟩ := List.cons.inj he
  have size := arc_length play
  have count : (replies tail).length = k := by rw [count_replies, size]; omega
  simp [List.sum_replicate, count]; ring

end MathlibExt.GameTheory.EvenPizza
