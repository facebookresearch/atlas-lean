/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Order.StrictTotalOrder
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic

/-!
# An odd-cycle obstruction to stable roommate pairings

**A closed odd cycle of first and second choices forces a blocking pair.**
On an odd cycle of at least three distinct people, suppose each participant ranks its
successor first and its predecessor second, ahead of all other possible partners. Then
every complete roommate pairing has a blocking pair on the cycle. Four people already
suffice for nonexistence; in contrast, on zero or two people a stable pairing always exists.

Sources: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.7, p. 189, defines the even-pool problem
and asks for nonexistence in some market. D. Gale and L. S. Shapley,
*College Admissions and the Stability of Marriage*, Amer. Math. Monthly 69 (1962), 9–15,
Example 3, p. 12 (not read; unverified), for the four-person
instance and its blocking-pair argument. The general odd-cycle argument, the extension to every
even size from six onward and minimality are proved here. Individual rankings need not arise
from a shared score.
-/

@[expose] public section

namespace MathlibExt.GameTheory.Matching.RoommateObstruction

open MathlibExt.Order

variable {P : Type*}

/-- **A complete roommate pairing.**
A pairing of a set of people assigns each person one partner different from itself and
assigns that partner back to the original person. Thus the pairs are unordered and disjoint
and nobody is single. This definition also allows the empty pool.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.7, p. 189, specifies pairings of an even
pool. The fixed-point-free involution encoding is defined here. -/
structure Pairing (P : Type*) where
  mate : P → P
  twice : Function.Involutive mate
  different : ∀ x, mate x ≠ x

/-- **Two people block a pairing under strict individual preferences.**
For a complete pairing $M$, distinct people $a,b$ block if they are not partners and each
strictly prefers the other to its assigned partner. The lists rank every other person;
we extend them to strict total orders on all labels, but never compare a person to itself
as a prospective partner. No symmetry between different people's rankings is imposed.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.7, p. 189, gives the blocking condition;
its predicate on partner maps is defined here. -/
def Blocks (p : P → StrictTotalOrder P) (M : Pairing P) (a b : P) : Prop :=
  a ≠ b ∧ M.mate a ≠ b ∧ (p a).lt b (M.mate a) ∧ (p b).lt a (M.mate b)

/-- **A stable roommate pairing has no blocking pair.**
Given individual strict rankings of all other people, a complete pairing is stable when no
two distinct nonpartners strictly prefer one another to their current partners. The index
type can be empty; then no blocking pair exists.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.7, p. 189, defines stability; the universal
form for the partner maps used here is encoded here. -/
def Stable (p : P → StrictTotalOrder P) (M : Pairing P) : Prop := ∀ a b, ¬ Blocks p M a b

/-- **One oriented segment of a top-two cycle.**
For three distinct people $a,b,c$ with strict lists, $a$ ranks $b$ first among eligible
partners, and $b$ ranks $a$ above everyone other than $c$, itself and $a$. Along a closed
ring this makes $c$ the first choice and $a$ the second choice of $b$. Outsiders' own
rankings play no role in these local conditions.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.7, p. 189, asks for a counterexample; this
sufficient condition on three successive lists is formulated here. -/
structure TopTwo (p : P → StrictTotalOrder P) (a b c : P) : Prop where
  ab : a ≠ b
  bc : b ≠ c
  ac : a ≠ c
  first : ∀ z, z ≠ a → z ≠ b → (p a).lt b z
  second : ∀ z, z ≠ b → z ≠ a → z ≠ c → (p b).lt a z

private theorem flip {p : P → StrictTotalOrder P} {a b c : P} (segment : TopTwo p a b c)
    (M : Pairing P) (safe : ¬ Blocks p M a b) : M.mate b = c ↔ M.mate a ≠ b := by
  have back : M.mate a = b ↔ M.mate b = a := by
    constructor <;> intro h
    · exact h ▸ M.twice a
    · exact h ▸ M.twice b
  constructor
  · intro fwd prev; exact segment.ac ((back.mp prev).symm.trans fwd)
  · intro prev; by_contra no
    exact safe ⟨segment.ab, prev, segment.first _ (M.different _) prev,
      segment.second _ (M.different _) (fun rev => prev (back.mpr rev)) no⟩

/-- **Odd top-two rings contain a blocking neighbor pair in every pairing.**
Let $k$ be odd, $v$ a sequence of people, and suppose $v_k=v_0$ and $v_{k+1}=v_1$. For
each $t<k$, the three successive people are distinct, $v_t$ ranks its successor first, and
$v_{t+1}$ ranks $v_t$ above all eligible alternatives except possibly $v_{t+2}$. For any
complete pairing $M$, at least one of the first $k$ successive edges is a blocking pair.
Only the indicated preference comparisons are needed; the rest of the market is arbitrary.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.7, p. 189, asks for nonexistence on an even
pool. This general odd-cycle obstruction and its alternating-edge proof are derived here. -/
theorem odd_ring_blocker (p : P → StrictTotalOrder P) (M : Pairing P) (k : ℕ) (v : ℕ → P)
    (odd : Odd k) (close : v k = v 0) (next : v (k + 1) = v 1)
    (ring : ∀ t < k, TopTwo p (v t) (v (t + 1)) (v (t + 2))) :
    ∃ t < k, Blocks p M (v t) (v (t + 1)) := by
  classical
  by_contra! no
  let used t := M.mate (v t) = v (t + 1)
  have toggle (t : ℕ) (h : t < k) : used (t + 1) ↔ ¬ used t := flip (ring t h) M (no t h)
  have even (r : ℕ) (le : 2 * r ≤ k) : used (2 * r) ↔ used 0 := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [show 2 * (r + 1) = 2 * r + 1 + 1 by omega, toggle _ (by omega),
        toggle _ (by omega), not_not]
      exact ih (by omega)
  obtain ⟨r, eq⟩ := odd
  have fixed : used k ↔ used 0 := by simp only [used, close, next, Nat.zero_add]
  have reverse : used k ↔ ¬ used 0 := by
    rw [eq, toggle _ (by omega), even _ (by omega)]
  tauto

/-- **Numerical ranks for the triangle construction.**
For a row of natural labels starting at zero, a triangle member assigns ranks zero and one
to its cyclic successor and predecessor when present, and rank two plus the label otherwise.
People outside the triangle order candidates by increasing label. Only distinct partners
are eligible, so the numerical rank assigned to oneself does not affect the game.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.7, p. 189, asks for a counterexample; the
numerical ranking used in this example is defined here. -/
def rank {n : ℕ} (x z : Fin n) : ℕ :=
  if x.val < 3 ∧ z.val = (x.val + 1) % 3 then 0
  else if x.val < 3 ∧ z.val = (x.val + 2) % 3 then 1 else 2 + z.val

private theorem injective_rank {n : ℕ} (x : Fin n) : Function.Injective (rank x) := by
  intro u v h; apply Fin.ext; unfold rank at h; split_ifs at h <;> omega

/-- **Complete strict lists exhibiting the triangle obstruction.**
On a finite pool numbered from zero, the first three people, when present, rank their
successor in the cycle $0,1,2,0$ first and their predecessor second. Remaining eligible
partners are ordered by increasing label; people outside the triangle use increasing labels
throughout. The self entry is ignored. These lists are used for pools of size at least four.

Sources: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.7, p. 189, poses the existence question.
D. Gale and L. S. Shapley,
*College Admissions and the Stability of Marriage*, Amer. Math. Monthly 69 (1962), 9–15,
Example 3, p. 12 (not read; unverified), for the four-person profile. Its extension to larger
pools and the rankings of outsiders are defined here. -/
def triangleProfile {n : ℕ} (x : Fin n) : StrictTotalOrder (Fin n) where
  lt a b := (rank x a) < (rank x b)
  irrefl _ := Nat.lt_irrefl _
  trans := Nat.lt_trans
  total h := by exact lt_or_gt_of_ne (fun eq => h (injective_rank x eq))

private def around (n : ℕ) (hn : 3 ≤ n) (t : ℕ) : Fin n := ⟨t % 3, by omega⟩

private theorem triangle_top (n : ℕ) (hn : 3 ≤ n) (t : ℕ) (ht : t < 3) :
    TopTwo triangleProfile (around n hn t) (around n hn (t + 1)) (around n hn (t + 2)) := by
  interval_cases t <;> constructor <;> intros <;>
    norm_num [triangleProfile, rank, around, ne_eq, Fin.ext_iff] at * <;>
    (repeat' split <;> rename_i h) <;> omega

/-- **A strict market without stable roommates at every even size at least four.**
For each natural $n\ge2$, use the indicated strict profile on $2n$ people. Every complete
roommate pairing admits a blocking pair, and the two members of some blocking pair lie in
the triangle on the first three labels.

Sources: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.7, p. 189, asks for a counterexample.
D. Gale and L. S. Shapley,
*College Admissions and the Stability of Marriage*, Amer. Math. Monthly 69 (1962), 9–15,
Example 3, p. 12 (not read; unverified), for the case of four people. The construction at every
even size from six onward is proved here. -/
theorem triangle_obstruction (n : ℕ) (hn : 2 ≤ n) (M : Pairing (Fin (2 * n))) :
    ∃ a b, a.val < 3 ∧ b.val < 3 ∧ Blocks triangleProfile M a b := by
  let v := around (2 * n) (by omega)
  obtain ⟨t, lt, block⟩ := odd_ring_blocker triangleProfile M 3 v (by decide) rfl rfl
    (triangle_top (2 * n) (by omega))
  exact ⟨v t, v (t + 1), Nat.mod_lt _ (by decide : 0 < 3), Nat.mod_lt _ (by decide : 0 < 3), block⟩

/-- **Explicit blocking pair for each of the three four-person pairings.**
With the triangle profile on labels zero through three, if person three gets zero, then
two and zero block. If three gets one, then zero and one block; if three gets two, then
one and two block. These exhaust the perfect pairings. Each displayed vector lists the
partners of zero, one, two and three in order.

Sources: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.7, p. 189, asks for nonexistence in some
instance. D. Gale and L. S. Shapley,
*College Admissions and the Stability of Marriage*, Amer. Math. Monthly 69 (1962), 9–15,
Example 3, p. 12 (not read; unverified), for this four-person profile and the
argument that whoever is paired with person three leaves a blocking pair in the triangle. -/
theorem four_blockers (M : Pairing (Fin 4)) :
    (M.mate = ![3, 2, 1, 0] ∧ Blocks triangleProfile M 2 0) ∨
    (M.mate = ![2, 3, 0, 1] ∧ Blocks triangleProfile M 0 1) ∨
    (M.mate = ![1, 0, 3, 2] ∧ Blocks triangleProfile M 1 2) := by
  -- The outsider's partner determines both pairs. Check the three possible partner maps
  -- against the two strict preferences in each claimed blocking pair.
  have maps : ∀ m : Fin 4 → Fin 4, (∀ x, m (m x) = x) → (∀ x, m x ≠ x) →
      m = ![3, 2, 1, 0] ∨ m = ![2, 3, 0, 1] ∨ m = ![1, 0, 3, 2] := by
    intro m; have allValues : ∀ a b c d : Fin 4,
        let f := ![a, b, c, d]
        (∀ x, f (f x) = x) → (∀ x, f x ≠ x) →
          f = ![3, 2, 1, 0] ∨ f = ![2, 3, 0, 1] ∨ f = ![1, 0, 3, 2] := by decide +kernel
    have eta : ![m 0, m 1, m 2, m 3] = m := by funext x; fin_cases x <;> rfl
    simpa only [eta] using allValues (m 0) (m 1) (m 2) (m 3)
  obtain e | e | e := maps M.mate M.twice M.different
  · left; refine ⟨e, ?_⟩; unfold Blocks; rw [e]; simp only [triangleProfile]; decide
  · right; left; refine ⟨e, ?_⟩; unfold Blocks; rw [e]; simp only [triangleProfile]; decide
  · right; right; refine ⟨e, ?_⟩; unfold Blocks; rw [e]; simp only [triangleProfile]; decide

/-- **A complete pairing always exists on an even pool.**
For each natural $n$, pairing the $2n$ labels in reverse order gives a fixed-point-free
involution, with the empty map at $n=0$. This is a feasible pairing, not necessarily a
stable one for the specified preferences.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.7, p. 189, fixes the even pool. This pairing
is constructed here to separate feasibility from stability. -/
def reversePairing (n : ℕ) : Pairing (Fin (2 * n)) where
  mate := Fin.rev
  twice := Fin.rev_involutive
  different x := by
    intro eq; have h := congrArg Fin.val eq; rw [Fin.val_rev] at h; have := x.isLt; omega

/-- **Four is the least even size permitting nonexistence.**
Among pools of $2n$ people with strict complete individual preferences, for natural $n$,
a profile with no stable roommate pairing exists exactly when $n\ge2$. On an empty pool
there is no possible blocking pair; on two people each person's only eligible partner is
its assigned partner. At all larger even sizes the triangle obstruction suffices.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.7, p. 189, asks only for possible
nonexistence; the sharp cardinality threshold and boundary cases are proved here. -/
theorem least_even_size (n : ℕ) :
    (∃ p : Fin (2 * n) → StrictTotalOrder (Fin (2 * n)), ∀ M, ¬ Stable p M) ↔ 2 ≤ n := by
  constructor
  · rintro ⟨p, no⟩; by_contra! small; apply no (reversePairing n)
    interval_cases n
    · intro a; exact Fin.elim0 a
    · intro a b block; have forced : ∀ x y : Fin 2, x ≠ y → Fin.rev x = y := by decide
      exact block.2.1 (forced a b block.1)
  · intro hn; refine ⟨triangleProfile, fun M stable => ?_⟩
    obtain ⟨a, b, _, _, bad⟩ := triangle_obstruction n hn M
    exact stable a b bad

end MathlibExt.GameTheory.Matching.RoommateObstruction
