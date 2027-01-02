/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Foundations.Semantics.LTS.Basic
public import Mathlib.Order.Bounds.Defs
import Mathlib.Data.List.Dedup

/-!
# Missionaries and cannibals with a boat of 2: 11 crossings for 3 pairs, none possible from 4 pairs

How many crossings does it take to bring $N$ missionaries and $N$ cannibals across a river? All
start on one bank with a boat of $k$ seats; a crossing carries between $1$ and $k$ people, and after
each crossing, on each bank there are no missionaries or at least as many missionaries as cannibals,
the passengers counted on the bank of arrival. With $3$ pairs and a boat of $2$, the least number of
crossings is $11$. With a boat of $2$ and $N \ge 4$ pairs, or a boat of $3$ and $N \ge 6$ pairs, no
sequence of crossings brings everyone across. With a boat of $4$, every $N \ge 2$ pairs cross in
$2N - 3$ crossings.

**Setting.** A state $(m, c, b)$ gives the numbers $m$ of missionaries and $c$ of cannibals on the
start bank and the side of the boat, $b = \mathrm{false}$ on the start bank. The crossings form a
labelled transition system (cslib's `LTS`), labelled by the numbers of missionaries and cannibals in
the boat. Nobody is constrained in the boat, and the start state, which is safe, is not checked.

* `Safe`: no missionaries or at least as many missionaries as cannibals on each bank.
* `Move`, `instDecidableMove`, `crossing`: one crossing, whether it is allowed, and the labelled
  transition system of the crossings.
* `least_crossings_3_2`: with $3$ pairs and a boat of $2$, the least number of crossings is $11$.
* `no_plan_boat2`: with a boat of $2$ and $N \ge 4$ pairs, no sequence of crossings brings everyone
  across.
* `no_plan_boat3`: with a boat of $3$ and $N \ge 6$ pairs, no sequence of crossings brings everyone
  across.
* `plan_boat4`: with a boat of $4$, every $N \ge 2$ pairs cross in $2N - 3$ crossings.

## References

* S. Amarel, *On representations of problems of reasoning about actions*, Machine Intelligence 3
  (1968).
* I. Pressman and D. Singmaster, *The jealous husbands and the missionaries and cannibals*, The
  Mathematical Gazette 73 (1989).
-/

@[expose] public section

namespace Cslib.Planning.RiverCrossing

/-- **A state of $N$ pairs is safe when, on each bank, there are no missionaries or at least as many
missionaries as cannibals.** For $N$ pairs and a state $(m, c, b)$ with $m$ missionaries and $c$
cannibals on the start bank, so $N - m$ and $N - c$ on the other, the state is safe when
$m, c \le N$, $m = 0$ or $c \le m$, and $N - m = 0$ or $N - c \le N - m$.

Source: the rule of S. Amarel, *On representations of problems of reasoning about actions*,
Machine Intelligence 3 (1968). -/
def Safe (N : ℕ) (s : ℕ × ℕ × Bool) : Prop :=
  s.1 ≤ N ∧ s.2.1 ≤ N ∧ (s.1 = 0 ∨ s.2.1 ≤ s.1) ∧ (N - s.1 = 0 ∨ N - s.2.1 ≤ N - s.1)

/-- **One crossing of $N$ pairs with a boat of $k$ seats: it carries between $1$ and $k$ people, and
afterwards the state is safe, the passengers counted on the bank of arrival.** A crossing from
$(m, c, b)$ with $d_m$ missionaries and $d_c$ cannibals, $1 \le d_m + d_c \le k$, leads to
$(m - d_m, c - d_c, \mathrm{true})$ when the boat is on the start bank, with $d_m \le m$ and
$d_c \le c$, and to $(m + d_m, c + d_c, \mathrm{false})$ when it is on the other bank; the new state
must be safe. Nobody is constrained in the boat.

Source: the crossings of S. Amarel, *On representations of problems of reasoning about actions*,
Machine Intelligence 3 (1968). -/
def Move (N k : ℕ) (s : ℕ × ℕ × Bool) (μ : ℕ × ℕ) (t : ℕ × ℕ × Bool) : Prop :=
  1 ≤ μ.1 + μ.2 ∧ μ.1 + μ.2 ≤ k ∧ Safe N t ∧
    ((s.2.2 = false ∧ μ.1 ≤ s.1 ∧ μ.2 ≤ s.2.1 ∧ t = (s.1 - μ.1, s.2.1 - μ.2, true)) ∨
      (s.2.2 = true ∧ t = (s.1 + μ.1, s.2.1 + μ.2, false)))

/-- **Whether a given crossing is allowed is decidable.** For all $N$, $k$, states $s$, $t$ and
loads $\mu$, the proposition that $\mu$ is a crossing from $s$ to $t$ with $N$ pairs and a boat of
$k$ seats is decided by checking its finitely many conditions on natural numbers.

Source: derived here. -/
instance instDecidableMove (N k : ℕ) (s : ℕ × ℕ × Bool) (μ : ℕ × ℕ)
    (t : ℕ × ℕ × Bool) : Decidable (Move N k s μ t) := by
  unfold Move Safe
  infer_instance

/-- **The labelled transition system of the crossings of $N$ pairs with a boat of $k$ seats, where
after each crossing, on each bank there are no missionaries or at least as many missionaries as
cannibals, the passengers counted on the bank of arrival.** The states are the triples $(m, c, b)$,
the labels the numbers of missionaries and cannibals in the boat, and the transitions the crossings.

Source: the puzzle as a planning problem, as in S. Amarel, *On representations of problems of
reasoning about actions*, Machine Intelligence 3 (1968). -/
def crossing (N k : ℕ) : LTS (ℕ × ℕ × Bool) (ℕ × ℕ) where
  Tr := Move N k

-- The states reachable with a boat of 2 seats, for at least 4 pairs.
private def Inv2 (N : ℕ) (s : ℕ × ℕ × Bool) : Prop :=
  s.1 ≤ N ∧ s.2.1 ≤ N ∧
    (s.1 = N ∨ (s.1 = N - 1 ∧ s.2.1 = N - 1) ∨ (s.1 = N - 2 ∧ s.2.1 = N - 2 ∧ s.2.2 = true))

private theorem inv2 {N : ℕ} (hN : 4 ≤ N) : (crossing N 2).TrInv (Inv2 N) := by
  rintro ⟨m, c, b⟩ ⟨dm, dc⟩ t ⟨h1, h2, hsafe, hmove⟩ hinv
  rcases hmove with ⟨hb, hdm, hdc, rfl⟩ | ⟨hb, rfl⟩ <;>
    simp only at hb <;> subst hb <;>
    simp only [Inv2, Safe, Bool.false_eq_true, and_false, or_false, and_true]
      at * <;> omega

/-- **With $N \ge 4$ missionaries, as many cannibals and a boat of $2$ seats, where after each
crossing, on each bank there are no missionaries or at least as many missionaries as cannibals, the
passengers counted on the bank of arrival, no sequence of crossings brings everyone across.** For
$N \ge 4$, the state $(0, 0, \mathrm{true})$ is not reached from $(N, N, \mathrm{false})$.

Source: in substance, I. Pressman and D. Singmaster, *The jealous husbands and the missionaries
and cannibals*, The Mathematical Gazette 73 (1989). Derived here: this statement. -/
theorem no_plan_boat2 {N : ℕ} (hN : 4 ≤ N) :
    ¬ (crossing N 2).CanReach (N, N, false) (0, 0, true) := by
  rintro ⟨μs, h⟩
  have := LTS.mtrInv_of_trInv (inv2 hN) _ _ _ h ⟨le_rfl, le_rfl, Or.inl rfl⟩
  dsimp only [Inv2] at this
  omega

-- The states reachable with a boat of 3 seats, for at least 6 pairs.
private def Inv3 (N : ℕ) (s : ℕ × ℕ × Bool) : Prop :=
  s.1 ≤ N ∧ s.2.1 ≤ N ∧
    (s.1 = N ∨ (s.1 = s.2.1 ∧ N - 2 ≤ s.1) ∨ (s.1 = N - 3 ∧ s.2.1 = N - 3 ∧ s.2.2 = true))

private theorem inv3 {N : ℕ} (hN : 6 ≤ N) : (crossing N 3).TrInv (Inv3 N) := by
  rintro ⟨m, c, b⟩ ⟨dm, dc⟩ t ⟨h1, h2, hsafe, hmove⟩ hinv
  rcases hmove with ⟨hb, hdm, hdc, rfl⟩ | ⟨hb, rfl⟩ <;>
    simp only at hb <;> subst hb <;>
    simp only [Inv3, Safe, Bool.false_eq_true, and_false, or_false, and_true]
      at * <;> omega

/-- **With $N \ge 6$ missionaries, as many cannibals and a boat of $3$ seats, where after each
crossing, on each bank there are no missionaries or at least as many missionaries as cannibals, the
passengers counted on the bank of arrival, no sequence of crossings brings everyone across.** For
$N \ge 6$, the state $(0, 0, \mathrm{true})$ is not reached from $(N, N, \mathrm{false})$.

Source: in substance, I. Pressman and D. Singmaster, *The jealous husbands and the missionaries
and cannibals*, The Mathematical Gazette 73 (1989). Derived here: this statement. -/
theorem no_plan_boat3 {N : ℕ} (hN : 6 ≤ N) :
    ¬ (crossing N 3).CanReach (N, N, false) (0, 0, true) := by
  rintro ⟨μs, h⟩
  have := LTS.mtrInv_of_trInv (inv3 hN) _ _ _ h ⟨le_rfl, le_rfl, Or.inl rfl⟩
  dsimp only [Inv3] at this
  omega

/-- **With $N \ge 2$ missionaries, as many cannibals and a boat of $4$ seats, where after each
crossing, on each bank there are no missionaries or at least as many missionaries as cannibals, the
passengers counted on the bank of arrival, some sequence of $2N - 3$ crossings brings everyone
across.** For $N \ge 2$, a sequence of $2N - 3$ crossings leads from $(N, N, \mathrm{false})$ to
$(0, 0, \mathrm{true})$.

Source: derived here. -/
theorem plan_boat4 {N : ℕ} (hN : 2 ≤ N) :
    ∃ μs : List (ℕ × ℕ), μs.length = 2 * N - 3 ∧
      (crossing N 4).MTr (N, N, false) μs (0, 0, true) := by
  have key : ∀ m, 2 ≤ m → m ≤ N → ∃ μs : List (ℕ × ℕ), μs.length = 2 * m - 3 ∧
      (crossing N 4).MTr (m, m, false) μs (0, 0, true) := by
    intro m
    induction m with
    | zero => intro h; omega
    | succ m ih =>
      intro h2 hN'
      rcases Nat.lt_or_ge m 2 with hm | hm
      · have : m = 1 := by omega
        subst this
        refine ⟨[(2, 2)], rfl, LTS.MTr.single _ ?_⟩
        change Move N 4 (2, 2, false) (2, 2) (0, 0, true)
        simp only [Move, Safe, Prod.mk.injEq, Bool.false_eq_true, and_true, true_and]
        omega
      obtain ⟨μs, hlen, hμs⟩ := ih hm (by omega)
      refine ⟨(2, 2) :: (1, 1) :: μs, by simp only [List.length_cons]; omega, ?_⟩
      refine LTS.MTr.stepL (s2 := (m - 1, m - 1, true)) ?_ (LTS.MTr.stepL ?_ hμs)
      · change Move N 4 (m + 1, m + 1, false) (2, 2) (m - 1, m - 1, true)
        simp only [Move, Safe, Prod.mk.injEq, Bool.false_eq_true, and_true, true_and]
        omega
      · change Move N 4 (m - 1, m - 1, true) (1, 1) (m, m, false)
        simp only [Move, Safe, Prod.mk.injEq, Bool.true_eq_false, false_and, false_or, and_true,
          true_and]
        omega
  exact key N hN le_rfl

-- The loads of a boat of `k` seats.
private def loads (k : ℕ) : List (ℕ × ℕ) :=
  (List.range (k + 1)).flatMap fun a => (List.range (k + 1 - a)).map fun b => (a, b)

private theorem mem_loads {k : ℕ} {μ : ℕ × ℕ} (h : μ.1 + μ.2 ≤ k) : μ ∈ loads k := by
  simp only [loads, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨μ.1, by omega, μ.2, by omega, rfl⟩


-- The state after a crossing, if the crossing is allowed.
private def next (N k : ℕ) (s : ℕ × ℕ × Bool) (μ : ℕ × ℕ) : Option (ℕ × ℕ × Bool) :=
  let t := if s.2.2 then (s.1 + μ.1, s.2.1 + μ.2, false) else (s.1 - μ.1, s.2.1 - μ.2, true)
  if Move N k s μ t then some t else none

private theorem next_of_move {N k : ℕ} {s t : ℕ × ℕ × Bool} {μ : ℕ × ℕ}
    (h : Move N k s μ t) : next N k s μ = some t := by
  have ht : t = if s.2.2 then (s.1 + μ.1, s.2.1 + μ.2, false)
      else (s.1 - μ.1, s.2.1 - μ.2, true) := by
    rcases h.2.2.2 with ⟨hb, -, -, rfl⟩ | ⟨hb, rfl⟩ <;> simp [hb]
  unfold next
  rw [← ht]
  exact ite_eq_left_iff.2 fun hn => absurd h hn

-- The states reached from the states of `L` in exactly `j` crossings, without repetitions.
private def after (N k : ℕ) : List (ℕ × ℕ × Bool) → ℕ → List (ℕ × ℕ × Bool)
  | L, 0 => L
  | L, j + 1 => after N k (L.flatMap fun s => (loads k).filterMap (next N k s)).dedup j

private theorem mem_after {N k : ℕ} {s t : ℕ × ℕ × Bool} {μs : List (ℕ × ℕ)}
    (h : (crossing N k).MTr s μs t) : ∀ L, s ∈ L → t ∈ after N k L μs.length := by
  induction h with
  | refl => intro L hL; exact hL
  | @stepL s1 μ s2 μs s3 htr _ ih =>
    intro L hL
    apply ih
    rw [List.mem_dedup, List.mem_flatMap]
    exact ⟨s1, hL, List.mem_filterMap.2 ⟨μ, mem_loads htr.2.1, next_of_move htr⟩⟩

/-- **With $3$ missionaries, $3$ cannibals and a boat of $2$ seats, where after each crossing, on
each bank there are no missionaries or at least as many missionaries as cannibals, the passengers
counted on the bank of arrival, the least number of crossings that brings everyone across is $11$.**
Some sequence of $11$ crossings leads from $(3, 3, \mathrm{false})$ to $(0, 0, \mathrm{true})$, and
no shorter sequence does.

Source: the example of S. Amarel, *On representations of problems of reasoning about actions*,
Machine Intelligence 3 (1968). Derived here: this statement. -/
theorem least_crossings_3_2 :
    IsLeast {l | ∃ μs : List (ℕ × ℕ), μs.length = l ∧
      (crossing 3 2).MTr (3, 3, false) μs (0, 0, true)} 11 := by
  refine ⟨⟨[(0, 2), (0, 1), (0, 2), (0, 1), (2, 0), (1, 1), (2, 0), (0, 1), (0, 2), (0, 1),
    (0, 2)], rfl, ?_⟩, ?_⟩
  · refine LTS.MTr.stepL (s2 := (3, 1, true)) (show Move 3 2 _ _ _ by decide) ?_
    refine LTS.MTr.stepL (s2 := (3, 2, false)) (show Move 3 2 _ _ _ by decide) ?_
    refine LTS.MTr.stepL (s2 := (3, 0, true)) (show Move 3 2 _ _ _ by decide) ?_
    refine LTS.MTr.stepL (s2 := (3, 1, false)) (show Move 3 2 _ _ _ by decide) ?_
    refine LTS.MTr.stepL (s2 := (1, 1, true)) (show Move 3 2 _ _ _ by decide) ?_
    refine LTS.MTr.stepL (s2 := (2, 2, false)) (show Move 3 2 _ _ _ by decide) ?_
    refine LTS.MTr.stepL (s2 := (0, 2, true)) (show Move 3 2 _ _ _ by decide) ?_
    refine LTS.MTr.stepL (s2 := (0, 3, false)) (show Move 3 2 _ _ _ by decide) ?_
    refine LTS.MTr.stepL (s2 := (0, 1, true)) (show Move 3 2 _ _ _ by decide) ?_
    refine LTS.MTr.stepL (s2 := (0, 2, false)) (show Move 3 2 _ _ _ by decide) ?_
    refine LTS.MTr.stepL (s2 := (0, 0, true)) (show Move 3 2 _ _ _ by decide) ?_
    exact LTS.MTr.refl
  · rintro l ⟨μs, rfl, h⟩
    by_contra hlt
    have hcheck : ∀ j, j < 11 → (0, 0, true) ∉ after 3 2 [(3, 3, false)] j := by decide +kernel
    exact hcheck _ (by omega) (mem_after h _ (List.mem_singleton_self _))

end Cslib.Planning.RiverCrossing
