/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Logic.Relation
public import MathlibExt.GameTheory.ImpartialAcyclicGame
public import MathlibExt.GameTheory.SpragueGrundy

/-!
# Slow A-Nim

A move removes one token from each selected stack. When all but one stack are played,
the change in the total token count and the parity of the omitted stack determine the
new residue and the number of odd stacks.

## References

- Matthieu Dufour and Silvia Heubach, *On the 𝒫-Positions of Some Infinite Families of
  Slow A-Nim*, INTEGERS 26 (2026), Article G3, pp. 1–25, Section 1 for the move rules and
  Lemma 5 for the parity calculation, and Lemma 1 for the bound on unplayable tokens.
  The latter proof was moved from `MathlibExt.GameTheory.SlowANimReductionOutcome`.
- Zev Friedman, *Sprague-Grundy Values for 4-Pile Princess and the Roses*,
  INTEGERS 26 (2026), Article G4, pp. 1–40, Section 2.1 for the one- or two-stack game.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Playing on a set of stacks.** Let $p$ be a position of Slow$A$-Nim on $n$ stacks, with
$p_i$ tokens on stack $i$, and let $S$ be a set of stacks. The position after playing on $S$ is
obtained by removing one token from each stack of $S$: its stack $i$ holds $p_i - 1$ if
$i \in S$ and $p_i$ otherwise, where an empty stack of $S$ stays empty.

Source: Matthieu Dufour and Silvia Heubach, *On the 𝒫-Positions of Some Infinite Families of
Slow`A`-Nim*, INTEGERS 26 (2026), Article G3, Definition in Section 1. -/
public def slowANimAfter {n : ℕ} (p : Fin n → ℕ) (S : Finset (Fin n)) : Fin n → ℕ :=
  fun i => if i ∈ S then p i - 1 else p i

/-- **Tokens removed by a Slow A-Nim move.** If each selected stack is nonempty,
then the number of tokens remaining plus the number of selected stacks equals the
original number of tokens. -/
public theorem sum_slowANimAfter_add_card {n : ℕ} (p : Fin n → ℕ) (S : Finset (Fin n))
    (hS : ∀ i ∈ S, 1 ≤ p i) : (∑ i, slowANimAfter p S i) + S.card = ∑ i, p i := by
  calc
    _ = ∑ i, (slowANimAfter p S i + if i ∈ S then 1 else 0) := by
      simp [Finset.sum_add_distrib]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ S
      · simp [slowANimAfter, hi, Nat.sub_add_cancel (hS i hi)]
      · simp [slowANimAfter, hi]

/-- **Options in Slow A-Nim.** Let $A$ be a finite set of natural numbers and $p$ a position on
$n$ stacks. The options of $p$ in Slow$A$-Nim are the positions obtained from $p$ by choosing a
nonempty set $S$ of stacks with $|S| \in A$, each holding at least one token, and removing one
token from each stack of $S$.

Source: Matthieu Dufour and Silvia Heubach, *On the 𝒫-Positions of Some Infinite Families of
Slow`A`-Nim*, INTEGERS 26 (2026), Article G3, Definition in Section 1. -/
public def slowANimMoves {n : ℕ} (A : Finset ℕ) (p : Fin n → ℕ) : Finset (Fin n → ℕ) :=
  ((Finset.univ : Finset (Finset (Fin n))).filter
      fun S => S.Nonempty ∧ S.card ∈ A ∧ ∀ i ∈ S, 1 ≤ p i).image (slowANimAfter p)

/-- **Moves in Slow$A$-Nim decrease the token count.** For every finite set $A$ of natural numbers
and all positions $p$, $q$ of Slow$A$-Nim on $n$ stacks, if $q$ is reached from $p$ by one move,
then the total number of tokens strictly decreases: $\sum_i q_i < \sum_i p_i$.

Source: Matthieu Dufour and Silvia Heubach, *On the 𝒫-Positions of Some Infinite Families of
Slow`A`-Nim*, INTEGERS 26 (2026), Article G3, Definition in Section 1. -/
public theorem sum_lt_of_mem_slowANimMoves {n : ℕ} (A : Finset ℕ) (p q : Fin n → ℕ)
    (h : q ∈ slowANimMoves A p) : ∑ i, q i < ∑ i, p i := by
  simp only [slowANimMoves, Finset.mem_image, Finset.mem_filter] at h
  obtain ⟨S, ⟨-, hne, -, hp⟩, rfl⟩ := h
  obtain ⟨j, hj⟩ := hne
  apply Finset.sum_lt_sum
  · intro i _
    unfold slowANimAfter
    split_ifs <;> omega
  · refine ⟨j, Finset.mem_univ _, ?_⟩
    have := hp j hj
    simp only [slowANimAfter, hj, ite_true]
    omega

/-- **Slow$A$-Nim.** For $n \in \mathbb{N}$ and a finite set $A$ of natural numbers, Slow$A$-Nim
$\mathrm{SN}(n, A)$ is the impartial game whose positions assign a number $p_i$ of tokens to
each of $n$ labelled stacks $i$, and whose options from $p$ are obtained by choosing a nonempty
set $S$ of stacks with $|S| \in A$, each holding at least one token, and removing one token from
each stack of $S$. Its rank is the total number of tokens $\sum_i p_i$, which every move lowers,
and its start position is the empty position.

Source: Matthieu Dufour and Silvia Heubach, *On the 𝒫-Positions of Some Infinite Families of
Slow`A`-Nim*, INTEGERS 26 (2026), Article G3, Definition in Section 1. -/
public def slowANimGame (n : ℕ) (A : Finset ℕ) : SpragueGrundy.ImpartialGame where
  Pos := Fin n → ℕ
  eqDec := inferInstance
  moves := slowANimMoves A
  rank := fun p => ∑ i, p i
  rank_lt := sum_lt_of_mem_slowANimMoves A
  start := fun _ => 0

/-- **Membership in the Slow$\{1,2\}$-Nim move set.** For positions `p` and `q` on `k` labelled
piles, `q` belongs to the finite move set of `p` exactly when each pile decreases by at most one,
and the total number of objects decreases by one or two. -/
public theorem mem_slowANimMoves_one_two_iff {k : ℕ} {p q : Fin k → ℕ} :
    q ∈ slowANimMoves {1, 2} p ↔
      (∀ i, q i ≤ p i ∧ p i ≤ q i + 1) ∧
        (∑ i, q i) < (∑ i, p i) ∧ (∑ i, p i) ≤ (∑ i, q i) + 2 := by
  simp only [slowANimMoves, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨S, ⟨-, hcard, hpos⟩, rfl⟩
    refine ⟨fun i => ?_, ?_⟩
    · unfold slowANimAfter
      split_ifs <;> omega
    · have hsum := sum_slowANimAfter_add_card p S hpos
      omega
  · rintro ⟨hpq, hlo, hhi⟩
    let S := Finset.univ.filter fun i => q i < p i
    have hpos (i : Fin k) (hi : i ∈ S) : 1 ≤ p i :=
      Nat.one_le_of_lt (Finset.mem_filter.mp hi).2
    have heq : slowANimAfter p S = q := by
      funext i
      have hi := hpq i
      by_cases hlt : q i < p i
      · simp [slowANimAfter, S, hlt]
        omega
      · simp [slowANimAfter, S, hlt]
        omega
    have hsum := sum_slowANimAfter_add_card p S hpos
    simp only [heq] at hsum
    exact ⟨S, ⟨Finset.card_pos.mp (by omega), by omega, hpos⟩, heq⟩

/-- **Options in Slow$\{1, 2\}$-Nim.** In Slow$A$-Nim with $A = \{1, 2\}$ on $k$ labelled
stacks (the Princess and the Roses game), a position $q$ is an option of $p$ if and only if
$q_i \le p_i \le q_i + 1$ for every stack $i$ and
$\sum_i q_i < \sum_i p_i \le \sum_i q_i + 2$.

Source: Zev Friedman, *Sprague-Grundy Values for 4-Pile Princess and the Roses*,
INTEGERS 26 (2026), Article G4, Section 2.1 (the move rules). -/
public theorem mem_slowANimGame_moves_one_two_iff {k : ℕ} {p q : Fin k → ℕ} :
    q ∈ (slowANimGame k {1, 2}).moves p ↔
      (∀ i, q i ≤ p i ∧ p i ≤ q i + 1) ∧
        (∑ i, q i) < (∑ i, p i) ∧ (∑ i, p i) ≤ (∑ i, q i) + 2 :=
  mem_slowANimMoves_one_two_iff

/-- **The empty position has no options.** For every finite set $A$ of natural numbers, the
position of Slow$A$-Nim on $n$ stacks in which every stack is empty has no options.

Source: Matthieu Dufour and Silvia Heubach, *On the 𝒫-Positions of Some Infinite Families of
Slow`A`-Nim*, INTEGERS 26 (2026), Article G3, Section 2. -/
public theorem slowANimMoves_zero {n : ℕ} (A : Finset ℕ) :
    slowANimMoves A (fun _ : Fin n => 0) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro q hq
  rw [slowANimMoves, Finset.mem_image] at hq
  obtain ⟨S, hS, -⟩ := hq
  rw [Finset.mem_filter] at hS
  obtain ⟨-, ⟨j, hj⟩, -, hp⟩ := hS
  have := hp j hj
  omega

/-- **The empty position is a P-position.** For every $n$ and every finite set $A$ of natural
numbers, the position of Slow$A$-Nim $\mathrm{SN}(n, A)$ with all $n$ stacks empty is a
P-position, since it has no options.

Source: Matthieu Dufour and Silvia Heubach, *On the 𝒫-Positions of Some Infinite Families of
Slow`A`-Nim*, INTEGERS 26 (2026), Article G3, Section 2. -/
public theorem slowANim_isP_zero (n : ℕ) (A : Finset ℕ) :
    SpragueGrundy.IsP (slowANimGame n A) (fun _ => 0) := by
  refine (SpragueGrundy.isP_iff (slowANimGame n A) (fun _ => 0)).2 ?_
  intro q hq
  have h0 : (slowANimGame n A).moves (fun _ => 0) = ∅ := slowANimMoves_zero A
  rw [h0] at hq
  simp at hq

/-- **P-positions of Slow $A$-Nim as vectors of stack heights.** The vector $p$ of $n$ labelled
stack heights is losing for the next player when it is a P-position of the normal-play game
with allowed move sizes $A$. -/
public noncomputable def SlowANimIsP {n : ℕ} (A : Finset ℕ) (p : Fin n → ℕ) : Prop :=
  SpragueGrundy.IsP (slowANimGame n A) p

/-- **Vector and game outcomes agree.** The P-position predicate on labelled height vectors
agrees with the Sprague–Grundy outcome of the corresponding Slow $A$-Nim game. -/
public theorem slowANimIsP_iff {n : ℕ} {A : Finset ℕ} {p : Fin n → ℕ} :
    SlowANimIsP A p ↔ SpragueGrundy.IsP (slowANimGame n A) p := Iff.rfl

/-- **P-positions via stack inequalities in Slow $\{1,2\}$-Nim.** A height vector $p$ is a
P-position if and only if every vector $q$ obtained by decreasing one or two positive heights
by one is not a P-position. The coordinate and total inequalities express these legal moves. -/
public theorem slowANimIsP_one_two_iff {n : ℕ} (p : Fin n → ℕ) :
    SlowANimIsP {1, 2} p ↔ ∀ q : Fin n → ℕ,
      ((∀ i, q i ≤ p i ∧ p i ≤ q i + 1) ∧
        (∑ i, q i) < (∑ i, p i) ∧ (∑ i, p i) ≤ (∑ i, q i) + 2) →
      ¬ SlowANimIsP {1, 2} q := by
  refine (slowANimIsP_iff.trans (SpragueGrundy.isP_iff (slowANimGame n {1, 2}) p)).trans ?_
  exact forall_congr' fun q => imp_congr mem_slowANimGame_moves_one_two_iff
    (not_congr (slowANimIsP_iff (p := q)).symm)

/-- **Reduced positions of Slow $A$-Nim.** A position $p$ of Slow $A$-Nim on $n$ stacks is
reduced when for every stack $i$ there is a terminal position $t$ (one with no options) that is
reachable from $p$ by a sequence of zero or more moves and has $t_i = 0$.

In the source's notation, $u_i(p) = \min_j t^{(j)}_i(p)$, the minimum over the terminal
positions $t^{(j)}(p)$ reachable from $p$, counts the unplayable tokens of stack $i$, and $p$ is
reduced exactly when $u_i(p) = 0$ for every $i$.

Source: Matthieu Dufour and Silvia Heubach, *On the 𝒫-Positions of Some Infinite Families of
Slow`A`-Nim*, INTEGERS 26 (2026), Article G3, Definition in Section 3.1. -/
public def SlowANimReduced {n : ℕ} (A : Finset ℕ) (p : Fin n → ℕ) : Prop :=
  ∀ i, ∃ t, Relation.ReflTransGen (fun x y => y ∈ slowANimMoves A x) p t ∧
    slowANimMoves A t = ∅ ∧ t i = 0

/-- **Reduction of a Slow$A$-Nim position.** Let $A$ be a finite set of natural numbers and let $p$
be a position of Slow$A$-Nim on $n$ stacks. For each stack $i$, let $u_i(p)$ be the least height
of stack $i$ over all terminal positions (positions with no moves) reachable from $p$ by a sequence
of zero or more moves. The reduction of $p$ is the position $r(p)$ with $r(p)_i = p_i - u_i(p)$
for every stack $i$.

Source: Matthieu Dufour and Silvia Heubach, *On the 𝒫-Positions of Some Infinite Families of
Slow`A`-Nim*, INTEGERS 26 (2026), Article G3, Definition in Section 3.1. -/
public noncomputable def slowANimReduction {n : ℕ} (A : Finset ℕ) (p : Fin n → ℕ) :
    Fin n → ℕ :=
  fun i => p i - sInf ((fun t : Fin n → ℕ => t i) ''
    {t | Relation.ReflTransGen (fun x y => y ∈ slowANimMoves A x) p t ∧
      slowANimMoves A t = ∅})

/-- **The empty position is reduced.** For every finite set $A$ of natural numbers and every
$n$, the position of Slow $A$-Nim on $n$ stacks in which every stack is empty is reduced.

Source: Matthieu Dufour and Silvia Heubach, *On the 𝒫-Positions of Some Infinite Families of
Slow`A`-Nim*, INTEGERS 26 (2026), Article G3, Definition in Section 3.1. -/
public theorem slowANimReduced_zero {n : ℕ} (A : Finset ℕ) :
    SlowANimReduced A (fun _ : Fin n => 0) := by
  intro i
  exact ⟨fun _ => 0, Relation.ReflTransGen.refl, slowANimMoves_zero A, rfl⟩

/-- **The reduction never adds tokens.** For every finite set $A$ of natural numbers, every
position $p$ of Slow$A$-Nim on $n$ stacks and every stack $i$, the reduction $r(p)$ of $p$
satisfies $r(p)_i \le p_i$.

Source: Matthieu Dufour and Silvia Heubach, *On the 𝒫-Positions of Some Infinite Families of
Slow`A`-Nim*, INTEGERS 26 (2026), Article G3, Definition in Section 3.1. -/
public theorem slowANimReduction_le {n : ℕ} (A : Finset ℕ) (p : Fin n → ℕ) (i : Fin n) :
    slowANimReduction A p i ≤ p i :=
  Nat.sub_le _ _

/-- **Unplayable tokens remain at every reachable position.** In Slow $A$-Nim on labelled
stacks, if `q` is reachable from `p` by zero or more legal moves, then each stack of `q`
still has at least as many tokens as the reduction removes from that stack of `p`. -/
public theorem sub_slowANimReduction_le_of_reflTransGen {n : ℕ} {A : Finset ℕ} {p q : Fin n → ℕ}
    (hpq : Relation.ReflTransGen (fun x y => y ∈ slowANimMoves A x) p q) (i : Fin n) :
    p i - slowANimReduction A p i ≤ q i := by
  have hwf : WellFounded (fun x y : Fin n → ℕ => x ∈ slowANimMoves A y) :=
    SpragueGrundy.wfRel (slowANimGame n A)
  obtain ⟨t, hqt, ht⟩ := hwf.has_min
    {t | Relation.ReflTransGen (fun x y => y ∈ slowANimMoves A x) q t} ⟨q, .refl⟩
  have hterminal : slowANimMoves A t = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun r hr => ?_
    exact ht r (hqt.tail hr) hr
  have hle : t ≤ q := by
    apply Relation.reflTransGen_le_of_le (r := (· ≥ ·)) _ _ _ hqt
    intro x y hxy j
    obtain ⟨S, -, rfl⟩ := Finset.mem_image.mp hxy
    by_cases hj : j ∈ S <;> simp [slowANimAfter, hj]
  let T : Set (Fin n → ℕ) := {r | Relation.ReflTransGen (fun x y => y ∈ slowANimMoves A x) p r ∧
    slowANimMoves A r = ∅}
  have hmem : t i ∈ (fun r => r i) '' T := ⟨t, ⟨hpq.trans hqt, hterminal⟩, rfl⟩
  have hmin : sInf ((fun r => r i) '' T) ≤ q i := (Nat.sInf_le hmem).trans (hle i)
  change p i - (p i - sInf ((fun r => r i) '' T)) ≤ q i
  omega

/-- **Legal move sequences in Slow A-Nim.** Let $A$ be a finite set of natural numbers and $p$ a
position of Slow$A$-Nim on $n$ stacks. A finite sequence $S_1, \dots, S_m$ of sets of stacks is
legal from $p$ when it is empty, or when $S_1$ is nonempty, $|S_1| \in A$, every stack in $S_1$
holds at least one token in $p$, and $S_2, \dots, S_m$ is legal from the position obtained from
$p$ by removing one token from each stack of $S_1$.

Source: Matthieu Dufour and Silvia Heubach, *On the 𝒫-Positions of Some Infinite Families of
Slow`A`-Nim*, INTEGERS 26 (2026), Article G3, Lemma 1 and its proof. -/
public def SlowANimLegalSeq {n : ℕ} (A : Finset ℕ) : (Fin n → ℕ) → List (Finset (Fin n)) → Prop
  | _, [] => True
  | p, S :: ss =>
    S.Nonempty ∧ S.card ∈ A ∧ (∀ i ∈ S, 1 ≤ p i) ∧ SlowANimLegalSeq A (slowANimAfter p S) ss

/-- **The empty move sequence is legal.** For every finite set $A$ of natural numbers and every
position $p$ of Slow$A$-Nim on $n$ stacks, the empty sequence of moves is legal from $p$.

Source: Matthieu Dufour and Silvia Heubach, *On the 𝒫-Positions of Some Infinite Families of
Slow`A`-Nim*, INTEGERS 26 (2026), Article G3, Lemma 1 and its proof. -/
public theorem slowANimLegalSeq_nil {n : ℕ} (A : Finset ℕ) (p : Fin n → ℕ) :
    SlowANimLegalSeq A p [] :=
  trivial

/-- **Stack budgets for legal Slow A-Nim sequences.** If zero is not an allowed move size, a
finite list of stack sets is legal from `p` exactly when each set has an allowed size and
no stack is selected more times than its initial height. -/
public theorem slowANimLegalSeq_iff_countP_le {n : ℕ} {A : Finset ℕ} (hA : 0 ∉ A)
    (p : Fin n → ℕ) (ss : List (Finset (Fin n))) :
    SlowANimLegalSeq A p ss ↔ (∀ S ∈ ss, S.card ∈ A) ∧ (∀ i : Fin n,
      ss.countP (fun S => decide (i ∈ S)) ≤ p i) := by
  induction ss generalizing p with
  | nil => simp [SlowANimLegalSeq]
  | cons S ss ih =>
    rw [SlowANimLegalSeq, ih, List.forall_mem_cons]
    have budget (i : Fin n) : (S :: ss).countP (fun T => decide (i ∈ T)) ≤ p i ↔
        (i ∈ S → 1 ≤ p i) ∧ ss.countP (fun T => decide (i ∈ T)) ≤ slowANimAfter p S i := by
      by_cases hi : i ∈ S
      · simp [slowANimAfter, hi]
        omega
      · simp [slowANimAfter, hi]
    constructor
    · rintro ⟨_, hcard, hpos, hsizes, htail⟩
      exact ⟨⟨hcard, hsizes⟩, fun i => (budget i).mpr ⟨hpos i, htail i⟩⟩
    · rintro ⟨⟨hcard, hsizes⟩, hcount⟩
      have hne := Finset.card_pos.mp (Nat.pos_of_ne_zero fun h => hA (h ▸ hcard))
      exact ⟨hne, hcard, fun i => ((budget i).mp (hcount i)).1, hsizes,
        fun i => ((budget i).mp (hcount i)).2⟩

/-- **A legal Slow A-Nim sequence accounts for the tokens used.** If a list of stack sets is
legal from `p`, it reaches a position `q` such that on each stack, the final height plus the
number of selections of that stack equals its initial height. -/
public theorem SlowANimLegalSeq.exists_reachable {n : ℕ} {A : Finset ℕ} {p : Fin n → ℕ}
    {ss : List (Finset (Fin n))} (h : SlowANimLegalSeq A p ss) :
    ∃ q, Relation.ReflTransGen (fun x y => y ∈ slowANimMoves A x) p q ∧
      ∀ i : Fin n, q i + ss.countP (fun S => decide (i ∈ S)) = p i := by
  induction ss generalizing p with
  | nil => exact ⟨p, .refl, by simp⟩
  | cons S ss ih =>
    rw [SlowANimLegalSeq] at h
    obtain ⟨hne, hcard, hpos, htail⟩ := h
    have step : slowANimAfter p S ∈ slowANimMoves A p := by
      simp only [slowANimMoves, Finset.mem_image, Finset.mem_filter]
      exact ⟨S, ⟨Finset.mem_univ _, hne, hcard, hpos⟩, rfl⟩
    obtain ⟨q, hq, hcount⟩ := ih htail
    refine ⟨q, hq.head step, fun i => ?_⟩
    have hi' := hcount i
    by_cases hi : i ∈ S
    · have hp := hpos i hi
      simp [slowANimAfter, hi] at hi'
      simp [hi]
      omega
    · simpa [slowANimAfter, hi] using hi'

/-- **Set of P-positions.** Let $R$ be a move relation on a type of positions, where $R\,x\,y$
means that $y$ is an option of $x$. A set $P$ of positions is a set of P-positions for $R$ when
no position of $P$ has an option in $P$, and every position outside $P$ has an option in $P$.

When there is no infinite sequence of moves, there is at most one such set.

Source: Matthieu Dufour and Silvia Heubach, *On the 𝒫-Positions of Some Infinite Families of
Slow`A`-Nim*, INTEGERS 26 (2026), Article G3, Section 1 (characterization of P-positions). -/
public def IsPPositionSet {α : Type*} (R : α → α → Prop) (P : Set α) : Prop :=
  (∀ x y, x ∈ P → R x y → y ∉ P) ∧ ∀ x, x ∉ P → ∃ y, R x y ∧ y ∈ P

/-- **The outcome kernel of Slow $\{1,2\}$-Nim.** Among height vectors of length $n$, no legal
move joins two P-positions, and every non-P-position has a move to a P-position. -/
public theorem slowANimIsP_one_two_isPPositionSet (n : ℕ) :
    IsPPositionSet (fun (p q : Fin n → ℕ) => q ∈ (slowANimGame n {1, 2}).moves p)
      {p | SlowANimIsP {1, 2} p} := by
  refine ⟨fun p q hp hq => (slowANimIsP_one_two_iff p).mp hp q
    (mem_slowANimGame_moves_one_two_iff.mp hq), ?_⟩
  intro p hp
  change ¬ SlowANimIsP {1, 2} p at hp
  rw [slowANimIsP_one_two_iff] at hp
  push Not at hp
  obtain ⟨q, hq, hqp⟩ := hp
  exact ⟨q, mem_slowANimGame_moves_one_two_iff.mpr hq, hqp⟩

/-- **Uniqueness of the set of P-positions.** Let $R$ be a move relation on a type of positions,
where $R\,x\,y$ means that $y$ is an option of $x$, and suppose that there is no infinite
sequence of moves (the relation "$y$ is an option of $x$" is well-founded). If $P$ and $Q$ are
both sets of P-positions for $R$, then $P = Q$.

Source: Matthieu Dufour and Silvia Heubach, *On the 𝒫-Positions of Some Infinite Families of
Slow`A`-Nim*, INTEGERS 26 (2026), Article G3, Section 1 (characterization of P-positions). -/
public theorem IsPPositionSet.eq {α : Type*} {R : α → α → Prop}
    (hR : WellFounded fun y x => R x y) {P Q : Set α} (hP : IsPPositionSet R P)
    (hQ : IsPPositionSet R Q) : P = Q :=
  pPositions_unique R hR P Q hP.1 hP.2 hQ.1 hQ.2

/-- **Sets of P-positions pull back along surjections.** Let $R$ be a move relation on a type
$\beta$ of positions, where $R\,x\,y$ means that $y$ is an option of $x$, let $P$ be a set of
P-positions for $R$, and let $f : \alpha \to \beta$ be surjective. Then $f^{-1}(P)$ is a set of
P-positions for the move relation on $\alpha$ in which $y$ is an option of $x$ when $f(y)$ is an
option of $f(x)$ for $R$.

Source: derived here. -/
public theorem IsPPositionSet.preimage {α β : Type*} {R : β → β → Prop} {P : Set β}
    (hP : IsPPositionSet R P) {f : α → β} (hf : Function.Surjective f) :
    IsPPositionSet (fun x y => R (f x) (f y)) (f ⁻¹' P) := by
  refine ⟨fun x y hx hxy hy => hP.1 _ _ hx hxy hy, fun x hx => ?_⟩
  obtain ⟨z, hz, hzP⟩ := hP.2 (f x) hx
  obtain ⟨y, rfl⟩ := hf z
  exact ⟨y, hz, hzP⟩

/-- **Moves of the playable game graph of Slow $A$-Nim.** The playable (reduced) game graph of
Slow $A$-Nim on $n$ stacks has the reduced positions as its positions. For reduced positions
$x$ and $y$, there is a move from $x$ to $y$ when $y$ is the reduction $r(q)$ of some option
$q$ of $x$ in Slow $A$-Nim, that is, of some position reached from $x$ by one legal move.

Source: Matthieu Dufour and Silvia Heubach, *On the 𝒫-Positions of Some Infinite Families of
Slow`A`-Nim*, INTEGERS 26 (2026), Article G3, Definition 3. -/
public def SlowANimReducedGraphMove {n : ℕ} (A : Finset ℕ)
    (x y : {p : Fin n → ℕ // SlowANimReduced A p}) : Prop :=
  ∃ q ∈ slowANimMoves A x.1, y.1 = slowANimReduction A q

/-- **The empty position is terminal in the playable game graph.** For every $n$ and every finite
set $A$ of natural numbers, the position of Slow$A$-Nim $\mathrm{SN}(n, A)$ with all $n$ stacks
empty has no move to any position in the playable game graph of $\mathrm{SN}(n, A)$.

Source: Matthieu Dufour and Silvia Heubach, *On the 𝒫-Positions of Some Infinite Families of
Slow`A`-Nim*, INTEGERS 26 (2026), Article G3, Definition 3. -/
public theorem not_slowANimReducedGraphMove_zero {n : ℕ} (A : Finset ℕ)
    (y : {p : Fin n → ℕ // SlowANimReduced A p}) :
    ¬ SlowANimReducedGraphMove A ⟨fun _ => 0, slowANimReduced_zero A⟩ y := by
  rintro ⟨q, hq, -⟩
  rw [slowANimMoves_zero] at hq
  simp at hq

/-- **Options without reduction in Slow {n - 1}-Nim.** Let $n \ge 2$, $k = n - 1$ and $A = \{k\}$,
so that a move removes one token from each of exactly $k$ nonempty stacks. Let $p$ be a position
of Slow$A$-Nim on $n$ stacks, with $s = (p_1 + \dots + p_n) \bmod 2k$ and $o$ odd stacks.
Let $p'$ be obtained from $p$ by playing on a set $S$ of $k$ stacks, each holding at least one
token in $p$, and let $j$ be the stack not in $S$. Then
$s' = (p'_1 + \dots + p'_n) \bmod 2k$ equals $s + k$ when $s < k$ and $s - k$ when $s \ge k$, and
the number $o'$ of odd stacks of $p'$ is $n - o + 1$ if $p_j$ is odd and $n - o - 1$ if $p_j$ is
even.

The closing remark of Lemma 5 that both values of $o'$ are legal when $0 < o < n$ is omitted: it
fails for $n = 3$ at $p = (0, 1, 1)$, whose only move omits the empty stack.

The cited Lemma 5 of Dufour and Heubach assumes that both $p$ and $p'$ are reduced positions;
the general case for arbitrary positions $p$ and $p'$ is proved here.

Source: Matthieu Dufour and Silvia Heubach, *On the 𝒫-Positions of Some Infinite Families of
Slow`A`-Nim*, INTEGERS 26 (2026), Article G3, Lemma 5. -/
public theorem slowANim_n_sub_one_option_of_reduced (n : ℕ) (hn : 2 ≤ n)
    (p : Fin n → ℕ) (S : Finset (Fin n))
    (hS : S.card = n - 1) (hSp : ∀ i ∈ S, 1 ≤ p i)
    (j : Fin n) (hj : j ∉ S) :
    (∑ i, slowANimAfter p S i) % (2 * (n - 1)) =
        (if (∑ i, p i) % (2 * (n - 1)) < n - 1 then (∑ i, p i) % (2 * (n - 1)) + (n - 1)
          else (∑ i, p i) % (2 * (n - 1)) - (n - 1)) ∧
      (Finset.univ.filter fun i => Odd (slowANimAfter p S i)).card =
        if Odd (p j) then n - (Finset.univ.filter fun i => Odd (p i)).card + 1
        else n - (Finset.univ.filter fun i => Odd (p i)).card - 1 := by
  have hsum : (∑ i, slowANimAfter p S i) + (n - 1) = ∑ i, p i := by
    simpa only [hS] using sum_slowANimAfter_add_card p S hSp
  constructor
  · set k := n - 1
    have hk : 0 < k := by dsimp [k]; omega
    have hshift : (∑ i, slowANimAfter p S i) + 2 * k = (∑ i, p i) + k := by
      omega
    rw [← Nat.add_mod_right (∑ i, slowANimAfter p S i) (2 * k), hshift, ← Nat.mod_add_mod]
    have hlt := Nat.mod_lt (∑ i, p i) (show 0 < 2 * k by omega)
    split_ifs with h
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  · have hall : insert j S = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      simp [hj, hS]
      omega
    have hflip : (S.filter fun i => Odd (slowANimAfter p S i)) =
        S.filter fun i => ¬ Odd (p i) := by
      apply Finset.filter_congr
      intro i hi
      have := hSp i hi
      simp only [slowANimAfter, hi, ite_true, Nat.odd_iff]
      omega
    have hcount := Finset.card_filter_add_card_filter_not (s := S) (fun i => Odd (p i))
    have hj' : slowANimAfter p S j = p j := by simp [slowANimAfter, hj]
    rw [← hall]
    simp only [Finset.filter_insert, hj', hflip]
    simp only [Nat.not_odd_iff_even] at hcount
    by_cases hodd : Odd (p j) <;> simp [hodd, hj] <;> omega

end

end MetaMathlibExt
