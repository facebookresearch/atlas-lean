/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Parallel bit-flipping on a near-lossless Tanner graph

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.10(1)–(2), p. 126; §5.5, Problem 5.5(3), pp. 161–162. Vadhan asks for a
polynomial-time decoder for sufficiently strong expansion and suggests the two-thirds parallel
flip rule. The finite hypotheses and quantitative estimates are proved here, without asserting a
running-time theorem.
-/

@[expose] public section
open Finset
open scoped symmDiff

namespace ParallelSyndromeContraction

variable {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
variable (G : L → Finset R) {C D K : ℕ}

/-- **Incidences at a check.** `G x` lists the distinct checks of bit `x`. `degree G S r`
counts the bits of `S` incident to check `r`.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 4.10(1), p. 126. Here each incidence has multiplicity one. -/
def degree (S : Finset L) (r : R) : ℕ := #{x ∈ S | r ∈ G x}

/-- **Neighbors of a left set.** These checks have at least one incident bit in `S`.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 4.10, p. 126, counts the neighborhood of a small left set. -/
abbrev neighbors {L R : Type*} [Fintype R] [DecidableEq R] (G : L → Finset R)
    (S : Finset L) := S.biUnion G

omit [Fintype L] [DecidableEq L] in
private theorem neighbors_eq (S : Finset L) :
    neighbors G S = univ.filter (fun r => 0 < degree G S r) := by
  ext r
  simp only [neighbors, mem_biUnion, mem_filter, mem_univ, true_and, degree, card_pos,
    Finset.Nonempty]

/-- **Actual syndrome.** A word is specified by its set of one bits. A check is unsatisfied
exactly when it sees an odd number of ones; the empty syndrome defines the code.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 5.5, p. 161, defines the binary parity-check code. -/
def syndrome (S : Finset L) := univ.filter fun r => degree G S r % 2 = 1

/-- **Vote count.** Count the adjacent checks of `x` that belong to `W`.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 5.5(3), pp. 161–162, uses unsatisfied adjacent checks. -/
def votes (W : Finset R) (x : L) : ℕ := ∑ r ∈ W, if r ∈ G x then 1 else 0

/-- **One parallel flip set.** On a left `D`-regular graph, select *all* bits with at least
`2D/3` odd checks, using the old word only. Integer multiplication avoids rounding conventions.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 5.5(3), pp. 161–162, suggests this inclusive threshold. -/
def flips (D : ℕ) (S : Finset L) := univ.filter fun x => 2 * D ≤ 3 * votes G (syndrome G S) x

/-- **Expansion with loss `1/C`.**
Every set `S` of at most `K` bit positions satisfies `C·D·|S| ≤ C·|N(S)| + D·|S|`. This always
holds at `C = 0`; for `C > 0` it says `|N(S)| ≥ (1-1/C)D|S|`.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problems 4.10 and 5.5(3), pp. 126, 161–162. The integer calibration used in the contraction proof
is local. -/
def Expands (D K C : ℕ) : Prop := ∀ S : Finset L, S.card ≤ K →
  C * (D * S.card) ≤ C * (neighbors G S).card + D * S.card

omit [Fintype L] [Fintype R] [DecidableEq L] in
private theorem count (S : Finset L) (W : Finset R) : (∑ x ∈ S, votes G W x) =
    ∑ r ∈ W, degree G S r := by simp only [votes, degree, card_filter]; exact sum_comm

omit [Fintype L] [DecidableEq L] in
private theorem full (reg : ∀ x, (G x).card = D) (S : Finset L) :
    ∑ r, degree G S r = D * S.card := by
  rw [← count]; simp [votes, reg, Nat.mul_comm]

omit [Fintype L] [DecidableEq L] in
private theorem split_vote (reg : ∀ x, (G x).card = D) (W : Finset R) (x : L) :
    votes G W x + votes G Wᶜ x = D := by
  rw [votes, votes, sum_add_sum_compl]; simp [reg]

omit [Fintype L] [DecidableEq L] in
private theorem even_waste (reg : ∀ x, (G x).card = D) (E : Finset L) :
    (∑ x ∈ E, votes G (syndrome G E)ᶜ x) + 2 * (neighbors G E).card ≤ 2 * (D * E.card) := by
  rw [count, ← full G reg E]
  simp only [syndrome, compl_filter, neighbors_eq, card_filter, sum_filter, mul_sum,
    ← sum_add_distrib]
  apply sum_le_sum; intro r _; split_ifs <;> omega

private theorem missed (reg : ∀ x, (G x).card = D) (hD : 0 < D) (hex : Expands G D K C)
    (E : Finset L) (hE : E.card ≤ K) : C * (E \ flips G D E).card ≤ 6 * E.card := by
  let M := E \ flips G D E
  have per (x) (hx : x ∈ M) : D ≤ 3 * votes G (syndrome G E)ᶜ x := by
    have h := (mem_sdiff.mp hx).2; simp [flips] at h
    have hv := split_vote G reg (syndrome G E) x; omega
  have hm : D * M.card ≤ 3 * ∑ x ∈ E, votes G (syndrome G E)ᶜ x := calc
    _ = ∑ _ ∈ M, D := by simp [Nat.mul_comm]
    _ ≤ ∑ x ∈ M, 3 * votes G (syndrome G E)ᶜ x := sum_le_sum per
    _ ≤ _ := by rw [← mul_sum]; gcongr; exact sdiff_subset
  have hw := even_waste G reg E
  have hx := hex E hE
  apply Nat.le_of_mul_le_mul_left (c := D) _ hD
  change D * (C * M.card) ≤ _
  nlinarith only [Nat.mul_le_mul_left C hm, Nat.mul_le_mul_left (3 * C) hw, hx]

omit [Fintype L] [DecidableEq L] in
private theorem spill (reg : ∀ x, (G x).card = D) (hD : 0 < D) (hex : Expands G D K C)
    (E P : Finset L) (dis : Disjoint E P) (hsize : E.card + P.card ≤ K) (a b : ℕ)
    (popular : ∀ x ∈ P, a * D ≤ b * votes G (neighbors G E) x) :
    a * C * P.card ≤ b * (E.card + P.card) := by
  classical
  have hc : (E ∪ P).card = E.card + P.card := card_union_of_disjoint dis
  have deg (r) : degree G (E ∪ P) r = degree G E r + degree G P r := by
    simp only [degree, card_filter]; exact sum_union dis
  have cost : (∑ r ∈ neighbors G E, degree G P r) + (neighbors G (E ∪ P)).card ≤
      D * (E.card + P.card) := by
    rw [← hc, ← full G reg (E ∪ P)]
    simp only [neighbors_eq, card_filter, sum_filter, ← sum_add_distrib, deg]
    apply sum_le_sum; intro r _; split_ifs <;> omega
  have hit : a * D * P.card ≤ b * ∑ r ∈ neighbors G E, degree G P r := calc
    _ = ∑ _ ∈ P, a * D := by simp [Nat.mul_comm]
    _ ≤ ∑ x ∈ P, b * votes G (neighbors G E) x := sum_le_sum popular
    _ = _ := by rw [← mul_sum, count]
  have ex := hex (E ∪ P) (hc ▸ hsize); rw [hc] at ex
  apply Nat.le_of_mul_le_mul_left (c := D) _ hD
  nlinarith only [Nat.mul_le_mul_left C hit, Nat.mul_le_mul_left (b * C) cost,
    Nat.mul_le_mul_left b ex]

private theorem outside (reg : ∀ x, (G x).card = D) (hD : 0 < D) (hex : Expands G D K C)
    (E P : Finset L) (hp : P ⊆ flips G D E \ E) (hsize : E.card + P.card ≤ K) :
    2 * C * P.card ≤ 3 * (E.card + P.card) := by
  apply spill G reg hD hex E P (disjoint_left.mpr fun x hx hp' => (mem_sdiff.mp (hp hp')).2 hx)
    hsize 2 3
  intro x hx; apply ((mem_filter.mp (mem_sdiff.mp (hp hx)).1).2).trans
  apply Nat.mul_le_mul_left; apply sum_le_sum_of_subset; intro r hr
  have ho := (mem_filter.mp hr).2
  rw [neighbors_eq]
  exact mem_filter.mpr ⟨mem_univ _, by change degree G E r % 2 = 1 at ho; omega⟩

/-- **Outside vertices with many contacts.** Suppose `D > 0`, each bit has exactly `D` distinct
checks, `C > 0`, sets of at most `K` bits expand with loss `1/C`, and `2|E| ≤ K`. Then twice the
number of bits `x` outside `E` with `3D ≤ C·v(x)` is at most `|E|`, where `v(x)` counts the
checks of `x` in the neighborhood of `E` (all touched checks, not just those with odd degree).
Equivalently, at most `|E|/2` bits outside `E` see at least `3D/C` checks of that neighborhood.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.10(2), p. 126, asks for this with threshold of order `ε D`. The explicit choice
`3/C` and integral endpoint treatment are proved here. -/
theorem crowded (reg : ∀ x, (G x).card = D) (hD : 0 < D) (hC : 0 < C) (hex : Expands G D K C)
    (E : Finset L) (room : 2 * E.card ≤ K) :
    2 * #{x | x ∉ E ∧ 3 * D ≤ C * votes G (neighbors G E) x} ≤ E.card := by
  let F := univ.filter fun x => x ∉ E ∧ 3 * D ≤ C * votes G (neighbors G E) x
  change 2 * F.card ≤ E.card
  by_cases hz : E.card = 0
  · have h : E = ∅ := card_eq_zero.mp hz
    have hf : F = ∅ := by simp [F, h, neighbors, votes]; omega
    simp [hf]
  by_contra! h
  obtain ⟨P, hp, eq⟩ : ∃ P ⊆ F, P.card = E.card / 2 + 1 := exists_subset_card_eq (by omega)
  have hP := spill G reg hD hex E P
    (disjoint_left.mpr fun x hx hp' => (mem_filter.mp (hp hp')).2.1 hx) (by omega) 3 C
    (fun x hx => (mem_filter.mp (hp hx)).2.2)
  have cut : C * (3 * P.card) ≤ C * (E.card + P.card) := by nlinarith only [hP]
  have := Nat.le_of_mul_le_mul_left cut hC; omega

/-- **Simultaneous contraction.** Suppose `D>0`, each bit has exactly `D` distinct checks,
and sets of at most `K` bits expand with loss `1/C`, `C≥24`. For `C|E|+3K≤CK`, flip every
qualifying bit at once. The missed and false-positive counts `m,f` satisfy `Cm≤6|E|` and
`2Cf≤3(|E|+f)`; the new error set has at most one third the old size. We do not assume the
union of old errors and false positives is initially within the expansion range.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 4.10(1)–(2), p. 126, asks for small-set neighbor bounds; Problem 5.5(3), pp. 161–162,
hints at parallel contraction. The finite constants are local. -/
theorem contraction (reg : ∀ x, (G x).card = D) (hD : 0 < D) (hC : 24 ≤ C)
    (hex : Expands G D K C) (E : Finset L) (radius : C * E.card + 3 * K ≤ C * K) :
    let M := E \ flips G D E
    let F := flips G D E \ E
    C * M.card ≤ 6 * E.card ∧ 2 * C * F.card ≤ 3 * (E.card + F.card) ∧
      3 * (E ∆ flips G D E).card ≤ E.card := by
  intro M F
  have hE : E.card ≤ K := Nat.le_of_mul_le_mul_left (by omega : C * E.card ≤ C * K) (by omega)
  have bound := outside G reg hD hex E
  have room : E.card + F.card ≤ K := by
    by_contra! h
    obtain ⟨P, hp, hP⟩ : ∃ P ⊆ F, P.card = K - E.card := exists_subset_card_eq (by omega)
    have eq : E.card + P.card = K := by omega
    have hb := bound P hp eq.le
    rw [← eq] at radius; rw [Nat.mul_add] at radius
    by_cases hk : K = 0
    · have h0 : E = ∅ := card_eq_zero.mp (by omega)
      have hf : flips G D E = ∅ := by simp [flips, h0, syndrome, degree, votes]; omega
      have hF : F = ∅ := by simp only [F, hf, empty_sdiff]
      simp [hF, h0] at h
    · nlinarith only [radius, hb, eq, Nat.one_le_iff_ne_zero.mpr hk]
  have hm := missed G reg hD hex E hE
  have hf := bound F Subset.rfl room
  refine ⟨hm, hf, ?_⟩
  have m4 : 4 * M.card ≤ E.card := by nlinarith only [hm, Nat.mul_le_mul_right M.card hC]
  have f15 : 15 * F.card ≤ E.card := by nlinarith only [hf, Nat.mul_le_mul_right F.card hC]
  have hu : (E ∆ flips G D E).card ≤ M.card + F.card := card_union_le ..
  omega

omit [Fintype L] [DecidableEq L] in
/-- **Unique-neighbor bound.** Suppose each bit has exactly `D` distinct checks and sets of at
most `K` bits expand with loss `1/C`. Then every set `S` of at most `K` bits satisfies
`C·D·|S| ≤ C·u + 2·D·|S|`, where `u` is the number of checks that see exactly one bit of `S`.
This is trivial at `C = 0`; for `C > 0` it says `u ≥ (1-2/C)D|S|`.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 4.10(1), p. 126, asks for this unique-neighbor inequality. Here the finite graph is
simple and the loss parameter is encoded by an integer. -/
theorem unique_count (reg : ∀ x, (G x).card = D) (hex : Expands G D K C) (S : Finset L)
    (hS : S.card ≤ K) : C * (D * S.card) ≤ C * #{r | degree G S r = 1} + 2 * (D * S.card) := by
  have u : 2 * (neighbors G S).card ≤ D * S.card + #{r | degree G S r = 1} := by
    rw [← full G reg S]; simp only [neighbors_eq, card_filter, mul_sum, ← sum_add_distrib]
    apply sum_le_sum; intro r _; split_ifs <;> omega
  nlinarith only [hex S hS, Nat.mul_le_mul_left C u]

omit [Fintype L] in
/-- **Parity of the error support.** Adding a word of empty syndrome by symmetric difference
preserves every check verdict. Hence the decoder may run on the received word without access
to either the transmitted codeword or the unknown error set.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 5.5, p. 161, defines the code by even checks. The error-support invariant here connects
the actual finite decoder to its progress calculation. -/
theorem translate (W E : Finset L) (hW : syndrome G W = ∅) :
    syndrome G (W ∆ E) = syndrome G E := by
  ext r
  have hv : degree G W r % 2 ≠ 1 := by
    intro h; have hr : r ∈ syndrome G W := mem_filter.mpr ⟨mem_univ _, h⟩; simp [hW] at hr
  let U := W ∪ E
  have form (S : Finset L) (hs : S ⊆ U) :
      degree G S r = ∑ x ∈ U, if x ∈ S ∧ r ∈ G x then 1 else 0 := by
    rw [degree, ← card_filter]; congr 1; ext x; simp; grind
  have identity : degree G (W ∆ E) r + 2 * degree G (W ∩ E) r = degree G W r + degree G E r := by
    rw [form _ (by intro x hx; simp [U, mem_symmDiff] at hx ⊢; tauto),
      form _ (inter_subset_left.trans subset_union_left), form W subset_union_left,
      form E subset_union_right, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl; intro x _
    by_cases a : x ∈ W <;> by_cases b : x ∈ E <;> by_cases c : r ∈ G x <;>
      simp [a, b, c, mem_symmDiff]
  simp only [syndrome, mem_filter, mem_univ, true_and]; omega

/-- **Run `t` simultaneous rounds.** Apply the old word's flip set by symmetric difference,
then repeat. Each round recomputes its parity syndrome; this is not sequential single-bit repair.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 5.5(3), pp. 161–162, hints at simultaneous flips. The bounded iteration here uses a
supplied number of rounds and returns the resulting word. -/
def decode (D : ℕ) : ℕ → Finset L → Finset L
  | 0, S => S
  | t + 1, S => decode D t (S ∆ flips G D S)

/-- **Finite recovery.** Let the transmitted word have empty syndrome, the bit degree be
positive and exactly `D`, and the small-set loss at most `1/C` up through `K`, with `C≥24`.
For any error set `E` with `C|E|+3K≤CK`, after `t` rounds the number of remaining wrong bits
times `3^t` is at most `|E|`. Thus every `t` with `3^t>|E|` recovers the actual codeword.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 5.5(3), pp. 161–162, asks for a polynomial-time decoder of a multigraph code. Here we
prove recovery and a round bound on simple incidence; evaluation cost in a graph-input machine
model is not formalized. -/
theorem recovery (reg : ∀ x, (G x).card = D) (hD : 0 < D) (hC : 24 ≤ C) (hex : Expands G D K C)
    (W E : Finset L) (hW : syndrome G W = ∅) (hr : C * E.card + 3 * K ≤ C * K) (t : ℕ) :
    3 ^ t * (W ∆ decode G D t (W ∆ E)).card ≤ E.card ∧
      (E.card < 3 ^ t → decode G D t (W ∆ E) = W) := by
  have bound : 3 ^ t * (W ∆ decode G D t (W ∆ E)).card ≤ E.card := by
    induction t generalizing E with
    | zero => simp [decode]
    | succ t ih =>
      let E' := E ∆ flips G D E
      have hc : 3 * E'.card ≤ E.card := (contraction G reg hD hC hex E hr).2.2
      have small : E'.card ≤ E.card := by omega
      have hr' := (Nat.add_le_add_right (Nat.mul_le_mul_left C small) _).trans hr
      have hh := Nat.mul_le_mul_left 3 (ih E' hr')
      have he : flips G D (W ∆ E) = flips G D E := by simp only [flips, translate G W E hW]
      rw [decode, he, symmDiff_assoc]; change _ * (W ∆ decode G D t (W ∆ E')).card ≤ _
      rw [pow_succ]; nlinarith only [hh, hc]
  refine ⟨bound, fun ht => ?_⟩
  have hz : (W ∆ decode G D t (W ∆ E)).card = 0 := by
    by_contra! h
    have := Nat.mul_le_mul_left (3 ^ t) (Nat.one_le_iff_ne_zero.mpr h)
    simp only [Nat.mul_one] at this; omega
  exact (symmDiff_eq_empty.mp (card_eq_zero.mp hz)).symm

/-- **A round budget independent of the error pattern.** Given the expansion cutoff `K`, run
`1+floor(log₃ K)` rounds (one round if `K=0`). The input to `decode` is only the received word,
graph, degree and round count: no oracle for the actual support or its size is needed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.5(3), pp. 161–162. This explicit round budget is local to the degree-regular
simple incidence analysis above. -/
theorem fixed_budget (reg : ∀ x, (G x).card = D) (hD : 0 < D) (hC : 24 ≤ C)
    (hex : Expands G D K C) (W E : Finset L) (hW : syndrome G W = ∅)
    (hr : C * E.card + 3 * K ≤ C * K) : decode G D (Nat.log 3 K + 1) (W ∆ E) = W := by
  apply (recovery G reg hD hC hex W E hW hr _).2
  exact (Nat.le_of_mul_le_mul_left (by omega : C * E.card ≤ C * K) (by omega)).trans_lt
    (Nat.lt_pow_succ_log_self (by decide : 1 < 3) K)

end ParallelSyndromeContraction
