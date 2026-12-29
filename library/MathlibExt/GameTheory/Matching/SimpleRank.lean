/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.StableMatchingDistribLattice
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Simple matchings and a receiver-rank potential

**Minimizing total receiver rank among simple partial matchings gives stability.**
Each side ranks every participant across the market above being single. A matching is simple
if a blocking pair must involve a single proposer. Match such a proposer to its favorite
willing receiver: simplicity is preserved, and the receiver-rank sum strictly decreases.
The process reaches a stable allocation even on unequal sides.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.6, p. 189, defines simplicity and the rank objective
and asks about a minimizer. The best-willing repair and its preservation of simplicity follow
M. Sotomayor, *A non-constructive elementary proof of the existence of stable marriages*, Games and
Economic Behavior 13 (1996), 135–137 (not read; unverified), to whom the book's Notes to Chapter 10,
pp. 186–187, attribute this proof (not read; unverified). The receiver-rank descent and the
step-count bounds are derived here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.Matching.SimpleRank

open MathlibExt.Order MathlibExt.GameTheory.Matching.RuralHospitals Finset
open MathlibExt.GameTheory.Matching.StableMatchingDistribLattice (prefRank prefRank_lt)

variable {A B : Type*}

/-- **Simple partial matching for complete strict lists.**
Let $p,q$ be the strict preference orders of the proposers and receivers, with any partner
preferred to being single. A partial one-to-one assignment is simple when every pair that
strictly prefers one another to their assigned partners has an unmatched proposer. Receivers
in such a pair may be matched or unmatched.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.6, p. 189, defines simplicity; this predicate
uses strict orders with the outside option last in the library's partial-matching model. -/
def Simple (p : A → StrictTotalOrder B) (q : B → StrictTotalOrder A) (μ : A ≃. B) : Prop :=
  ∀ a b, (withSingleLast (p a)).lt (some b) (μ a) →
    (withSingleLast (q b)).lt (some a) (μ.symm b) → μ a = none

/-- **Sum of the receivers' zero-based ranks.**
For a finite market on sides A and B with strict complete receiver orders $q$, the rank of
receiver $b$ is the number of proposers strictly preferred to its current partner under
$\mu$. This counts all $|A|$ proposers when $b$ is single. The potential sums these ranks
over the receivers; a smaller value is better for that objective.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.6, p. 189, specifies this sum and the rank
of an unmatched receiver. Its finite-set expression is defined here. -/
noncomputable def potential [Fintype A] [Fintype B] (q : B → StrictTotalOrder A)
    (μ : A ≃. B) : ℕ := by
  classical exact ∑ b, (univ.filter fun a => (withSingleLast (q b)).lt (some a) (μ.symm b)).card

/-- **Move a single proposer to one receiver.**
For a partial one-to-one assignment $\mu$, a single proposer $a$ and a receiver $b$, assign
$a$ to $b$. Any former partner of $b$ becomes single; all other pairs stay unchanged. The
label types have decidable equality. This operation itself imposes no preference test.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.6, p. 189, for the simple-matching question;
this update on partial bijections is constructed here. -/
def reassign [DecidableEq A] [DecidableEq B] (μ : A ≃. B) (a : A) (b : B) (free : μ a = none) :
    A ≃. B where
  toFun x := if x = a then some b else if μ x = some b then none else μ x
  invFun y := if y = b then some a else μ.symm y
  inv x y := by
    by_cases ha : x = a <;> by_cases hb : y = b
    · subst x; subst y; simp
    · subst x; simp [hb, free, μ.eq_some_iff, Ne.symm hb]
    · subst y; by_cases h : μ x = some b <;> simp [ha, Ne.symm ha, h]
    · simp only [ha, hb, ite_false, μ.eq_some_iff]; split <;> rename_i h
      · simp [h, Ne.symm hb]
      · rfl

/-- **A best-willing repair.**
For strict complete lists $p,q$ and decidable label equality, $\mu$ can be repaired to $\nu$
when some single proposer chooses its most preferred receiver among those strictly willing
to switch to it, and the reassignment is made. The former partner, if any, is released.
If there is no willing receiver for a given proposer, it cannot make such a step.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.6, p. 189, poses the minimization problem. The
best-willing step follows M. Sotomayor, *A non-constructive elementary proof of the existence of
stable marriages*, Games and Economic Behavior 13 (1996), 135–137 (not read; unverified), to whom
the book's Notes to Chapter 10, pp. 186–187, attribute this proof (not read; unverified). -/
def Repair [DecidableEq A] [DecidableEq B] (p : A → StrictTotalOrder B) (q : B → StrictTotalOrder A)
    (μ ν : A ≃. B) : Prop :=
  ∃ (a : A) (b : B) (free : μ a = none), (withSingleLast (q b)).lt (some a) (μ.symm b) ∧
    (∀ y, (withSingleLast (q y)).lt (some a) (μ.symm y) → ¬ (p a).lt y b) ∧
    ν = reassign μ a b free

variable {p : A → StrictTotalOrder B} {q : B → StrictTotalOrder A} {μ ν : A ≃. B}

private theorem ir {X Y : Type*} (prefs : X → StrictTotalOrder Y) (assign : X → Option Y) (x : X) :
    ¬ (withSingleLast (prefs x)).lt none (assign x) := by cases assign x <;> exact id

private theorem blocking_of_unstable (bad : ¬ IsStableSingle (fun a => withSingleLast (p a))
    (fun b => withSingleLast (q b)) μ) : ∃ a b,
    (withSingleLast (p a)).lt (some b) (μ a) ∧ (withSingleLast (q b)).lt (some a) (μ.symm b) := by
  by_contra! no
  exact bad ⟨ir p μ, ir q μ.symm, fun a b pair => no a b pair.1 pair.2⟩

variable [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

omit [Fintype A] [Fintype B] in
private theorem exists_repair [Finite B] (simple : Simple p q μ) (bad : ¬ IsStableSingle
    (fun a => withSingleLast (p a)) (fun b => withSingleLast (q b)) μ) : ∃ ν, Repair p q μ ν := by
  classical
  let := Fintype.ofFinite B
  obtain ⟨a, y, ha, hy⟩ := blocking_of_unstable bad
  let W := univ.filter fun b => (withSingleLast (q b)).lt (some a) (μ.symm b)
  obtain ⟨b, hb, minimal⟩ :=
    exists_min_image W (prefRank (p a)) ⟨y, mem_filter.mpr ⟨mem_univ _, hy⟩⟩
  have free := simple a y ha hy
  refine ⟨reassign μ a b free, a, b, free,(mem_filter.mp hb).2, ?_, rfl⟩
  intro z willing better
  exact (prefRank_lt better).not_ge (minimal z (mem_filter.mpr ⟨mem_univ _, willing⟩))

/-- **Repair preserves simplicity and decreases total receiver rank.**
For finite sides with decidable equality, strict complete preference lists, and a simple
partial assignment $\mu$, every best-willing repair produces a simple assignment $\nu$
with strictly smaller natural-number potential. No equal-size assumption is needed.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.6, p. 189, gives the objective and asks for
stability at a minimum. Preservation of simplicity under the repair follows M. Sotomayor,
*A non-constructive elementary proof of the existence of stable marriages*, Games and Economic
Behavior 13 (1996), 135–137 (not read; unverified), to whom the book's Notes to Chapter 10,
pp. 186–187, attribute this proof (not read; unverified); the strict descent of the receiver-rank
sum is derived here. -/
theorem repair_descent (simple : Simple p q μ) (step : Repair p q μ ν) :
    Simple p q ν ∧ potential q ν < potential q μ := by
  classical
  obtain ⟨a, b, free, will, best, rfl⟩ := step
  let u := reassign μ a b free
  have inv (y : B) : u.symm y = if y = b then some a else μ.symm y := rfl
  have fwd (x : A) : u x = if x = a then some b else if μ x = some b then none else μ x := rfl
  have oldWant {x y} (wants : (withSingleLast (q y)).lt (some x) (u.symm y)) :
      (withSingleLast (q y)).lt (some x) (μ.symm y) := by
    by_cases eq : y = b
    · subst y; rw [inv, ite_eq_left rfl] at wants; exact (withSingleLast (q b)).trans wants will
    · rwa [inv, ite_eq_right eq] at wants
  constructor
  · change Simple p q u
    intro x y hx hy
    by_cases eq : x = a
    · subst x; rw [fwd, ite_eq_left rfl] at hx
      exact (best y (oldWant hy) hx).elim
    · rw [fwd, ite_eq_right eq] at hx ⊢
      by_cases old : μ x = some b
      · simp [old]
      · rw [ite_eq_right old] at hx ⊢; exact simple x y hx (oldWant hy)
  · change potential q u < potential q μ
    unfold potential
    let W (v : A ≃. B) (y : B) := univ.filter fun x => (withSingleLast (q y)).lt (some x) (v.symm y)
    change ∑ y, (W u y).card < ∑ y, (W μ y).card
    have sub (y : B) : W u y ⊆ W μ y := fun _ hx =>
      mem_filter.mpr ⟨mem_univ _, oldWant (mem_filter.mp hx).2⟩
    apply sum_lt_sum (fun y _ => card_le_card (sub y)) ⟨b, mem_univ _, card_lt_card ?_⟩
    apply ssubset_iff_subset_not_subset.mpr; refine ⟨sub b, fun back => ?_⟩
    have old : a ∈ W μ b := mem_filter.mpr ⟨mem_univ _, will⟩
    have new := (mem_filter.mp (back old)).2
    rw [inv, ite_eq_left rfl] at new
    exact (withSingleLast (q b)).irrefl _ new

omit [DecidableEq A] [DecidableEq B] in
/-- **Every minimum-rank simple assignment is stable.**
In a finite two-sided market, let both sides have strict complete lists. Suppose $\mu$ is simple
and its receiver-rank sum is no greater than that of any
simple partial assignment. Then $\mu$ is individually rational and has no blocking pair.
Proposers and receivers may be present in different numbers, including zero on either side.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.6, p. 189, asks for this stability statement. The
best-willing repair used in the proof follows M. Sotomayor, *A non-constructive elementary
proof of the existence of stable marriages*, Games and Economic Behavior 13 (1996),
135–137 (not read; unverified), to whom the book's Notes to Chapter 10, pp. 186–187, attribute
this proof (not read; unverified). -/
theorem minimizer_stable (simple : Simple p q μ)
    (least : ∀ ν, Simple p q ν → potential q μ ≤ potential q ν) :
    IsStableSingle (fun a => withSingleLast (p a)) (fun b => withSingleLast (q b)) μ := by
  classical
  by_contra bad
  obtain ⟨ν, step⟩ := exists_repair simple bad
  obtain ⟨sv, lt⟩ := repair_descent simple step
  exact lt.not_ge (least ν sv)

omit [DecidableEq A] [DecidableEq B] in
/-- **A simple rank minimizer exists.**
For finite sides with complete strict orders, some partial assignment
is simple and attains the smallest total receiver rank over all simple assignments. The
set being minimized over is nonempty even when one of the sides is empty.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.6, p. 189, notes the empty assignment is
simple and considers a minimizer; existence by well-ordering is verified here. -/
theorem exists_minimizer (p : A → StrictTotalOrder B) (q : B → StrictTotalOrder A) :
    ∃ μ, Simple p q μ ∧ ∀ ν, Simple p q ν → potential q μ ≤ potential q ν := by
  classical
  let attained (n : ℕ) := ∃ μ, Simple p q μ ∧ potential q μ = n
  have empty : Simple p q (⊥ : A ≃. B) := fun _ _ _ _ => rfl
  have nonempty : ∃ n, attained n := ⟨_,⊥, empty, rfl⟩
  obtain ⟨μ, simple, eq⟩ := Nat.find_spec nonempty
  refine ⟨μ, simple, fun ν s => ?_⟩
  rw [eq]; exact Nat.find_min' nonempty (show attained (potential q ν) from ⟨ν, s, rfl⟩)

/-- **A stable allocation is reached in a bounded number of repairs.**
For finite sides with decidable equality and strict complete lists, begin at any simple
partial matching $\mu$. There is a sequence of $k$ best-willing repairs to a stable simple
assignment $\nu$ with $k+R(\nu)\le R(\mu)$, where $R$ sums receiver ranks. The list records
the successive assignments after the initial one.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.6, p. 189, asks about minimizers; the
finite repair sequence from an arbitrary simple start and its length bound are proved here. -/
theorem bounded_repairs (simple : Simple p q μ) : ∃ xs : List (A ≃. B),
    (μ :: xs).IsChain (Repair p q) ∧ Simple p q (xs.getLastD μ) ∧
    IsStableSingle (fun a => withSingleLast (p a)) (fun b => withSingleLast (q b)) (xs.getLastD μ) ∧
    xs.length + potential q (xs.getLastD μ) ≤ potential q μ := by
  induction μ using (measure (potential q)).wf.induction with
  | h μ ih =>
    by_cases stable : IsStableSingle (fun a => withSingleLast (p a))
        (fun b => withSingleLast (q b)) μ
    · exact ⟨[], by simp, simple, stable, by simp⟩
    obtain ⟨ν, step⟩ := exists_repair simple stable
    obtain ⟨sv, lt⟩ := repair_descent simple step
    obtain ⟨xs, chain, send, done, budget⟩ := ih ν lt sv
    refine ⟨ν :: xs, List.isChain_cons_cons.mpr ⟨step, chain⟩, ?_⟩
    have eq : (ν :: xs).getLastD μ = xs.getLastD ν := by cases xs <;> rfl
    rw [eq]; refine ⟨send, done, ?_⟩; simp only [List.length_cons]; omega

/-- **Every repair chain spends at least one rank unit per step.**
In a finite market with strict complete lists and decidable equality on labels, take a
simple starting assignment and a finite chain of $k$ best-willing repairs. Its last
assignment is simple, and its receiver-rank sum plus $k$ is at most the starting sum.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.6, p. 189, gives the rank objective; the
bound for arbitrary repair chains is proved here. -/
theorem chain_budget (simple : Simple p q μ) {xs : List (A ≃. B)}
    (chain : (μ :: xs).IsChain (Repair p q)) : Simple p q (xs.getLastD μ) ∧
    xs.length + potential q (xs.getLastD μ) ≤ potential q μ := by
  induction xs generalizing μ with
  | nil => exact ⟨simple, by simp⟩
  | cons ν xs ih =>
    obtain ⟨step, tail⟩ := List.isChain_cons_cons.mp chain
    obtain ⟨sv, lt⟩ := repair_descent simple step
    obtain ⟨last, budget⟩ := ih sv tail
    rw [List.getLastD_cons]; exact ⟨last, by simp only [List.length_cons]; omega⟩

omit [DecidableEq A] [DecidableEq B] in
/-- **Initial rank budget with everyone unmatched.**
For a finite market with $n$ proposers, $m$ receivers and strict complete receiver lists,
the empty assignment has potential $nm$: each receiver ranks all $n$ possible partners
ahead of singlehood. The identity also covers either side being empty.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.6, p. 189, specifies the unmatched rank and
mentions the empty simple matching; its total budget is computed here. -/
theorem empty_budget (q : B → StrictTotalOrder A) : potential q (⊥ : A ≃. B) =
    Fintype.card A * Fintype.card B := by
  classical
  unfold potential
  have each (b : B) : (univ.filter fun a => (withSingleLast (q b)).lt (some a)
      ((⊥ : A ≃. B).symm b)) = (univ : Finset A) := by
    apply filter_true_of_mem; intro _ _; trivial
  simp only [each, card_univ, sum_const, nsmul_eq_mul, Nat.cast_id]; exact Nat.mul_comm ..

end MathlibExt.GameTheory.Matching.SimpleRank
