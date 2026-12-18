/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Prod
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Optimal rules of persuasion with one verifiable aspect

A speaker's type is a pair `x = (x₁, x₂)` of aspects in a product `X₁ × X₂` of finite sets, and a
listener should accept the types in a set `A` and reject the others; the speaker always wants
acceptance. The listener can check at most one aspect. A mechanism maps each message of the
speaker to a lottery of the listener (`Lottery`), which checks no aspect, aspect `1` or aspect
`2` with given probabilities and then accepts or rejects. The paper assumes that each type sends a
message maximizing its acceptance probability. Here `mistake` uses the supremum of
`Lottery.acceptProb` over messages, even when no message attains it. Glazer and Rubinstein show that
the mistakes of `(i, j)`, `(i, s)` and `(t, j)` add up to at least `1` whenever `(i, j)` is to be
accepted and `(i, s)` and `(t, j)` are to be rejected (the L-principle), and, for positive weights
of the types, that the solutions of the linear program that minimizes the weighted mistakes subject
to these constraints are the mistakes of optimal mechanisms.

## Main definitions

* `Lottery`, `Lottery.acceptProb`: the listener's lotteries and their acceptance probabilities.
* `mistake`, `weightedMistake`, `IsOptimal`: the mistakes and the weighted mistakes of a mechanism,
  and optimal mechanisms.
* `IsFeasible`, `IsSolution`: the feasible points and the solutions of the linear program.

## Main results

* `lPrinciple_and_exists_isOptimal_mistake_eq`: the L-principle, and, for positive weights of the
  types, an optimal mechanism whose mistakes are a given solution of the linear program, which has
  a solution and of which the mistakes of every mechanism are a feasible point.

## Implementation notes

A mechanism with messages in a type `M` is a map `f : M → Lottery X₁ X₂`. The mistake of a type
uses the supremum over messages of the acceptance probability; the source uses the maximum, which
it is whenever some message attains it, as one does when there are finitely many messages and at
least one (`exists_acceptProb_eq_iSup`). `IsOptimal` compares a mechanism with the mechanisms whose
messages form a type of one universe, a parameter of the definition; the source compares it with
the mechanisms whose messages form any set.

The optimal mechanism is the direct mechanism of the source's proof of Proposition 1, whose
messages are the types, with one change. After a message outside `A` the listener rejects. After a
message `(i, j) ∈ A` it rejects with probability `c = min κ(i, j) 1`, verifies aspect `1` (accepts
exactly when the first aspect is `i`) with probability `min a (1 - c)`, where `a` is the least
`κ(i, s)` over the types `(i, s)` outside `A` (`1` if there is none), and verifies aspect `2`
otherwise. When `κ(i, j) > 0`, the source rejects with probability `κ(i, j)` and verifies the two
aspects with the least values of `κ` along the row and along the column, which form a lottery by
its Step 1, and when `κ(i, j) = 0` it splits the verification below these values. The caps used
here form a lottery for every feasible point, so the proof needs only the source's Steps 3 and 4:
every type's mistake is at most its value of `κ`, and the solution's minimality makes them equal.

Public helpers: `Lottery.acceptProb_nonneg`, `Lottery.acceptProb_le_one`, `mistake_of_mem`,
`mistake_of_notMem`, `mistake_nonneg`, `exists_acceptProb_eq_iSup`,
`one_le_mistake_add_mistake_add_mistake`, `isFeasible_mistake`, `exists_isOptimal_mistake_eq` and
`exists_isSolution`.

## References

* J. Glazer and A. Rubinstein, *On optimal rules of persuasion*, Econometrica 72(6) (2004),
  1715–1736, https://doi.org/10.1111/j.1468-0262.2004.00551.x.
-/

@[expose] public section

open Finset

namespace Domains.Economics.MechanismDesign.OptimalPersuasionRules

variable {X₁ X₂ : Type*}

/-- **Listener's lottery.** A lottery $\langle\pi_0,d_0;\pi_1,d_1;\pi_2,d_2\rangle$ that the
listener applies to a speaker whose type is a pair $(x_1,x_2)$ of aspects, with $x_1\in X_1$ and
$x_2\in X_2$: with probability $\pi_0$ no aspect is checked and the action $d_0$ is taken; with
probability $\pi_1$ the first aspect is checked and the action $d_1(x_1)$ is taken; with probability
$\pi_2$ the second aspect is checked and the action $d_2(x_2)$ is taken. The three probabilities are
nonnegative and sum to $1$. An action is acceptance or rejection.

Source: J. Glazer and A. Rubinstein, "On optimal rules of persuasion", *Econometrica* 72(6) (2004),
1715–1736 (the version read: the published version, on the first author's page), Section 2, the
lotteries $\langle\pi_0,d_0;\pi_1,d_1;\pi_2,d_2\rangle$ for two aspects. -/
structure Lottery (X₁ X₂ : Type*) where
  /-- The probability that no aspect is checked. -/
  prob₀ : ℝ
  /-- The probability that the first aspect is checked. -/
  prob₁ : ℝ
  /-- The probability that the second aspect is checked. -/
  prob₂ : ℝ
  /-- The action taken when no aspect is checked: `true` for acceptance. -/
  accept₀ : Bool
  /-- The action taken when the first aspect is checked, as a function of its value. -/
  accept₁ : X₁ → Bool
  /-- The action taken when the second aspect is checked, as a function of its value. -/
  accept₂ : X₂ → Bool
  /-- The probability that no aspect is checked is nonnegative. -/
  prob₀_nonneg : 0 ≤ prob₀
  /-- The probability that the first aspect is checked is nonnegative. -/
  prob₁_nonneg : 0 ≤ prob₁
  /-- The probability that the second aspect is checked is nonnegative. -/
  prob₂_nonneg : 0 ≤ prob₂
  /-- The three probabilities sum to $1$. -/
  prob₀_add_prob₁_add_prob₂ : prob₀ + prob₁ + prob₂ = 1

namespace Lottery

/-- **Acceptance probability of a listener's lottery.** For a lottery
$q=\langle\pi_0,d_0;\pi_1,d_1;\pi_2,d_2\rangle$ of the listener and a type $x=(x_1,x_2)$, the
probability $q(x)$ that $q$ accepts $x$: the sum of those of $\pi_0$, $\pi_1$ and $\pi_2$ whose
action, $d_0$, $d_1(x_1)$ or $d_2(x_2)$ respectively, is acceptance.

Source: J. Glazer and A. Rubinstein, "On optimal rules of persuasion", *Econometrica* 72(6) (2004),
1715–1736 (the version read: the published version, on the first author's page), Section 2, the
probability $q(x)$, for two aspects. -/
def acceptProb (q : Lottery X₁ X₂) (x : X₁ × X₂) : ℝ :=
  (if q.accept₀ then q.prob₀ else 0) + (if q.accept₁ x.1 then q.prob₁ else 0) +
    (if q.accept₂ x.2 then q.prob₂ else 0)

-- An acceptance probability is nonnegative.
theorem acceptProb_nonneg (q : Lottery X₁ X₂) (x : X₁ × X₂) : 0 ≤ q.acceptProb x := by
  have h₀ := q.prob₀_nonneg
  have h₁ := q.prob₁_nonneg
  have h₂ := q.prob₂_nonneg
  unfold acceptProb
  split_ifs <;> linarith

-- An acceptance probability is at most `1`.
theorem acceptProb_le_one (q : Lottery X₁ X₂) (x : X₁ × X₂) : q.acceptProb x ≤ 1 := by
  have h₀ := q.prob₀_nonneg
  have h₁ := q.prob₁_nonneg
  have h₂ := q.prob₂_nonneg
  have h := q.prob₀_add_prob₁_add_prob₂
  unfold acceptProb
  split_ifs <;> linarith

end Lottery

open Classical in
/-- **Mistakes induced by a persuasion mechanism.** For a set $A$ of types that the listener should
accept and a mechanism, that is a map $f$ from a type $M$ of messages to lotteries of the listener,
the mistake of a type $x$: with $S$ the supremum over the messages $m$ of the acceptance
probability $f(m)(x)$, it is $1-S$ if $x\in A$ and $S$ if $x\notin A$, where the supremum over no
messages is $0$. When some message attains $S$, it is the probability that the listener takes the
wrong action against $x$ when $x$ sends such a message.

Source: introduced here, for the vector of mistakes $(\mu_x)$ of J. Glazer and A. Rubinstein, "On
optimal rules of persuasion", *Econometrica* 72(6) (2004), 1715–1736 (the version read: the
published version, on the first author's page), Section 2, which is stated there with a maximum
over messages, assuming that one exists. -/
noncomputable def mistake (A : Set (X₁ × X₂)) {M : Type*} (f : M → Lottery X₁ X₂)
    (x : X₁ × X₂) : ℝ :=
  if x ∈ A then 1 - ⨆ m, (f m).acceptProb x else ⨆ m, (f m).acceptProb x

/-- **Weighted mistakes of a persuasion mechanism.** For finite sets $X_1$ and $X_2$ of aspects, a
set $A$ of types that the listener should accept, real weights $p_x$ of the types and a mechanism
$f$, the sum over the types $x$ of $p_x$ times the mistake of $x$. When $p$ is a probability
distribution on the types and every type has a message with the highest acceptance probability, it
is the probability that the listener takes the wrong action.

Source: introduced here, for the mistake probability of a mechanism of J. Glazer and A. Rubinstein,
"On optimal rules of persuasion", *Econometrica* 72(6) (2004), 1715–1736 (the version read: the
published version, on the first author's page), Section 2, which is stated there for weights that
are the probabilities of the types. -/
noncomputable def weightedMistake [Fintype X₁] [Fintype X₂] (A : Set (X₁ × X₂)) (p : X₁ × X₂ → ℝ)
    {M : Type*} (f : M → Lottery X₁ X₂) : ℝ :=
  ∑ x, p x * mistake A f x

/-- **Optimal persuasion mechanism.** For finite sets $X_1$ and $X_2$ of aspects, a set $A$ of types
that the listener should accept and real weights $p$ of the types, a mechanism $f$ is optimal when
its weighted mistakes are at most those of every mechanism.

Source: introduced here, for the optimal mechanisms of J. Glazer and A. Rubinstein, "On optimal
rules of persuasion", *Econometrica* 72(6) (2004), 1715–1736 (the version read: the published
version, on the first author's page), Section 2, which are stated there for weights that are the
probabilities of the types. -/
def IsOptimal [Fintype X₁] [Fintype X₂] (A : Set (X₁ × X₂)) (p : X₁ × X₂ → ℝ) {M : Type*}
    (f : M → Lottery X₁ X₂) : Prop :=
  ∀ (M' : Type*) (f' : M' → Lottery X₁ X₂), weightedMistake A p f ≤ weightedMistake A p f'

/-- **Feasible point of the persuasion linear program.** For a set $A$ of types $(i,j)$ that the
listener should accept, a vector $\kappa$ indexed by the types is feasible when $\kappa_x\ge0$ for
every type $x$ and $\kappa_{ij}+\kappa_{is}+\kappa_{tj}\ge1$ whenever $(i,j)\in A$, $(i,s)\notin A$
and $(t,j)\notin A$.

Source: introduced here for arbitrary aspect types and acceptance sets, using the inequalities of
J. Glazer and A. Rubinstein, “On optimal rules of persuasion”, *Econometrica* 72(6) (2004),
1715–1736, Section 5, p. 1725. There $P(X,A,p)$ is defined for a finite problem with a nonempty
acceptance set and strictly positive type probabilities. -/
def IsFeasible (A : Set (X₁ × X₂)) (κ : X₁ × X₂ → ℝ) : Prop :=
  (∀ x, 0 ≤ κ x) ∧
    ∀ (i t : X₁) (j s : X₂), (i, j) ∈ A → (i, s) ∉ A → (t, j) ∉ A →
      1 ≤ κ (i, j) + κ (i, s) + κ (t, j)

/-- **Solution of the persuasion linear program.** For finite sets $X_1$ and $X_2$ of aspects, a set
$A$ of types that the listener should accept and real weights $p$ of the types, a vector $\kappa$
indexed by the types is a solution when it is feasible and
$\sum_x p_x\kappa_x\le\sum_x p_x\kappa'_x$ for every feasible $\kappa'$.

Source: introduced here, for the solutions of the linear program $P(X,A,p)$ of J. Glazer and
A. Rubinstein, "On optimal rules of persuasion", *Econometrica* 72(6) (2004), 1715–1736 (the version
read: the published version, on the first author's page), Section 5, which is stated there for
weights $p$ that are the probabilities of the types. -/
def IsSolution [Fintype X₁] [Fintype X₂] (A : Set (X₁ × X₂)) (p : X₁ × X₂ → ℝ)
    (κ : X₁ × X₂ → ℝ) : Prop :=
  IsFeasible A κ ∧ ∀ κ', IsFeasible A κ' → ∑ x, p x * κ x ≤ ∑ x, p x * κ' x

/-! ### Mistakes -/

section Mistakes

variable {A : Set (X₁ × X₂)} {M : Type*}

-- For a type to accept, the mistake is one minus the supremum of its acceptance probabilities.
theorem mistake_of_mem (f : M → Lottery X₁ X₂) {x : X₁ × X₂} (hx : x ∈ A) :
    mistake A f x = 1 - ⨆ m, (f m).acceptProb x := by
  classical
  rw [mistake, ite_eq_left hx]

-- For a type to reject, the mistake is the supremum of its acceptance probabilities.
theorem mistake_of_notMem (f : M → Lottery X₁ X₂) {x : X₁ × X₂} (hx : x ∉ A) :
    mistake A f x = ⨆ m, (f m).acceptProb x := by
  classical
  rw [mistake, ite_eq_right hx]

private theorem bddAbove_acceptProb (f : M → Lottery X₁ X₂) (x : X₁ × X₂) :
    BddAbove (Set.range fun m => (f m).acceptProb x) :=
  ⟨1, by
    rintro _ ⟨m, rfl⟩
    exact (f m).acceptProb_le_one x⟩

private theorem iSup_acceptProb_nonneg (f : M → Lottery X₁ X₂) (x : X₁ × X₂) :
    0 ≤ ⨆ m, (f m).acceptProb x :=
  Real.iSup_nonneg fun m => (f m).acceptProb_nonneg x

private theorem iSup_acceptProb_le_one (f : M → Lottery X₁ X₂) (x : X₁ × X₂) :
    ⨆ m, (f m).acceptProb x ≤ 1 :=
  Real.iSup_le (fun m => (f m).acceptProb_le_one x) zero_le_one

-- Mistakes are nonnegative.
theorem mistake_nonneg (f : M → Lottery X₁ X₂) (x : X₁ × X₂) : 0 ≤ mistake A f x := by
  by_cases hx : x ∈ A
  · rw [mistake_of_mem f hx]
    linarith [iSup_acceptProb_le_one f x]
  · rw [mistake_of_notMem f hx]
    exact iSup_acceptProb_nonneg f x

-- With finitely many messages, at least one, some message attains the highest acceptance
-- probability.
theorem exists_acceptProb_eq_iSup [Finite M] [Nonempty M] (f : M → Lottery X₁ X₂)
    (x : X₁ × X₂) : ∃ m, (f m).acceptProb x = ⨆ m, (f m).acceptProb x :=
  exists_eq_ciSup_of_finite

-- **L-principle.** Whenever `(i, j)` is to be accepted and `(i, s)` and `(t, j)` are to be
-- rejected, the three mistakes add up to at least `1`.
theorem one_le_mistake_add_mistake_add_mistake (f : M → Lottery X₁ X₂) {i t : X₁} {j s : X₂}
    (hij : (i, j) ∈ A) (his : (i, s) ∉ A) (htj : (t, j) ∉ A) :
    1 ≤ mistake A f (i, j) + mistake A f (i, s) + mistake A f (t, j) := by
  rw [mistake_of_mem f hij, mistake_of_notMem f his, mistake_of_notMem f htj]
  have key : ⨆ m, (f m).acceptProb (i, j) ≤
      (⨆ m, (f m).acceptProb (i, s)) + ⨆ m, (f m).acceptProb (t, j) := by
    refine Real.iSup_le (fun m => ?_)
      (add_nonneg (iSup_acceptProb_nonneg f _) (iSup_acceptProb_nonneg f _))
    have hs := le_ciSup (bddAbove_acceptProb f (i, s)) m
    have ht := le_ciSup (bddAbove_acceptProb f (t, j)) m
    have hm : (f m).acceptProb (i, j) ≤ (f m).acceptProb (i, s) + (f m).acceptProb (t, j) := by
      have h₀ := (f m).prob₀_nonneg
      have h₁ := (f m).prob₁_nonneg
      have h₂ := (f m).prob₂_nonneg
      dsimp only [Lottery.acceptProb]
      split_ifs <;> linarith
    linarith
  linarith

-- The mistakes of every mechanism form a feasible point of the linear program.
theorem isFeasible_mistake (A : Set (X₁ × X₂)) (f : M → Lottery X₁ X₂) :
    IsFeasible A (mistake A f) :=
  ⟨mistake_nonneg f, fun _ _ _ _ hij his htj =>
    one_le_mistake_add_mistake_add_mistake f hij his htj⟩

end Mistakes

/-! ### The optimal mechanism -/

section Construction

open Classical in
-- The value of `κ` at a type to reject, and `1` at a type to accept.
private noncomputable def capVal (A : Set (X₁ × X₂)) (κ : X₁ × X₂ → ℝ) (x : X₁ × X₂) : ℝ :=
  if x ∈ A then 1 else κ x

private theorem capVal_of_mem {A : Set (X₁ × X₂)} (κ : X₁ × X₂ → ℝ) {x : X₁ × X₂} (hx : x ∈ A) :
    capVal A κ x = 1 := by
  classical
  rw [capVal, ite_eq_left hx]

private theorem capVal_of_notMem {A : Set (X₁ × X₂)} (κ : X₁ × X₂ → ℝ) {x : X₁ × X₂}
    (hx : x ∉ A) : capVal A κ x = κ x := by
  classical
  rw [capVal, ite_eq_right hx]

private theorem capVal_nonneg (A : Set (X₁ × X₂)) {κ : X₁ × X₂ → ℝ} (hκ : ∀ x, 0 ≤ κ x)
    (x : X₁ × X₂) : 0 ≤ capVal A κ x := by
  by_cases hx : x ∈ A
  · rw [capVal_of_mem κ hx]
    exact zero_le_one
  · rw [capVal_of_notMem κ hx]
    exact hκ x

-- The least `κ (i, s)` over the types `(i, s)` to reject, where types to accept count as `1`.
private noncomputable def rowMin (A : Set (X₁ × X₂)) (κ : X₁ × X₂ → ℝ) (i : X₁) : ℝ :=
  ⨅ s : X₂, capVal A κ (i, s)

-- The least `κ (t, j)` over the types `(t, j)` to reject, where types to accept count as `1`.
private noncomputable def colMin (A : Set (X₁ × X₂)) (κ : X₁ × X₂ → ℝ) (j : X₂) : ℝ :=
  ⨅ t : X₁, capVal A κ (t, j)

private theorem rowMin_nonneg (A : Set (X₁ × X₂)) {κ : X₁ × X₂ → ℝ} (hκ : ∀ x, 0 ≤ κ x)
    (i : X₁) : 0 ≤ rowMin A κ i :=
  Real.iInf_nonneg fun s => capVal_nonneg A hκ (i, s)

private theorem colMin_nonneg (A : Set (X₁ × X₂)) {κ : X₁ × X₂ → ℝ} (hκ : ∀ x, 0 ≤ κ x)
    (j : X₂) : 0 ≤ colMin A κ j :=
  Real.iInf_nonneg fun t => capVal_nonneg A hκ (t, j)

private theorem rowMin_le [Finite X₂] {A : Set (X₁ × X₂)} (κ : X₁ × X₂ → ℝ) {i : X₁} {s : X₂}
    (hs : (i, s) ∉ A) : rowMin A κ i ≤ κ (i, s) := by
  rw [← capVal_of_notMem κ hs]
  exact ciInf_le (Set.finite_range fun s => capVal A κ (i, s)).bddBelow s

private theorem colMin_le [Finite X₁] {A : Set (X₁ × X₂)} (κ : X₁ × X₂ → ℝ) {t : X₁} {j : X₂}
    (ht : (t, j) ∉ A) : colMin A κ j ≤ κ (t, j) := by
  rw [← capVal_of_notMem κ ht]
  exact ciInf_le (Set.finite_range fun t => capVal A κ (t, j)).bddBelow t

-- For a feasible point and a type `(i, j)` to accept, the capped value at `(i, j)` and the two
-- least values along its row and column add up to at least `1`.
private theorem one_le_min_add_rowMin_add_colMin [Finite X₁] [Finite X₂] {A : Set (X₁ × X₂)}
    {κ : X₁ × X₂ → ℝ} (hκ : IsFeasible A κ) {i : X₁} {j : X₂} (hij : (i, j) ∈ A) :
    1 ≤ min (κ (i, j)) 1 + rowMin A κ i + colMin A κ j := by
  have : Nonempty X₁ := ⟨i⟩
  have : Nonempty X₂ := ⟨j⟩
  obtain ⟨s, hs⟩ := exists_eq_ciInf_of_finite (f := fun s => capVal A κ (i, s))
  obtain ⟨t, ht⟩ := exists_eq_ciInf_of_finite (f := fun t => capVal A κ (t, j))
  have hrow : rowMin A κ i = capVal A κ (i, s) := hs.symm
  have hcol : colMin A κ j = capVal A κ (t, j) := ht.symm
  have hr₀ := rowMin_nonneg A hκ.1 i
  have hc₀ := colMin_nonneg A hκ.1 j
  have hij₀ := hκ.1 (i, j)
  have hmin : 1 ≤ κ (i, j) + rowMin A κ i + colMin A κ j := by
    by_cases his : (i, s) ∈ A
    · rw [hrow, capVal_of_mem κ his] at hr₀ ⊢
      linarith
    · by_cases htj : (t, j) ∈ A
      · rw [hcol, capVal_of_mem κ htj] at hc₀ ⊢
        linarith
      · rw [hrow, hcol, capVal_of_notMem κ his, capVal_of_notMem κ htj]
        exact hκ.2 i t j s hij his htj
  rcases min_cases (κ (i, j)) 1 with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith

-- After a message `(i, j)` to accept: reject with probability `c`, verify the first aspect with
-- probability `min a (1 - c)`, and verify the second aspect otherwise.
private noncomputable def verifyLottery [DecidableEq X₁] [DecidableEq X₂] (c a : ℝ) (hc₀ : 0 ≤ c)
    (hc₁ : c ≤ 1) (ha : 0 ≤ a) (i : X₁) (j : X₂) : Lottery X₁ X₂ where
  prob₀ := c
  prob₁ := min a (1 - c)
  prob₂ := 1 - c - min a (1 - c)
  accept₀ := false
  accept₁ x₁ := decide (x₁ = i)
  accept₂ x₂ := decide (x₂ = j)
  prob₀_nonneg := hc₀
  prob₁_nonneg := le_min ha (by linarith)
  prob₂_nonneg := by linarith [min_le_right a (1 - c)]
  prob₀_add_prob₁_add_prob₂ := by ring

-- After a message to reject: reject.
private def rejectLottery : Lottery X₁ X₂ where
  prob₀ := 1
  prob₁ := 0
  prob₂ := 0
  accept₀ := false
  accept₁ _ := false
  accept₂ _ := false
  prob₀_nonneg := zero_le_one
  prob₁_nonneg := le_rfl
  prob₂_nonneg := le_rfl
  prob₀_add_prob₁_add_prob₂ := by norm_num

private theorem acceptProb_verifyLottery [DecidableEq X₁] [DecidableEq X₂] (c a : ℝ) (hc₀ : 0 ≤ c)
    (hc₁ : c ≤ 1) (ha : 0 ≤ a) (i : X₁) (j : X₂) (x : X₁ × X₂) :
    (verifyLottery c a hc₀ hc₁ ha i j).acceptProb x =
      (if x.1 = i then min a (1 - c) else 0) + (if x.2 = j then 1 - c - min a (1 - c) else 0) := by
  simp [Lottery.acceptProb, verifyLottery]

private theorem acceptProb_rejectLottery (x : X₁ × X₂) :
    (rejectLottery : Lottery X₁ X₂).acceptProb x = 0 := by
  simp [Lottery.acceptProb, rejectLottery]

open Classical in
-- The direct mechanism built from a nonnegative vector `κ`.
private noncomputable def directMechanism (A : Set (X₁ × X₂)) (κ : X₁ × X₂ → ℝ)
    (hκ : ∀ x, 0 ≤ κ x) (m : X₁ × X₂) : Lottery X₁ X₂ :=
  if m ∈ A then
    verifyLottery (min (κ m) 1) (rowMin A κ m.1) (le_min (hκ m) zero_le_one) (min_le_right _ _)
      (rowMin_nonneg A hκ m.1) m.1 m.2
  else rejectLottery

-- Under the direct mechanism of a feasible point, every type's mistake is at most its value.
private theorem mistake_directMechanism_le [Finite X₁] [Finite X₂] {A : Set (X₁ × X₂)}
    {κ : X₁ × X₂ → ℝ} (hκ : IsFeasible A κ) (x : X₁ × X₂) :
    mistake A (directMechanism A κ hκ.1) x ≤ κ x := by
  classical
  set f := directMechanism A κ hκ.1 with hf
  by_cases hx : x ∈ A
  · rw [mistake_of_mem f hx]
    have hacc : 1 - κ x ≤ (f x).acceptProb x := by
      rw [hf, directMechanism, ite_eq_left hx, acceptProb_verifyLottery]
      simp only [↓reduceIte]
      linarith [min_le_left (κ x) 1]
    linarith [le_ciSup (bddAbove_acceptProb f x) x]
  · rw [mistake_of_notMem f hx]
    refine Real.iSup_le (fun m => ?_) (hκ.1 x)
    by_cases hm : m ∈ A
    · obtain ⟨i, j⟩ := m
      obtain ⟨y₁, y₂⟩ := x
      rw [hf, directMechanism, ite_eq_left hm, acceptProb_verifyLottery]
      dsimp only
      by_cases h₁ : y₁ = i
      · subst h₁
        have h₂ : y₂ ≠ j := fun h => hx (h ▸ hm)
        rw [ite_eq_left rfl, ite_eq_right h₂, add_zero]
        exact (min_le_left _ _).trans (rowMin_le κ hx)
      · rw [ite_eq_right h₁, zero_add]
        by_cases h₂ : y₂ = j
        · subst h₂
          rw [ite_eq_left rfl]
          have hsum := one_le_min_add_rowMin_add_colMin hκ hm
          have hcol := colMin_le κ hx
          have hc0 := colMin_nonneg A hκ.1 y₂
          rcases min_cases (rowMin A κ i) (1 - min (κ (i, y₂)) 1) with ⟨h, -⟩ | ⟨h, -⟩ <;>
            rw [h] <;> linarith
        · rw [ite_eq_right h₂]
          exact hκ.1 _
    · rw [hf, directMechanism, ite_eq_right hm, acceptProb_rejectLottery]
      exact hκ.1 x

end Construction

-- **Proposition 1.** If `κ` solves the linear program and every type has positive weight, some
-- direct mechanism is optimal and has mistakes `κ`.
theorem exists_isOptimal_mistake_eq [Fintype X₁] [Fintype X₂] {A : Set (X₁ × X₂)}
    {p : X₁ × X₂ → ℝ} (hp : ∀ x, 0 < p x) {κ : X₁ × X₂ → ℝ} (hκ : IsSolution A p κ) :
    ∃ f : X₁ × X₂ → Lottery X₁ X₂, IsOptimal A p f ∧ mistake A f = κ := by
  set f := directMechanism A κ hκ.1.1
  have hle : ∀ x, mistake A f x ≤ κ x := mistake_directMechanism_le hκ.1
  have hopt := hκ.2 _ (isFeasible_mistake A f)
  have hsum : ∑ x, p x * mistake A f x ≤ ∑ x, p x * κ x :=
    sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hle x) (hp x).le
  have heq : mistake A f = κ := by
    funext x
    have h₀ : ∑ y, p y * (κ y - mistake A f y) = 0 := by
      simp only [mul_sub, sum_sub_distrib]
      linarith
    have hnn : ∀ y ∈ (univ : Finset (X₁ × X₂)), 0 ≤ p y * (κ y - mistake A f y) :=
      fun y _ => mul_nonneg (hp y).le (sub_nonneg.2 (hle y))
    have hx := (sum_eq_zero_iff_of_nonneg hnn).1 h₀ x (mem_univ x)
    rcases mul_eq_zero.1 hx with h | h
    · exact absurd h (hp x).ne'
    · linarith
  refine ⟨f, fun M' f' => ?_, heq⟩
  rw [weightedMistake, weightedMistake, heq]
  exact hκ.2 _ (isFeasible_mistake A f')

-- The linear program has a solution for nonnegative weights.
theorem exists_isSolution [Fintype X₁] [Fintype X₂] (A : Set (X₁ × X₂)) {p : X₁ × X₂ → ℝ}
    (hp : ∀ x, 0 ≤ p x) : ∃ κ, IsSolution A p κ := by
  classical
  let K : Set (X₁ × X₂ → ℝ) := {κ | IsFeasible A κ ∧ ∀ x, κ x ≤ 1}
  have hclosed : IsClosed K := by
    have h₁ : IsClosed {κ : X₁ × X₂ → ℝ | ∀ x, 0 ≤ κ x} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun x => isClosed_le continuous_const (continuous_apply x)
    have h₂ : IsClosed {κ : X₁ × X₂ → ℝ | ∀ (i t : X₁) (j s : X₂), (i, j) ∈ A → (i, s) ∉ A →
        (t, j) ∉ A → 1 ≤ κ (i, j) + κ (i, s) + κ (t, j)} := by
      simp only [Set.ofPred_forall]
      refine isClosed_iInter fun i => isClosed_iInter fun t => isClosed_iInter fun j =>
        isClosed_iInter fun s => isClosed_iInter fun hij => isClosed_iInter fun his =>
          isClosed_iInter fun htj => ?_
      exact isClosed_le continuous_const (by fun_prop)
    have h₃ : IsClosed {κ : X₁ × X₂ → ℝ | ∀ x, κ x ≤ 1} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun x => isClosed_le (continuous_apply x) continuous_const
    exact (h₁.inter h₂).inter h₃
  have hcompact : IsCompact K := by
    refine (isCompact_univ_pi fun _ : X₁ × X₂ =>
      isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset hclosed ?_
    exact fun κ hκ x _ => ⟨hκ.1.1 x, hκ.2 x⟩
  have hne : K.Nonempty :=
    ⟨fun _ => 1, ⟨fun _ => zero_le_one, fun _ _ _ _ _ _ _ => by norm_num⟩, fun _ => le_rfl⟩
  obtain ⟨κ, hκK, hmin⟩ := hcompact.exists_isMinOn hne
    (continuous_finsetSum _ fun x _ => continuous_const.mul (continuous_apply x)).continuousOn
  refine ⟨κ, hκK.1, fun κ' hκ' => ?_⟩
  have htr : (fun x => min (κ' x) 1) ∈ K := by
    refine ⟨⟨fun x => le_min (hκ'.1 x) zero_le_one, fun i t j s hij his htj => ?_⟩,
      fun x => min_le_right _ _⟩
    have h := hκ'.2 i t j s hij his htj
    have h₁ := hκ'.1 (i, s)
    have h₂ := hκ'.1 (t, j)
    rcases min_cases (κ' (i, j)) 1 with ⟨ha, -⟩ | ⟨ha, -⟩ <;>
      rcases min_cases (κ' (i, s)) 1 with ⟨hb, -⟩ | ⟨hb, -⟩ <;>
        rcases min_cases (κ' (t, j)) 1 with ⟨hc, -⟩ | ⟨hc, -⟩ <;>
          simp only [ha, hb, hc] <;> linarith [hκ'.1 (i, j)]
  calc ∑ x, p x * κ x ≤ ∑ x, p x * min (κ' x) 1 := hmin htr
    _ ≤ ∑ x, p x * κ' x :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (min_le_left _ _) (hp x)

/-- **Optimal rules of persuasion with one verifiable aspect.** Let $X_1$ and $X_2$ be finite sets
of aspects, let $A$ be a set of types $x=(x_1,x_2)\in X_1\times X_2$ that the listener should
accept, and let $p_x>0$ be a weight of each type $x$. A mechanism maps each message of a set $M$ to
a lottery of the listener. Under it, the mistake of a type $x$ is $1-S$ if $x\in A$ and $S$ if
$x\notin A$, where $S$ is the supremum over the messages of the probability that the lottery accepts
$x$ ($0$ when there are no messages), and its weighted mistakes are the sum over the types $x$ of
$p_x$ times the mistake of $x$. A mechanism is optimal when its weighted mistakes are at most those
of every mechanism. The linear program minimizes $\sum_x p_x\kappa_x$ over the vectors $\kappa$
indexed by the types with $\kappa_x\ge0$ for every type $x$ and
$\kappa_{ij}+\kappa_{is}+\kappa_{tj}\ge1$ for all types $(i,j)\in A$, $(i,s)\notin A$ and
$(t,j)\notin A$.

1. (*L-principle*) For every mechanism and all types $(i,j)\in A$, $(i,s)\notin A$ and
   $(t,j)\notin A$, the mistakes of $(i,j)$, $(i,s)$ and $(t,j)$ add up to at least $1$.
2. For every solution $\kappa$ of the linear program, there is an optimal mechanism, whose messages
   are the types, whose mistake at every type $x$ is $\kappa_x$.
3. For every mechanism, the vector of its mistakes is feasible for the linear program, and the
   linear program has a solution.

Source's version: the source takes $A$ nonempty and $p$ a probability distribution on the types
with $p_x>0$ for every type $x$ (Section 2), and defines a type's mistake through the maximum over
messages of its acceptance probability, assuming that one exists; here $A$ is any set and $p$ any
positive weights, not necessarily summing to $1$, and the mistake uses the supremum, which is that
maximum whenever it exists. The first claim of part 3 is Step 2 of the source's proof of
Proposition 1, from Proposition 0; the second is the existence of a solution of the linear program,
the source's $P(X,A,p)$ of Section 5.

Source: J. Glazer and A. Rubinstein, "On optimal rules of persuasion", *Econometrica* 72(6) (2004),
1715–1736 (the version read: the published version, on the first author's page), Proposition 0
(the L-principle) and Proposition 1, with their proofs, and Section 5. -/
theorem lPrinciple_and_exists_isOptimal_mistake_eq [Fintype X₁] [Fintype X₂]
    (A : Set (X₁ × X₂)) {p : X₁ × X₂ → ℝ} (hp : ∀ x, 0 < p x) :
    (∀ {M : Type*} (f : M → Lottery X₁ X₂) (i t : X₁) (j s : X₂), (i, j) ∈ A → (i, s) ∉ A →
      (t, j) ∉ A → 1 ≤ mistake A f (i, j) + mistake A f (i, s) + mistake A f (t, j)) ∧
    (∀ κ : X₁ × X₂ → ℝ, IsSolution A p κ →
      ∃ f : X₁ × X₂ → Lottery X₁ X₂, IsOptimal A p f ∧ mistake A f = κ) ∧
    (∀ {M : Type*} (f : M → Lottery X₁ X₂), IsFeasible A (mistake A f)) ∧
    ∃ κ, IsSolution A p κ :=
  ⟨fun f _ _ _ _ hij his htj => one_le_mistake_add_mistake_add_mistake f hij his htj,
    fun _ hκ => exists_isOptimal_mistake_eq hp hκ, fun f => isFeasible_mistake A f,
    exists_isSolution A fun x => (hp x).le⟩

end Domains.Economics.MechanismDesign.OptimalPersuasionRules
