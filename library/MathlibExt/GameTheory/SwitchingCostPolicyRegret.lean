/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Regret
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# External and policy regret with delayed switching charges

The two benchmarks use different histories. External regret prices each fixed comparator on
the observed histories; policy regret prices it on its own constant history. All comparisons
below hold the realized path, or its probability law, fixed.
-/

@[expose] public section

namespace MathlibExt.GameTheory.Regret

open Finset Convexity

variable {A : Type*} {T : ℕ}

/-- **History-dependent loss vectors.** At time $t$, the loss of a candidate action is a
function of that action and the $t$ earlier actions. Time starts at zero.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §18.5.4, pp. 327–328, histories in (18.19)–(18.20).
The book uses a history of previously played actions for its adaptive losses. The zero-based
finite history type and unrestricted real loss maps are defined here. -/
abbrev HistoryLoss (T : ℕ) (A : Type*) := (t : Fin T) → (Fin t.val → A) → A → ℝ

/-- **Observed history.** For a play path $a$, its history before round $t$ consists of
$a_0,\ldots,a_{t-1}$ and excludes $a_t$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §18.5.4, p. 327, history argument of (18.19).
The strict-prefix restriction of an individual play path is defined here. -/
def priorActions (a : Fin T → A) (t : Fin T) (s : Fin t.val) : A :=
  a ⟨s.val, s.isLt.trans t.isLt⟩

/-- **Delayed switch charge.** A history of length $t\ge 2$ incurs a unit loss if its last
two actions differ. Shorter histories incur zero. Thus a switch into the final round does
not incur a charge within the horizon.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §18.5.4, p. 328, application (2); no pre-play actions.
The book charges for different actions in the preceding two rounds. Zero charge before two
actions have been played is the boundary convention used here. -/
def delayedSwitch [DecidableEq A] {t : ℕ} (h : Fin t → A) : ℝ :=
  if ht : 2 ≤ t then
    if h ⟨t - 1, by omega⟩ ≠ h ⟨t - 2, by omega⟩ then 1 else 0
  else 0

/-- **Adaptive switching loss.** Every candidate action receives its base loss plus the same
charge computed from the two most recent plays.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §18.5.4, p. 328, application (2).
The additive delayed surcharge is the book’s example. Its version on finite zero-based
histories, with no pre-play actions, is defined here. -/
def switchingLoss [DecidableEq A] (ℓ : Fin T → A → ℝ) : HistoryLoss T A :=
  fun t h i => ℓ t i + delayedSwitch h

variable [Fintype A] [Nonempty A]

/-- **External regret along one path.** For a finite nonempty action set, compare the realized
loss with the smallest loss of a fixed action evaluated on the realized history at every round.
are point masses at the actions actually taken.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §18.5.4, p. 327, the quantity averaged in (18.19). -/
def pathExternalRegret [DecidableEq A] (L : HistoryLoss T A) (a : Fin T → A) : ℝ :=
  externalRegret (fun t i => if i = a t then 1 else 0) (fun t => L t (priorActions a t))

/-- **Policy regret along one path.** For a finite nonempty action set, subtract from the
realized loss the best fixed action's counterfactual cumulative loss. For comparator $i$, both
the trial action and every action
in the supplied history are $i$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §18.5.4, p. 328, the quantity averaged in (18.20). -/
def pathPolicyRegret (L : HistoryLoss T A) (a : Fin T → A) : ℝ :=
  (∑ t, L t (priorActions a t) (a t)) -
    univ.inf' univ_nonempty (fun i => ∑ t, L t (fun _ => i) i)

variable [DecidableEq A]

/-- **Oblivious losses have one benchmark.** If the loss vector does not depend on past
play, evaluating each constant action on its own history gives the same regret as evaluating
it on the observed one.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §18.5.4, pp. 327–328, consequence of (18.19) and
(18.20), proved here for each finite path. -/
theorem pathPolicyRegret_oblivious (ℓ : Fin T → A → ℝ) (a : Fin T → A) :
    pathPolicyRegret (fun t _ => ℓ t) a = pathExternalRegret (fun t _ => ℓ t) a := by
  simp only [pathPolicyRegret, pathExternalRegret, externalRegret, expectedLoss, ite_mul,
    one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  rfl

/-- **Switching separates the two regret benchmarks.** On any fixed path, adding the delayed
charge leaves external regret unchanged. Policy regret instead equals the external regret of
the base losses plus the sum of all charges incurred on that path.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §18.5.4, pp. 327–328, pathwise identities for application
(2) of (18.19)–(18.20).
The book describes ordinary regret ignoring the surcharge and policy regret counting it. The
two exact identities at each fixed path and the finite-horizon endpoint convention are proved
here. -/
theorem switching_regret_path (ℓ : Fin T → A → ℝ) (a : Fin T → A) :
    pathExternalRegret (switchingLoss ℓ) a = pathExternalRegret (fun t _ => ℓ t) a ∧
    pathPolicyRegret (switchingLoss ℓ) a = pathExternalRegret (fun t _ => ℓ t) a +
      ∑ t, delayedSwitch (priorActions a t) := by
  constructor
  · apply externalRegret_add_roundConst
    intro t
    apply (isSimplex_iff _).mpr
    exact ⟨fun i => by split <;> norm_num, by simp⟩
  · have hz (t : Fin T) (i : A) : delayedSwitch (fun _ : Fin t.val => i) = 0 := by
      simp [delayedSwitch]
    rw [← pathPolicyRegret_oblivious]
    simp only [pathPolicyRegret, switchingLoss, hz, add_zero, sum_add_distrib]
    ring

/-- **Expected regret at a fixed law of play.** For any probability distribution on complete
paths, ordinary expected regret is invariant under the switching surcharge. Expected policy
regret increases over the base external benchmark by the mean cumulative switch charge. The
minimum over comparators is taken separately on each path, before averaging.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §18.5.4, pp. 327–328, (18.19)–(18.20), application (2).
The statement holds the path law fixed, not an algorithm run on changed feedback.
The book compares the usual and policy benchmarks for switching costs. The exact identity
averaged under an arbitrary fixed law on whole paths is proved here. -/
theorem switching_regret_expectation (ℓ : Fin T → A → ℝ) (μ : StdSimplex ℝ (Fin T → A)) :
    (∑ a, μ.weights a * pathExternalRegret (switchingLoss ℓ) a) =
      (∑ a, μ.weights a * pathExternalRegret (fun t _ => ℓ t) a) ∧
    (∑ a, μ.weights a * pathPolicyRegret (switchingLoss ℓ) a) =
      (∑ a, μ.weights a * pathExternalRegret (fun t _ => ℓ t) a) +
        ∑ a, μ.weights a * ∑ t, delayedSwitch (priorActions a t) := by
  exact ⟨sum_congr rfl fun a _ => congrArg _ (switching_regret_path ℓ a).1, by
    simp_rw [(switching_regret_path ℓ _).2, mul_add, sum_add_distrib]⟩

/-- **A growing policy-regret gap.** Take two actions, zero base losses, and alternate actions
for $n+2$ rounds. External regret is zero, whereas policy regret is exactly $n$. In particular
the gap is strictly positive for each $n>0$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §18.5.4, p. 328, application (2); this deterministic
zero-base-loss example is proved here, not a claim about multiplicative weights. -/
theorem alternating_switching_regret (n : ℕ) :
    let a : Fin (n + 2) → Bool := fun t => decide (t.val % 2 = 0)
    let L := switchingLoss (T := n + 2) (A := Bool) (fun _ _ => 0)
    pathExternalRegret L a = 0 ∧ pathPolicyRegret L a = n := by
  let a (N : ℕ) (t : Fin N) := decide (t.val % 2 = 0)
  have hsum : ∀ n, ∑ t : Fin (n + 2), delayedSwitch (priorActions (a _) t) = (n : ℝ) := by
    intro k
    induction k with
    | zero =>
      rw [Nat.cast_zero]
      apply sum_eq_zero
      intro t _
      simp [delayedSwitch, not_le.mpr t.isLt]
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      have hne : decide ((k + 1) % 2 = 0) ≠ decide (k % 2 = 0) := by simp; omega
      have hlast : delayedSwitch (priorActions (a _) (Fin.last (k + 2))) = 1 := by
        simp [delayedSwitch, priorActions, a, hne]
      rw [hlast, Nat.cast_add_one]
      exact congrArg (· + 1) ih
  have hbase : pathExternalRegret (fun _ _ _ => 0) (a (n + 2)) = 0 := by
    simp [pathExternalRegret, externalRegret, expectedLoss, cumulativeLoss]
  obtain ⟨he, hp⟩ := switching_regret_path (fun _ _ => 0) (a (n + 2))
  exact ⟨he.trans hbase, hp.trans (by rw [hbase, zero_add, hsum n])⟩

end MathlibExt.GameTheory.Regret
