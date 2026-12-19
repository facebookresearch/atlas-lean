/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.Turing.MultiTape.RandomTape
public import MathlibExt.Computability.Complexity
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Las Vegas and Monte Carlo algorithms on random tapes

One finite machine handles all inputs. A tape has independent fair bits; a second read of a cell
returns the same bit. Time counts transitions, not just the number of new random bits read.
-/

@[expose] public section

open MeasureTheory MetaMathlibExt.ComplexityTheory
open scoped ENNReal

namespace Cslib.Turing.RandomTapeTM

variable {k s : ℕ} (M : RandomTapeTM k s)

/-- **Time and output of a randomized algorithm.** A finite binary Turing machine reads an
extra tape of independent fair bits, one bit per integer position. On binary input $x$ and
tape $r$, record the number of transitions up to the first halt and the binary output word
at that step. Record no pair if the machine never halts.

Source: [G. Valiant, updated by M. Wootters, *CS265/CME309*, Lecture 1
(§2, Definition 2.1 and pp. 1–2)][valiantWootters2022randomized] for access to random bits and
fixed-input observations. Integer indexing and the value for divergence are conventions here. -/
noncomputable def outcome (x : List Bool) (r : ℤ → Bool) : Option (ℕ × List Bool) := by
  classical
  exact if h : ∃ t, (M.run x r t).Halted then
    some (Nat.find h, (M.run x r (Nat.find h)).output)
  else none

/-- **Running time and output are jointly measurable.** For each fixed binary input the pair
of first halting time and output, with a separate value for nontermination, is measurable from
the product space of random tapes to the discrete space of outcomes.

Source: [G. Valiant, updated by M. Wootters, *CS265/CME309*, Lecture 1
(§2, p. 2)][valiantWootters2022randomized] for the random variables; the joint statement with
nontermination is derived here. -/
theorem measurable_outcome (x : List Bool) : Measurable[inferInstance, ⊤] (M.outcome x) := by
  classical
  let H := fun t ↦ {r | (M.run x r t).Halted}
  have hm : ∀ t, MeasurableSet (H t) := M.measurableSet_run_halted x
  let _ : MeasurableSpace (Option (ℕ × List Bool)) := ⊤
  apply measurable_to_countable'
  rintro (_ | ⟨t, y⟩)
  · suffices M.outcome x ⁻¹' {none} = (⋃ t, H t)ᶜ by
      rw [this]; exact (MeasurableSet.iUnion hm).compl
    ext r
    simp [outcome, H, dite_eq_right_iff]
  · suffices M.outcome x ⁻¹' {some (t, y)} =
        disjointed H t ∩ {r | (M.run x r t).output = y} by
      rw [this]
      have hy : MeasurableSet[⊤] ({y} : Set (List Bool)) := trivial
      exact (MeasurableSet.disjointed hm t).inter (M.measurable_run_output x t hy)
    ext r
    simp only [Set.mem_preimage, Set.mem_singleton_iff, outcome, disjointed_eq_inter_compl,
      Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff, H, Set.mem_ofPred_eq]
    split
    · rename_i h
      rw [Option.some.injEq, Prod.mk.injEq, ← Nat.find_eq_iff h]
      exact and_congr_right fun ht ↦ by rw [ht]
    · rename_i h
      simp [show ¬(M.run x r t).Halted from fun ht ↦ h ⟨t, ht⟩]

/-- **Las Vegas computation.** A random-tape machine computes a word function $f$ in the Las
Vegas sense if, on each binary input $x$, every terminating run returns $f(x)$ and the expected
number of transitions is finite. A nonterminating run costs infinity. The expectation uses the
product law of independent fair bits and need not have a polynomial bound.

Source: [G. Valiant, updated by M. Wootters, *CS265/CME309*, Lecture 1
(§2, pp. 1–3)][valiantWootters2022randomized] for correctness and finite expectation;
[S. P. Vadhan, *Pseudorandomness* (§2.2.2, p. 20)][vadhan2012pseudorandomness] for expected
running time. The infinite cost convention allows divergence on a null set. -/
def IsLasVegas (f : List Bool → List Bool) : Prop :=
  ∀ x, (∀ r t y, M.outcome x r = some (t, y) → y = f x) ∧
    (∫⁻ r, (M.outcome x r).elim (∞ : ℝ≥0∞) (fun z ↦ z.1) ∂tapeLaw) < ∞

/-- **Monte Carlo computation.** A random-tape machine has a worst-case time bound: there
is a function $T$ from natural numbers to natural numbers such that on every input $x$ and
every tape it halts within $T(|x|)$ transitions. No correctness guarantee is imposed here.

Source: [G. Valiant, updated by M. Wootters, *CS265/CME309*, Lecture 1
(§2, p. 3)][valiantWootters2022randomized] for bounded time with possible errors;
[S. P. Vadhan, *Pseudorandomness* (§2.2.2, p. 18)][vadhan2012pseudorandomness] for the
worst-case bound. -/
def IsMonteCarlo : Prop := ∃ T, M.RunsInTime T

/-- **One-sided and two-sided Monte Carlo decisions.** To decide a binary decision problem
$L$, require a worst-case time bound by input length and a one-bit output on every input and
tape. There must be a single real constant $p$ such that on every input $x$ the bit agrees
with $L(x)$ with probability at least $p$ under independent fair tape bits. With a designated
bit $b$, require $0 < p \le 1$ and exact agreement on every tape whenever $L(x) = b$.
Without a designated bit, require $1/2 < p \le 1$ instead.

Source: [G. Valiant, updated by M. Wootters, *CS265/CME309*, Lecture 1
(§2, p. 3)][valiantWootters2022randomized] for both error criteria, including the exchange of
yes and no. A singleton word encodes a decision here. -/
def MonteCarloDecides (L : DecisionProblem) (exactOn : Option Bool) : Prop :=
  M.IsMonteCarlo ∧ ∃ p : ℝ, (if exactOn.isSome then 0 else 1 / 2) < p ∧ p ≤ 1 ∧
    ∀ x, (∀ r, ∃ t b, M.outcome x r = some (t, [b])) ∧
      (exactOn = some (L x) → ∀ r, (M.outcome x r).map Prod.snd = some [L x]) ∧
      p ≤ tapeLaw.real {r | (M.outcome x r).map Prod.snd = some [L x]}

/-- **RP, coRP and BPP on random tapes.** A binary decision problem belongs to the class
exactly when some finite random-tape machine decides it within a polynomial in the input
length, with natural coefficients, on all inputs (including the empty word) and all tapes.
With false designated (RP), it never errs on no-instances; with true designated (coRP), it
never errs on yes-instances. Both require a uniform positive success probability.
With no bit designated (BPP), the uniform success bound must exceed one half. Success is measured
over independent fair tape bits, and each decision is a single output bit.

Source: [S. P. Vadhan, *Pseudorandomness* (§§2.2.1–2.2.2, pp. 17–20, Definitions 2.9, 2.11
and 2.13)][vadhan2012pseudorandomness] for random tapes, polynomial time and the directions of
error; [G. Valiant, updated by M. Wootters, *CS265/CME309*, Lecture 1
(§2, p. 3)][valiantWootters2022randomized] for the variable constant bounds. -/
def monteCarloClass (exactOn : Option Bool) : DecisionComplexityClass :=
  {L | ∃ k s, ∃ M : RandomTapeTM k s, M.IsPPT ∧ M.MonteCarloDecides L exactOn}

end Cslib.Turing.RandomTapeTM
