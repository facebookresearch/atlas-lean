/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Circuit.MinimumCircuitSize
public import CSLibExt.Computability.Machines.Turing.MultiTape.RandomTape
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import CSLibExt.Computability.Kolmogorov.ConditionalLevinKt

/-!
# Gap problems for circuit size and description length

This specification uses the disjoint set pairs of `minimumCircuitSizeProblems`, but compares
against the upper endpoint inclusively. It uses `GapMcKtPWanted.BinaryMachine.outputsWithin`
with a fixed time budget, not the sum of description length and log running time.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.GapMetaComplexityWanted

open CircuitComplexityWanted (circuitComplexity)
open GapMcKtPWanted (TimedUniversalMachine)
open Cslib.Turing (RandomTapeTM)
open Filter

-- The same type as the gap component of `minimumCircuitSizeProblems` at length `2 ^ m`.
abbrev PromiseAt (n : ℕ) :=
  {p : Set (Fin n → Bool) × Set (Fin n → Bool) // Disjoint p.1 p.2}

-- Index by the actual input lengths: all lengths for strings, powers of two for truth tables.
abbrev HardnessPredicate :=
  (ℓ : ℕ ↪o ℕ) → ((i : ℕ) → PromiseAt (ℓ i)) → ((n : ℕ) → PMF (Fin n → Bool)) → Prop

structure GapProblems where
  gapMCSP : (m : ℕ) → (s c : ℝ) → s < c → PromiseAt (2 ^ m)
  gapK : (n : ℕ) → (s c : ℝ) → s < c → PromiseAt n
  gapTimeK : TimedUniversalMachine → (ℕ → ℕ) → (n : ℕ) → (s c : ℝ) → s < c → PromiseAt n
  weak : HardnessPredicate
  strong : HardnessPredicate

-- Sample once from D, then run the algorithm on that word. Neither answer is an error in the gap.
open scoped Classical in
noncomputable def promiseError {n : ℕ} (P : PromiseAt n) (D : PMF (Fin n → Bool))
    (A : List Bool → PMF (List Bool)) : ℝ :=
  ((D.bind fun x ↦ (A (List.ofFn x)).map fun y ↦
    decide ((x ∈ P.val.1 ∧ y ≠ [true]) ∨ (x ∈ P.val.2 ∧ y = [true]))) true).toReal

/-- **GapMCSP, GapK, time-bounded GapK and average-case hardness.** Construct three families
of promise problems and two predicates on distributional promise problems. At each input length
$n$ and real thresholds $s<c$, the yes set consists of the words of complexity at most $s$ and
the no set of those of complexity at least $c$. No answer is prescribed strictly between them.
The complexity is:

* for $\mathrm{GapMCSP}$, the minimum gate count of the Boolean function whose lexicographic
  truth table is the input, with $n=2^m$ for $m$ variables, including $m=0$. Every gate counts:
  binary AND, binary OR, NOT and the two constants;
* for $\mathrm{GapK}$, the shortest description length for `Cslib.Kolmogorov.U`;
* for $\mathrm{GapK}^\tau$, the shortest program length for a fixed `TimedUniversalMachine`
  with empty auxiliary input. Program $p$ is supplied as $1^{|p|}0p$ but costs only $|p|$.
  It must reach the clean halt configuration with the whole word as output within $\tau(n)$
  multi-stack transitions. If no program does, the complexity is infinite and the word belongs
  to the no set.

Let $n=\ell(i)$ enumerate the problem's input lengths in strictly increasing order: $i$ for
all binary words or $2^i$ for truth tables, for example. Take disjoint yes and no sets at each
such length. Let $D$ assign to every natural number $n$ a probability distribution $D_n$ on
$n$-bit words, as for local samplability, but without a sampling condition. A single finite
machine $M$ must halt within a polynomial in the input length on every word and every random
tape. Its error at length $n$ is the probability of rejecting a yes word or accepting a no
word, over a draw from $D_n$ and independent fair tape bits. Only the one-bit output $1$ means
acceptance. Off-promise draws contribute zero; there is no conditioning on the promise.

* Weak hardness means that for every such $M$ there is a natural $d$ such that its error is at
  least $1/n^d$ for all sufficiently large $i$.
* Strong hardness means that for every such $M$ and every natural $d$ its error is at least
  $1/2-1/n^d$ for all sufficiently large $i$.

Source: [R. Ilango, H. Ren and R. Santhanam, *Robustness of Average-Case Meta-Complexity via
Pseudorandomness*, STOC 2022 (§2.1, p. 1577 before Theorems 2.1 and 2.3; p. 1578, Theorem 2.4
for the time-bounded notation)][ilango2022robustness]. The gate basis, machine models and
output conventions are choices of this formalization. Theorem 2.4 uses sufficiently large
polynomial time bounds; the definition here takes any natural-valued time bound. -/
def_wanted gapMetaComplexity :
    { d : GapProblems //
      (∀ (m : ℕ) (s c : ℝ) (h : s < c) (x : Fin (2 ^ m) → Bool),
        let spec := circuitComplexity m
        let size : ℝ := spec.complexity (spec.truthTableEquiv.symm x)
        (x ∈ (d.gapMCSP m s c h).val.1 ↔ size ≤ s) ∧
        (x ∈ (d.gapMCSP m s c h).val.2 ↔ c ≤ size)) ∧
      (∀ (n : ℕ) (s c : ℝ) (h : s < c) (x : Fin n → Bool),
        let k : ℝ := Kolmogorov.K (List.ofFn x)
        (x ∈ (d.gapK n s c h).val.1 ↔ k ≤ s) ∧
        (x ∈ (d.gapK n s c h).val.2 ↔ c ≤ k)) ∧
      (∀ (U : TimedUniversalMachine) (τ : ℕ → ℕ) (n : ℕ) (s c : ℝ) (h : s < c)
          (x : Fin n → Bool),
        let outputs := fun p ↦ U.machine.outputsWithin p [] (List.ofFn x) (τ n)
        (x ∈ (d.gapTimeK U τ n s c h).val.1 ↔ ∃ p, outputs p ∧ (p.length : ℝ) ≤ s) ∧
        (x ∈ (d.gapTimeK U τ n s c h).val.2 ↔ ∀ p, outputs p → c ≤ (p.length : ℝ))) ∧
      (∀ (ℓ : ℕ ↪o ℕ) (P : (i : ℕ) → PromiseAt (ℓ i)) (D : (n : ℕ) → PMF (Fin n → Bool)),
        (d.weak ℓ P D ↔ ∀ (k q : ℕ) (M : RandomTapeTM k q) (hM : M.IsPPT),
          ∃ a : ℕ, ∀ᶠ i in atTop,
            1 / (ℓ i : ℝ) ^ a ≤ promiseError (P i) (D (ℓ i)) (M.outputLaw hM)) ∧
        (d.strong ℓ P D ↔ ∀ (k q : ℕ) (M : RandomTapeTM k q) (hM : M.IsPPT) (a : ℕ),
          ∀ᶠ i in atTop,
            1 / 2 - 1 / (ℓ i : ℝ) ^ a ≤ promiseError (P i) (D (ℓ i)) (M.outputLaw hM))) }

end Cslib.GapMetaComplexityWanted
