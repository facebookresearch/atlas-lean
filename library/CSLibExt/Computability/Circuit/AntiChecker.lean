/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Circuit.MinimumCircuitSize
public import Mathlib.Data.PNat.Defs

/-!
# Anti-checkers

`IsAntiChecker` uses the minimum gate count on a set of inputs. `isAntiChecker_iff`
expresses the same condition by giving each small circuit a counterexample in the set.
-/

@[expose] public section

namespace Cslib.CircuitComplexityWanted

open Cslib.Circuits

/-- **Anti-checkers.** Let $f : \{0,1\}^n \to \{0,1\}$ and let $s$ be a positive integer.
A set $Y \subseteq \{0,1\}^n$ is an anti-checker for $f$ at size $s$ if $\mathrm{CC}_Y(f) > s$:
the smallest single-output De Morgan circuit agreeing with $f$ throughout $Y$ has more than
$s$ gates. Binary AND and OR, unary NOT and constants each count as one gate. The definition
allows $n = 0$ and imposes no additional bound on the cardinality of $Y$.

Source: [I. C. Oliveira, J. Pich and R. Santhanam, *Hardness Magnification near
State-Of-The-Art Lower Bounds*, CCC 2019 (§4.1, Lemma 17, p. 27:14)][oliveira2019magnification],
using the disagreement condition in the conclusion on the set of distinct inputs, with the
gate count of `circuitComplexity`. For the earlier error-fraction version on multisets with
binary encoding length as size, see [R. J. Lipton and N. E. Young, *Simple Strategies for Large
Zero-Sum Games with Applications to Complexity Theory*, STOC 1994, arXiv:cs/0205035v1
(§5, opening paragraph and Definition 4, p. 4)][lipton1994strategies]. -/
def IsAntiChecker {n : ℕ} (f : BooleanFunction n) (s : ℕ+) (Y : Set (BitString n)) : Prop :=
  (s : ℕ) < (circuitComplexity n).complexityOn Y f

/-- A set of $n$-bit inputs is an anti-checker for a Boolean function $f$ at positive size
$s$ if and only if every single-output De Morgan circuit with at most $s$ gates differs from
$f$ on some input in the set. The input may depend on the circuit.

Source: derived here. -/
theorem isAntiChecker_iff {n : ℕ} {f : BooleanFunction n} {s : ℕ+} {Y : Set (BitString n)} :
    IsAntiChecker f s Y ↔ ∀ c : Circuit Boolean.signature n 1, c.size ≤ (s : ℕ) →
      ∃ x ∈ Y, c.eval Boolean.interpretation x 0 ≠ f x := by
  change (s : ℕ) < complexityOn Boolean.interpretation Y (single f) ↔ _
  rw [← not_le, complexityOn_le_iff, not_exists]
  refine forall_congr' fun c => ?_
  rw [and_comm, not_and]
  simp only [Circuit.ComputesOn, Set.EqOn, funext_iff, Fin.forall_fin_one, single_apply,
    not_forall, exists_prop, ne_eq]

end Cslib.CircuitComplexityWanted
