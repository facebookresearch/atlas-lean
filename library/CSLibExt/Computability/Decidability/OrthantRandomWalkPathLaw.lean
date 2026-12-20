/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.OrthantRandomWalk
public import Mathlib.Probability.Kernel.CondDistrib

/-!
# Path laws of a constrained homogeneous random walk

A probability law on trajectories of states in `Fin d → ℕ` is a path law of a constrained
homogeneous random walk `W` when, at every time, the conditional distribution of the next state
given the history so far is `W`'s one-step transition from the current state, almost surely under
the law of the history. This file defines that predicate.

## Main definitions

* `orthantRandomWalk_pathLaw_wanted W`: the path-law predicate of `W`, with the proof that it is
  the stated condition.

## Implementation notes

The declarations keep the namespace `ConstrainedHomogeneousRandomWalkWanted` in which they were
stated, so their full names match the wanted statement's page. The predicate is the stated
condition itself, so its characterization holds by `Iff.rfl`.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ConstrainedHomogeneousRandomWalkWanted

-- The states of the walk: the points of the nonnegative orthant of dimension `d`.
@[nolint docBlame]
abbrev State (d : ℕ) := Fin d → ℕ

/-- The first `t + 1` states `ω 0, …, ω t` of a trajectory `ω`. -/
def history (d t : ℕ) (ω : ℕ → State d) : Fin (t + 1) → State d :=
  fun s => ω s

-- The name is kept from the wanted statement, whose page links it.
/-- **Path laws of a constrained homogeneous random walk in the nonnegative orthant.** For a
constrained homogeneous random walk `W` (`Cslib.Decidability.OrthantRandomWalk`), the predicate
holds exactly for the probability laws on trajectories `ℕ → (Fin d → ℕ)` whose conditional
distribution of the next state, given the entire finite history, is `W`'s one-step transition
from the current state (`W.toDTMC`), almost everywhere under the history law. The initial
distribution is unrestricted, and histories of probability zero impose no condition. A
deterministic walk is one with `W.Deterministic`.

Gamarnik (§3) specifies that “the next state is chosen to be $Q(t)+\Delta$ with probability
$p(\Lambda,\Delta)$” on face $\Lambda$; Poonen (§11) assumes rational probabilities for these
increments. The condition above expresses that one-step rule as a test on a supplied trajectory law
with unrestricted initial distribution.

Sources: David Gamarnik, "On the Undecidability of Computing Stationary
Distributions and Large Deviation Rates for Constrained Random Walks",
*Mathematics of Operations Research* 32(2) (2007), 257–265,
doi:10.1287/moor.1060.0247, arXiv:math/0204268v1, Section 3;
Bjorn Poonen, "Undecidable problems: a sampler", in *Interpreting Gödel:
Critical Essays* (2014), 211–241, doi:10.1017/CBO9780511756306.015,
arXiv:1204.0299v2, Section 11. -/
@[nolint defsWithUnderscore]
def orthantRandomWalk_pathLaw_wanted {d : ℕ} (W : Cslib.Decidability.OrthantRandomWalk d) :
  { isPathLaw : Measure (ℕ → State d) → Prop //
    ∀ law : Measure (ℕ → State d), isPathLaw law ↔
      ∃ probability_law : IsProbabilityMeasure law,
        letI : IsProbabilityMeasure law := probability_law
        ∀ t : ℕ, ∀ᵐ h ∂law.map (history d t),
          condDistrib (fun ω : ℕ → State d => ω (t + 1)) (history d t) law h =
            ((W.toDTMC (h 0)).transition (h ⟨t, Nat.lt_succ_self t⟩)).toMeasure } :=
  ⟨fun law => ∃ probability_law : IsProbabilityMeasure law,
      letI : IsProbabilityMeasure law := probability_law
      ∀ t : ℕ, ∀ᵐ h ∂law.map (history d t),
        condDistrib (fun ω : ℕ → State d => ω (t + 1)) (history d t) law h =
          ((W.toDTMC (h 0)).transition (h ⟨t, Nat.lt_succ_self t⟩)).toMeasure,
    fun _ => Iff.rfl⟩

end ConstrainedHomogeneousRandomWalkWanted
