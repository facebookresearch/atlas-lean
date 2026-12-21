/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Automata.Register.Parallel

/-!
# Uniqueness of runs of deterministic register automata with simultaneous writes

The target concerns paths of configurations, not choices of rules inducing the same step.
-/

public section

namespace Cslib.Automata.Register.ParallelRegisterAutomaton

/-- Over a finite alphabet and countably infinite equality atoms, a deterministic register
machine with simultaneous writes has at most one run on each finite data word, including the
empty word. A run starts in an initial configuration and need not be accepting.

Source: [L. Clemente, S. Lasota and R. Piórkowski, *Determinisability of register and timed
automata* (§3)][clemente2022determinisability] (not read; unverified). -/
theorem_wanted subsingleton_runs {S Atom : Type*} [Finite S] [Countable Atom] [Infinite Atom]
    {k n : ℕ} (A : ParallelRegisterAutomaton S Atom k n) (hA : A.IsDeterministic)
    (w : DataWord S Atom) :
    Subsingleton (Σ c : A.toNFA.start, Σ d, A.toNFA.Path c.val d w.toList)

end Cslib.Automata.Register.ParallelRegisterAutomaton
