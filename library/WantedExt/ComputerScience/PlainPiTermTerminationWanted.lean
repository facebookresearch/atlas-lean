/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.ComputerScience.HierarchicalPiTerms

@[expose] public section

namespace WantedExt.ComputerScience.PlainPiTermTerminationWanted

open Cslib.PiCalculus.Annotated

/-- **Termination of a plain π-term.** A plain $\pi$-term $P$ terminates exactly when
there is no sequence $(P_i)_{i\in\mathbb N}$ of plain terms with $P_0 = P$ and
$P_i \to P_{i+1}$ for every $i \in \mathbb N$. Here $\to$ is reduction up to
structural congruence; applying a congruence law alone does not count as a step.

Source: Emanuele D'Osualdo and C.-H. Luke Ong, *On Hierarchical Communication
Topologies in the π-calculus*, ESOP 2016, doi:10.1007/978-3-662-49498-1_7. -/
def_wanted terminates :
    { t : Term → Prop // ∀ P : Term, t P ↔
        ¬ ∃ run : ℕ → Term, run 0 = P ∧ ∀ i : ℕ, Reduces (run i) (run (i + 1)) }

end WantedExt.ComputerScience.PlainPiTermTerminationWanted
