/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.InteractingTrajectories.Slopes

/-!
# Wanted: slope functions of interacting trajectories at declared cost `O(kn)`

The remaining target is the correctness and declared cost of the slope walk for initial slopes in
`{1, …, k}`. The Poissonian kink rate is proved in
`Domains.Biology.PopulationGenetics.InteractingTrajectories.RenewalKinks`.

## References

* [K. Friedl, V. Nemkin and A. Tóbiás, *Resident fitness computation in linear time and other
  algorithmic aspects of interacting trajectories*
  (Corollary 3.4 and §4.3)][friedlNemkinTobias2026TrajectoriesV4]
-/

@[expose] public section

namespace WantedExt.Biology.PoissonianInteractingTrajectoriesWanted

open Domains.Biology.PopulationGenetics.InteractingTrajectories

/-- **Slope functions of interacting trajectories at declared cost at most $C (k + 1)(n + 1)$.**
There is a constant $C$ such that, for every $k$ and every ordered non-degenerate list $\beta$ of
$n$ births whose initial slopes are integers in $\{1, \ldots, k\}$: computing all slope functions
has declared cost at most $C (k + 1)(n + 1)$ under its cost model (one unit per birth, per forward
move and per removed residency of the residency computation, and per pointer move and per visited
residency of the slope walks); and for every $i \le n$ and $s \ge 0$, the slope that the $i$-th
breakpoint list records at $s$ is the right slope $v_i(s)$.

The source does not prove the cost or the correctness of this walk; the algorithm of its Section 5.2
works differently.

Source's version: Corollary 3.4 states that, for any finite, nondegenerate, ordered input of size
$n$ with every initial slope in $\{1, \ldots, k\}$, the slope functions can be computed by a
deterministic algorithm of runtime $O(kn)$.

Source: Friedl, Nemkin and Tóbiás, Random Structures & Algorithms 69 (2026) e70087,
https://doi.org/10.1002/rsa.70087, Corollary 3.4 and its proof (Section 4.3); numbering of
arXiv:2502.11561v4 (the version read). -/
public theorem_wanted allSlopes_time_correct :
    ∃ C : ℕ, ∀ (k : ℕ) (β : List (ℝ × ℝ)), IsOrderedInput β.length (inT β) (inA β) →
      ¬IsDegenerate β.length (inT β) (inA β) →
      (∀ i, 1 ≤ i → i ≤ β.length → ∃ m : ℕ, 1 ≤ m ∧ m ≤ k ∧ inA β i = m) →
      (allSlopes β).time ≤ C * (k + 1) * (β.length + 1) ∧
        ∀ i ≤ β.length, ∀ s, 0 ≤ s →
          slopeAt ((allSlopes β).ret.getD i []) s = slope β.length (inT β) (inA β) i s

end WantedExt.Biology.PoissonianInteractingTrajectoriesWanted
