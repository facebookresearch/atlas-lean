/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.SystemsBiology.InformativeExperiments

/-!
# The approximation guarantee of greedy experiment selection

* `greedyRun_length_le`: the statement that a greedy run
  (`Domains.Biology.SystemsBiology.InformativeExperiments.Design.IsGreedyRun`) over a finite set
  of candidate experiments, for $r$ programs and responses in a set of $k' \ge 2$ values, has at
  most $1 + \ln r + \ln \ln k'$ times as many experiments as any list of candidates inducing the
  same partition as all candidates.
-/

public section

namespace WantedExt.Biology.InformativeExperimentsWanted

open Domains.Biology.SystemsBiology.InformativeExperiments

/-- **Approximation guarantee of greedy experiment selection.** Consider a design with $r$
programs, responses in a finite set of $k' \ge 2$ values and a finite set $C$ of candidate
experiments, and let a list of candidates be a greedy run: each step adds a candidate of largest
gain in the partition entropy (natural logarithm) as long as the partition differs from the
partition $S(C)$ of all candidates, and the run stops once it reaches $S(C)$.

E. Szczurek, I. Gat-Viks, J. Tiuryn and M. Vingron, *Elucidating regulatory mechanisms downstream
of a signaling pathway using informative experiments* (2009), Supplementary information,
Propositions 1 and 2 (not read; unverified), as the page credits it, states that greedy
selection by entropy gain uses at most $1 + \ln r + \ln(\log k')$ times as many experiments as the
optimum, the least length of a list of candidates whose partition equals $S(C)$.

The bound is taken for the run at the step where $S(C)$ is first reached, as the page states it.
Here $\log$ is the natural logarithm, as in the partition entropy; this reading is introduced
here.

Source: as stated on the repository page [Greedy partition-entropy selection of informative
experiments](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/systems-biology/identifiability-and-inference/experiment-design-for-distinguishing-regulatory-programs/greedy-partition-entropy-selection-of-informative-experiments.md),
which credits [E. Szczurek, I. Gat-Viks, J. Tiuryn and M. Vingron, *Elucidating regulatory
mechanisms downstream of a signaling pathway using informative experiments* (Supplementary
information, Propositions 1 and 2)][szczurek2009elucidating] (not read; unverified). -/
theorem_wanted greedyRun_length_le {R X M V : Type*} [Fintype R] [Fintype V]
    (D : Design R X M V) (hV : 2 ≤ Fintype.card V) {C : Finset X} {L : List X}
    (hL : D.IsGreedyRun C L) {E : List X} (hE : ∀ e ∈ E, e ∈ C)
    (hEC : D.listPartition E = D.listPartition C.toList) :
    (L.length : ℝ) ≤
      (1 + Real.log (Fintype.card R) + Real.log (Real.log (Fintype.card V))) * E.length

end WantedExt.Biology.InformativeExperimentsWanted
