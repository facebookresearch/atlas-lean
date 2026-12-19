/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.OrderedScaffoldOrientationCircularMachine
public import CSLibExt.Computability.Complexity.Karp.CliqueComplete

/-!
# NP-hardness of orienting a circular genome

`oosCircularDec_npHard`: the OOS problem restricted to the circular genome
`(0, 1), …, (n + 1, n + 2), (0, n + 2)` with unknown orientations is NP-hard. INDEPENDENT-SET
(exact size `k`, `indSetDec`) reduces to it by `CircularReduction.reduceCircOOS`, which is
polynomial-time by `CircularReduction.isPolyTime_reduceCircOOS` and preserves the answer on every
input by `CircularReduction.indSetDec_eq_oosCircularDec_reduceCircOOS`; INDEPENDENT-SET is
NP-hard by `Cslib.Complexity.Karp.indSetDec_npHard`. The source proves the statement by a
reduction from MAX-CUT; this reduction from INDEPENDENT-SET is derived here, from the description
of the consistent points of a circular genome in the proof of the source's Lemma 7
(`isConsistent_circular_iff`).

Source: S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered
Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019), Section 3.3, Lemma 7.
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.OrderedScaffoldOrientationWanted

open Domains.Biology.ComputationalBiology.OrderedScaffoldOrientation

/-- **NP-hardness of orienting a circular genome.** The decision problem `oosCircularDec`, which
accepts the encoded OOS instances whose assembly is the circular genome
`(0, 1), …, (n + 1, n + 2), (0, n + 2)` with unknown orientations for some `n` and that pass
`OOSAccepts` (positively weighted orientation-imposing points on scaffolds of the assembly, and a
non-conflicting realization reaching the objective `K`), is NP-hard.

Source: S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered
Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019), Section 3.3, Lemma 7. -/
theorem oosCircularDec_npHard : Cslib.Complexity.NPHard oosCircularDec :=
  Cslib.Complexity.NPHard.of_polyManyOneRed Cslib.Complexity.Karp.indSetDec_npHard
    ⟨CircularReduction.reduceCircOOS, CircularReduction.isPolyTime_reduceCircOOS,
      CircularReduction.indSetDec_eq_oosCircularDec_reduceCircOOS⟩

end WantedExt.Biology.ComputationalBiology.OrderedScaffoldOrientationWanted
