/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.LinkLift
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Capacity checks for the last exterior link
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **Edge-count condition for a tight-path partition.** If a family of $r$-sets with $r>0$
is partitioned into simple tight paths with $q$ edges each, its size is divisible by $q$.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: edge divisibility)][glockKuhnLoOsthus2023]. -/
public theorem path_partition_dvd {V : Type*} [DecidableEq V] {r q : ℕ} (hr : 0 < r)
    {H : Finset (Finset V)} (hh : HasPathPartition r q H) : q ∣ H.card := by
  classical
  obtain ⟨C, dj, rfl⟩ := hh
  rw [Finset.card_biUnion dj]
  apply Finset.dvd_sum
  intro f _
  rw [card_path_copy hr]

end MathlibExt.Combinatorics.UniversalCycles
