/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.DataStructures.OpenAddressing
public import CSLibExt.Algorithms.Lean.DataStructures.OpenAddressing.ProbeBound
public import CSLibExt.Algorithms.Lean.Random.ExpectedCost
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

namespace Cslib.Algorithms.Lean.OpenAddressing

/-- Lookup with the query's probe order replaced by `order`, charging one unit per inspected
slot, including the stopping slot, with the canonical budget of `m` probes. The cost is the
prefix of probes holding other keys plus one, capped at `m`. Slot zero extends short lists;
this extension is never used on a permutation of all `m` slots. -/
def lookupWithProbeOrder {K V : Type*} [DecidableEq K] {m : ℕ}
    {probe : K → ℕ → Fin m} (table : OpenAddressing K V m probe) (key : K)
    (hm : 0 < m) (order : List (Fin m)) : TimeM ℕ (Option V) :=
  let probe' : K → ℕ → Fin m := fun k i =>
    if k = key then order[i]?.getD ⟨0, hm⟩ else probe k i
  let table' : OpenAddressing K V m probe' := ⟨table.slots⟩
  ⟨lookup table' key,
    min m (((List.range m).takeWhile (fun i =>
      match table'.slots.get (probe' key i) with
      | none => false
      | some (k, _) => decide (k ≠ key))).length + 1)⟩

/-- **Expected probes in an unsuccessful open-addressing search.** For a fixed table with
`m > 0` slots, exactly `n < m` occupied slots, and an absent query key, choose the query's probe
order uniformly from all permutations of the slots, independently of the fixed contents.
Counting every inspected slot, including the first empty slot, the expected probe count is
at most `1 / (1 - α)`, where `α = n / m`. When `n = 0`, every sampled lookup takes one probe.
The expectation is valued in `ℝ≥0∞`; the finite real upper bound is embedded by `ENNReal.ofReal`.

Sources: Northeastern CS5800, *Open Addressing (CLRS 4th ed., §11.4)*, §2.4, Theorem 1,
<https://www.ccs.neu.edu/home/vip/teach/Algorithms/7_hash_RBtree_simpleDS/open_addressing/open_addressing_notes.pdf>;
MIT 6.006, Fall 2011, Lecture 10, *Open Addressing*, uniform hashing assumption and proof,
<https://ocw.mit.edu/courses/6-006-introduction-to-algorithms-fall-2011/resources/mit6_006f11_lec10/>.
The probe-prefix estimate is `first_k_probes_bound`; the geometric-series identity is
`hasSum_geometric_of_abs_lt_one`. -/
theorem_wanted expected_probes_unsuccessful_search_le {K V : Type*} [DecidableEq K]
    {m : ℕ} {probe : K → ℕ → Fin m} (table : OpenAddressing K V m probe)
    (key : K) (n : ℕ) (hm : 0 < m)
    (hn : (Finset.univ.filter (fun j : Fin m => (table.slots.get j).isSome)).card = n)
    (hnm : n < m) (habsent : ∀ value : V, ¬Stored table key value) :
    TimeM.expectedTime (lookupWithProbeOrder table key hm)
        (TimeM.uniformPermutation (List.finRange m)) ≤
      ENNReal.ofReal (1 / (1 - (n : ℝ) / (m : ℝ))) ∧
    (n = 0 → ∀ order ∈ (TimeM.uniformPermutation (List.finRange m)).support,
      (lookupWithProbeOrder table key hm order).time = 1)

end Cslib.Algorithms.Lean.OpenAddressing
