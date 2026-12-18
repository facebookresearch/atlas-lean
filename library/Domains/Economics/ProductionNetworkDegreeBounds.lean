/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Filter.IsBounded
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.OrderClosed

/-!
# Indegree and outdegree bounds in large production networks

For `θ ≤ 1`, exponents `α i j` nonnegative for `i, j ≥ 1` whose rows
`j ↦ α i (j + 1)` are summable with sum at most `θ`, any supplier networks
`S n i ⊆ Finset.Icc 1 n`, and average exogenous outdegrees
`(∑ i ∈ Finset.Icc 1 n, α i j) / n` tending to `αbar j` for every `j ≥ 1`
(Assumption 5′), the formal theorem assumes every hypothesis for every part and
gives the three conclusions together: the normalized indegrees are at most
`θ / n` and so tend to `0` uniformly in `i`, and for every `j ≥ 1` the normalized
outdegree sequence has limsup at most `αbar j`.

## Main results

`WantedExt.Economics.ProductionNetworkDegreeBoundsWanted.productionNetwork_indegreeOutdegreeBounds`
is the main theorem: the `sSup` indegree bound, uniform convergence of
indegrees to `0`, and the outdegree limsup bound. It builds on:

* `WantedExt.Economics.ProductionNetworkDegreeBoundsWanted.maskedExpenditure`:
  the masked expenditure, `α i j` on active links and `0` off-network.
* `WantedExt.Economics.ProductionNetworkDegreeBoundsWanted.normalizedIndegree`:
  the normalized indegree `(∑ j ∈ Finset.Icc 1 n, masked) / n` for `1 ≤ i ≤ n`
  and `0` otherwise.
* `WantedExt.Economics.ProductionNetworkDegreeBoundsWanted.normalizedOutdegree`:
  the normalized outdegree `(∑ i ∈ Finset.Icc 1 n, masked) / n` for `1 ≤ j ≤ n`
  and `0` otherwise.

## References

* D. Acemoglu and P. D. Azar, "Endogenous production networks", Econometrica
88(1):33–82, 2020, https://doi.org/10.3982/ECTA15899: Section 6.2, the normalized
indegrees and outdegrees, Assumption 5′ and Theorem 10, parts 1 and 2, pp. 61–62,
and their proofs in Appendix A, pp. 79–80.
-/

@[expose] public section

open Filter Topology

namespace WantedExt.Economics.ProductionNetworkDegreeBoundsWanted

noncomputable def maskedExpenditure (α : ℕ → ℕ → ℝ) (S : ℕ → ℕ → Finset ℕ)
    (n i j : ℕ) : ℝ :=
  if j ∈ S n i then α i j else 0

noncomputable def normalizedIndegree (α : ℕ → ℕ → ℝ) (S : ℕ → ℕ → Finset ℕ)
    (n i : ℕ) : ℝ :=
  if 1 ≤ i ∧ i ≤ n then
    (∑ j ∈ Finset.Icc 1 n, maskedExpenditure α S n i j) / n
  else 0

noncomputable def normalizedOutdegree (α : ℕ → ℕ → ℝ) (S : ℕ → ℕ → Finset ℕ)
    (n j : ℕ) : ℝ :=
  if 1 ≤ j ∧ j ≤ n then
    (∑ i ∈ Finset.Icc 1 n, maskedExpenditure α S n i j) / n
  else 0

/-- **Indegree and outdegree bounds in large production networks.**
Let `α i j` be nonnegative exponents with `∑' j, α i (j + 1) ≤ θ` for every `i ≥ 1`,
for some `θ ≤ 1`; the shift `j + 1` sums over `j ≥ 1`, and `Summable` is required
explicitly since `∑'` vanishes on non-summable series. Suppose that, for every `j ≥ 1`,
the average exogenous outdegree `(∑ i ∈ Finset.Icc 1 n, α i j) / n` tends to `αbar j`
as `n → ∞` (Assumption 5′). For each `n`, let `S n i` be any finite supplier set with
`S n i ⊆ Finset.Icc 1 n` (the network `S(n)`, totalized to all `n` and `i`).
Write `maskedExpenditure α S n i j = α i j` if `j ∈ S n i` and `0` otherwise.
The normalized indegrees and outdegrees are
`normalizedIndegree α S n i = (∑ j ∈ Finset.Icc 1 n, maskedExpenditure α S n i j) / n`
for `1 ≤ i ≤ n` and
`normalizedOutdegree α S n j = (∑ i ∈ Finset.Icc 1 n, maskedExpenditure α S n i j) / n`
for `1 ≤ j ≤ n`, with value `0` for `i, j > n` (and for the dummy index `0`).
Then, for every choice of networks: (1)
`sSup (Set.range (normalizedIndegree α S n ·)) ≤ θ / n` for every `n`, so the indegrees
tend to `0` uniformly in `i`; (2)
`Filter.limsup (normalizedOutdegree α S · j) atTop ≤ αbar j` for every `j ≥ 1`.

Source: D. Acemoglu and P. D. Azar, "Endogenous production networks", Econometrica
88(1):33–82, 2020, https://doi.org/10.3982/ECTA15899: Section 6.2, the normalized
indegrees and outdegrees, Assumption 5′ and Theorem 10, parts 1 and 2, pp. 61–62,
and their proofs in Appendix A, pp. 79–80. -/
public theorem productionNetwork_indegreeOutdegreeBounds
    (θ : ℝ) (hθ : θ ≤ 1)
    (α : ℕ → ℕ → ℝ)
    (h_nonneg : ∀ i j, 1 ≤ i → 1 ≤ j → 0 ≤ α i j)
    (h_sum : ∀ i, 1 ≤ i →
      Summable (fun j : ℕ => α i (j + 1)) ∧ ∑' j, α i (j + 1) ≤ θ)
    (αbar : ℕ → ℝ)
    (h_avg : ∀ j, 1 ≤ j →
      Tendsto (fun n : ℕ => (∑ i ∈ Finset.Icc 1 n, α i j) / n) atTop (𝓝 (αbar j)))
    (S : ℕ → ℕ → Finset ℕ)
    (hS : ∀ n i j, j ∈ S n i → 1 ≤ j ∧ j ≤ n) :
    (∀ n, sSup (Set.range (fun i => normalizedIndegree α S n i)) ≤ θ / n) ∧
    TendstoUniformly (fun n : ℕ => fun i : ℕ => normalizedIndegree α S n i)
      (fun _ => 0) atTop ∧
    ∀ j, 1 ≤ j →
      Filter.limsup (fun n => normalizedOutdegree α S n j) atTop ≤ αbar j := by
  -- `hθ` and `hS` are part of the pinned interface; the bounds below need neither.
  have _hθ_unused := hθ
  have _hS_unused := hS
  have hθ0 : 0 ≤ θ := by
    obtain ⟨-, hle⟩ := h_sum 1 le_rfl
    exact le_trans
      (tsum_nonneg (fun j => h_nonneg 1 (j + 1) le_rfl (Nat.le_add_left 1 j))) hle
  have hmask_le : ∀ n i j : ℕ, 1 ≤ i → 1 ≤ j →
      maskedExpenditure α S n i j ≤ α i j := by
    intro n i j hi hj
    unfold maskedExpenditure
    split_ifs with h
    · exact le_rfl
    · exact h_nonneg i j hi hj
  have hmask_nn : ∀ n i j : ℕ, 1 ≤ i → 1 ≤ j →
      0 ≤ maskedExpenditure α S n i j := by
    intro n i j hi hj
    unfold maskedExpenditure
    split_ifs with h
    · exact h_nonneg i j hi hj
    · exact le_rfl
  have hreindex : ∀ f : ℕ → ℝ, ∀ n : ℕ,
      ∑ j ∈ Finset.Icc 1 n, f j = ∑ j ∈ Finset.range n, f (j + 1) := by
    intro f n
    rw [← Finset.Ico_add_one_right_eq_Icc 1 n, Finset.sum_Ico_eq_sum_range]
    have hn : n + 1 - 1 = n := Nat.add_sub_cancel n 1
    rw [hn]
    apply Finset.sum_congr rfl
    intro k _
    exact congrArg f (add_comm 1 k)
  have hIn_le : ∀ n i : ℕ, normalizedIndegree α S n i ≤ θ / n := by
    intro n i
    unfold normalizedIndegree
    split_ifs with h
    · obtain ⟨hi, -⟩ := h
      have hsum : ∑ j ∈ Finset.Icc 1 n, maskedExpenditure α S n i j ≤ θ := by
        calc ∑ j ∈ Finset.Icc 1 n, maskedExpenditure α S n i j
            ≤ ∑ j ∈ Finset.Icc 1 n, α i j := by
              apply Finset.sum_le_sum
              intro j hj
              rw [Finset.mem_Icc] at hj
              exact hmask_le n i j hi hj.1
          _ = ∑ j ∈ Finset.range n, α i (j + 1) := hreindex (fun j => α i j) n
          _ ≤ ∑' j, α i (j + 1) := by
              obtain ⟨hsumm, -⟩ := h_sum i hi
              refine Summable.sum_le_tsum _ ?_ hsumm
              intro j _
              exact h_nonneg i (j + 1) hi (Nat.le_add_left 1 j)
          _ ≤ θ := (h_sum i hi).2
      exact div_le_div_of_nonneg_right hsum (Nat.cast_nonneg n)
    · exact div_nonneg hθ0 (Nat.cast_nonneg n)
  have hIn_nn : ∀ n i : ℕ, 0 ≤ normalizedIndegree α S n i := by
    intro n i
    unfold normalizedIndegree
    split_ifs with h
    · obtain ⟨hi, -⟩ := h
      apply div_nonneg _ (Nat.cast_nonneg n)
      apply Finset.sum_nonneg
      intro j hj
      rw [Finset.mem_Icc] at hj
      exact hmask_nn n i j hi hj.1
    · exact le_rfl
  refine ⟨?_, ?_, ?_⟩
  · intro n
    refine csSup_le ?_ ?_
    · exact ⟨_, 0, rfl⟩
    · intro b hb
      obtain ⟨i, rfl⟩ := hb
      exact hIn_le n i
  · rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hev : ∀ᶠ n : ℕ in atTop, θ / (n : ℝ) < ε :=
      (tendsto_const_div_atTop_nhds_zero_nat θ).eventually (eventually_lt_nhds hε)
    filter_upwards [hev] with n hn i
    have hnn := hIn_nn n i
    have hle := hIn_le n i
    simp only [Real.dist_eq]
    rw [zero_sub, abs_neg, abs_of_nonneg hnn]
    exact lt_of_le_of_lt hle hn
  · intro j hj1
    have hOut_le : ∀ n : ℕ,
        normalizedOutdegree α S n j ≤ (∑ i ∈ Finset.Icc 1 n, α i j) / n := by
      intro n
      unfold normalizedOutdegree
      split_ifs
      · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
        apply Finset.sum_le_sum
        intro i hi
        rw [Finset.mem_Icc] at hi
        exact hmask_le n i j hi.1 hj1
      · apply div_nonneg _ (Nat.cast_nonneg n)
        apply Finset.sum_nonneg
        intro i hi
        rw [Finset.mem_Icc] at hi
        exact h_nonneg i j hi.1 hj1
    have hOut_nn : ∀ n : ℕ, 0 ≤ normalizedOutdegree α S n j := by
      intro n
      unfold normalizedOutdegree
      split_ifs
      · apply div_nonneg _ (Nat.cast_nonneg n)
        apply Finset.sum_nonneg
        intro i hi
        rw [Finset.mem_Icc] at hi
        exact hmask_nn n i j hi.1 hj1
      · exact le_rfl
    have hbound : ∀ᶠ n : ℕ in atTop,
        (∑ i ∈ Finset.Icc 1 n, α i j) / n ≤ αbar j + 1 := by
      filter_upwards [(h_avg j hj1).eventually
        (eventually_lt_nhds (lt_add_one (αbar j)))] with n hn
      exact le_of_lt hn
    have hle := Filter.limsup_le_limsup (Filter.Eventually.of_forall hOut_le)
      (Filter.isCoboundedUnder_le_of_eventually_le atTop
        (Filter.Eventually.of_forall hOut_nn))
      (Filter.isBoundedUnder_of_eventually_le hbound)
    calc Filter.limsup (fun n => normalizedOutdegree α S n j) atTop
        ≤ Filter.limsup (fun n => (∑ i ∈ Finset.Icc 1 n, α i j) / n) atTop := hle
      _ = αbar j := Filter.Tendsto.limsup_eq (h_avg j hj1)

end WantedExt.Economics.ProductionNetworkDegreeBoundsWanted
