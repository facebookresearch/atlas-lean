/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.OptimisticOptimization.Assumptions
public import CSLibExt.MachineLearning.OptimisticOptimization.Loss
public import CSLibExt.MachineLearning.OptimisticOptimization.StoSOOConcentration
import CSLibExt.MachineLearning.OptimisticOptimization.NearOptimalCells
import CSLibExt.MachineLearning.OptimisticOptimization.StoSOODepth
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The loss of StoSOO

Let `f` be locally smooth around a maximizer with respect to a semi-metric `ℓ`, let `w` bound the
diameters of the cells of a hierarchical partition with branching factor `K`, let the cells be well
shaped for `ℓ` and `w` with constant `ν`, and let `d ≥ 0` and `C > 0` satisfy the
`ν/3`-near-optimality condition up to `3 w 0`. Consider StoSOO with `k` evaluations at a node's
center before its expansion, counting the evaluations at all the nodes with that center, maximal
depth `H`, budget `n` and confidence level `δ`, on reward stacks that are independent with means
`f`, where at most `m` nodes of depth at most `H - 1` share a center and `4 K H m ≤ k`,
and let `ε = (log (n k / δ) / (2 k)) ^ (1/2)`. Let `h(n)` be the least `h` with
`n ≤ 4 C k H ∑_{l ≤ h} (w l + 2 ε) ^ (-d)`. Then, with probability at least `1 - 2δ`, the loss of
the returned point is at most `2 ε + w h` for `h = 0` and for every `h ≤ min (H, h(n) - 1)` with
`2 ε (K H m) ^ (1/2) ≤ w h`. This replaces the loss bounds of the sources for StoSOO: the 2013
depth lemma and the monograph's `n / k` expansion estimate fail for StoSOO, so the published
arguments do not establish the published StoSOO loss guarantee.

## Main statements

* `StoSOO.measureReal_loss_le_ge`: the loss of StoSOO.

## Implementation notes

The proof is deterministic on the event that the estimates are accurate
(`StoSOO.IsRun.loss_le_of_accurate`), whose probability is at least `1 - 2δ` by the concentration
of the estimates (`StoSOO.measureReal_accurate_ge`). On that event, the averages at the centers of
the expanded nodes, which have `k` evaluations, are within `ε` of `f`, so the returned point, the
center of the expanded node of largest average, has a value at least that of every expanded node
minus `2 ε`. For `h = 0` the root is expanded, and its cell contains the maximizer. For `h ≥ 1` the
depth reached by StoSOO (`StoSOO.IsRun.exists_expanded_mem_cell_le_fst`), with `t = n`, gives an
expanded node of depth at least `h` whose cell contains the maximizer: the number of the
`3 w l`-near-optimal cells of depth `l` is at most `C (3 w l) ^ (-d) ≤ C (w l + 2 ε) ^ (-d)`
(`HierarchicalPartition.card_nearOptimalCells_le_of_isMaxOn`, for the diameter bound `3 w` and the
constant `ν / 3`), and the condition at the scale `w 0 + 2 ε`, applied to the maximizer alone,
gives `1 ≤ C (w 0 + 2 ε) ^ (-d)`, which bounds the term `2 (k + H)`.

## References

* M. Valko, A. Carpentier and R. Munos, *Stochastic Simultaneous Optimistic Optimization*,
  Proceedings of the 30th International Conference on Machine Learning, PMLR 28(2), 2013,
  19–27, Theorem 1.
* R. Munos, *From Bandits to Monte-Carlo Tree Search: The Optimistic Principle Applied to
  Optimization and Planning*, Foundations and Trends in Machine Learning 7(1), 2014, 1–129,
  Section 4.2.1, the reduction of StoSOO to an `ε`-optimistic SOO and Theorem 4.6.
-/

@[expose] public section

open Finset unitInterval MeasureTheory

namespace Cslib.MachineLearning.OptimisticOptimization

namespace StoSOO

variable {X : Type*} {K : ℕ}

open Classical in
/- The loss of StoSOO on accurate estimates. Let `ℓ` be a semi-metric on `X`, let `f` satisfy
`f x ≤ f x*` and `f x* - f x ≤ ℓ x x*` for every `x`, let `w` bound the diameters of the cells
(`BoundsDiameters`), let the cells be well shaped for `ℓ` and `w` with constant `ν`, and let
`d ≥ 0` and `C > 0` satisfy the `ν/3`-near-optimality condition up to `3 w 0` for `f`. Consider a
run of StoSOO with at most `m` nodes of depth at most `H - 1` sharing a center and
`4 K H m ≤ k`, whose estimates are accurate for `f` after every step with at most `n`
evaluations. Then for every `h ≤ H` such that `h = 0`, or `4 C k H ∑_{l ≤ h} (w l + 2 ε) ^ (-d) < n`
and `2 ε (K H m) ^ (1/2) ≤ w h`, the returned point has loss at most `2 ε + w h`. -/
theorem IsRun.loss_le_of_accurate {P : HierarchicalPartition X K} {ℓ : SemiMetric X}
    {f : X → ℝ} {xstar : X} (hf : ∀ x, f x ≤ f xstar ∧ f xstar - f x ≤ ℓ x xstar) {w : ℕ → ℝ}
    (hw : P.BoundsDiameters ℓ w) {ν d C : ℝ} (hshape : P.WellShaped ℓ w ν)
    (hcond : NearOptimalityCondition ℓ f (ν / 3) (3 * w 0) d C) (hd : 0 ≤ d) (hC : 0 < C)
    {k H n m : ℕ} {δ : ℝ} {τ : TieRule K} {y : ℕ → I} {acts : List (Action K)} {xr : X}
    (hrun : IsRun P k H n δ τ y acts xr)
    (hm : ∀ x, ((nodesUpTo K (H - 1)).filter fun a ↦ point P a = x).card ≤ m)
    (hk : 4 * K * H * m ≤ k)
    (hacc : ∀ j, (state P k H τ (bValue P k n δ y) j).evals.length ≤ n →
      Accurate P k n δ f y (state P k H τ (bValue P k n δ y) j).evals)
    {h : ℕ} (hh : h ≤ H) (hwh : h = 0 ∨
      (4 * C * k * H * ∑ l ∈ range (h + 1), Real.rpow (w l + 2 * eps k n δ) (-d) < n ∧
        2 * eps k n δ * Real.rpow (K * H * m) (1 / 2) ≤ w h)) :
    loss f xr ≤ 2 * eps k n δ + w h := by
  have hH := hrun.one_le_maxDepth
  obtain ⟨hk1, hkn, -, hδ0, hδ1, L, hL, -, -, hne, hxr⟩ := isRun_iff.1 hrun
  set b := bValue P k n δ y with hb
  have hmax : ∀ x, f x ≤ f xstar := fun x ↦ (hf x).1
  have hsup : (⨆ x, f x) = f xstar := iSup_eq_of_isMaxOn (isMaxOn_univ_iff.2 hmax)
  have hw_anti : Antitone w := antitone_nat_of_succ_le hw.2.1
  have hlog : 0 < Real.log (n * k / δ) := by
    refine Real.log_pos ?_
    rw [lt_div_iff₀ hδ0]
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have h3 : (2 : ℝ) * 1 ≤ n * k := mul_le_mul h2 h1 zero_le_one (by positivity)
    linarith
  have heps0 : 0 ≤ eps k n δ := width_nonneg _ _ _ _
  -- On the final tree, the average at the center of every expanded node is within `ε` of `f`.
  have hexpL : ∀ a ∈ expanded (state P k H τ b L).tree,
      |mean P (state P k H τ b L).evals y (point P a) - f (point P a)| ≤ eps k n δ := by
    intro a ha
    rw [expanded_eq, mem_filter] at ha
    obtain ⟨-, c, hc⟩ := ha
    have hcnt := le_count_of_child_mem P k H τ b hc
    exact (hacc L hL.le (point P a) (by omega)).trans (width_le_eps hlog.le (by omega) hcnt)
  -- An expanded node of the final tree whose cell contains `x*` has depth at least `h`.
  have hopt : ∃ a ∈ expanded (state P k H τ b L).tree, xstar ∈ P.cell a.1 a.2 ∧ h ≤ a.1 := by
    rcases hwh with rfl | ⟨hlt, hwh⟩
    · -- The root is expanded after `2 k + 1` steps, with `k < n` evaluations.
      have h21 := state_two_mul_add_one P k H n δ τ y hk1
      have hle : 2 * k + 1 ≤ L := by
        by_contra hcon
        have := length_evals_mono P k H τ b (show L ≤ 2 * k + 1 by omega)
        rw [hb, h21, hL, List.length_replicate] at this
        omega
      refine ⟨Node.root, ?_, (P.cell_zero _).symm ▸ Set.mem_univ xstar, le_rfl⟩
      rw [expanded_eq, mem_filter]
      refine ⟨tree_mono P k H τ b hle ?_, ⟨0, P.branching_pos⟩, tree_mono P k H τ b hle ?_⟩
      · rw [hb, h21]
        exact mem_union_left _ (mem_singleton_self _)
      · rw [hb, h21]
        exact mem_union_right _ (mem_image_of_mem _ (mem_univ _))
    · -- The depth reached by StoSOO, with `t = n`.
      have hm1 : 1 ≤ m := by
        refine le_trans ?_ (hm (point P Node.root))
        exact card_pos.2 ⟨Node.root, mem_filter.2 ⟨mem_nodesUpTo.2 (by simp [Node.root]), rfl⟩⟩
      have hKHm : (1 : ℝ) ≤ K * H * m := by
        have : 1 ≤ K * H * m := Nat.mul_pos (Nat.mul_pos P.branching_pos hH) hm1
        exact_mod_cast this
      have hsq1 : (1 : ℝ) ≤ Real.rpow ((K : ℝ) * H * m) (1 / 2) :=
        Real.one_le_rpow hKHm (by norm_num)
      have hεw : ∀ l ≤ h, 2 * eps k n δ ≤ w l := fun l hl ↦ by
        have h1 : 2 * eps k n δ * 1 ≤ 2 * eps k n δ * Real.rpow ((K : ℝ) * H * m) (1 / 2) :=
          mul_le_mul_of_nonneg_left hsq1 (by positivity)
        linarith [hw_anti hl]
      have hshape3 : P.WellShaped ℓ (fun l ↦ 3 * w l) (ν / 3) := fun l i ↦ by
        have : ν / 3 * (3 * w l) = ν * w l := by ring
        simpa only [this] using hshape l i
      -- Each count is at most `C (3 w l) ^ (-d) ≤ C (w l + 2 ε) ^ (-d)`.
      have hcard : ∀ l ∈ Icc 1 h, ((univ.filter fun i : Fin (K ^ l) ↦
          f xstar ≤ f (P.center l i) + 3 * w l).card : ℝ) ≤
            C * Real.rpow (w l + 2 * eps k n δ) (-d) := by
        intro l hl
        have hl' := (mem_Icc.1 hl).2
        have h1 := HierarchicalPartition.card_nearOptimalCells_le_of_isMaxOn P ℓ
          (isMaxOn_univ_iff.2 hmax) hshape3 hcond (h := l) (by linarith [hw.1 l])
          (by linarith [hw_anti (Nat.zero_le l)])
        refine h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
          (by linarith [hw.1 l]) (by linarith [hεw l hl']) (by linarith)) hC.le)
      -- The condition at the scale `w 0 + 2 ε`, applied to `{x*}`.
      have hone : (1 : ℝ) ≤ C * Real.rpow (w 0 + 2 * eps k n δ) (-d) := by
        have h0 := hεw 0 (Nat.zero_le h)
        have := hcond (w 0 + 2 * eps k n δ) (by linarith [hw.1 0]) (by linarith) {xstar}
          (fun x hx ↦ by
            rw [coe_singleton, Set.mem_singleton_iff] at hx
            subst hx
            change (⨆ y, f y) - _ ≤ f x
            rw [hsup]
            linarith [hw.1 0])
          (by rw [coe_singleton]; exact Set.pairwiseDisjoint_singleton _ _)
        simpa [Real.rpow_eq_pow] using this
      have hsplit : ∑ l ∈ range (h + 1), Real.rpow (w l + 2 * eps k n δ) (-d) =
          Real.rpow (w 0 + 2 * eps k n δ) (-d) +
            ∑ l ∈ Icc 1 h, Real.rpow (w l + 2 * eps k n δ) (-d) := by
        rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (Nat.succ_pos h), zero_add, Nat.succ_eq_add_one,
          Ico_add_one_right_eq_Icc]
      have hS : ((∑ l ∈ Icc 1 h, (univ.filter fun i : Fin (K ^ l) ↦
          f xstar ≤ f (P.center l i) + 3 * w l).card : ℕ) : ℝ) ≤
            C * ∑ l ∈ Icc 1 h, Real.rpow (w l + 2 * eps k n δ) (-d) := by
        push_cast
        rw [mul_sum]
        exact sum_le_sum hcard
      have hS0 : 0 ≤ ∑ l ∈ Icc 1 h, Real.rpow (w l + 2 * eps k n δ) (-d) :=
        sum_nonneg fun l _ ↦ Real.rpow_nonneg (by linarith [hw.1 l]) _
      have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      have hHr : (1 : ℝ) ≤ H := by exact_mod_cast hH
      have hkH : 2 * ((k : ℝ) + H) ≤ 4 * k * H := by nlinarith
      have ht : 2 * (k + H) + 2 * k * H * ∑ l ∈ Icc 1 h, (univ.filter fun i : Fin (K ^ l) ↦
          f xstar ≤ f (P.center l i) + 3 * w l).card < n := by
        have h4 : (4 : ℝ) * k * H * 1 ≤ 4 * k * H * (C * Real.rpow (w 0 + 2 * eps k n δ) (-d)) :=
          mul_le_mul_of_nonneg_left hone (by positivity)
        have h5 := mul_le_mul_of_nonneg_left hS (show (0 : ℝ) ≤ 2 * k * H by positivity)
        have h6 : (2 : ℝ) * k * H * (C * ∑ l ∈ Icc 1 h, Real.rpow (w l + 2 * eps k n δ) (-d)) ≤
            4 * k * H * (C * ∑ l ∈ Icc 1 h, Real.rpow (w l + 2 * eps k n δ) (-d)) := by
          have : 0 ≤ (k : ℝ) * H * (C * ∑ l ∈ Icc 1 h, Real.rpow (w l + 2 * eps k n δ) (-d)) := by
            positivity
          linarith
        rw [hsplit] at hlt
        have : ((2 * (k + H) + 2 * k * H * ∑ l ∈ Icc 1 h, (univ.filter fun i : Fin (K ^ l) ↦
            f xstar ≤ f (P.center l i) + 3 * w l).card : ℕ) : ℝ) < n := by
          push_cast at h5 ⊢
          linarith
        exact_mod_cast this
      obtain ⟨j, hj, a, ha, hx, hha⟩ :=
        hrun.exists_expanded_mem_cell_le_fst hf hw hm hk hacc hh hwh le_rfl ht
      have hj' : (state P k H τ b j).evals.length < n := hj
      have hjL : j ≤ L := by
        by_contra hcon
        have := length_evals_mono P k H τ b (show L ≤ j by omega)
        omega
      refine ⟨a, ?_, hx, hha⟩
      rw [expanded_eq, mem_filter] at ha ⊢
      obtain ⟨ha1, c, hc⟩ := ha
      exact ⟨tree_mono P k H τ b hjL ha1, c, tree_mono P k H τ b hjL hc⟩
  obtain ⟨a, ha, hx, hha⟩ := hopt
  -- The returned point is the center of the expanded node of largest average.
  have hr : τ.argmax (expanded (state P k H τ b L).tree)
      (fun a ↦ mean P (state P k H τ b L).evals y (point P a)) ∈
        expanded (state P k H τ b L).tree := τ.argmax_mem hne _
  have hra := τ.le_argmax (fun a ↦ mean P (state P k H τ b L).evals y (point P a)) ha
  have h1 := abs_le.1 (hexpL a ha)
  have h2 := abs_le.1 (hexpL _ hr)
  have hfa : f xstar - w h ≤ f (point P a) := by
    have h₁ := (hf (point P a)).2
    have h₂ : ℓ (point P a) xstar ≤ w a.1 := hw.2.2 a.1 a.2 xstar hx
    linarith [hw_anti hha]
  rw [hxr, loss_eq_max_sub hmax]
  linarith

section Loss

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

open Classical in
/-- **Loss of StoSOO.** Let `(X_{h,i}, x_{h,i})` be a hierarchical partition `P` of a set `X` with
branching factor `K`, let `ℓ` be a semi-metric on `X`, and let `f : X → ℝ` be locally smooth around
a maximizer with respect to `ℓ` (`IsLocallySmoothAroundMax`). Let `w` bound the diameters of the
cells (`BoundsDiameters`), let the cells be well shaped for `ℓ` and `w` with constant `ν`
(`WellShaped`), and let `d ≥ 0` and `C > 0` satisfy the `ν/3`-near-optimality condition up to
`3 w 0` for `f` (`NearOptimalityCondition`). Let `k`, `H`, `n` and `m` be integers with
`4 K H m ≤ k`, such that at most `m` nodes of depth at most `H - 1` have the same center, let `δ`
be a real number, `τ` a rule to break ties (`TieRule`), and `ε = (log (n k / δ) / (2 k)) ^ (1/2)`
(`eps`). Let `μ` be a probability measure on a measurable space `Ω`, and let `Z x u ω ∈ [0, 1]`,
for `x ∈ X`, `u ∈ ℕ` and `ω ∈ Ω`, be reward stacks such that the rewards `Z x u` with `x ∈ P_H`
(the centers of the nodes of depth at most `H`) and `u < k` are measurable, independent
(`iIndepFun`) and of mean `f x`. For each `ω`, let the rewards `y ω` read the stacks
(`ReadsStacks`), and let `acts ω` and `x(n)(ω)` be a run of StoSOO (`IsRun`) with the rewards
`y ω`, the parameters `k`, `H`, `n` and `δ` and the rule `τ`. Then the least integer `h(n) ≥ 0`
with `n ≤ 4 C k H ∑_{l=0}^{h(n)} (w l + 2 ε) ^ (-d)` exists, and with probability at least
`1 - 2δ` the returned point `x(n)` has loss (`loss`) at most `2 ε + w h` for `h = 0` and for
every integer `h` with `1 ≤ h ≤ H`, `h + 1 ≤ h(n)` and `2 ε (K H m) ^ (1/2) ≤ w h`. The
probability is `μ.real`, the outer measure for a set not known to be measurable, and the powers
are real powers.

The sources' statement is corrected here. The 2013 paper's Theorem 1 (p. 23) reads: "Assume that
Assumptions A1-2 hold. Let d be the ν/3-near-optimality dimension and C be the corresponding
constant. Then the loss of StoSOO run with parameters k, h_max, and δ > 0, after n iterations is
bounded, with probability 1 − δ, as: R_n ≤ 2ε + w(min(h(n) − 1, h_ε, h_max)) where ε =
√(log(nk/δ)/(2k)) and h(n) is the smallest h ∈ N, such that: C(k + 1)h_max ∑_{l=0}^{h} (w(l) +
2ε)^{−d} ≥ n.", with "h_ε = arg min{h ∈ N : w(h + 1) < ε}" ((8), p. 23). The monograph's Theorem 4.6
(HAL version hal-00747575v5, Section 4.2.1, p. 80), for an "ε-optimistic" SOO after "m ε-positively
perturbed evaluations of f", reads: "Let d be the ν/2-near-optimality dimension and h(m) be the
smallest integer h such that C h_max(m) ∑_{l=0}^{h} (δ(l) + ε)^{−d} ≥ m. (4.4) Then the loss of
ε-optimistic SOO is bounded as r_m ≤ ε + δ(min(h(m) − 1, h_max(m), h_ε)). (4.5)", with "h_ε ≝ min{h
≥ 0, s.t. δ(h + 1) < ε}" (p. 79), and the monograph applies it to StoSOO through its reduction to an
ε-optimistic SOO with the budget of expansions "m = n/k" (pp. 78–79). The count `C(k + 1)h_max ∑_l`
comes from the 2013 paper's depth lemma (its Lemma 2), and the budget `n/k` from the monograph's
expansion estimate. The 2013 depth lemma and the monograph's `n/k` expansion estimate fail for
StoSOO, so these arguments do not establish the published StoSOO loss guarantee. This does not
refute Theorem 4.6 on its own inputs, `m` perturbed evaluations of an ε-optimistic SOO, and the
failure of the count of the 2013 Lemma 2 invalidates the derivation of Theorem 1, not necessarily
its final inequality. That derivation has a second gap (p. 24): for the deepest expanded node
`(h, j)` and the expanded node `(h*_n, i*)` of the optimal branch, it says: "As ◦[h, j] was
expanded, the true value of its representative point and the representative point of ◦[h*_n, i*] is
in the event ξ at most 2ε away", and concludes "f(x_{h,j}) ≥ f(x_{h*_n,i*}) − 2ε". The event bounds
the distance between each average and the value at its own center only. The expansion rule of
Algorithm 1 (p. 21) compares the b-value of `(h, j)` only with those of the leaves of its own depth
and with `b_max`, which is `−∞` at the start of each sweep and then the b-value of the node last
expanded in the sweep, and Algorithm 1 returns the point of largest average among the deepest
expanded nodes only (p. 21). So the averages of the two nodes are not compared. The corrected depth
lemma (`IsRun.exists_expanded_mem_cell_le_fst`) needs strictly more than
`2 (k + H) + 2 k H ∑_{l=1}^{h} |I_l|` evaluations, where `I_l` is the set of the cells of depth `l`
whose centers are `3 w l`-optimal, and it needs `w h ≥ 2 ε (K H m) ^ (1/2)`, with `4 K H m ≤ k`. For
`1 ≤ h ≤ h_ε`, the depths that Theorem 1 admits, the minimality of `h_ε` gives `w h ≥ ε`, the
condition that the threshold `2 ε (K H m) ^ (1/2)` replaces. The probability `1 − δ` is that of the
2013 paper's Lemma 1, for rewards with `|r_t| ≤ 1`. Here the rewards are in `[0, 1]`, and the event
of the concentration of the estimates has probability at least `1 - 2δ` (`measureReal_accurate_ge`):
at the width `(log (n k / δ) / (2 u)) ^ (1/2)`, Hoeffding's inequality bounds the probability that
an average of `u` rewards in an interval of length `1` is off by more than the width by
`2 δ / (n k)`, the factor `2` coming from the two sides. For rewards in an interval of length `2`,
as `|r_t| ≤ 1` allows, the exponent of Hoeffding's bound is divided by `4`, so the same width gives
only `2 (δ / (n k)) ^ (1/4)`. Here the count is `4 C k H ∑_{l=0}^{h} (w l + 2 ε) ^ (-d)`, which
bounds the corrected one by the near-optimality condition (`card_nearOptimalCells_le`), the
threshold is `2 ε (K H m) ^ (1/2)`, the probability is `1 - 2δ`, and the depth is a constant `H`, as
in StoSOO here. The returned point is the center of the expanded node of largest average among all
the expanded nodes, as in the monograph, so that its average is compared with that of the expanded
node of the optimal branch; the hypothesis on `d` and `C` is the local near-optimality condition,
which the `ν/3`-near-optimality dimension of the 2013 paper implies, and the bound is stated for
every admissible `h`, so that `w(-1)` does not arise when `h(n) = 0`.

The sources' form follows by taking `h = max {0, min (h(n) - 1, h_ε, H)}`, where `h_ε` is the
least `h ≥ 0` with `w (h + 1) < 2 ε (K H m) ^ (1/2)`, when there is one; when there is none, `h_ε`
is dropped from the minimum. The bound holds for every rule to break ties, for every real `ν`,
while the sources take `ν > 0`, and for every `ℓ`, `w`, `d` and `C` that satisfy the hypotheses,
which StoSOO does not use. A run has `H ≥ 1` (`IsRun.one_le_maxDepth`). In Lean, `hf` is the
local smoothness, `hm` says that for every `x` at most `m` nodes `a` of `nodesUpTo K (H - 1)` have
`point P a = x`, `hmeas`, `hindep` and `hmean` are the hypotheses on the stacks with
`centersUpTo P H` for `P_H` and `Fin k` for the counts `u < k`, `hy` and `hrun` give the rewards
and the runs, and `h(n)` is the least element of a set of natural numbers (`IsLeast`). -/
theorem measureReal_loss_le_ge (P : HierarchicalPartition X K) {ℓ : SemiMetric X} {f : X → ℝ}
    (hf : IsLocallySmoothAroundMax ℓ f) {w : ℕ → ℝ} (hw : P.BoundsDiameters ℓ w) {ν d C : ℝ}
    (hshape : P.WellShaped ℓ w ν) (hcond : NearOptimalityCondition ℓ f (ν / 3) (3 * w 0) d C)
    (hd : 0 ≤ d) (hC : 0 < C) {k H n m : ℕ} {δ : ℝ}
    (hm : ∀ x, ((nodesUpTo K (H - 1)).filter fun a ↦ point P a = x).card ≤ m)
    (hk : 4 * K * H * m ≤ k) (τ : TieRule K) {Z : X → ℕ → Ω → I}
    (hmeas : ∀ x ∈ centersUpTo P H, ∀ u < k, Measurable (Z x u))
    (hindep : ProbabilityTheory.iIndepFun (fun p : centersUpTo P H × Fin k ↦ Z p.1 p.2) μ)
    (hmean : ∀ x ∈ centersUpTo P H, ∀ u < k, ∫ ω, (Z x u ω : ℝ) ∂μ = f x)
    {y : Ω → ℕ → I} (hy : ∀ ω, ReadsStacks P k H n δ τ (fun x u ↦ Z x u ω) (y ω))
    {acts : Ω → List (Action K)} {xr : Ω → X}
    (hrun : ∀ ω, IsRun P k H n δ τ (y ω) (acts ω) (xr ω)) :
    ∃ hn, IsLeast {h : ℕ | (n : ℝ) ≤
        4 * C * k * H * ∑ l ∈ range (h + 1), Real.rpow (w l + 2 * eps k n δ) (-d)} hn ∧
      1 - 2 * δ ≤ μ.real {ω | ∀ h ≤ H,
        (h = 0 ∨ (h + 1 ≤ hn ∧ 2 * eps k n δ * Real.rpow (K * H * m) (1 / 2) ≤ w h)) →
          loss f (xr ω) ≤ 2 * eps k n δ + w h} := by
  obtain ⟨xstar, hxs⟩ := hf
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure μ
  obtain ⟨hk1, -, -, hδ0, -⟩ := isRun_iff.1 (hrun ω₀)
  have hH := (hrun ω₀).one_le_maxDepth
  -- `h(n)` exists: every term of the sum is at least `(w 0 + 2 ε) ^ (-d) > 0`.
  have hε : 0 ≤ eps k n δ := width_nonneg _ _ _ _
  have hw_anti : Antitone w := antitone_nat_of_succ_le hw.2.1
  have hterm : ∀ l, Real.rpow (w 0 + 2 * eps k n δ) (-d) ≤
      Real.rpow (w l + 2 * eps k n δ) (-d) := fun l ↦
    Real.rpow_le_rpow_of_nonpos (by linarith [hw.1 l]) (by linarith [hw_anti (Nat.zero_le l)])
      (by linarith)
  have hpos0 : 0 < Real.rpow (w 0 + 2 * eps k n δ) (-d) :=
    Real.rpow_pos_of_pos (by linarith [hw.1 0]) _
  have hkH : (0 : ℝ) < 4 * C * k * H := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have : (1 : ℝ) ≤ H := by exact_mod_cast hH
    positivity
  have hne : {h : ℕ | (n : ℝ) ≤
      4 * C * k * H * ∑ l ∈ range (h + 1), Real.rpow (w l + 2 * eps k n δ) (-d)}.Nonempty := by
    obtain ⟨h, hh⟩ :=
      exists_nat_ge ((n : ℝ) / (4 * C * k * H * Real.rpow (w 0 + 2 * eps k n δ) (-d)))
    refine ⟨h, ?_⟩
    have hsum : ((h : ℝ) + 1) * Real.rpow (w 0 + 2 * eps k n δ) (-d) ≤
        ∑ l ∈ range (h + 1), Real.rpow (w l + 2 * eps k n δ) (-d) := by
      have := Finset.sum_le_sum (s := range (h + 1)) fun l _ ↦ hterm l
      simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using this
    have hpos : 0 < 4 * C * k * H * Real.rpow (w 0 + 2 * eps k n δ) (-d) := mul_pos hkH hpos0
    have hn : (n : ℝ) ≤ h * (4 * C * k * H * Real.rpow (w 0 + 2 * eps k n δ) (-d)) :=
      (div_le_iff₀ hpos).1 hh
    change (n : ℝ) ≤ 4 * C * k * H * _
    have h1 := mul_le_mul_of_nonneg_left hsum hkH.le
    nlinarith
  obtain ⟨hn, hleast⟩ : ∃ hn, IsLeast {h : ℕ | (n : ℝ) ≤
      4 * C * k * H * ∑ l ∈ range (h + 1), Real.rpow (w l + 2 * eps k n δ) (-d)} hn :=
    ⟨Nat.find hne, hne.isLeast_natFind⟩
  refine ⟨hn, hleast, (measureReal_accurate_ge P τ hmeas hindep hmean hδ0 hy).trans
    (measureReal_mono fun ω hω ↦ ?_)⟩
  intro h hh hwh
  refine (hrun ω).loss_le_of_accurate hxs hw hshape hcond hd hC hm hk hω hh
    (hwh.imp_right fun ⟨hhn, hwh⟩ ↦ ⟨lt_of_not_ge fun hmem ↦ ?_, hwh⟩)
  have := hleast.2 hmem
  omega

end Loss

end StoSOO

end Cslib.MachineLearning.OptimisticOptimization
