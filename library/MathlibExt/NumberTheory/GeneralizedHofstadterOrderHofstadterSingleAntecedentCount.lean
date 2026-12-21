/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GeneralizedHofstadterOrder
public import Mathlib.SetTheory.Cardinal.Finite
import MathlibExt.NumberTheory.GeneralizedHofstadterOrderHofstadterLimits
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Count
import Mathlib.Order.Interval.Set.Nat

/-!
# Singleton fibres of generalized Hofstadter functions

For `k ≥ 1`, the fibre over zero is a singleton. For positive values `i + 1`, the fibre has the
length of the substitution of the letter at index `i`. Thus the non-singleton fibres
are counted by occurrences of the letter `k`.

The result cited below is numbered Proposition 6.5 (pp. 17–18) in the
[journal PDF](https://cs.uwaterloo.ca/journals/JIS/VOL29/Letouzey/letouzey3.pdf#page=17).
-/

open Filter Topology

namespace MetaMathlibExt

open Classical in
/-- **Values with exactly one preimage under a Hofstadter function.** Let $k \ge 1$, let
$\alpha > 0$ satisfy $\alpha^k + \alpha - 1 = 0$ and let $\beta > 0$ satisfy
$\beta^k - \beta^{k-1} - 1 = 0$. Write $f^j$ for the $j$-fold iterate of a function $f$ and let
$F_k$ be the generalized Hofstadter function. Let $\tau_k$ be the substitution on letters with
$\tau_k(k) = k\,1$ and $\tau_k(i) = i + 1$ for $1 \le i < k$, let $x_k$ be the infinite word fixed
by $\tau_k$ that is the limit of the words $\tau_k^m(k)$, write $x_k[0:n)$ for its prefix of
length $n$ and let $L_k(n) = |\tau_k(x_k[0:n))|$. Let $U_k(n)$ be the number of $j$ with
$0 \le j < n$ for which exactly one natural number $m$ satisfies $F_k(m) = j$. Then for every
$n \ge 1$, $U_k(n) = 2n - 1 - L_k(n - 1)$ and $U_k(n) = n - F_k^{k-1}(n - 1)$. Moreover
$U_k(n)/n \to 1 - \alpha^{k-1}$ as $n \to \infty$, and $1 - \alpha^{k-1} = 2 - \beta$.

Source: Pierre Letouzey, Shuo Li, and Wolfgang Steiner, *Pointwise Order of Generalized
Hofstadter Functions G, H, and Beyond*, Journal of Integer Sequences 29 (2026), Article 26.3.3,
Proposition 18 (`jis-2026-26.3.3-prop-18`). -/
public theorem hofstadter_single_antecedent_count {k : ℕ} (hk : 1 ≤ k) {α β : ℝ}
    (hα : 0 < α ∧ α ^ k + α - 1 = 0) (hβ : 0 < β ∧ β ^ k - β ^ (k - 1) - 1 = 0) :
    (∀ n, 0 < n →
      ((Finset.range n).filter fun j => Nat.card {m // hofstadterF k m = j} = 1).card =
          2 * n - 1 - hofL k (n - 1) ∧
        ((Finset.range n).filter fun j => Nat.card {m // hofstadterF k m = j} = 1).card =
          n - (hofstadterF k)^[k - 1] (n - 1)) ∧
      Tendsto (fun n : ℕ =>
          (((Finset.range n).filter fun j => Nat.card {m // hofstadterF k m = j} = 1).card : ℝ) /
            n) atTop (𝓝 (1 - α ^ (k - 1))) ∧
      1 - α ^ (k - 1) = 2 - β := by
  have hzero : Nat.card {m // hofstadterF k m = 0} = 1 := by
    have h : hofstadterF k ⁻¹' {0} = {0} := by
      ext m
      simpa only [Set.mem_preimage, Set.mem_singleton_iff, Function.iterate_one,
        show hofL k 0 = 0 from rfl, Nat.le_zero] using (hofstadterF_hofL_galoisInsertion hk 1).1 m 0
    change (hofstadterF k ⁻¹' {0}).ncard = 1
    rw [h, Set.ncard_singleton]
  have hsucc (i : ℕ) : Nat.card {m // hofstadterF k m = i + 1} = 1 ↔ ¬hofWord k i = k := by
    have hf := (hofstadterF_iterate_preimage_eq_Ioc hk 1).1 (i + 1) (Nat.succ_pos _)
    have hl := (hofL_iterate_basic hk 1).2.2.1 i
    simp only [Function.iterate_one, Nat.add_sub_cancel] at hf hl
    change (hofstadterF k ⁻¹' {i + 1}).ncard = 1 ↔ _
    rw [hf, Set.ncard_Ioc_nat, hl, Nat.add_sub_cancel_left]
    by_cases h : hofWord k i = k <;> simp [hofTauList, hofTau, h]
  -- Count the positive values by shifting the range, keeping zero separate.
  have hcount (n : ℕ) :
      ((Finset.range (n + 1)).filter fun j => Nat.card {m // hofstadterF k m = j} = 1).card +
        (hofstadterF k)^[k - 1] n = n + 1 := by
    rw [← Nat.count_eq_card_filter_range, Nat.count_succ', ite_eq_left hzero,
      Nat.count_eq_card_filter_range, (hofstadterF_iterate_eq_hofCount hk n).1, hofCount_eq_card]
    rw [Finset.filter_congr (fun i _ => hsucc i), add_comm, ← add_assoc,
      Finset.card_filter_add_card_filter_not, Finset.card_range]
  obtain ⟨hlim, _, _, _, hroot⟩ := hofstadter_limits hk (k - 1) hα hβ
  refine ⟨?_, ?_, by rw [hroot]; ring⟩
  · rintro (_ | n) hn
    · exact (lt_irrefl _ hn).elim
    rw [Nat.succ_sub_one, (hofL_eq_add_hofCount hk n).2]
    have := hcount n
    omega
  · apply (tendsto_add_atTop_iff_nat 1).mp
    have hr := hlim.mul (tendsto_natCast_div_add_atTop (1 : ℝ))
    rw [mul_one] at hr
    apply (tendsto_const_nhds.sub hr).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [div_mul_div_cancel₀ (by positivity : (n : ℝ) ≠ 0), one_sub_div (by positivity),
      Nat.cast_add, Nat.cast_one]
    congr 1
    exact (eq_sub_iff_add_eq.mpr (by exact_mod_cast hcount n)).symm

end MetaMathlibExt
