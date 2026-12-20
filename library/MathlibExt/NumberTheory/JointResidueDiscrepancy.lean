/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Quantitative joint equidistribution of residues
-/

namespace ZMod
open Finset

private lemma completeBlock {q : ℕ} [NeZero q] {E : Type*} [AddCommMonoid E] (g : ZMod q → E) :
    (∑ i ∈ range q, g (i : ZMod q)) = ∑ a, g a := by
  rw [← Fin.sum_univ_eq_sum_range]
  have hv (i : Fin q) : finEquiv q i = (i.val : ZMod q) := by
    cases q with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ m => exact (ZMod.natCast_zmod_val (n := m+1) i).symm
  simp_rw [← hv]; exact Equiv.sum_comp (finEquiv q).toEquiv g

private lemma oneMod {q : ℕ} [NeZero q] (g : ZMod q → ℂ) (N : ℕ) :
    ‖(∑ i ∈ range N, g (i : ZMod q)) - ((N : ℝ)/q) • ∑ a, g a‖ ≤ 2 * ∑ a, ‖g a‖ := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    by_cases h : N < q
    · apply (norm_sub_le ..).trans
      have hsmall : ‖∑ i ∈ range N, g (i : ZMod q)‖ ≤ ∑ a, ‖g a‖ := by
        rw [← completeBlock fun a => ‖g a‖]
        exact (norm_sum_le ..).trans (sum_le_sum_of_subset_of_nonneg (range_mono h.le)
          (fun _ _ _ => norm_nonneg _))
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have hw : (N : ℝ)/q ≤ 1 := (div_le_one hq).mpr (by exact_mod_cast h.le)
      have hs := mul_le_mul_of_nonneg_right hw (norm_nonneg (∑ a, g a))
      linarith [norm_sum_le univ (fun a => g a)]
    · let k := N-q
      have he : N = q+k := by dsimp [k]; omega
      have H := ih k (by dsimp [k]; have := NeZero.pos q; omega)
      rw [he, sum_range_add, completeBlock]
      simp only [Nat.cast_add, ZMod.natCast_self, zero_add]
      rw [add_div, div_self hq.ne', add_smul, one_smul, add_sub_add_left_eq_sub]
      exact H

/-- **Uniform joint residue discrepancy.** Let the positive moduli $q_i$ be pairwise coprime
and $Q=\prod_i q_i$. For every complex function $f$ on the product of the residue rings, the
sum of $f((n\bmod q_i)_i)$ for $1\le n\le N$ differs from $(N/Q)\sum_x f(x)$ by at most
$2\sum_x|f(x)|$. Dividing by $N>0$ gives the empirical expectation bound.

Source: E. Kowalski, [*An introduction to probabilistic number theory*](https://people.math.ethz.ch/~kowalski/probabilistic-number-theory.pdf), 10 May 2021, §1.3, Proposition 1.3.7, (1.5), p. 12. -/
public theorem joint_residue_discrepancy {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι → ℕ)
    [∀ i, NeZero (q i)] (hc : Pairwise (fun i j => (q i).Coprime (q j)))
    (f : (∀ i, ZMod (q i)) → ℂ) (N : ℕ) :
    ‖(∑ j ∈ range N, f (fun i => ((j + 1 : ℕ) : ZMod (q i)))) -
      ((N : ℝ) / (∏ i, q i : ℕ)) • ∑ x, f x‖ ≤ 2 * ∑ x, ‖f x‖ := by
  classical
  let Q := ∏ i, q i
  have : NeZero Q := ⟨prod_ne_zero_iff.mpr fun i _ => NeZero.ne (q i)⟩
  let e := (Equiv.addRight (1 : ZMod Q)).trans (prodEquivPi q hc).toEquiv
  have H := oneMod (fun t => f (e t)) N
  rw [Equiv.sum_comp e f, Equiv.sum_comp e (fun x => ‖f x‖)] at H
  convert H using 3
  apply sum_congr rfl; intro j _; congr 1; funext i
  change ((j+1 : ℕ) : ZMod (q i)) = prodEquivPi q hc ((j : ZMod Q)+1) i
  rw [prodEquivPi_apply, map_add, map_natCast, map_one, Nat.cast_add, Nat.cast_one]

end ZMod
