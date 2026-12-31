/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.WeightedAnalyticCenter
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Complementarity for self-dual weighted analytic centers

The first block of products accounts for the entire pairing of a feasible point
with its dual slack. Each remaining product is nonnegative, so each must vanish.
-/

open Matrix Finset

namespace Domains.Economics

/-- **Complementarity at a self-dual weighted analytic center.** Let `A` be a real
`m × n` matrix of full row rank and let `1 ≤ ℓ ≤ m`. Suppose `A x` has ones in its
first `ℓ` entries and zeros elsewhere. Let `s = Aᵀ y` with `x` and `s` nonnegative.
If `s j * x j = y j` on the first `ℓ` coordinates, then `s j * x j = 0` on all
remaining coordinates. Thus `(x, y, s)` belongs to the set of self-dual weighted
analytic centers. The first block uses the zero-based indices `j < ℓ`.

Source: [Y. Ye, *A Path to the Arrow-Debreu Competitive Market Equilibrium*
(manuscript revised July 15, 2005, §3.1, (16)–(17), p. 15, and the calculation
before Corollary 3 and system (18), p. 18)][ye2005arrowDebreu]. -/
public theorem selfDualWeightedAnalyticCenter_of_partial_complementarity
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (hA : A.rank = m)
    (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (hlm : ℓ ≤ m) (x : Fin n → ℝ) (y : Fin m → ℝ) (s : Fin n → ℝ)
    (hlead : ∀ (j : Fin n) (hj : j.val < ℓ), s j * x j = y ⟨j.val, hj.trans_le hlm⟩)
    (hdual : s = Aᵀ *ᵥ y)
    (hprimal : A *ᵥ x = fun i : Fin m => if i.val < ℓ then (1 : ℝ) else 0)
    (hx : 0 ≤ x) (hs : 0 ≤ s) :
    (∀ j : Fin n, ℓ ≤ j.val → s j * x j = 0) ∧
      (x, y, s) ∈ (weightedAnalyticCenter A hA ℓ hℓ hlm).1.2 := by
  have hmn : m ≤ n := hA.symm.trans_le A.rank_le_width
  let cols := univ.filter (fun j : Fin n => j.val < ℓ)
  let rows := univ.filter (fun i : Fin m => i.val < ℓ)
  let tail := univ.filter (fun j : Fin n => ¬ j.val < ℓ)
  -- Match just the leading coordinates, since the two ambient dimensions may differ.
  have hfirst : (∑ j ∈ cols, s j * x j) = ∑ i ∈ rows, y i := by
    have ltℓ (j : Fin n) (hj : j ∈ cols) : j.val < ℓ := (mem_filter.mp hj).2
    refine sum_bij (fun j hj => (⟨j.val, (ltℓ j hj).trans_le hlm⟩ : Fin m)) ?_ ?_ ?_ ?_
    · intro j hj
      exact mem_filter.mpr ⟨mem_univ _, ltℓ j hj⟩
    · intro j _ k _ he
      exact Fin.ext (congrArg (fun i : Fin m => i.val) he)
    · intro i hi
      have hi' : i.val < ℓ := (mem_filter.mp hi).2
      let j : Fin n := ⟨i.val, i.isLt.trans_le hmn⟩
      have hj : j ∈ cols := mem_filter.mpr ⟨mem_univ _, hi'⟩
      exact ⟨j, hj, Fin.ext rfl⟩
    · intro j hj
      exact hlead j (ltℓ j hj)
  have htotal : (∑ j, s j * x j) = ∑ i ∈ rows, y i := by
    change s ⬝ᵥ x = _
    rw [hdual, mulVec_transpose, ← dotProduct_mulVec, hprimal]
    dsimp only [dotProduct, rows]
    rw [sum_filter]
    refine sum_congr rfl ?_
    intro i _
    by_cases hi : i.val < ℓ <;> simp [hi]
  have hsplit : (∑ j ∈ cols, s j * x j) + (∑ j ∈ tail, s j * x j) = ∑ j, s j * x j :=
    sum_filter_add_sum_filter_not univ (fun j : Fin n => j.val < ℓ) (fun j => s j * x j)
  rw [hfirst, htotal] at hsplit
  have hzero : (∑ j ∈ tail, s j * x j) = 0 :=
    add_left_cancel (hsplit.trans (add_zero _).symm)
  have hcomp (j : Fin n) (hj : ℓ ≤ j.val) : s j * x j = 0 :=
    (sum_eq_zero_iff_of_nonneg (s := tail) (f := fun k => s k * x k)
      (fun k _ => mul_nonneg (hs k) (hx k))).mp hzero j
        (mem_filter.mpr ⟨mem_univ _, not_lt.mpr hj⟩)
  exact ⟨hcomp, ((weightedAnalyticCenter A hA ℓ hℓ hlm).2.2 x y s).mpr
    ⟨hlead, hcomp, hdual, hprimal, hx, hs⟩⟩

end Domains.Economics
