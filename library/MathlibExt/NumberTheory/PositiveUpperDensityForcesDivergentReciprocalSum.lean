/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic

/-!
# An upper natural density criterion for divergence

If the reciprocals were summable, they would dominate all the normalized initial-interval
counts term by term. For a fixed integer each contribution goes to zero, so dominated
convergence would force the densities themselves, not merely the lower density, to go to zero.
-/

namespace MathlibExt.NumberTheory
open Filter Topology Finset

/-- **Positive upper natural density forces divergence of the reciprocal sum.**
Let $S\subseteq\mathbb N$. If $\limsup_{N\to\infty}|S\cap[1,N]|/N>0$, then
$\sum_{n\in S,\ n\ge 1}1/n$ diverges. Membership of zero affects neither expression. No
natural density is assumed to exist.

Source: Pete L. Clark, *Number Theory: A Contemporary Introduction*, Chapter 10, §4,
Example 6, p. 142. The proof is left as an exercise and is derived here.
<https://web.archive.org/web/20210407160157id_/http://alpha.math.uga.edu/~pete/4400FULL2018.pdf>. -/
public theorem positive_upper_density_forces_divergent_reciprocal_sum (S : Set ℕ) :
    let d (N : ℕ) := (((S ∩ Set.Icc 1 N).ncard : ℝ) / N)
    0 < limsup d atTop → ¬ Summable (fun n : ℕ ↦ S.indicator (fun k ↦ (k : ℝ)⁻¹) n) := by
  classical
  intro d pos hs
  let f (N n : ℕ) : ℝ := if n ∈ S ∧ 1 ≤ n ∧ n ≤ N then (N : ℝ)⁻¹ else 0
  have point (n : ℕ) : Tendsto (f · n) atTop (𝓝 0) := by
    by_cases h : n ∈ S ∧ 1 ≤ n
    · apply tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop |>.congr'
      filter_upwards [eventually_ge_atTop n] with N hN; simp [f,h.1,h.2,hN]
    · have eq : (f · n) = fun _ ↦ 0 := by funext N; simp only [f]; split_ifs <;> tauto
      rw [eq]; exact tendsto_const_nhds
  have H := tendsto_tsum_of_dominated_convergence (g := fun _ : ℕ ↦ (0 : ℝ)) hs point
    (Eventually.of_forall (fun N n ↦ by
      by_cases hn : n ∈ S
      · simp only [Set.indicator_of_mem hn, f]; split_ifs with h
        · rw [Real.norm_of_nonneg (by positivity)]
          apply inv_anti₀ (by exact_mod_cast h.2.1 : (0:ℝ)<n)
          exact_mod_cast h.2.2
        · simp
      · simp [f,hn]))
  have sum (N : ℕ) : ∑' n, f N n = d N := by
    let A := (Icc 1 N).filter (· ∈ S)
    have hA : (A : Set ℕ) = S ∩ Set.Icc 1 N := by
      ext n; simp only [A,mem_coe,mem_filter,Finset.mem_Icc,Set.mem_inter_iff,
        Set.mem_Icc]; tauto
    rw [tsum_eq_sum (s := A) (fun n hn ↦ by
      apply ite_eq_right; intro h; exact hn (mem_filter.mpr ⟨Finset.mem_Icc.mpr h.2,h.1⟩))]
    change _=((S ∩ Set.Icc 1 N).ncard:ℝ)/N; rw [← hA, Set.ncard_coe_finset]
    calc ∑ n ∈ A, f N n = ∑ _ ∈ A, (N:ℝ)⁻¹ := by
           apply sum_congr rfl; intro n hn; simp only [A,mem_filter,mem_Icc] at hn
           simp [f,hn.1.1,hn.1.2,hn.2]
         _ = _ := by simp [div_eq_mul_inv]
  simp only [sum,tsum_zero] at H; exact (not_lt_of_ge (le_of_eq H.limsup_eq)) pos

end MathlibExt.NumberTheory
