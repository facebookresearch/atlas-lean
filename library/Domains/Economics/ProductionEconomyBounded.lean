/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.ProductionEconomyWalrasianEquilibrium
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Order.Filter.Extr
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Boundedness of feasible allocations in a production economy

We prove that the feasible set of a production economy is bounded when consumption sets are
nonempty, closed, convex subsets of the nonnegative orthant, production sets are nonempty, closed
and convex, and some strictly positive price vector admits a nonempty bounded set of profit
maximizers in every production set.

## References

* [A. Jofré, R. T. Rockafellar and R. J-B. Wets, *Variational inequalities and economic
  equilibrium* (Section 4, p. 40; Section 5, Theorem 2, p. 42)][jofre2007variationalinequalities]
  (not read; unverified).
-/

@[expose] public section

namespace WantedExt.Economics.ProductionEconomyBoundedWanted

open Filter Topology
open scoped BigOperators
open ProductionEconomyWalrasianEquilibriumWanted

/-- **The production economy is bounded.** Jofré, Rockafellar and Wets state that, for a production
economy with `I > 0` consumers, `J` producers and `K` goods, the set of feasible allocations is
bounded under the following conditions. Each consumption set is nonempty, closed and convex and
lies in the nonnegative orthant, and each production set is nonempty, closed and convex. There is
a price vector `p` with every coordinate strictly positive such that, for each producer `j`, the
set of profit maximizers of `p ⬝ᵥ y` over `E.Y j` is nonempty and bounded.

Source: [A. Jofré, R. T. Rockafellar and R. J-B. Wets, *Variational inequalities and economic
equilibrium* (Section 4, Assumptions (A1), (A4) and (A5), p. 40; Section 5, Theorem 2,
p. 42)][jofre2007variationalinequalities] (not read; unverified). The recession-cone compactness
contradiction proof is derived here. -/
public theorem isBounded_of_boundedProfitMaximizers {I J K : ℕ}
    (E : ProductionEconomy I J K)
    (hX : ∀ i, (E.X i).Nonempty ∧ IsClosed (E.X i) ∧ Convex ℝ (E.X i) ∧
      E.X i ⊆ Set.Ici 0)
    (hY : ∀ j, (E.Y j).Nonempty ∧ IsClosed (E.Y j) ∧ Convex ℝ (E.Y j))
    (hPrice : ∃ p : Fin K → ℝ, (∀ k, 0 < p k) ∧ ∀ j,
      let maximizers : Set (Fin K → ℝ) :=
        {y ∈ E.Y j | IsMaxOn (fun w => p ⬝ᵥ w) (E.Y j) y}
      maximizers.Nonempty ∧ Bornology.IsBounded maximizers) :
    (walrasianEquilibriumSpecification I J K E).IsBounded := by
  change Bornology.IsBounded (feasibleSet E)
  by_contra hnot
  obtain ⟨p, hp, hmax⟩ := hPrice
  have hy₀_ex (j : Fin J) :
      ∃ y ∈ E.Y j, IsMaxOn (fun w => p ⬝ᵥ w) (E.Y j) y := (hmax j).1
  choose y₀ hy₀_mem hy₀_max using hy₀_ex
  have hM_ex (j : Fin J) : ∃ M : ℝ,
      {y ∈ E.Y j | IsMaxOn (fun w => p ⬝ᵥ w) (E.Y j) y} ⊆ Metric.closedBall 0 M :=
    Metric.isBounded_iff_subset_closedBall 0 |>.mp (hmax j).2
  choose M hM using hM_ex
  have hseq_ex (n : ℕ) :
      ∃ q ∈ feasibleSet E, (n : ℝ) + 1 < ‖q‖ := by
    by_contra hball
    push Not at hball
    exact hnot ((Metric.isBounded_iff_subset_closedBall 0).mpr
      ⟨(n : ℝ) + 1, fun q hq => by simpa [Metric.mem_closedBall] using hball q hq⟩)
  choose q hq_feas hq_norm using hseq_ex
  let u (n : ℕ) : (Fin I → Fin K → ℝ) × (Fin J → Fin K → ℝ) :=
    (‖q n‖)⁻¹ • q n
  have hq_pos (n : ℕ) : 0 < ‖q n‖ := by linarith [hq_norm n, Nat.cast_nonneg (α := ℝ) n]
  have hu_sphere (n : ℕ) : u n ∈ Metric.sphere (0 : _) 1 := by
    simp [u, norm_smul, (hq_pos n).ne']
  obtain ⟨d, hd_sphere, φ, hφ_mono, hφ_tend⟩ :=
    (isCompact_sphere (0 : (Fin I → Fin K → ℝ) × (Fin J → Fin K → ℝ)) 1).tendsto_subseq
      hu_sphere
  have hd_norm : ‖d‖ = 1 := by simpa [Metric.mem_sphere] using hd_sphere
  have hnorm_atTop : Tendsto (fun n => ‖q (φ n)‖) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) (tendsto_natCast_atTop_atTop (R := ℝ))
    have hle : (n : ℝ) ≤ (φ n : ℝ) := by exact_mod_cast hφ_mono.id_le n
    linarith [hq_norm (φ n)]
  have hinv_zero : Tendsto (fun n => (‖q (φ n)‖)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hnorm_atTop
  have hdx_tend (i : Fin I) (k : Fin K) :
      Tendsto (fun n => (u (φ n)).1 i k) atTop (𝓝 (d.1 i k)) :=
    ((continuous_apply k).comp
      ((continuous_apply i).comp
        (continuous_fst (X := Fin I → Fin K → ℝ) (Y := Fin J → Fin K → ℝ)))).tendsto d
      |>.comp hφ_tend
  have hdy_tend (j : Fin J) :
      Tendsto (fun n => (u (φ n)).2 j) atTop (𝓝 (d.2 j)) :=
    ((continuous_apply j).comp continuous_snd).tendsto d |>.comp hφ_tend
  have hdy_k_tend (j : Fin J) (k : Fin K) :
      Tendsto (fun n => (u (φ n)).2 j k) atTop (𝓝 (d.2 j k)) :=
    (continuous_apply k).tendsto (d.2 j) |>.comp (hdy_tend j)
  have hdx_nonneg (i : Fin I) (k : Fin K) : 0 ≤ d.1 i k := by
    refine ge_of_tendsto (hdx_tend i k) (Eventually.of_forall fun n => ?_)
    have hxi : 0 ≤ (q (φ n)).1 i k := (hX i).2.2.2 ((hq_feas (φ n)).1 i) k
    change 0 ≤ (‖q (φ n)‖)⁻¹ * (q (φ n)).1 i k
    exact mul_nonneg (inv_nonneg.mpr (hq_pos (φ n)).le) hxi
  have hrec (j : Fin J) (t : ℝ) (ht : 0 ≤ t) : y₀ j + t • d.2 j ∈ E.Y j := by
    let lam (n : ℕ) : ℝ := t * (‖q (φ n)‖)⁻¹
    have hlam_tend : Tendsto lam atTop (𝓝 0) := by
      simpa [lam] using hinv_zero.const_mul t
    have hlam_le : ∀ᶠ n in atTop, lam n ≤ 1 :=
      (tendsto_order.mp hlam_tend).2 1 zero_lt_one |>.mono fun n hn => hn.le
    have hseq_mem : ∀ᶠ n in atTop, (1 - lam n) • y₀ j + t • (u (φ n)).2 j ∈ E.Y j := by
      refine hlam_le.mono fun n hle => ?_
      have h0 : 0 ≤ lam n := mul_nonneg ht (inv_nonneg.mpr (hq_pos (φ n)).le)
      have hconv := (hY j).2.2 (hy₀_mem j) ((hq_feas (φ n)).2.1 j)
        (sub_nonneg.mpr hle) h0 (by ring)
      convert hconv using 1
      change (1 - lam n) • y₀ j + t • ((‖q (φ n)‖)⁻¹ • (q (φ n)).2 j) =
        (1 - lam n) • y₀ j + lam n • (q (φ n)).2 j
      rw [smul_smul]
    have hseq_tend : Tendsto (fun n => (1 - lam n) • y₀ j + t • (u (φ n)).2 j)
        atTop (𝓝 (y₀ j + t • d.2 j)) := by
      have h1 : Tendsto (fun n => (1 - lam n) • y₀ j)
          atTop (𝓝 (((1 : ℝ) - 0) • y₀ j)) :=
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hlam_tend).smul
          (tendsto_const_nhds (x := y₀ j))
      have h2 : Tendsto (fun n => t • (u (φ n)).2 j) atTop (𝓝 (t • d.2 j)) :=
        (hdy_tend j).const_smul t
      simpa using h1.add h2
    exact (hY j).2.1.mem_of_tendsto hseq_tend hseq_mem
  have hdy_dot_le (j : Fin J) : p ⬝ᵥ d.2 j ≤ 0 := by
    have hmem : y₀ j + d.2 j ∈ E.Y j := by simpa using hrec j 1 zero_le_one
    have hle : p ⬝ᵥ (y₀ j + d.2 j) ≤ p ⬝ᵥ y₀ j := hy₀_max j hmem
    rw [dotProduct_add] at hle
    linarith
  have hdy_zero (j : Fin J) (hd0 : p ⬝ᵥ d.2 j = 0) : d.2 j = 0 := by
    by_contra hne
    have hpos : 0 < ‖d.2 j‖ := norm_pos_iff.mpr hne
    let B : ℝ := max (M j + ‖y₀ j‖) 0
    let t : ℝ := (B + 1) / ‖d.2 j‖
    have ht_nonneg : 0 ≤ t := div_nonneg (by positivity) hpos.le
    have hmemY : y₀ j + t • d.2 j ∈ E.Y j := hrec j t ht_nonneg
    have hmax_pt : IsMaxOn (fun w => p ⬝ᵥ w) (E.Y j) (y₀ j + t • d.2 j) := by
      intro w hw
      have := hy₀_max j hw
      change p ⬝ᵥ w ≤ p ⬝ᵥ (y₀ j + t • d.2 j)
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hd0, mul_zero, add_zero]
      exact this
    have hnorm_le : ‖y₀ j + t • d.2 j‖ ≤ M j := by
      simpa [Metric.mem_closedBall] using hM j ⟨hmemY, hmax_pt⟩
    have htri : ‖t • d.2 j‖ ≤ ‖y₀ j + t • d.2 j‖ + ‖y₀ j‖ := by
      have := norm_sub_le (y₀ j + t • d.2 j) (y₀ j)
      simpa [add_sub_cancel_left] using this
    have htd : ‖t • d.2 j‖ = B + 1 := by
      rw [norm_smul, Real.norm_of_nonneg ht_nonneg, div_mul_cancel₀ _ hpos.ne']
    have hBM : M j + ‖y₀ j‖ ≤ B := le_max_left _ _
    linarith
  have hsum_le (k : Fin K) : ∑ i : Fin I, d.1 i k ≤ ∑ j : Fin J, d.2 j k := by
    have htsum {ι : Type} (s : Finset ι) (f : ι → ℕ → ℝ) (g : ι → ℝ)
        (hf : ∀ a ∈ s, Tendsto (f a) atTop (𝓝 (g a))) :
        Tendsto (fun n => ∑ a ∈ s, f a n) atTop (𝓝 (∑ a ∈ s, g a)) := by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simpa [Finset.sum_insert ha] using
          (hf a (Finset.mem_insert_self a s)).add
            (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))
    have hL : Tendsto (fun n => ∑ i : Fin I, (u (φ n)).1 i k)
        atTop (𝓝 (∑ i : Fin I, d.1 i k)) :=
      htsum Finset.univ (fun i n => (u (φ n)).1 i k) (fun i => d.1 i k)
        fun i _ => hdx_tend i k
    have hR : Tendsto (fun n => ∑ j : Fin J, (u (φ n)).2 j k +
        (‖q (φ n)‖)⁻¹ * ∑ i : Fin I, E.e i k)
        atTop (𝓝 (∑ j : Fin J, d.2 j k)) := by
      have h1 := htsum Finset.univ (fun j n => (u (φ n)).2 j k) (fun j => d.2 j k)
        fun j _ => hdy_k_tend j k
      have h2 := hinv_zero.mul_const (∑ i : Fin I, E.e i k)
      simpa using h1.add h2
    refine le_of_tendsto_of_tendsto hL hR (Eventually.of_forall fun n => ?_)
    have hf := (hq_feas (φ n)).2.2 k
    simp only [excessDemand, Pi.sub_apply, Finset.sum_apply, Pi.zero_apply] at hf
    have hinv_nn : 0 ≤ (‖q (φ n)‖)⁻¹ := inv_nonneg.mpr (hq_pos (φ n)).le
    have hmul := mul_le_mul_of_nonneg_left hf hinv_nn
    rw [mul_zero] at hmul
    have hlhs : (‖q (φ n)‖)⁻¹ * (∑ i : Fin I, (q (φ n)).1 i k -
        ∑ j : Fin J, (q (φ n)).2 j k - ∑ i : Fin I, E.e i k) =
        ∑ i : Fin I, (u (φ n)).1 i k - (∑ j : Fin J, (u (φ n)).2 j k +
        (‖q (φ n)‖)⁻¹ * ∑ i : Fin I, E.e i k) := by
      simp only [u, mul_sub, Finset.mul_sum, Prod.smul_fst, Prod.smul_snd,
        Pi.smul_apply, smul_eq_mul]
      ring
    linarith
  have hsum_dx_nonneg : 0 ≤ ∑ i : Fin I, p ⬝ᵥ d.1 i :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ =>
      mul_nonneg (hp k).le (hdx_nonneg i k)
  have hsum_dy_nonpos : ∑ j : Fin J, p ⬝ᵥ d.2 j ≤ 0 :=
    Finset.sum_nonpos fun j _ => hdy_dot_le j
  have hsum_chain : ∑ i : Fin I, p ⬝ᵥ d.1 i ≤ ∑ j : Fin J, p ⬝ᵥ d.2 j := by
    have h1 : ∑ i : Fin I, p ⬝ᵥ d.1 i = ∑ k : Fin K, p k * ∑ i : Fin I, d.1 i k := by
      simp only [dotProduct, Finset.mul_sum]
      exact Finset.sum_comm
    have h2 : ∑ j : Fin J, p ⬝ᵥ d.2 j = ∑ k : Fin K, p k * ∑ j : Fin J, d.2 j k := by
      simp only [dotProduct, Finset.mul_sum]
      exact Finset.sum_comm
    rw [h1, h2]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hsum_le k) (hp k).le
  have hsum_dx_zero : ∑ i : Fin I, p ⬝ᵥ d.1 i = 0 := by linarith
  have hsum_dy_zero : ∑ j : Fin J, p ⬝ᵥ d.2 j = 0 := by linarith
  have hdx_eq_zero : d.1 = 0 := by
    funext i k
    have hi : p ⬝ᵥ d.1 i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i' _ => Finset.sum_nonneg fun k' _ =>
        mul_nonneg (hp k').le (hdx_nonneg i' k'))).mp hsum_dx_zero i (Finset.mem_univ i)
    have hk : p k * d.1 i k = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k' _ =>
        mul_nonneg (hp k').le (hdx_nonneg i k'))).mp hi k (Finset.mem_univ k)
    exact (mul_eq_zero.mp hk).resolve_left (hp k).ne'
  have hdy_eq_zero : d.2 = 0 := by
    funext j
    have hj : -(p ⬝ᵥ d.2 j) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ =>
        neg_nonneg.mpr (hdy_dot_le j'))).mp (by
          rw [Finset.sum_neg_distrib, hsum_dy_zero, neg_zero]) j (Finset.mem_univ j)
    exact hdy_zero j (by linarith)
  have hd_eq_zero : d = 0 := Prod.ext hdx_eq_zero hdy_eq_zero
  rw [hd_eq_zero, norm_zero] at hd_norm
  exact zero_ne_one hd_norm

end WantedExt.Economics.ProductionEconomyBoundedWanted
