/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.ArcsinTaylorSeries
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open MathlibExt.Analysis.SpecialFunctions.ArcsinTaylorSeries Real Filter Finset
open scoped Topology

/-- **The endpoint mass of the arcsine series gives its exact uniform truncation error.**
Write $c_j=\binom{2j}{j}/(4^j(2j+1))$. These positive weights sum to $\pi/2$. On the
entire interval $[-1,1]$, arcsine is their absolutely convergent odd-power series. After
retaining indices $j<m$, the absolute error is at most $\sum_{j\ge m}c_j$, with equality
at $1$ and $-1$ for every $m$, including zero.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 5.18(c), p. 136, which asks to verify the arcsine expansion at
both endpoints, with the interior series in (5.9), p. 122. Endpoint summability, the total mass
of the normalized coefficients and a uniform truncation estimate on the closed interval are
proved here; no convergence rate for finite majorities is claimed. -/
theorem arcsine_endpoint_mass :
    let c := fun j : ℕ => centralBinomialCoeff j/(2*j+1:ℝ)
    let S := fun (m : ℕ) (t : ℝ) => ∑ j∈range m,c j*t^(2*j+1)
    HasSum c (π/2) ∧ (∀ t∈Set.Icc (-1:ℝ) 1, HasSum (fun j => c j*t^(2*j+1)) (arcsin t)) ∧
      ∀ m, let E := ∑' j,c (j+m)
        (∀ t∈Set.Icc (-1:ℝ) 1, |arcsin t-S m t|≤E) ∧
          |arcsin 1-S m 1|=E ∧ |arcsin (-1)-S m (-1)|=E := by
  intro c S
  have nn j : 0 ≤ c j := div_nonneg (centralBinomialCoeff_nonneg _) (by positivity)
  have inner {x : ℝ} (hx : x∈Set.Ioo (-1:ℝ) 1) : HasSum (fun j => c j*x^(2*j+1)) (arcsin x) := by
    have h := (summable_arcsinSeries_term (by rwa [Real.norm_eq_abs,abs_lt] : ‖x‖<1)).hasSum
    rw [← arcsinSeries_eq_arcsin hx]; dsimp only [arcsinSeries]; convert h using 1
    funext j; dsimp [c]; push_cast; ring
  have asc : ∀ᶠ x in 𝓝[<] (1:ℝ), x∈Set.Ioo (0:ℝ) 1 := by
    have gt0 := lt_mem_nhds (zero_lt_one : (0:ℝ)<1)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds gt0] with x h p using ⟨p,h⟩
  have summ : Summable c := by
    apply summable_of_sum_le (c := π/2) nn; intro s
    have lim : Tendsto (fun x : ℝ => ∑ j∈s,c j*x^(2*j+1)) (𝓝[<] 1) (𝓝 (∑ j∈s,c j)) := by
      have h : Continuous (fun x : ℝ => ∑ j∈s,c j*x^(2*j+1)) := by fun_prop
      simpa using (h.continuousAt (x := 1)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
    apply le_of_tendsto_of_tendsto lim tendsto_const_nhds
    filter_upwards [asc] with x hx
    have g := inner (show x∈Set.Ioo (-1:ℝ) 1 from ⟨by linarith [hx.1],hx.2⟩)
    exact (g.summable.sum_le_tsum s (fun j _ => mul_nonneg (nn _) (pow_nonneg hx.1.le _))).trans
      (g.tsum_eq.trans_le (arcsin_le_pi_div_two _))
  let F := fun x : ℝ => ∑' j,c j*x^(2*j+1)
  have normB {x : ℝ} (hx : x∈Set.Icc (-1:ℝ) 1) j : ‖c j*x^(2*j+1)‖≤c j := by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (nn _),abs_pow]; apply mul_le_of_le_one_right (nn _)
    exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨hx.1,hx.2⟩)
  have continuous : ContinuousOn F (Set.Icc (-1:ℝ) 1) :=
    continuousOn_tsum (fun i => by fun_prop) summ (fun i x hx => normB hx i)
  have eq : Set.EqOn F arcsin (Set.Icc (-1:ℝ) 1) := by
    have a : Set.EqOn F arcsin (Set.Ioo (-1:ℝ) 1) := fun x hx => (inner hx).tsum_eq
    apply a.of_subset_closure continuous continuous_arcsin.continuousOn Set.Ioo_subset_Icc_self
    rw [closure_Ioo (by norm_num : (-1:ℝ)≠1)]
  have all {t : ℝ} (ht : t∈Set.Icc (-1:ℝ) 1) : HasSum (fun j => c j*t^(2*j+1)) (arcsin t) :=
    (Summable.of_norm_bounded summ (fun j => normB ht j)).hasSum_iff.mpr (eq ht)
  have total := all (show (1:ℝ)∈Set.Icc (-1) 1 by norm_num)
  refine ⟨by simpa using total,fun _ ht => all ht,?_⟩
  intro m E
  have rem {t : ℝ} (ht : t∈Set.Icc (-1:ℝ) 1) : arcsin t-S m t=∑' j,c (j+m)*t^(2*(j+m)+1) := by
    have h := (all ht).summable.sum_add_tsum_nat_add m
    rw [(all ht).tsum_eq] at h; linarith only [h]
  have nE : 0≤E := tsum_nonneg fun _ => nn _
  refine ⟨?_,?_,?_⟩
  · intro t ht; have sc := summ.comp_injective (add_left_injective m)
    have sn : Summable (fun j : ℕ => ‖c (j+m)*t^(2*(j+m)+1)‖) :=
      sc.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => normB ht (j+m))
    rw [rem ht,← Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm sn).trans (sn.tsum_le_tsum (fun j => normB ht (j+m)) sc)
  · rw [rem (by norm_num)]; simp [E,abs_of_nonneg nE]
  · rw [rem (by norm_num)]
    simp [pow_succ,Even.neg_one_pow (even_two_mul _),tsum_neg,E,abs_of_nonneg nE]

end MathlibExt.Complexity
