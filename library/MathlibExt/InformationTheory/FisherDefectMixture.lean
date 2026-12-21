/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Real Filter Finset
open scoped Topology

/-- **Fisher defect in a one-sided mixture expansion.**
On a finite alphabet let $h_t(x)=\sqrt{P_t(x)}$ for probability laws indexed by $t\ge0$.
Assume each square root has right derivative $v_x$ at zero. Set $J=4\sum_x v_x^2$ and let
$B$ be the sum of $v_x^2$ over cells missing at time zero. The squared Hellinger distance
$\sum_x(h_t-h_0)^2$, divided by $t^2$, tends to $J/4$. For $0<e<1$, the Pearson divergence
of $P_t$ from $(1-e)P_0+eP_t$, also divided by $t^2$, tends to
$(1-e)^2(J+(1/e-4)B)$. A cell of zero mass in both laws contributes zero. No positive
lower bound on the starting masses is required. The two algebraic limits also hold for
unnormalized real amplitudes with the stated right slopes.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §7.11, Theorem 7.23, (7.75)–(7.76), p. 143, gives the Hellinger and Pearson
expansions for probability densities under the regularity assumptions of Definition 7.21. The
finite-sum limits here are proved for arbitrary real amplitudes with right derivatives at zero,
without normalization.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem fisher_defect_mixture {X : Type*} [Fintype X] (h : ℝ → X → ℝ) (v : X → ℝ)
    (slope : ∀ x, Tendsto (fun t => (h t x - h 0 x) / t) (𝓝[>] 0) (𝓝 (v x)))
    {e : ℝ} (he : e ∈ Set.Ioo 0 1) :
    let p := fun t x => (h t x)^2
    let q := fun t x => (1-e)*p 0 x+e*p t x
    let J := 4*∑ x, (v x)^2
    let B := ∑ x, if h 0 x=0 then (v x)^2 else 0
    Tendsto (fun t => (∑ x, (h t x-h 0 x)^2)/t^2) (𝓝[>] 0) (𝓝 (J/4)) ∧
      Tendsto (fun t => (∑ x, (p t x-q t x)^2/q t x)/t^2) (𝓝[>] 0)
        (𝓝 ((1-e)^2*(J+(1/e-4)*B))) := by
  intro p q J B
  have near : ∀ᶠ t : ℝ in 𝓝[>] 0, t ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0<t); exact ht.ne'
  have zero : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have cont x : Tendsto (fun t => h t x) (𝓝[>] 0) (𝓝 (h 0 x)) := by
    have a := ((slope x).mul zero).add_const (h 0 x)
    apply (by simpa using a : Tendsto _ _ (𝓝 (h 0 x))).congr'; filter_upwards [near] with t ht
    field_simp; ring
  have hel := tendsto_finsetSum univ fun x _ => (slope x).pow 2
  constructor
  · simpa only [div_pow,← sum_div,J,mul_div_cancel_left₀ _ (by norm_num : (4:ℝ)≠0)] using hel
  let limit := fun x => if h 0 x=0 then (1-e)^2/e*(v x)^2 else 4*(1-e)^2*(v x)^2
  have cell x : Tendsto (fun t => ((p t x-q t x)^2/q t x)/t^2) (𝓝[>] 0) (𝓝 (limit x)) := by
    by_cases z : h 0 x=0
    · have a := ((slope x).pow 2).const_mul ((1-e)^2/e)
      rw [show limit x = (1-e)^2/e*(v x)^2 by simp [limit,z]]
      apply a.congr'; filter_upwards [near] with t ht
      dsimp only [p,q]; rw [z]; by_cases h0 : h t x=0
      · simp [h0]
      · field_simp [h0,he.1.ne']; ring
    · have a := ((slope x).pow 2).mul (((cont x).add_const (h 0 x)).pow 2)
      have den : Tendsto (fun t => q t x) (𝓝[>] 0) (𝓝 ((h 0 x)^2)) := by
        convert (((cont x).pow 2).const_mul e).const_add ((1-e)*(h 0 x)^2) using 1; ring
      have b := (a.div den (pow_ne_zero _ z)).const_mul ((1-e)^2)
      have lim : (1-e)^2*((v x)^2*(h 0 x+h 0 x)^2/(h 0 x)^2) = limit x := by
        simp only [limit,z,ite_false]; field_simp; ring
      rw [← lim]; apply b.congr'; filter_upwards [near] with t ht
      have eq : p t x-q t x = (1-e)*(h t x-h 0 x)*(h t x+h 0 x) := by dsimp [p,q]; ring
      change (1-e)^2*((((h t x-h 0 x)/t)^2*(h t x+h 0 x)^2)/q t x) = _
      rw [eq]; ring
  have a := tendsto_finsetSum univ fun x _ => cell x
  have ls : ∑ x, limit x = (1-e)^2*(J+(1/e-4)*B) := by
    have row x : limit x = 4*(1-e)^2*(v x)^2+(1-e)^2*(1/e-4)*(if h 0 x=0 then (v x)^2 else 0) := by
      by_cases z : h 0 x=0 <;> simp [limit,z]; ring
    simp_rw [row,sum_add_distrib,← mul_sum]; dsimp [J,B]; ring
  simpa only [← sum_div,ls] using a

end InformationTheory
