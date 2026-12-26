/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.NonconvexPolynomialSublevelComponent
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Each component of an open polynomial lemniscate has a zero

For a nonconstant complex polynomial `P` and a real `c`, every connected component of the strict
sublevel set `{z | ‖P.eval z‖ < c}` contains a zero of `P`. The components are those of main's
`MathlibExt.Analysis.ErdosProblem1047Wanted.componentsIn`: for each point `z` of the set, the
connected component `connectedComponentIn s z` of the set containing it, as a subset of `ℂ`. The
set is written out; it is by definition `strictSublevelSet P c` of
`WantedExt/Analysis/ErdosProblem1047Wanted.lean`, which this module does not import, since a
`MathlibExt` module may not import a `WantedExt` one.

The proof takes a point of the closure of a component where `‖P.eval z‖` is least. The closed
sublevel set is compact, by Mathlib's `Polynomial.tendsto_norm_atTop`, so the minimum exists
(`IsCompact.exists_isMinOn`). It is less than `c`, so the minimiser lies in the open set, and a
small disc about it lies in the component. If the value there were nonzero, the open mapping
principle, `AnalyticAt.eventually_constant_or_nhds_le_map_nhds`, would give nearby points of the
component with smaller modulus; the polynomial is not constant near any point, by
`Polynomial.eq_zero_of_infinite_isRoot`.
-/

public section

open Filter Topology Metric
open MathlibExt.Analysis.ErdosProblem1047Wanted (componentsIn)

namespace Polynomial

/-- **Each component of an open polynomial lemniscate has a zero.** Let $P$ be a nonconstant
complex polynomial and $c$ a real number. Every connected component of the strict sublevel set
$\{z \in \mathbb{C} : |P(z)| < c\}$ contains a zero of $P$.

The page takes $c > 0$. That hypothesis is not needed here: for $c \le 0$ the set is empty, so
it has no components.

Source: [J. Lebl, *Guide to Cultivating Complex Analysis: Working the Complex Field* (§3.3,
Exercise 3.3.22, p. 78; Exercise 1.3.9, p. 20; Exercise 3.3.20, p. 78)][lebl2026gcca] (not read;
unverified). -/
theorem exists_eval_eq_zero_of_mem_componentsIn {P : ℂ[X]} (hP : 0 < P.natDegree) {c : ℝ}
    {T : Set ℂ} (hT : T ∈ componentsIn {z : ℂ | ‖P.eval z‖ < c}) :
    ∃ z ∈ T, P.eval z = 0 := by
  obtain ⟨z, hz, rfl⟩ := hT
  set S : Set ℂ := {w : ℂ | ‖P.eval w‖ < c} with hS
  set T := connectedComponentIn S z with hT
  have hcont : Continuous fun w => ‖P.eval w‖ := P.continuous.norm
  have hSopen : IsOpen S := isOpen_lt hcont continuous_const
  have hzT : z ∈ T := mem_connectedComponentIn hz
  have hTS : T ⊆ S := connectedComponentIn_subset S z
  -- the closed sublevel set is compact
  have hdeg : 0 < P.degree := by
    rw [degree_eq_natDegree (ne_zero_of_natDegree_gt hP)]
    exact_mod_cast hP
  have hK : IsCompact {w : ℂ | ‖P.eval w‖ ≤ c} := by
    have ht : Tendsto (fun w => ‖P.eval w‖) (cocompact ℂ) atTop :=
      P.tendsto_norm_atTop hdeg tendsto_norm_cocompact_atTop
    obtain ⟨K, hKc, hKsub⟩ := mem_cocompact.mp (ht.eventually (eventually_gt_atTop c))
    refine hKc.of_isClosed_subset (isClosed_le hcont continuous_const) fun w hw => ?_
    by_contra hwK
    exact absurd (show c < ‖P.eval w‖ from hKsub hwK) (not_lt.mpr hw)
  have hclK : closure T ⊆ {w : ℂ | ‖P.eval w‖ ≤ c} :=
    closure_minimal (fun w hw => (show ‖P.eval w‖ ≤ c from le_of_lt (hTS hw)))
      (isClosed_le hcont continuous_const)
  obtain ⟨z₀, hz₀cl, hmin⟩ := (hK.of_isClosed_subset isClosed_closure hclK).exists_isMinOn
    ⟨z, subset_closure hzT⟩ hcont.continuousOn
  -- the minimiser lies in the open set, and a disc about it lies in the component
  have hz₀S : z₀ ∈ S :=
    show ‖P.eval z₀‖ < c from lt_of_le_of_lt (hmin (subset_closure hzT)) hz
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hSopen z₀ hz₀S
  have hballT : ball z₀ r ⊆ T := by
    obtain ⟨y, hyT, hyB⟩ := Metric.mem_closure_iff.mp hz₀cl r hr
    have hyB' : y ∈ ball z₀ r := by rw [mem_ball, dist_comm]; exact hyB
    have h1 : ball z₀ r ⊆ connectedComponentIn S y :=
      (convex_ball z₀ r).isPreconnected.subset_connectedComponentIn hyB' hball
    rwa [← connectedComponentIn_eq hyT] at h1
  refine ⟨z₀, hballT (mem_ball_self hr), ?_⟩
  by_contra h0
  -- the open mapping theorem near the minimiser
  have han : AnalyticAt ℂ (fun w => P.eval w) z₀ := P.differentiable.analyticAt z₀
  rcases han.eventually_constant_or_nhds_le_map_nhds with hconst | hopen
  · -- `P` would be constant near `z₀`, so `P - P(z₀)` would have infinitely many roots
    have hmem : {w : ℂ | (P - C (P.eval z₀)).IsRoot w} ∈ 𝓝 z₀ := by
      filter_upwards [hconst] with w hw
      simp [IsRoot, hw]
    have hPC : P = C (P.eval z₀) :=
      sub_eq_zero.mp (eq_zero_of_infinite_isRoot _ (infinite_of_mem_nhds z₀ hmem))
    have h0deg : P.natDegree = 0 := by rw [hPC]; exact natDegree_C _
    omega
  · have himg : (fun w => P.eval w) '' ball z₀ r ∈ 𝓝 (P.eval z₀) :=
      hopen (image_mem_map (ball_mem_nhds z₀ hr))
    obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.mp himg
    have hpos : 0 < ‖P.eval z₀‖ := norm_pos_iff.mpr h0
    set δ : ℝ := min (1 / 2) (ε / (2 * ‖P.eval z₀‖)) with hδ
    have hδpos : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
    have hδle : δ ≤ 1 / 2 := min_le_left _ _
    have hw : ((1 - δ : ℝ) : ℂ) * P.eval z₀ ∈ ball (P.eval z₀) ε := by
      rw [mem_ball, dist_eq_norm]
      have : ((1 - δ : ℝ) : ℂ) * P.eval z₀ - P.eval z₀ = -((δ : ℂ) * P.eval z₀) := by
        push_cast
        ring
      rw [this, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδpos]
      have h2 : δ ≤ ε / (2 * ‖P.eval z₀‖) := min_le_right _ _
      calc δ * ‖P.eval z₀‖ ≤ ε / (2 * ‖P.eval z₀‖) * ‖P.eval z₀‖ :=
            mul_le_mul_of_nonneg_right h2 hpos.le
        _ = ε / 2 := by field_simp
        _ < ε := by linarith
    obtain ⟨u, huB, hu⟩ := hεsub hw
    have hlt : ‖P.eval u‖ < ‖P.eval z₀‖ := by
      simp only at hu
      rw [hu, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      nlinarith
    exact absurd (hmin (subset_closure (hballT huB))) (not_le.mpr hlt)

end Polynomial
