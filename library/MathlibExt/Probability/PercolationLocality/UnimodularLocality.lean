/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.TwoClusterTail
public import MathlibExt.Probability.PercolationLocality.SeparationLocality
public import MathlibExt.Probability.PercolationLocality.LocalVolume

/-! # Threshold convergence when the approximating graphs are eventually unimodular -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open MeasureTheory StatMech Filter Topology ProductBondPercolation
open ExpanderLimitPercolationThresholdAMR99Problem0027Wanted
open scoped NNReal

private noncomputable def majorant (d : ℕ) (p : ℝ) (n : ℕ) :=
  if n = 0 then (1 : ℝ) else 64 * d * Real.sqrt ((1-p) / (p*n))

private theorem majorant_zero (d : ℕ) (p : ℝ) : Tendsto (majorant d p) atTop (𝓝 0) := by
  have hdiv : Tendsto (fun n : ℕ => ((1-p)/p) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h := (Real.continuous_sqrt.continuousAt.tendsto.comp hdiv).const_mul (64 * (d : ℝ))
  simp only [Real.sqrt_zero, mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp [majorant, Nat.ne_of_gt hn, div_div]

variable {V : ℕ → Type*} {W B : Type*} [∀ i, Countable (V i)] [Countable W]
variable [∀ i, Nontrivial (V i)] [Infinite W] (Gs : ∀ i, SimpleGraph (V i)) (G : SimpleGraph W)
variable [∀ i, (Gs i).LocallyFinite] [G.LocallyFinite]

/-- **Upper locality for eventually unimodular approximants.** Suppose connected transitive
graphs converge locally, with uniformly exponential lower ball growth. If the approximants
eventually have a unimodular transitive group preserving their marks, their critical bond
probabilities have upper limit at most that of the limit graph $G$.

Source: Local proof for the two-cluster bound used in the unimodular case; see [T. Hutchcroft,
*Locality of the critical probability for transitive graphs of exponential growth* (§1.1,
Corollary 1.7)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem unimodular_limsup_le (hcs : ∀ i, (Gs i).Connected) (hTs : ∀ i, (Gs i).IsVertexTransitive)
    (hc : G.Connected) (ht : G.IsVertexTransitive) (hloc : ConvergesLocally Gs G)
    (os : ∀ i, V i) (o : W) {g : ℝ} (hg : 1 < g)
    (hvol : ∀ᶠ i in atTop, ∀ r : ℕ, g ^ r ≤ (({v | (Gs i).dist (os i) v ≤ r} : Set _).ncard : ℝ))
    (ms : ∀ i, V i → V i → B) (hms : ∀ᶠ i in atTop, MarkTransitive (Gs i) (ms i) ∧
      ∀ x y : V i, modularRatio (markedAut (Gs i) (ms i)) x y = 1) :
    limsup (fun i => criticalProb (Gs i)) atTop ≤ criticalProb G := by
  classical
  apply le_of_forall_gt_imp_ge_of_dense
  intro a ha
  apply limsup_le_of_le (isCoboundedUnder_le_of_le atTop fun i => (criticalProb_mem_unit (Gs i)).1)
  by_cases h₁ : a < 1
  · let p : ℝ≥0 := ⟨a, (criticalProb_mem_unit G).1.trans ha.le⟩
    have hp₀ : 0 < p := (criticalProb_mem_unit G).1.trans_lt ha
    let d := G.degree o
    refine eventually_pc_le_of_separation Gs G hc ht hcs hTs hloc o os hg hvol p h₁ ha
      (majorant d a) (fun n => by unfold majorant; split <;> positivity) (majorant_zero d a) ?_
    intro n
    filter_upwards [hms, eventually_degree_eq hloc hcs hc] with i hi hd hsub x y hxy
    by_cases hn : n = 0
    · rw [hn, majorant, ite_eq_left rfl]
      exact measureReal_le_one (μ := bernoulliProductMeasure (E := Sym2 (V i)) p
        (show p ≤ 1 from h₁.le))
    · rw [majorant, ite_eq_right hn]
      exact two_cluster_vertex_le (Gs i) (ms i) (hcs i) hi.1 hi.2 (fun z => (hd z o).le)
        hxy p hp₀ h₁.le hsub (Nat.pos_of_ne_zero hn)
  · exact .of_forall (fun i => (criticalProb_mem_unit (Gs i)).2.trans (le_of_not_gt h₁))

/-- **Unimodular expander-limit locality.** For locally convergent connected transitive graphs
under an eventual common spectral radius bound below $1$, eventual unimodularity of the
approximating full automorphism groups suffices for convergence of the bond thresholds. No
unimodularity assumption on the limit is needed.

Source: Local proof for the two-cluster bound used in the unimodular case; see [T. Hutchcroft,
*Locality of the critical probability for transitive graphs of exponential growth* (§1.1,
Corollary 1.7)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem unimodular_expander_locality [∀ i, DecidableEq (V i)] (hcs : ∀ i, (Gs i).Connected)
    (hTs : ∀ i, (Gs i).IsVertexTransitive) (hc : G.Connected) (ht : G.IsVertexTransitive)
    (hloc : ConvergesLocally Gs G) {c : ℝ} (hc₁ : c < 1)
    (hρ : ∀ᶠ i in atTop, ∀ x : V i, spectralRadius (Gs i) x ≤ c)
    (hu : ∀ᶠ i in atTop, ∀ x y : V i, modularRatio (markedAut (Gs i) (fun _ _ => ())) x y = 1) :
    Tendsto (fun i => criticalProb (Gs i)) atTop (𝓝 (criticalProb G)) := by
  classical
  let os (i : ℕ) := (hcs i).nonempty.some
  let o := hc.nonempty.some
  let C := max c (1/2 : ℝ)
  have hC : 0 < C := (by norm_num : (0 : ℝ) < 1/2).trans_le (le_max_right ..)
  have hC₁ : C < 1 := max_lt hc₁ (by norm_num)
  have hg : 1 < 1 / C ^ 2 := (one_lt_div (sq_pos_of_pos hC)).mpr
    (by nlinarith [sq_pos_of_pos (sub_pos.mpr hC₁)])
  have hv : ∀ᶠ i in atTop, ∀ r : ℕ,
      (1 / C^2)^r ≤ (({y | (Gs i).dist (os i) y ≤ r} : Set _).ncard : ℝ) := by
    filter_upwards [hρ] with i hi r
    exact ball_volume_ge_inv_sq_pow (Gs i) (hcs i) (hTs i) (os i) hC
      ((hi _).trans (le_max_left ..)) r
  have hm : ∀ᶠ i in atTop, MarkTransitive (Gs i) (fun _ _ => ()) ∧
      ∀ x y : V i, modularRatio (markedAut (Gs i) (fun _ _ => ())) x y = 1 :=
    hu.mono (fun i hi => ⟨fun x y => by
        obtain ⟨e, he⟩ := hTs i x y; exact ⟨e, he, fun _ _ => rfl⟩, hi⟩)
  exact tendsto_of_le_liminf_of_limsup_le (criticalProb_le_liminf hcs hc hTs ht hloc)
    (unimodular_limsup_le Gs G hcs hTs hc ht hloc os o hg hv _ hm)
    ⟨1, eventually_map.mpr (Eventually.of_forall fun i => (criticalProb_mem_unit (Gs i)).2)⟩
    ⟨0, eventually_map.mpr (Eventually.of_forall fun i => (criticalProb_mem_unit (Gs i)).1)⟩

end MathlibExt.Probability.PercolationLocality
