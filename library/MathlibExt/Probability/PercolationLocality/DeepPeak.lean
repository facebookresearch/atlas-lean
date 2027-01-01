/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.PeakBudget

/-! # Bounding deep descents from strict peaks by upward half-space crossings -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open MeasureTheory StatMech ProductBondPercolation SimpleGraph
open scoped NNReal ENNReal

/-- **Deep descent event.** The component contains a vertex of weight at most $e^{-t}$ from
its origin; there is no constraint on the connecting path.

Source: Local definition for the distinction between heavy and light clusters; see [T.
Hutchcroft, *Nonuniqueness and mean-field criticality for percolation on nonunimodular transitive
graphs* (§1.1)][Hutchcroft2020NonunimodularPercolation] for the surrounding result. -/
def deepDescent {V : Type*} (G : SimpleGraph V) (D : V → V → ℝ) (o : V) (t : ℝ) :
    Set (Sym2 V → Bool) := {ω | ∃ z ∈ gcluster G ω o, D o z ≤ Real.exp (-t)}

/-- **Deep descents are measurable.** The test is a countable union of individual connection
events to vertices of relative weight at most $e^{-t}$.

Source: Local proof for the distinction between heavy and light clusters; see [T. Hutchcroft,
*Nonuniqueness and mean-field criticality for percolation on nonunimodular transitive graphs*
(§1.1)][Hutchcroft2020NonunimodularPercolation] for the surrounding result. -/
theorem measurable_deepDescent {V : Type*} [Countable V] (G : SimpleGraph V) (D : V → V → ℝ)
    (o : V) (t : ℝ) : MeasurableSet (deepDescent G D o t) := by
  let S := {z | D o z ≤ Real.exp (-t)}
  have he : deepDescent G D o t = ⋃ z : S, {ω | z.val ∈ gcluster G ω o} := by
    ext ω; exact ⟨fun ⟨z,hz,hD⟩ => Set.mem_iUnion.mpr ⟨⟨z,hD⟩,hz⟩, fun h => by
      obtain ⟨z,hz⟩ := Set.mem_iUnion.mp h; exact ⟨z,hz,z.property⟩⟩
  rw [he]; exact MeasurableSet.iUnion fun z => measurable_connected G o z

/-- **Strict peaks with a deep branch.** The probability of a strict peak reaching down a
height $t>0$ is at most $(d+1)e^t A_p(t)$, where $A_p(t)$ is the upward half-space hitting
probability. The reversed first descent supplies the sender, also when clusters are infinite.

Source: Local proof for the distinction between heavy and light clusters; see [T. Hutchcroft,
*Nonuniqueness and mean-field criticality for percolation on nonunimodular transitive graphs*
(§1.1)][Hutchcroft2020NonunimodularPercolation] for the surrounding result. -/
theorem deep_peak_prob_le {V A : Type*} [Countable V] (G : SimpleGraph V) [G.LocallyFinite]
    (m : V → V → A) (hc : G.Connected) (ht : MarkTransitive G m) (o : V) {d : ℕ}
    (hd : ∀ z, G.degree z ≤ d) (p : ℝ≥0) (hp : p ≤ 1) {t : ℝ} (ht₀ : 0 < t) :
    let D := modularRatio (markedAut G m)
    (bernoulliProductMeasure p hp).real (strictPeak G D o ∩ deepDescent G D o t) ≤
      ((d : ℝ)+1) * Real.exp t * halfSpaceProb G D o p hp t := by
  classical
  let Γ := markedAut G m
  let D := modularRatio Γ (V := V)
  let H := upperGraph G D
  let B (x y : V) := {ω : Sym2 V → Bool | Real.exp t ≤ D x y ∧
    y ∈ gcluster (H x) ω x ∧ ω ∈ strictPeak G D y}
  have hm (x y : V) : MeasurableSet (B x y) := by
    by_cases h : Real.exp t ≤ D x y
    · simp only [B,h,true_and]
      exact (measurable_connected (H x) x y).inter (measurable_strictPeak G D y)
    · simp [B,h]
  have hi (g : Γ) (ω : Sym2 V → Bool) (x y : V) :
      ω ∈ B (g • x) (g • y) ↔ (fun i => ω (i.map (markedAutIso G m g))) ∈ B x y := by
    let e := markedAutIso G m g
    let j : H x ≃g H (g • x) := {
      toEquiv := e.toEquiv
      map_rel_iff' := by
        intro u v; change (upperGraph G D (g • x)).Adj (e u) (e v) ↔ (upperGraph G D x).Adj u v
        simp only [upper_adj,e.map_adj_iff,show ∀ z, D (g • x) (e z) = D x z from
          modularRatio_smul Γ g x] }
    have hr : e y ∈ gcluster (H (g • x)) ω (e x) ↔
        y ∈ gcluster (H x) (fun i => ω (i.map e)) x :=
          SimpleGraph.Iso.reachable_iff (φ := openBondIso j ω)
    exact and_congr (by rw [show D (g • x) (g • y) = D x y from modularRatio_smul Γ g x y])
      (and_congr hr
      (strictPeak_iso (e := e) (o := y) D D (modularRatio_smul Γ g y)))
  let U := strictPeak G D o ∩ deepDescent G D o t
  let μ := bernoulliProductMeasure (E := Sym2 V) p hp
  have bound := peak_transport_bound G m hc ht o p hp B hm hi
    (fun _ _ _ h => ⟨h.2.1.mono (inf_le_inf_left _ inf_le_left),h.2.2⟩)
    (halfSpaceEvent G D o t) U (measurableSet_halfSpaceEvent G D o t)
    ((measurable_strictPeak G D o).inter (measurable_deepDescent G D o t))
    (c := Real.exp (-t)/((d : ℝ)+1)) (by positivity) (fun _ y h => ⟨y,h.1,h.2.1⟩) (by
      intro ω hω
      obtain ⟨y,hy,hty,hw⟩ := first_descent_witness G m hc hd o ω ht₀ hω.2
      have hmem : ω ∈ B y o := ⟨hty,hw,hω.1⟩
      apply le_trans _ (le_tsum (f := fun x => (B x o).indicator (fun _ => (1 : ℝ≥0∞)) ω *
        ENNReal.ofReal (D o x)) y)
      rw [Set.indicator_of_mem hmem,one_mul]; exact ENNReal.ofReal_le_ofReal hy)
  change Real.exp (-t)/((d : ℝ)+1) * μ.real U ≤ halfSpaceProb G D o p hp t at bound
  change μ.real U ≤ _
  rw [Real.exp_neg] at bound
  have hscale : (Real.exp t)⁻¹ / ((d : ℝ)+1) * μ.real U =
      μ.real U / (((d : ℝ)+1)*Real.exp t) := by
        rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]; ac_rfl
  rw [hscale] at bound
  exact ((div_le_iff₀ (by positivity)).mp bound).trans_eq (mul_comm _ _)

end MathlibExt.Probability.PercolationLocality
