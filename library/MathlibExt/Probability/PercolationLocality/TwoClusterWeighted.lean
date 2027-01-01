/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.NetRootCharge

/-! # The two-large-cluster estimate on unimodular transitive graphs -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open MeasureTheory StatMech ProductBondPercolation Filter
open scoped NNReal

variable {V A : Type*} [Countable V] (G : SimpleGraph V) [G.LocallyFinite]

/-- **Weighted two-cluster estimate.** Suppose the bonded clusters are almost surely finite
on a connected graph with unimodular transitive mark-preserving group and degrees at most $d$.
For any edge $xy$, the probability of separate endpoint clusters each touching $n$ bonds,
times $p(1-e^{-hn})^2$, is at most $8d\sqrt{p(1-p)h}$.

Source: Local proof for the two-ghost estimate; see [T. Hutchcroft, *Locality of the critical
probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem two_cluster_weighted (m : V → V → A) (hc : G.Connected) (ht : MarkTransitive G m)
    (hu : ∀ x y : V, modularRatio (markedAut G m) x y = 1) {d : ℕ} (hd : ∀ x, G.degree x ≤ d)
    {o v : V} (hov : G.Adj o v) (p : ℝ≥0) (hp : p ≤ 1) {h : ℝ} (hh : 0 < h) (n : ℕ)
    (hf : ∀ x, ∀ᵐ ω ∂bernoulliProductMeasure (E := Sym2 V) p hp, (gcluster G ω x).Finite) :
    (p : ℝ) * (bernoulliProductMeasure p hp).real (separatedIncident G o v n) * (hitFactor h n)^2 ≤
      8 * d * Real.sqrt ((p : ℝ) * (1 - p) * h) := by
  classical
  let μ := bernoulliProductMeasure (E := Sym2 V) p hp
  let C z := (p : ℝ) * μ.real (separatedIncident G o z n) * (hitFactor h n)^2
  let U := G.neighborFinset o
  let allBits := fun _ : Bool => true
  let R := fun b => rootCharge G h b o
  let E := fun b z => ∫ ω, edgeCharge G h b o z ω ∂μ
  have transport (b : Bool → Bool) : (∑ z ∈ U, E b z) = ∫ ω, R b ω ∂μ :=
    incident_charge_balance G m hc ht hu p hp o hh.le b
  have hstep (z : V) (hz : z ∈ U) : C z + E id z ≤ p * E allBits z := by
    have hins := ghost_edge_insert_bound G ((G.mem_neighborFinset o z).mp hz) p hp hh.le n
      ((hf o).and (hf z))
    let O := {ω : Sym2 V → Bool | ω s(o, z) = true}
    have hO : MeasurableSet O := (show Measurable (fun ω : Sym2 V → Bool => ω s(o, z)) from
      measurable_pi_apply _) (measurableSet_singleton true)
    have he : edgeCharge G h id o z = O.indicator (pairHit G h o z) := by
      ext ω
      cases H : ω s(o, z) <;> simp [edgeCharge, O, H]
    have ht' : E allBits z = ∫ ω, pairHit G h o z ω ∂μ := by simp [E, edgeCharge, allBits]
    change C z + (∫ ω, edgeCharge G h id o z ω ∂μ) ≤ _
    rw [he, integral_indicator hO, ht']; exact hins
  have hs := Finset.sum_le_sum hstep
  change ∑ z ∈ U, (C z + E id z) ≤ ∑ z ∈ U, (p : ℝ) * E allBits z at hs
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, transport, transport] at hs
  have hsingle : C v ≤ ∑ z ∈ U, C z := Finset.single_le_sum (f := C)
    (fun z _ => mul_nonneg (mul_nonneg p.2 measureReal_nonneg) (sq_nonneg _))
    ((G.mem_neighborFinset _ _).mpr hov)
  have hint (b : Bool → Bool) : Integrable (R b) μ := (integrable_const (2 * d : ℝ)).mono'
    (measurable_rootCharge G h b o).aestronglyMeasurable (.of_forall fun ω =>
      (abs_of_nonneg (rootCharge_range G hh.le b o ω hd).1).trans_le
        (rootCharge_range G hh.le b o ω hd).2)
  have hr : C v ≤ ∫ ω, (p : ℝ) * R allBits ω - R id ω ∂μ := by
    rw [integral_sub ((hint allBits).const_mul _) (hint id), integral_const_mul]
    linarith only [hsingle, hs]
  have zint := integrable_terminal_ghost G p hp hh.le o
  have hh' := integral_mono ((hint allBits).const_mul (p : ℝ) |>.sub (hint id))
    (zint.const_mul (2 * d : ℝ))
    (rootCharge_sub_le G hd p hh.le o)
  rw [integral_const_mul] at hh'
  apply (hr.trans hh').trans
  have hg := ghost_cluster_imbalance G o p hp hh
  calc (2 * d : ℝ) * (∫ ω, ghostReward p h (terminalRecord G o ω) ∂μ) ≤
         (2 * d : ℝ) * (4 * Real.sqrt ((p : ℝ) * (1 - p) * h)) :=
           mul_le_mul_of_nonneg_left hg (by positivity)
       _ = _ := by ring

end MathlibExt.Probability.PercolationLocality
