/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.CutPivotal

/-! # The pivotal probability bound on each fixed separated set -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open StatMech MeasureTheory
open scoped NNReal

variable {V : Type*} [Countable V] (G : SimpleGraph V) [G.LocallyFinite]

/-- **Flux times surface probability.** Inside a finite escape window, the flux of a fixed
separated set containing the root, multiplied by its surface probability, is bounded by the sum
of its closed pivotal masses times the bond density $p$.

Source: Local proof for the differential inequality for escape probabilities; see [H.
Duminil-Copin and V. Tassion, *A new proof of the sharpness of the phase transition for Bernoulli
percolation and the Ising model* (§1.3, Lemma 1.4)][DuminilCopinTassion2016Sharpness] for the
surrounding result. -/
theorem flux_mul_cut_le [DecidableEq V] (p : ℝ≥0) (hp : p ≤ 1) {L S : Finset V} (hSL : S ⊆ L)
    {o : V} (ho : o ∈ S) :
    let F := escapeWindow G L
    let μ := bernoulliProductMeasure (E := Sym2 V) p hp
    let A := windowEscape G F L o
    let D := cutEvent G F L S
    boundaryFlux G p hp o S * μ.real D ≤ p * ∑ i ∈ F, μ.real (closedPivotal A i ∩ D) := by
  classical
  dsimp only
  let F := escapeWindow G L
  let μ := bernoulliProductMeasure (E := Sym2 V) p hp
  let D := cutEvent G F L S
  let A := windowEscape G F L o
  let B := boundaryPairs G S
  let edge (e : V × V) := s(e.1,e.2)
  let P i := μ.real (closedPivotal A i ∩ D)
  have subset : B.image edge ⊆ F := by
    intro i hi
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hi
    exact boundary_mem_escapeWindow G hSL he
  have inj : (B : Set (V × V)).InjOn edge := by
    intro e he z hz h
    obtain heq | hswap := Sym2.mk_eq_mk_iff.mp h
    · exact heq
    · subst e
      exact ((mem_boundaryPairs.mp hz).2.2 (mem_boundaryPairs.mp he).1).elim
  have per (e : V × V) (he : e ∈ B) : windowProb G p hp S.sym2 o e.1 * μ.real D ≤ P (edge e) := by
    have hi := StatMech.Percolation.indep_cylinder_inf p hp (windowConnection G S.sym2 o e.1) D
      S.sym2 (F \ S.sym2) (Finset.disjoint_left.mpr (fun _ hi hj => (Finset.mem_sdiff.mp hj).2 hi))
      (ih_indicator_dependsOn_of_event (windowConnection_dependsOn G S.sym2 o e.1))
      (ih_indicator_dependsOn_of_event (cutEvent_dependsOn G F L S))
    change μ.real (windowConnection G S.sym2 o e.1) * μ.real D ≤ _
    rw [← hi]
    apply measureReal_mono (μ := μ) _ (measure_ne_top μ _)
    exact fun ω hω => ⟨cut_boundary_pivotal G hSL ho he hω, hω.2⟩
  calc boundaryFlux G p hp o S * μ.real D =
          p * ∑ e ∈ B, windowProb G p hp S.sym2 o e.1 * μ.real D := by
            rw [boundaryFlux, Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by ring
       _ ≤ p * ∑ e ∈ B, P (edge e) := mul_le_mul_of_nonneg_left (Finset.sum_le_sum per) p.2
       _ = p * ∑ i ∈ B.image edge, P i := by rw [Finset.sum_image inj]
       _ ≤ p * ∑ i ∈ F, P i := mul_le_mul_of_nonneg_left
         (Finset.sum_le_sum_of_subset_of_nonneg subset (fun _ _ _ => measureReal_nonneg)) p.2

end MathlibExt.Probability.PercolationLocality
