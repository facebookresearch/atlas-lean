/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.SurfaceMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # The finite-volume differential inequality for bond escape on arbitrary graphs -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open MeasureTheory StatMech
open scoped NNReal

variable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]

/-- **Escape probability polynomial.** On the real line, use the finite Bernoulli polynomial
of the escape event in the escape window. On $[0,1]$ its value is the escape probability.

Source: Local definition for the differential inequality for escape probabilities; see [H.
Duminil-Copin and V. Tassion, *A new proof of the sharpness of the phase transition for Bernoulli
percolation and the Ising model* (§1.3, Lemma 1.4)][DuminilCopinTassion2016Sharpness] for the
surrounding result. -/
noncomputable def escapePoly (L : Finset V) (o : V) (p : ℝ) : ℝ := by
  classical
  let F := escapeWindow G L
  exact prob p (ih_section (windowEscape G F L o) F)

/-- **Escape polynomial equals probability.** At bond densities in $[0,1]$ the escape
polynomial is the probability of a connection to the exterior in the escape window.

Source: Local proof for the differential inequality for escape probabilities; see [H.
Duminil-Copin and V. Tassion, *A new proof of the sharpness of the phase transition for Bernoulli
percolation and the Ising model* (§1.3, Lemma 1.4)][DuminilCopinTassion2016Sharpness] for the
surrounding result. -/
theorem escapePoly_eq [Countable V] (L : Finset V) (o : V) (p : ℝ≥0) (hp : p ≤ 1) :
    escapePoly G L o p = (bernoulliProductMeasure (E := Sym2 V) p hp).real
      (windowEscape G (escapeWindow G L) L o) := by
  classical
  let F := escapeWindow G L
  let A := windowEscape G F L o
  calc escapePoly G L o p = (bernoulliProductMeasure (E := F) p hp).real (ih_section A F) :=
         (finiteRealProb_eq_prob _ _ _).symm
       _ = _ := by
         rw [← realProb_cylinder, ← ih_eq_cylinder_of_dependsOn F (windowEscape_dependsOn G F L o)]

/-- **Escape differential inequality.** For countable locally finite bond percolation at
$0<p<1$, if every subset of the finite volume containing the root has flux at least one,
the derivative of the escape probability is at least $(1-f(p))/(p(1-p))$, where $f$ is
the escape probability polynomial.

Source: Local proof for the differential inequality for escape probabilities; see [H.
Duminil-Copin and V. Tassion, *A new proof of the sharpness of the phase transition for Bernoulli
percolation and the Ising model* (§1.3, Lemma 1.4)][DuminilCopinTassion2016Sharpness] for the
surrounding result. -/
theorem escape_deriv_ge [Countable V] (L : Finset V) (o : V) (p : ℝ≥0) (hp : p ≤ 1)
    (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    (hφ : ∀ S ⊆ L, o ∈ S → 1 ≤ boundaryFlux G p hp o S) :
    (1 / ((p : ℝ) * (1 - p))) * (1 - escapePoly G L o p) ≤ deriv (escapePoly G L o) p := by
  classical
  let F := escapeWindow G L
  let μ := bernoulliProductMeasure (E := Sym2 V) p hp
  let A := windowEscape G F L o
  let D := cutEvent G F L
  let T := L.powerset.filter (fun S => o ∈ S)
  have hmD (S) : MeasurableSet (D S) := StatMech.Percolation.measurableSet_of_dependsOn
    (ih_indicator_dependsOn_of_event (cutEvent_dependsOn G F L S))
  have hA := windowEscape_dependsOn G F L o
  have hmA : MeasurableSet A := StatMech.Percolation.measurableSet_of_dependsOn
    (ih_indicator_dependsOn_of_event hA)
  have hd : (T : Set (Finset V)).PairwiseDisjoint D :=
    Set.pairwiseDisjoint_fiber (fun ω => dryVertices (windowGraph G F ω) L) _
  have hu : (⋃ S ∈ T, D S) = Aᶜ := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_compl_iff]
    constructor
    · rintro ⟨S, hS, he⟩
      have hmem := (Finset.mem_filter.mp hS).2
      exact mem_dryVertices.mp (he ▸ hmem : o ∈ dryVertices (windowGraph G F ω) L)
    · intro h
      exact ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (dryVertices_subset _ _),
        mem_dryVertices.mpr h⟩, rfl⟩
  have hsum : ∑ S ∈ T, μ.real (D S) = 1 - escapePoly G L o p := by
    rw [← measureReal_biUnion_finset hd (fun S _ => hmD S), hu, measureReal_compl hmA,
      escapePoly_eq G L o p hp]
    simp [Measure.real, μ, A, F]
  have hpiv (i : Sym2 V) (hi : i ∈ F) :
      ∑ S ∈ T, μ.real (closedPivotal A i ∩ D S) ≤ μ.real (closedPivotal A i) := by
    rw [← measureReal_biUnion_finset (hd.mono (fun S => Set.inter_subset_right))
      (fun S _ => (measurableSet_closedPivotal hA hi).inter (hmD S))]
    exact measureReal_mono (Set.iUnion₂_subset fun S _ => Set.inter_subset_left)
      (measure_ne_top μ _)
  have hmain : 1 - escapePoly G L o p ≤ (p : ℝ) * (1 - p) * deriv (escapePoly G L o) p := by
    calc 1 - escapePoly G L o p = ∑ S ∈ T, μ.real (D S) := hsum.symm
         _ ≤ ∑ S ∈ T, (p : ℝ) * ∑ i ∈ F, μ.real (closedPivotal A i ∩ D S) := by
           apply Finset.sum_le_sum
           intro S hS
           obtain ⟨hL, ho⟩ := Finset.mem_filter.mp hS
           have hSL := Finset.mem_powerset.mp hL
           exact (le_mul_of_one_le_left measureReal_nonneg (hφ S hSL ho)).trans
             (flux_mul_cut_le G p hp hSL ho)
         _ = p * ∑ i ∈ F, ∑ S ∈ T, μ.real (closedPivotal A i ∩ D S) := by
           rw [← Finset.mul_sum, Finset.sum_comm]
         _ ≤ p * ∑ i ∈ F, μ.real (closedPivotal A i) :=
           mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpiv) p.2
         _ = _ := by
           rw [closedPivotal_sum F hA (windowEscape_increasing G F L o) p hp]
           change _ = (p : ℝ) * (1 - p) * deriv (fun q => prob q (ih_section A F)) p
           ring
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (mul_pos hp₀ (sub_pos.mpr hp₁)), mul_comm]
  exact hmain

end MathlibExt.Probability.PercolationLocality
