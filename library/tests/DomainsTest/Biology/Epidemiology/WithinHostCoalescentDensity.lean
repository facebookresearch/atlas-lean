/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.WithinHostCoalescentDensity

/-! # Tests for the within-host genealogy model -/

namespace Domains.Biology.Epidemiology.WithinHostCoalescentDensity

/-- One edge `(0, 2)` has length `1` available between ages `0` and `1`. -/
example : availableLength [((0 : ℝ), (2 : ℝ))] 0 1 = 1 := by
  norm_num [availableLength]

/-- Below an edge's young end nothing is available. -/
example : availableLength [((1 : ℝ), (2 : ℝ))] 0 (1 / 2) = 0 := by
  norm_num [availableLength]

/-- Inserting a leaf dated `1` on edge `0` of `[(0, 2)]` at age `3 / 2`. -/
example : insertLeaf [((0 : ℝ), (2 : ℝ))] (1, (0, 3 / 2)) =
    [(0, 3 / 2), (3 / 2, 2), (1, 3 / 2)] := by
  simp [insertLeaf]

/-- Before the first transmission leaf the partial genealogy is the removal sample's edge. -/
example {n : ℕ} (T : TransmissionTree n) (i : Fin n) (G : HostGenealogy T i)
    (j : Fin (T.children i).length) (hj : j.val = 0) :
    partialEdges T i G j = [(T.removalAge i, T.infectionAge i)] := by
  simp [partialEdges, hj]

/-- The host density vanishes off admissible coordinates. -/
example {n : ℕ} (T : TransmissionTree n) (τ : ℝ) (i : Fin n) (G : HostGenealogy T i)
    (h : ¬ Admissible T i G) : hostDensity T τ i G = 0 := by
  simp [hostDensity, h]

/-- The genealogy density vanishes when some host's coordinates are not admissible. -/
example {n : ℕ} (T : TransmissionTree n) (τ : ℝ) (G : ColouredGenealogy T) (i : Fin n)
    (h : ¬ Admissible T i (G i)) : genealogyDensity T τ G = 0 := by
  have : ¬ ∀ k, Admissible T k (G k) := fun hall => h (hall i)
  simp [genealogyDensity, this]

open WantedExt.Biology.WithinHostCoalescentDensityWanted in
/-- Each host's sequential attachment law is a probability measure (here `N_e = 2`, `g = 3`). -/
example {n : ℕ} (T : TransmissionTree n) (i : Fin n) :
    MeasureTheory.IsProbabilityMeasure
      ((hostReference T i).withDensity (hostDensity T (2 * 3) i)) :=
  (colouredGenealogyLaw T 2 3 (by norm_num) (by norm_num)).1 i

open WantedExt.Biology.WithinHostCoalescentDensityWanted in
/-- The density of a coloured genealogy integrates to one against the product reference measure. -/
example {n : ℕ} (T : TransmissionTree n) :
    MeasureTheory.IsProbabilityMeasure
      ((genealogyReference T).withDensity (genealogyDensity T (1 * 1))) := by
  obtain ⟨h1, h2⟩ := colouredGenealogyLaw T 1 1 one_pos one_pos
  rw [← h2]
  infer_instance

open WantedExt.Biology.WithinHostCoalescentDensityWanted in
/-- The hosts' genealogies are independent: the joint law is the product of the host laws. -/
example {n : ℕ} (T : TransmissionTree n) (N_e g : ℝ) (hN_e : 0 < N_e) (hg : 0 < g) :
    MeasureTheory.Measure.pi (fun i => (hostReference T i).withDensity (hostDensity T (N_e * g) i)) =
      (genealogyReference T).withDensity (genealogyDensity T (N_e * g)) :=
  (colouredGenealogyLaw T N_e g hN_e hg).2

end Domains.Biology.Epidemiology.WithinHostCoalescentDensity
