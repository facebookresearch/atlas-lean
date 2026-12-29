/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.MultilayerDecomposability

open WantedExt.Biology.MultilayerPageRankWanted WantedExt.Biology.MultilayerDecomposabilityWanted

open scoped Matrix

/-- With no edges the spectral radius condition holds, and the decomposition applies: on one gene
in two layers, local plus global centrality is three times the versatility. -/
example (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p < 1) (x l g : Fin 1 × Fin 2 → ℝ)
    (hx : x = p • ((0 + 0 : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℝ) *ᵥ x) +
      ((1 - p) / ((1 * 2 : ℕ) : ℝ)) • allOnesVec 1 2)
    (hl : l = p • ((0 : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℝ) *ᵥ l) +
      ((1 - p) / ((1 : ℕ) : ℝ)) • allOnesVec 1 2)
    (hg : g = p • (((0 + 0 : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℝ) *ᵥ g) +
      ((0 : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℝ) *ᵥ l)) +
      ((1 - p) / ((1 * 2 : ℕ) : ℝ)) • allOnesVec 1 2) :
    l + g = ((2 + 1 : ℕ) : ℝ) • x := by
  have hρ : matrixSpectralRadius (p • (0 + 0 : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℝ)) < 1 := by
    simp [matrixSpectralRadius, spectrum.spectralRadius_zero]
  exact (multicens_decomposability 1 2 one_pos two_pos 0 0 (fun _ _ => le_rfl)
    (fun _ _ => le_rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) p hp0 hp1 hρ).1 x l g hx hl hg

/-- The layer-specific local centralities sum to the local centrality. -/
example (n L : ℕ) (hn : 0 < n) (hL : 0 < L)
    (A C : Matrix (Fin n × Fin L) (Fin n × Fin L) ℝ)
    (hA0 : ∀ x y, 0 ≤ A x y) (hC0 : ∀ x y, 0 ≤ C x y)
    (hA : ∀ x y, x.2 ≠ y.2 → A x y = 0) (hC : ∀ x y, x.2 = y.2 → C x y = 0)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p < 1) (hρ : matrixSpectralRadius (p • (A + C)) < 1)
    (l : Fin n × Fin L → ℝ) (li : Fin L → Fin n × Fin L → ℝ)
    (hl : l = p • (A *ᵥ l) + ((1 - p) / (n : ℝ)) • allOnesVec n L)
    (hli : ∀ i, li i = p • ((colBlockZero n L A i) *ᵥ (li i)) +
      ((1 - p) / (n : ℝ)) • layerIndicator n L i) :
    ∑ i, li i = l :=
  (multicens_decomposability n L hn hL A C hA0 hC0 hA hC p hp0 hp1 hρ).2.1 l li hl hli
