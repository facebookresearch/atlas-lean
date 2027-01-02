/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.MultivariateMixedModelAssociation

/-!
# Tests for the multivariate mixed-model rotation

A singular genetic covariance still gives a regular likelihood and a two-sided score.
An empty list of proposals leaves the previous best unchanged at zero selection cost.
-/

public section

namespace DomainsTest.Biology.MultivariateMixedModelAssociation

open Matrix WantedExt.Biology.MultivariateMixedModelAssociationWanted

example (y : Matrix (Fin 2) (Fin 1) ℝ) (W : Matrix (Fin 2) (Fin 0) ℝ) :
    HasDerivAt (fun t : ℝ => logLikelihood y W 0 1 0 0 (t • 1) 1)
      (covarianceScore 1 y 0 1 1 0) 0 := by
  have hp : ∀ i : Fin 2, (rowCov ((1 : Fin 2 → ℝ) i) (0 : Matrix (Fin 1) (Fin 1) ℝ) 1).PosDef := by
    intro i
    simpa [rowCov] using (PosDef.one (n := Fin 1) (R := ℝ))
  have h := likelihood_derivatives (U := 1) (lam := 1) (K := 1) (by simp) (by simp)
    y W 0 0 0 hp isHermitian_one isHermitian_zero isHermitian_zero isHermitian_one
  have hm : modelMean W 0 0 (0 : Fin 1 → ℝ) = 0 := by ext; simp [modelMean]
  simpa [hm] using h.1

example (V : Matrix (Fin 2) (Fin 2) ℝ) (hv : V.PosSemidef) :
    (rowCov 0 V 1).PosDef :=
  rowCov_pos (lam := fun _ : Fin 1 => 0) (fun _ => le_rfl) hv PosDef.one 0

example (r : Fin 1 → ℝ) :
    (evaluateBlock 0 r 0 1 0 0 0 0).operations = 42 := by
  norm_num [evaluateBlock, Bind.bind, Pure.pure, instMonadCounted, charge]

example {n c d : ℕ} (lam : Fin n → ℝ) (y : Matrix (Fin n) (Fin d) ℝ)
    (W : Matrix (Fin n) (Fin c) ℝ) (x : Fin n → ℝ) (null : Bool)
    (p : {p : Parameters c d // p.Valid null}) (v : ℝ) :
    fitStep null lam y W x (p, v) [] = charge 0 (p, v) := by
  rfl

end DomainsTest.Biology.MultivariateMixedModelAssociation
