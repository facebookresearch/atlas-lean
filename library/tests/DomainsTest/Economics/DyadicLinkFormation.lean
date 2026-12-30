/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Economics.DyadicLinkFormation

/-!
# Tests for dyadic link formation with degree heterogeneity
-/

namespace DomainsTest.Economics.DyadicLinkFormation

open MeasureTheory ProbabilityTheory
open Domains.Economics.DyadicLinkFormation

-- A pair with zero attributes, heterogeneity and surplus links: its total surplus is `0`.
example (x : Fin 2 → Unit) (p : {p : Fin 2 × Fin 2 // p.1 < p.2}) :
    link (K := 1) (fun _ _ _ => 0) (fun _ => 1) x (fun _ => 0) (fun _ => 0) p = 1 := by
  simp [link_def]

-- A surplus above the index leaves the pair unlinked.
example (x : Fin 2 → Unit) (p : {p : Fin 2 × Fin 2 // p.1 < p.2}) :
    link (K := 1) (fun _ _ _ => 0) (fun _ => 1) x (fun _ => 0) (fun _ => 1) p = 0 := by
  simp [link_def]

-- In the complete network on three agents every agent has degree `2`.
example : degreeSequence (N := 3) (fun _ => 1) = fun _ => 2 := by
  funext i
  rw [degreeSequence_apply]
  revert i
  decide

-- In the network on three agents whose only link joins agents `0` and `1`, the degree sequence is
-- `(1, 1, 0)`.
example : degreeSequence (N := 3) (fun p => if p.1 = (0, 1) then 1 else 0) = ![1, 1, 0] := by
  funext i
  rw [degreeSequence_apply]
  revert i
  decide

-- Conditional on the attributes and heterogeneity terms, a pair links with the logistic probability
-- of its index.
example {Ω 𝒳 : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace 𝒳] {N K : ℕ} {X : Ω → Fin N → 𝒳} {A : Ω → Fin N → ℝ}
    {w : 𝒳 → 𝒳 → Fin K → ℝ} {U : {p : Fin N × Fin N // p.1 < p.2} → Ω → ℝ}
    (h : IsDyadicLinkFormationModel P X A w U) (β : Fin K → ℝ)
    (p : {p : Fin N × Fin N // p.1 < p.2}) :
    P⟦{ω | link w β (X ω) (A ω) (fun q => U q ω) p = 1} |
        MeasurableSpace.comap (fun ω => (X ω, A ω)) inferInstance⟧ =ᵐ[P]
      fun ω => Real.sigmoid (w (X ω p.1.1) (X ω p.1.2) ⬝ᵥ β + A ω p.1.1 + A ω p.1.2) :=
  (condProb_link h β).1 p

end DomainsTest.Economics.DyadicLinkFormation
