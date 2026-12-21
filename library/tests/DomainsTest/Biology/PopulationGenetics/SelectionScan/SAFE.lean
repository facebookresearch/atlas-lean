/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.SelectionScan.SAFE
import Mathlib.Tactic.NormNum.RealSqrt

/-! # Tests for HAF and SAFE scores on small binary samples -/

open Cslib.Bioinformatics.PopulationGenetics.HudsonKaplan (carriers)
open Domains.Biology.PopulationGenetics.SelectionScan.SAFE
open Finset

namespace DomainsTest.Biology.PopulationGenetics.SelectionScan.SAFE

/-- The two-row sample `10, 01`. -/
private def tied (r j : Fin 2) : Bool := decide (r = j)

private theorem tied_fractions :
    frequency tied 0 = 1 / 2 ∧ kappa tied 0 = 1 ∧ phi tied 0 = 1 / 2 := by
  have hcount : derivedCount tied 0 = 1 := by decide
  have hclasses : ((carriers tied 0 true).image (haf tied)).card = 1 := by decide
  have hall : (univ.image (haf tied)).card = 1 := by decide
  have hmass : hafMass tied (carriers tied 0 true) = 1 := by decide
  have htotal : hafMass tied univ = 2 := by decide
  norm_num [frequency, kappa, phi, hcount, hclasses, hall, hmass, htotal]

/-- At the first site of `10, 01`, the tied HAF values give a signed SAFE score of `−1`. -/
example : score? tied 0 = some (-1) := by
  have hcount : derivedCount tied 0 = 1 := by decide
  norm_num [score?, hcount, tied_fractions.1, tied_fractions.2.1, tied_fractions.2.2,
    Real.sqrt_div]

/-- Rows `10, 10, 01`: the repeated sequence occurs twice in the sample. -/
private def repeated (r : Fin 3) (j : Fin 2) : Bool :=
  if r = 2 then decide (j = 1) else decide (j = 0)

/-- Rows `10, 10, 01` have HAF scores `2, 2, 1`. At the first site the carriers represent
one half of the distinct HAF values and contribute four fifths of total HAF mass. -/
example : haf repeated 0 = 2 ∧ haf repeated 1 = 2 ∧ haf repeated 2 = 1 ∧
    kappa repeated 0 = 1 / 2 ∧ phi repeated 0 = 4 / 5 := by
  have hclasses : ((carriers repeated 0 true).image (haf repeated)).card = 1 := by decide
  have hall : (univ.image (haf repeated)).card = 2 := by decide
  have hmass : hafMass repeated (carriers repeated 0 true) = 4 := by decide
  have htotal : hafMass repeated univ = 5 := by decide
  refine ⟨by decide, by decide, by decide, ?_⟩
  norm_num [kappa, phi, hclasses, hall, hmass, htotal]

/-- The sole column is fixed for the derived allele in both rows, so `score?` returns `none`. -/
example : score? (fun (_ : Fin 2) (_ : Fin 1) ↦ true) 0 = none := by
  have hc : derivedCount (fun (_ : Fin 2) (_ : Fin 1) ↦ true) 0 = 2 := by decide
  simp [score?, hc]

/-- With no sampled rows, `score?` returns `none` at the sole site. -/
example : score? (fun (r : Fin 0) (_ : Fin 1) ↦ r.elim0) 0 = none := by
  have hc : derivedCount (fun (r : Fin 0) (_ : Fin 1) ↦ r.elim0) 0 = 0 := by decide
  simp [score?, hc]

/-- For two all-ancestral rows at one site, the set of attained HAF values is `{0}`, total
HAF mass is zero, and `score?` returns `none`. -/
example : let M := fun (_ : Fin 2) (_ : Fin 1) ↦ false
    univ.image (haf M) = {0} ∧ hafMass M univ = 0 ∧ score? M 0 = none := by
  dsimp only
  refine ⟨by decide, by decide, ?_⟩
  exact (score?_eq_none_iff _ _).mpr (Or.inl (by decide))

/-- For the single segregating site with rows `1, 0`, `score?` returns `some 1`. -/
example : score? (fun (r : Fin 2) (_ : Fin 1) ↦ decide (r = 0)) 0 = some 1 := by
  let M : Fin 2 → Fin 1 → Bool := fun r _ ↦ decide (r = 0)
  change score? M 0 = some 1
  have hc : derivedCount M 0 = 1 := by decide
  have hclasses : ((carriers M 0 true).image (haf M)).card = 1 := by decide
  have hall : (univ.image (haf M)).card = 2 := by decide
  have hmass : hafMass M (carriers M 0 true) = 1 := by decide
  have htotal : hafMass M univ = 1 := by decide
  norm_num [score?, frequency, kappa, phi, hc, hclasses, hall, hmass, htotal, Real.sqrt_div]

/-- With five singleton sites on five different rows, `score?` returns `some (-2)` at site 0. -/
example : score? (fun (r j : Fin 5) ↦ decide (r = j)) 0 = some (-2) := by
  let M : Fin 5 → Fin 5 → Bool := fun r j ↦ decide (r = j)
  change score? M 0 = some (-2)
  have hc : derivedCount M 0 = 1 := by decide
  have hclasses : ((carriers M 0 true).image (haf M)).card = 1 := by decide
  have hall : (univ.image (haf M)).card = 1 := by decide
  have hmass : hafMass M (carriers M 0 true) = 1 := by decide
  have htotal : hafMass M univ = 5 := by decide
  norm_num [score?, frequency, kappa, phi, hc, hclasses, hall, hmass, htotal, Real.sqrt_div]

end DomainsTest.Biology.PopulationGenetics.SelectionScan.SAFE
