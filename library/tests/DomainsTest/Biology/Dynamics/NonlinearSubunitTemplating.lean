/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.NonlinearSubunitTemplating
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Concrete cases of nonlinear subunit templating

The examples apply
`WantedExt.Biology.NonlinearSubunitTemplatingWanted.diseaseFree_local_stability` with every
rate and the nucleus size equal to one. Linear templating with slopes one and three exercises
the two strict threshold cases; quadratic templating exercises the zero right derivative case.

Source: P. Lemarre, L. Pujo-Menjouet and S. S. Sindi, "Generalizing a mathematical model of
prion aggregation allows strain coexistence and co-stability by including a novel misfolded
species", Journal of Mathematical Biology 78 (2019), 465–495, Section 3, System (9),
Proposition 1. https://doi.org/10.1007/s00285-018-1280-4
-/

open WantedExt.Biology.NonlinearSubunitTemplatingWanted

namespace DomainsTest.Biology.Dynamics.NonlinearSubunitTemplating

example :
    let p : TemplateParams :=
      { lambda := 1, gamma := 1, tau := fun _ => 1, beta := fun _ => 1,
        mu := fun _ => 1, x := fun _ => 1, rho := 1, omega := 1, delta := 1 };
    IsTemplateLocallyAsymptoticallyStable p (fun S => S) (templateDiseaseFree p) ∧
      IsTemplateUnstable p (fun S => 3 * S) (templateDiseaseFree p) ∧
      IsTemplateLyapunovStable p (fun S => S ^ 2) (templateDiseaseFree p) := by
  let unitParams : TemplateParams :=
    { lambda := 1, gamma := 1, tau := fun _ => 1, beta := fun _ => 1,
      mu := fun _ => 1, x := fun _ => 1, rho := 1, omega := 1, delta := 1 }
  change IsTemplateLocallyAsymptoticallyStable unitParams (fun S => S)
    (templateDiseaseFree unitParams) ∧
    IsTemplateUnstable unitParams (fun S => 3 * S) (templateDiseaseFree unitParams) ∧
    IsTemplateLyapunovStable unitParams (fun S => S ^ 2) (templateDiseaseFree unitParams)
  refine ⟨?_, ?_, ?_⟩
  · have h := diseaseFree_local_stability unitParams (fun S => S)
      (by norm_num [unitParams]) (by norm_num [unitParams])
      (by norm_num [unitParams]) (by norm_num [unitParams]) (by norm_num [unitParams])
      (by norm_num [unitParams]) (by norm_num [unitParams])
      (by norm_num [unitParams]) (by norm_num [unitParams])
      contDiff_id.contDiffOn (fun _ hS => hS) rfl
    apply h.2.1
    have hd : derivWithin (fun S : ℝ => S) (Set.Ici 0) 0 = 1 :=
      (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)
    norm_num [unitParams, hd]
  · have h := diseaseFree_local_stability unitParams (fun S => 3 * S)
      (by norm_num [unitParams]) (by norm_num [unitParams])
      (by norm_num [unitParams]) (by norm_num [unitParams]) (by norm_num [unitParams])
      (by norm_num [unitParams]) (by norm_num [unitParams])
      (by norm_num [unitParams]) (by norm_num [unitParams])
      ((contDiff_const (c := (3 : ℝ))).mul (contDiff_id : ContDiff ℝ 1 (fun S : ℝ => S))).contDiffOn
      (fun _ hS => mul_nonneg (by norm_num) hS) (by norm_num)
    apply h.2.2.1
    have hd : derivWithin (fun S : ℝ => 3 * S) (Set.Ici 0) 0 = 3 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 3).hasDerivWithinAt.derivWithin
        (uniqueDiffWithinAt_Ici 0)
    norm_num [unitParams, hd]
  · have h := diseaseFree_local_stability unitParams (fun S => S ^ 2)
      (by norm_num [unitParams]) (by norm_num [unitParams])
      (by norm_num [unitParams]) (by norm_num [unitParams]) (by norm_num [unitParams])
      (by norm_num [unitParams]) (by norm_num [unitParams])
      (by norm_num [unitParams]) (by norm_num [unitParams])
      ((contDiff_id : ContDiff ℝ 1 (fun S : ℝ => S)).pow 2).contDiffOn
      (fun S _ => sq_nonneg S) (by norm_num)
    apply h.2.2.2
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)

end DomainsTest.Biology.Dynamics.NonlinearSubunitTemplating
