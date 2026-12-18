/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.TwoPatchReinfectionDiseaseFreeStability
import Mathlib.Tactic.NormNum

/-!
# Tests of two-patch disease-free stability

The examples in
`DomainsTest.Biology.Epidemiology.TwoPatchReinfectionDiseaseFreeStability` apply
[WantedExt.Biology.TwoPatchReinfectionDiseaseFreeStabilityWanted.diseaseFree_locallyAsymptoticallyStable](https://doi.org/10.48550/arXiv.1907.08887)
to positive movement, demographic, recovery, transmission and reinfection rates and
positive balanced susceptible populations. They exercise a subcritical case and a
threshold case with an urban reproduction number greater than one.

Sources: J. G. Calvo, A. Hernández, M. A. Porter and F. Sanchez,
"A two-patch epidemic model with nonlinear reinfection", arXiv:1907.08887 (2019),
Section 2 and Lemma 3.1 (Section 3.1),
https://doi.org/10.48550/arXiv.1907.08887.
-/

namespace DomainsTest.Biology.Epidemiology.TwoPatchReinfectionDiseaseFreeStability

open Filter Topology
open WantedExt.Biology.TwoPatchReinfectionDiseaseFreeStabilityWanted

example :
    (∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → Fin 6 → ℝ,
      IsIntegralCurveOn x (fun _ => field 1 1 1 1 1 1 1 1 1 1) (Set.Ici 0) →
      (∀ i, 0 ≤ x 0 i) ∧ ∑ i, x 0 i = 1 + 1 →
      dist (x 0) (diseaseFree 1 1) < δ →
      ∀ t, 0 ≤ t → dist (x t) (diseaseFree 1 1) < ε) ∧
    ∃ δ > 0, ∀ x : ℝ → Fin 6 → ℝ,
      IsIntegralCurveOn x (fun _ => field 1 1 1 1 1 1 1 1 1 1) (Set.Ici 0) →
      (∀ i, 0 ≤ x 0 i) ∧ ∑ i, x 0 i = 1 + 1 →
      dist (x 0) (diseaseFree 1 1) < δ →
      Tendsto x atTop (𝓝 (diseaseFree 1 1)) := by
  have h := diseaseFree_locallyAsymptoticallyStable
    1 1 1 1 1 1 1 1 1 1 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact h.1 (h.2 (by norm_num [R0u, R0r]))

example :
    ((∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → Fin 6 → ℝ,
      IsIntegralCurveOn x (fun _ => field 1 1 (5 / 2) (1 / 2) 1 1 1 1 1 1) (Set.Ici 0) →
      (∀ i, 0 ≤ x 0 i) ∧ ∑ i, x 0 i = 1 + 1 →
      dist (x 0) (diseaseFree 1 1) < δ →
      ∀ t, 0 ≤ t → dist (x t) (diseaseFree 1 1) < ε) ∧
    ∃ δ > 0, ∀ x : ℝ → Fin 6 → ℝ,
      IsIntegralCurveOn x (fun _ => field 1 1 (5 / 2) (1 / 2) 1 1 1 1 1 1) (Set.Ici 0) →
      (∀ i, 0 ≤ x 0 i) ∧ ∑ i, x 0 i = 1 + 1 →
      dist (x 0) (diseaseFree 1 1) < δ →
      Tendsto x atTop (𝓝 (diseaseFree 1 1))) ∧
      ¬ (R0u (5 / 2) 1 1 < 1) := by
  have h := diseaseFree_locallyAsymptoticallyStable
    1 1 (5 / 2) (1 / 2) 1 1 1 1 1 1 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h.1 (by norm_num [R0u, R0r]), by norm_num [R0u]⟩

end DomainsTest.Biology.Epidemiology.TwoPatchReinfectionDiseaseFreeStability
