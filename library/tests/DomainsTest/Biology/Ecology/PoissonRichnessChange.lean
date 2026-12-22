/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.PoissonRichnessChange

/-!
# Tests for the change in expected species richness under Poisson counts

Check the expected richness of one Poisson species; of two species whose counts are always equal,
a joint law with Poisson marginals that is not a product; and that the hypotheses of the
independent model can be met, with constant abundance and proportions on the whole line, where
the expected richness is constant and its derivative vanishes.

## Main results

* `DomainsTest.Biology.Ecology.PoissonRichnessChange.one_species`: a single species with a
  Poisson count of mean `λ` is present with probability `1 - exp (-λ)`.
* `DomainsTest.Biology.Ecology.PoissonRichnessChange.equal_counts`: two species with one shared
  Poisson count of mean `λ` give expected richness `2 (1 - exp (-λ))`.
* `DomainsTest.Biology.Ecology.PoissonRichnessChange.constant_model`: abundance `2` and
  proportions `1 / 2` for two species on the whole line satisfy the hypotheses of
  `hasDerivAt_integral_card_pos_pi`, which then gives derivative `0`.
-/

@[expose] public section

namespace DomainsTest.Biology.Ecology.PoissonRichnessChange

open MeasureTheory Real
open scoped NNReal Finset
open Domains.Biology.Ecology.PoissonRichnessChange MathlibExt.Probability.PoissonWeakConvergence

private theorem one_species (lam : ℝ≥0) :
    ∫ x, (#{i | 0 < x i} : ℝ)
        ∂(Measure.pi fun _ : Fin 1 => (poissonProbMeasure lam : Measure ℝ)) =
      1 - exp (-(lam : ℝ)) := by
  rw [integral_card_pos_eq_sum_one_sub_exp _ (fun _ => lam)
    (fun i => (measurePreserving_eval _ i).map_eq)]
  simp

private theorem equal_counts (lam : ℝ≥0) :
    ∫ x, (#{i | 0 < x i} : ℝ)
        ∂((poissonProbMeasure lam : Measure ℝ).map fun y (_ : Fin 2) => y) =
      2 * (1 - exp (-(lam : ℝ))) := by
  have hdiag : Measurable fun (y : ℝ) (_ : Fin 2) => y := measurable_pi_iff.2 fun _ =>
    measurable_id
  rw [integral_card_pos_eq_sum_one_sub_exp _ (fun _ => lam) fun i => by
    rw [Measure.map_map (measurable_pi_apply i) hdiag]
    exact Measure.map_id]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

private theorem constant_model (t : ℝ) :
    HasDerivAt (fun _ : ℝ => ∫ x, (#{i | 0 < x i} : ℝ)
        ∂(Measure.pi fun _ : Fin 2 => (poissonProbMeasure 1 : Measure ℝ))) 0 t := by
  have hmean : ((2 : ℝ) * (1 / 2)).toNNReal = 1 := by norm_num
  have h := (hasDerivAt_integral_card_pos_pi (k := 2) (by norm_num) isOpen_univ
    (A := fun _ => 2) (p := fun _ _ => 1 / 2) (differentiableOn_const _)
    (fun _ => differentiableOn_const _) (fun _ _ => by norm_num) (fun _ _ _ => by norm_num)
    (fun _ _ => by norm_num [Fin.sum_univ_two])
    (fun _ => Measure.pi fun _ : Fin 2 => (poissonProbMeasure 1 : Measure ℝ))
    (fun _ _ => by simp only [hmean]) (Set.mem_univ t)).2
  simpa using h

end DomainsTest.Biology.Ecology.PoissonRichnessChange
