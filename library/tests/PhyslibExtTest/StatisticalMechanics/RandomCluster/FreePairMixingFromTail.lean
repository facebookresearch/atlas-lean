/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib
public import PhyslibExt.StatisticalMechanics.RandomCluster.FreePairMixingFromTail

/-!
# Tests for `PhyslibExt.StatisticalMechanics.RandomCluster.FreePairMixingFromTail`

In `ℤ²` at `p = 1/2` (`q = 2`):
* `freeAxisTranslationPower_eq_pow` at `n = 3`;
* `freeInfiniteVolume_axisShift_ergodic`: the unit axis shift is ergodic for the free measure;
* `freeInfiniteVolume_pairMixing_q2`: the free measure satisfies pair mixing.

For every `d ≥ 1`, pair mixing gives the condition `ftb_FarBoxProductDom` of `FKTwoBoxDecoupling`
for the free measures.
-/

@[expose] public section

namespace PhyslibExtTest.StatisticalMechanics.RandomCluster.FreePairMixingFromTail

open MeasureTheory _root_.StatMech _root_.StatMech.FK _root_.StatMech.Lattice

-- The `n`-th axis translation is the `n`-th power of the unit one.
example : freeAxisTranslationPower (d := 2) one_le_two 3 = freeAxisTranslation one_le_two ^ 3 :=
  freeAxisTranslationPower_eq_pow one_le_two 3

-- The unit axis shift is ergodic for the free FK-Ising measure on `ℤ²`.
example := freeInfiniteVolume_axisShift_ergodic (d := 2) one_le_two (p := 1 / 2) (by norm_num)
  (by norm_num)

-- Pair mixing of the free FK-Ising measure on `ℤ²`.
example := freeInfiniteVolume_pairMixing_q2 (d := 2) one_le_two (p := 1 / 2) (by norm_num)
  (by norm_num)

-- For `d ≥ 1` the free measures satisfy the far-box product domination of `FKTwoBoxDecoupling`.
example {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    ftb_FarBoxProductDom hp hp1
      (fun m => (freeFiniteMeasure d m hp hp1 (by norm_num : (0 : ℝ) < 2)
        : Measure (ConfigSpace (Sym2 (Site d)))))
      (freeInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2)
        : Measure (ConfigSpace (Sym2 (Site d)))) := by
  intro P δ hδ
  obtain ⟨g, hg⟩ := freeInfiniteVolume_pairMixing_q2 hd hp hp1 P (δ / 2) (half_pos hδ)
  have hbox : ∀ᶠ m in Filter.atTop, ∀ T ∈ P, ∀ T' ∈ P,
      |(freeFiniteMeasure d m hp hp1 (by norm_num : (0 : ℝ) < 2)
            : Measure (ConfigSpace (Sym2 (Site d)))).real (fmu_multiOpen T)
          * (freeFiniteMeasure d m hp hp1 (by norm_num : (0 : ℝ) < 2)
            : Measure (ConfigSpace (Sym2 (Site d)))).real (fmu_multiOpen T')
        - (freeInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2)
              : Measure (ConfigSpace (Sym2 (Site d)))).real (fmu_multiOpen T)
          * (freeInfiniteVolume d hp hp1 (by norm_num : (0 : ℝ) < 2)
              : Measure (ConfigSpace (Sym2 (Site d)))).real (fmu_multiOpen T')| < δ / 2 := by
    rw [Filter.eventually_all_finset P]
    intro T _
    rw [Filter.eventually_all_finset P]
    intro T' _
    simpa only [Real.dist_eq] using
      Metric.tendsto_nhds.mp (ftb_boxProd_multiOpen_tendsto_free T T' hp hp1) (δ / 2) (half_pos hδ)
  filter_upwards [hbox] with m hm
  refine ⟨g, fun T hT T' hT' => ?_⟩
  have h1 := (abs_lt.mp (hg T hT T' hT')).2
  have h2 := (abs_lt.mp (hm T hT T' hT')).1
  linarith

end PhyslibExtTest.StatisticalMechanics.RandomCluster.FreePairMixingFromTail
