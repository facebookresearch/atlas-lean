/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.AnalyticPeriodSourcesTatePowerSeries

/-!
# Tests for the restricted power series Tate pair

The zero-variable scalar map is onto, and each variable of the polydisc belongs to the plus ring.
-/

noncomputable section

open MathlibExt.AlgebraicGeometry AnalyticTateAdicModels AnalyticProperSmoothSources
open WantedExt.AlgebraicGeometry.AnalyticPeriodSources MvPowerSeries Filter Topology

variable (p : ℕ) (P : TatePair p)

example : Function.Surjective (tatePowerSeries p P 0).scalar.hom := by
  intro f
  let T := tatePowerSeries p P 0
  refine ⟨coeff 0 (T.coordinates f).val, T.coordinates.injective (Subtype.ext ?_)⟩
  apply MvPowerSeries.ext
  intro d
  rw [Subsingleton.elim d 0]
  exact (T.scalar_coefficients _ 0).trans (by simp)

example (n : ℕ) (j : Fin n) : ∃ f ∈ (tatePowerSeries p P n).pair.plus,
    ((tatePowerSeries p P n).coordinates f).val = X j := by
  classical
  let T := tatePowerSeries p P n
  have hX : X j ∈ T.series := by
    apply (T.restricted _).mpr
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [eventually_cofinite_ne (Finsupp.single j 1)] with d hd
    simp [X_def, coeff_monomial, hd]
  refine ⟨T.coordinates.symm ⟨X j, hX⟩, (T.plus_coefficients _).mpr ?_, ?_⟩
  · intro d
    rw [T.coordinates.apply_symm_apply]
    change coeff d (X j : MvPowerSeries (Fin n) P.ring) ∈ P.plus
    rw [X_def, coeff_monomial]
    split <;> simp
  · exact congrArg Subtype.val (T.coordinates.apply_symm_apply ⟨X j, hX⟩)

-- A single zero neighborhood excludes unit coefficients at every degree simultaneously.
example (n : ℕ) (V : Set P.ring) (hV : V ∈ 𝓝 0) (h1 : (1 : P.ring) ∉ V) :
    ∃ U ∈ 𝓝 (0 : (tatePowerSeries p P n).pair.ring), ∀ f ∈ U, ∀ d,
      coeff d ((tatePowerSeries p P n).coordinates f).val ≠ 1 := by
  let T := tatePowerSeries p P n
  let U := {f : T.pair.ring | ∀ d, coeff d (T.coordinates f).val ∈ V}
  refine ⟨U, (T.coefficient_neighborhoods U).mpr ⟨V, hV, Set.Subset.rfl⟩, ?_⟩
  exact fun _ hf d he => h1 (he ▸ hf d)
