/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.AnalyticCurrentsNefPositiveVolumeKahlerCurrent

/-!
# Kähler currents in nef classes of positive volume

The first example applies the theorem to `eta` assuming positive volume. The second takes general
`alpha` satisfying the theorem's hypotheses and obtains a representing current strictly positive on
a positive test form `beta` when `∫ eta ∧ beta > 0`.
-/

namespace MathlibExtTest.AlgebraicGeometry.AnalyticCurrentsNefPositiveVolumeKahlerCurrent

open MathlibExt.AlgebraicGeometry
open KahlerClassGeometry ManifoldDifferentialForms CoordinateFormIntegrals AnalyticCurrents
open scoped Manifold ContDiff

variable (n : ℕ) (hn : 0 < n) (M : Type) [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold 𝓘(ℝ, Coordinates n) ∞ M] [IsManifold 𝓘(ℂ, Coordinates n) ∞ M]
  [ExteriorTheory ℝ (Coordinates n) M] [FiniteDimensional ℝ (H2 n M)] (eta : KahlerStructure n M)

/-- With `ExteriorTheory` and finite-dimensional second real de Rham cohomology, the class of a
Kähler form is nef. -/
theorem kahler_nef : letI := cohomologyTopology n M
    classOfClosedTwoForm ℝ (Coordinates n) M eta.form ∈ closure (kahlerCone n M) := by
  let := cohomologyTopology n M
  exact subset_closure (KahlerStructure.class_mem n M eta)

variable [T2Space M] [CompactSpace M] [ConnectedSpace M] [SecondCountableTopology M]
  [WedgeTheory n M] [CurrentDifferentialTheory n M] (R : RealCoordinateMap n)
  (A : IntegrationAtlas n M) [IntegrationTheory n M R A]

-- The class of a Kähler form of positive volume contains a Kähler current.
example (hvolume : 0 < integral n M R A
    (castForm n M (Nat.mul_comm 2 n) (wedgePower n M eta.form.val n))) :
    ∃ T : Current n M 2, IsTypeOneOneCurrent n M T ∧ IsClosedCurrent n M T ∧
      Represents n M R A hn T eta.form ∧
      ∃ epsilon : ℝ, 0 < epsilon ∧ Dominates n M R A hn T eta.form.val epsilon :=
  WantedExt.AlgebraicGeometry.AnalyticCurrentsWanted.nef_positiveVolume_kahlerCurrent
    n hn M R A eta eta.form (kahler_nef n M eta) hvolume

-- The bound evaluated on one positive test form.
example (alpha : ClosedTwoForms n M)
    (hnef : letI := cohomologyTopology n M
      classOfClosedTwoForm ℝ (Coordinates n) M alpha ∈ closure (kahlerCone n M))
    (hvolume : 0 < integral n M R A
      (castForm n M (Nat.mul_comm 2 n) (wedgePower n M alpha.val n)))
    (beta : Forms n M (n * 2 - 2)) (hbeta : IsPositiveTest n M beta)
    (h : 0 < formFunctional n M R A 2 (by omega) eta.form.val beta) :
    ∃ T : Current n M 2, Represents n M R A hn T alpha ∧ 0 < T.functional beta := by
  obtain ⟨T, -, -, hT, epsilon, hepsilon, hdom⟩ :=
    WantedExt.AlgebraicGeometry.AnalyticCurrentsWanted.nef_positiveVolume_kahlerCurrent
      n hn M R A eta alpha hnef hvolume
  exact ⟨T, hT, (mul_pos hepsilon h).trans_le (hdom beta hbeta)⟩

end MathlibExtTest.AlgebraicGeometry.AnalyticCurrentsNefPositiveVolumeKahlerCurrent
