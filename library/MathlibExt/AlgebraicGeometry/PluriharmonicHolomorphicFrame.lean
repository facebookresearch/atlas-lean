/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.BarConnectionCoordinates
import MathlibExt.AlgebraicGeometry.BarGaugeCoordinateStep
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Local holomorphic frames from pluriharmonicity

For a smooth complex bundle with a Hermitian metric and a pluriharmonic connection on a
Hausdorff second-countable manifold smooth over both the reals and the complex numbers,
only the first pluriharmonic equation is needed. We solve in coordinates and pull back
the normalized gauge to an open subset of the original smooth frame.
-/

noncomputable section

open MathlibExt.AlgebraicGeometry.KahlerClassGeometry
open MathlibExt.AlgebraicGeometry.SmoothHarmonicBundleGeometry
open MathlibExt.AlgebraicGeometry.HarmonicHolomorphicFrameModels
open Filter Topology Set TopologicalSpace LocalBar
open scoped Matrix.Norms.Operator ContDiff Manifold

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  {r : ℕ}

open scoped Matrix.Norms.Elementwise in
private theorem pullback_gauge [IsManifold 𝓘(ℝ, Coordinates n) ∞ M]
    [IsManifold 𝓘(ℂ, Coordinates n) ∞ M]
    (B : SmoothComplexBundle n M r) (h : HermitianMetric B) (A : SmoothConnection B)
    (x : M) (i : Fin B.count) (hi : x ∈ B.core.baseSet i)
    (C : Coordinates n → Coordinates n → Matrices r) (Q : Coordinates n → Matrices r)
    (h0 : Q (extChartAt 𝓘(ℝ, Coordinates n) x x) = 1)
    (hq : ∀ᶠ z in 𝓝 (extChartAt 𝓘(ℝ, Coordinates n) x x), ContDiffAt ℝ ∞ Q z ∧
      IsUnit (Q z) ∧ ∀ v, bar Q v z + C v z * Q z = 0)
    (hc : ∀ᶠ y in 𝓝 x, ∀ u : Coordinates n,
      let L := mfderiv 𝓘(ℝ, Coordinates n) 𝓘(ℝ, Coordinates n) (extChartAt 𝓘(ℝ, Coordinates n) x) y
      C (L u) (extChartAt 𝓘(ℝ, Coordinates n) x y) = extractedBarConnection B h A i y u ∧
        L (Complex.I • u) = Complex.I • (show Coordinates n from L u)) :
    Nonempty (LocalHolomorphicFrame B h A x) := by
  let φ := extChartAt 𝓘(ℝ, Coordinates n) x
  have hm := (contMDiffAt_extChartAt (I := 𝓘(ℝ, Coordinates n)) (n := ∞) (x := x))
  have hd : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, Coordinates n) 𝓘(ℝ, Coordinates n) ∞ φ y := by
    filter_upwards [(chartAt (Coordinates n) x).open_source.mem_nhds (mem_chart_source _ x)]
      with y hy
    exact contMDiffOn_extChartAt.contMDiffAt ((chartAt _ x).open_source.mem_nhds hy)
  obtain ⟨s, hs, ho, hx⟩ := mem_nhds_iff.mp
    (((B.core.isOpen_baseSet i).eventually_mem hi).and
      (hd.and ((hm.continuousAt.eventually hq).and hc)))
  let U : Opens M := ⟨s, ho⟩
  refine ⟨⟨U, hx, i, fun _ hy => (hs hy).1, Q ∘ φ, ?_, ?_, ?_, h0⟩⟩
  · intro y hy
    obtain ⟨-, hφ, hQ, -⟩ := hs hy
    exact (hQ.1.contMDiffAt.comp y hφ).contMDiffWithinAt
  · exact fun y => (hs y.property).2.2.1.2.1
  · intro y u
    obtain ⟨-, hφ, hQ, hC⟩ := hs y.property
    let L := mfderiv 𝓘(ℝ, Coordinates n) 𝓘(ℝ, Coordinates n) φ y.val
    have hd' := mfderiv_comp y.val (hQ.1.contMDiffAt.mdifferentiableAt (by simp))
      (hφ.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at hd'
    have he (v : Coordinates n) : mfderivWithin 𝓘(ℝ, Coordinates n) 𝓘(ℝ, Matrices r)
        (Q ∘ φ) (U : Set M) y.val v = fderiv ℝ Q (φ y.val) (L v) := by
      rw [mfderivWithin_of_isOpen U.isOpen y.property]
      exact DFunLike.congr_fun hd' v
    have h := hQ.2.2 (L u)
    obtain ⟨h1, h2⟩ := hC u
    unfold barGaugeValue
    rw [he, he, ← h1]
    unfold bar at h
    erw [← h2] at h
    exact h

/-- The actual integrable bar connection admits new local holomorphic frames. -/
public def pluriharmonic_local_holomorphic_frame [T2Space M] [SecondCountableTopology M]
    [IsManifold 𝓘(ℝ, Coordinates n) ∞ M] [IsManifold 𝓘(ℂ, Coordinates n) ∞ M]
    (B : SmoothComplexBundle n M r) (h : HermitianMetric B) (A : SmoothConnection B)
    (hh : IsPluriharmonic B h A) (x : M) : LocalHolomorphicFrame B h A x := by
  apply Classical.choice
  have hi := B.core.mem_baseSet_at x
  obtain ⟨U, C, hC, he, hc⟩ := chart_system B h A _ hh x hi
  obtain ⟨Q, h0, hq⟩ := local_gauge (extChartAt 𝓘(ℝ, Coordinates n) x x)
    (PiLp.basisFun 2 ℂ (Fin n)) U C hC he
  refine pullback_gauge B h A x _ hi C Q h0 ?_ hc
  filter_upwards [hq] with y hy
  exact ⟨matrix_smooth_iff.mpr hy.1, hy.2.1, hy.2.2⟩
