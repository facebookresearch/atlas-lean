/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-! # Persistence of normally hyperbolic critical manifolds -/

public section

namespace WantedExt.Dynamics.FenichelPersistenceWanted

open Set
open scoped ContDiff Manifold Topology

variable {k l : ℕ}

local notation "ℝᵏ" => (Fin k → ℝ)
local notation "ℝˡ" => (Fin l → ℝ)

/-- **Fenichel's first theorem**, in the formulation attributed to Hek. For positive dimensions
`k, l`, let `f, g` be jointly `C^∞` in `(u, v, ε)` and consider `u' = f`, `v' = ε g`.
Let `M₀` be the image of a smooth embedding `ι₀` of a compact `l`-manifold `M`, possibly
with boundary. On `M₀` suppose `f(u, v, 0) = 0` and every complex eigenvalue of the fast
Jacobian `Dᵤ f(u, v, 0)` has nonzero real part.

For each integer `r ≥ 1`, Hek's persistence statement asks for `ε₀, K > 0` and, for every
`0 < ε < ε₀`, a `C^r` embedding `ι ε` of the same `M`, so its image `Mε` is `C^r`-diffeomorphic
to `M₀`. The Hausdorff distance in the max norm is at most `K ε`. Local invariance means that
any solution segment from a point of `Mε` to a point outside, in either time direction,
meets the image of the manifold boundary.

If `M₀` is the graph of `p₀` over a compact set `C`, the same `Mε` are graphs of functions
`p ε` over `C` tending uniformly to `p₀`. In slow time `τ = ε t`, solutions there correspond
exactly to solutions in `C` of `dv/dτ = g(p ε v, v, ε)`. These right-hand sides converge
uniformly on `C` to the reduced field `g(p₀ v, v, 0)` as `ε` tends to zero from above.

Source: [G. Hek, *Geometric singular perturbation theory in biological practice*
(§1.1, pp. 348–349; Theorem 2 and discussion, pp. 354–355, (2.1))][hek2010geometric]
(not read; unverified). -/
theorem_wanted fenichelPersistence [NeZero k] [NeZero l]
    (f : (ℝᵏ × ℝˡ) × ℝ → ℝᵏ) (g : (ℝᵏ × ℝˡ) × ℝ → ℝˡ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {M : Type*} [TopologicalSpace M] [CompactSpace M] [ChartedSpace (EuclideanHalfSpace l) M]
    [IsManifold (𝓡∂ l) ∞ M] (ι₀ : M → ℝᵏ × ℝˡ)
    (hι₀ : Manifold.IsSmoothEmbedding (𝓡∂ l) 𝓘(ℝ, ℝᵏ × ℝˡ) ∞ ι₀)
    (hcrit : ∀ z ∈ range ι₀, f (z, 0) = 0)
    (hhyp : ∀ z ∈ range ι₀,
      let D := fderiv ℝ (fun u => f ((u, z.2), 0)) z.1
      let J := (LinearMap.toMatrix' D.toLinearMap).map Complex.ofReal
      ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toLin' J) μ → μ.re ≠ 0)
    (r : ℕ) (hr : 1 ≤ r) :
    let field := fun (ε : ℝ) (_ : ℝ) (z : ℝᵏ × ℝˡ) => (f (z, ε), ε • g (z, ε))
    ∃ ε₀ K : ℝ, 0 < ε₀ ∧ 0 < K ∧ ∃ ι : ℝ → M → ℝᵏ × ℝˡ,
      (∀ ε ∈ Ioo 0 ε₀,
        Manifold.IsSmoothEmbedding (𝓡∂ l) 𝓘(ℝ, ℝᵏ × ℝˡ) r (ι ε) ∧
        Metric.hausdorffDist (range (ι ε)) (range ι₀) ≤ K * ε ∧
        ∀ (z : ℝ → ℝᵏ × ℝˡ) (s t : ℝ), IsIntegralCurveOn z (field ε) (uIcc s t) →
          z s ∈ range (ι ε) → z t ∉ range (ι ε) →
          ∃ a ∈ uIcc s t, z a ∈ ι ε '' (𝓡∂ l).boundary M) ∧
      ∀ (C : Set ℝˡ) (p₀ : ℝˡ → ℝᵏ), IsCompact C → range ι₀ = (fun v => (p₀ v, v)) '' C →
        ∃ p : ℝ → ℝˡ → ℝᵏ, TendstoUniformlyOn p p₀ (𝓝[>] 0) C ∧
          (∀ ε ∈ Ioo 0 ε₀, range (ι ε) = (fun v => (p ε v, v)) '' C ∧
            ∀ (v : ℝ → ℝˡ) (I : Set ℝ), OrdConnected I → MapsTo v I C →
              (IsIntegralCurveOn v (fun _ w => g ((p ε w, w), ε)) I ↔
                IsIntegralCurveOn (fun t => (p ε (v (ε * t)), v (ε * t))) (field ε)
                  ((fun t => ε * t) ⁻¹' I))) ∧
          TendstoUniformlyOn (fun ε v => g ((p ε v, v), ε))
            (fun v => g ((p₀ v, v), 0)) (𝓝[>] 0) C

end WantedExt.Dynamics.FenichelPersistenceWanted
