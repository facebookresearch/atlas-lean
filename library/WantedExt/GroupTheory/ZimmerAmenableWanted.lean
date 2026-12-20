/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import MathlibExt.GroupTheory.LeftInvariantMean

@[expose] public section

open MeasureTheory

namespace WantedExt.GroupTheory.ZimmerAmenableWanted

structure ZimmerConditionalExpectation (G S : Type*) [Group G]
    [MeasurableSpace G] [MeasurableSpace S] [MulAction G S]
    (μ : Measure G) (ν : Measure S) extends
    Lp ℝ ⊤ (μ.prod ν) →L[ℝ] Lp ℝ ⊤ ν where
  norm_one : ‖toContinuousLinearMap‖ = 1
  positive : ∀ f : Lp ℝ ⊤ (μ.prod ν),
    (∀ᵐ x ∂μ.prod ν, 0 ≤ f x) → ∀ᵐ s ∂ν, 0 ≤ toContinuousLinearMap f s
  normalized : ∃ f : Lp ℝ ⊤ (μ.prod ν),
    (∀ᵐ x ∂μ.prod ν, f x = 1) ∧ ∀ᵐ s ∂ν, toContinuousLinearMap f s = 1
  equivariant : ∀ (g : G) (f : Lp ℝ ⊤ (μ.prod ν)),
    ∃ f' : Lp ℝ ⊤ (μ.prod ν),
      (∀ᵐ x ∂μ.prod ν, f' x = f (g⁻¹ * x.1, g⁻¹ • x.2)) ∧
        ∀ᵐ s ∂ν, toContinuousLinearMap f' s = toContinuousLinearMap f (g⁻¹ • s)
  module_map : ∀ (h : Lp ℝ ⊤ ν) (f : Lp ℝ ⊤ (μ.prod ν)),
    ∃ k : Lp ℝ ⊤ (μ.prod ν),
      (∀ᵐ x ∂μ.prod ν, k x = h x.2 * f x) ∧
        ∀ᵐ s ∂ν, toContinuousLinearMap k s = h s * toContinuousLinearMap f s
  extends_pullback : ∀ h : Lp ℝ ⊤ ν, ∃ k : Lp ℝ ⊤ (μ.prod ν),
    (∀ᵐ x ∂μ.prod ν, k x = h x.2) ∧ toContinuousLinearMap k = h

/-- **Zimmer-amenable G-space.** For a locally compact second-countable Hausdorff topological
group `G` with a Haar measure `μ`, and a standard Borel probability space `(S, ν)` with a Borel
measure-class-preserving left action, Zimmer amenability is the predicate `P` defined by
`P ↔ Nonempty (ZimmerConditionalExpectation G S μ ν)`.

Thus `P` holds exactly when there exists a bounded real-linear operator
`M : L∞(G × S, μ.prod ν) → L∞(S, ν)` with `‖M‖ = 1`, positive almost everywhere,
satisfying `M(1) = 1`, extending pullback along `pr_S`, and satisfying
`M((h ∘ pr_S) * f) = h * M(f)` for every `h` and `f`. It is equivariant for
`(g • f)(h, s) = f(g⁻¹ * h, g⁻¹ • s)` and `(g • u)(s) = u(g⁻¹ • s)`.
Pullbacks, products, and translations are specified by `L∞` representatives and almost-everywhere
identities; the group action need only preserve the measure class.

Sources: R. J. Zimmer, *Amenable ergodic group actions and an application to Poisson boundaries
of random walks*, J. Funct. Anal. 27 (1978), 350–372, DOI 10.1016/0022-1236(78)90013-7;
N. Monod, *Continuous Bounded Cohomology of Locally Compact Groups*, LNM 1758 (2001),
DOI 10.1007/b80626; N. Monod, *On the bounded cohomology of semi-simple groups, S-arithmetic
groups and products*, J. Reine Angew. Math. 640 (2010), 167–202,
DOI 10.1515/CRELLE.2010.024, arXiv:0710.5361v1, Section 3.A. -/
def_wanted ZimmerAmenable (G S : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace S] [StandardBorelSpace S]
    [MulAction G S] (μ : Measure G) [μ.IsHaarMeasure]
    (ν : Measure S) [IsProbabilityMeasure ν]
    (borel_action : Measurable (fun x : G × S ↦ x.1 • x.2))
    (nonsingular : ∀ g : G, QuasiMeasurePreserving (fun s : S ↦ g • s) ν ν) :
    {P : Prop // P ↔ Nonempty (ZimmerConditionalExpectation G S μ ν)}

end WantedExt.GroupTheory.ZimmerAmenableWanted
