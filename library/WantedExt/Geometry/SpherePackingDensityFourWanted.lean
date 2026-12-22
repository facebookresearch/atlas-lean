/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Geometry.SpherePackingDensityFour
public import MathlibExt.Geometry.SpherePackingDensityFourLowerBoundDLOV2014Wanted
public import MathlibExt.Geometry.SpherePackingDensityFourClosure

@[expose] public section

open Filter MeasureTheory

namespace MathlibExt.Geometry.SpherePackingDensityFourWanted

/-!
# Sphere-packing density in four dimensions

Source: optimizationproblems `constants/36a.md`, frozen catalogue SHA256
`5be76ae842abb1b5154ab2fd538c4c5c4cebd91ee72b0fc009bd6ba99fd9b89b`;
H. Cohn and N. Elkies, *New upper bounds on sphere packings I*, Annals of
Mathematics 157 (2003), 689--714, arXiv:math/0110009, Appendix A and Table 3;
D. de Laat, F. M. de Oliveira Filho and F. Vallentin, *Upper bounds for packings
of spheres of several radii*, Forum of Mathematics, Sigma 2 (2014),
DOI 10.1017/fms.2014.24, arXiv:1206.2608, Section 1.4 and Table 1.

The observation-center supremum is taken before the radius limsup. The region
is the union of closed congruent balls; disjoint open interiors allow tangency.
Positive observation radii exclude a zero-volume denominator. `ENNReal` is
the complete-lattice measure codomain; the proved bound by one makes the
optimized value finite. No optimum-attainment assertion is made.

The three displayed upper decimals are approximations to the exact converted
expressions, not extra exact bounds.
The primary tables call their center-density numbers bounds. Their numerical
certificates have not been replayed here. Periodic approximation
(`periodicApproximation`) is proved in `MathlibExt.Geometry.PeriodicApproximation`,
the two CE2003 upper bounds are proved in
`MathlibExt.Geometry.SpherePackingDensityFourClosure`, and the de Laat–Oliveira–Vallentin
upper bound remains a `theorem_wanted` goal;
`lowerBound_dLOV2014_wanted` is proved, and `lowerBound_dLOV2014` is defined, in
`MathlibExt.Geometry.SpherePackingDensityFourLowerBoundDLOV2014Wanted`.
The catalogue states no open exact-value conjecture, so this is a WantedExt
entry, not an OpenConjectures entry.
-/

noncomputable section

/-- **Statement of the de Laat–Oliveira–Vallentin upper bound in dimension four.** The
proposition that the sphere packing density $\Delta_4$ of $\mathbb{R}^4$, the supremum of the
upper densities of all packings of congruent balls in $\mathbb{R}^4$, satisfies
$\Delta_4 \le \frac{\pi^2}{2} \cdot \frac{130587}{1000000}$.

Source: dLOV2014 Table 1, center-density upper bound `0.130587`,
converted exactly; displayed `0.644421…` is only an approximation. -/
def upperBound_dLOV2014 : Prop :=
  spherePackingDensity4 ≤ ENNReal.ofReal ((Real.pi ^ 2 / 2) * ((130587 : ℝ) / 1000000))

/-- **de Laat–Oliveira–Vallentin upper bound for sphere packing in dimension four.** The sphere
packing density $\Delta_4$ of $\mathbb{R}^4$, the supremum of the upper densities of all packings
of congruent balls in $\mathbb{R}^4$, satisfies
$\Delta_4 \le \frac{\pi^2}{2} \cdot \frac{130587}{1000000}$.

Source: dLOV2014 Table 1. Known literature bound; no Lean proof supplied. -/
theorem_wanted upperBound_dLOV2014_wanted : upperBound_dLOV2014

end
end MathlibExt.Geometry.SpherePackingDensityFourWanted
