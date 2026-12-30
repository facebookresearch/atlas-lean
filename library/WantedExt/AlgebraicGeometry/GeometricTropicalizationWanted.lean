/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.AlgebraicGeometry.ValuativeTropicalization

/-!
# Lifting a prescribed residue point of an initial degeneration

Let `K` be a complete algebraically closed field with a nontrivial `NNReal`-valued valuation,
`I` an arbitrary Laurent ideal on a finite-dimensional split torus over `K`, and `t` a torus
point. Given a residue-field point `p` of the translated initial scheme, `initialPointLift` asks
for a `K`-point `x` of `V(I)` such that each `xᵢ / tᵢ` is a valuation-ring unit with residue `pᵢ`.
The support comparison in `MathlibExt.AlgebraicGeometry.GeometricTropicalizationInitialSupport`
does not prescribe these residues.

## References

* [W. Gubler, *A guide to tropicalizations*
  (Theorem 5.6 and Proposition 11.5)][gubler2011guide] (not read; unverified).
-/

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.GeometricTropicalizationWanted

open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ValuativeTropicalization

/-- Tropical lifting: let $K$ be a complete, algebraically closed field with a nontrivial
valuation $v$ with values in $ℝ_{≥0}$, $I$ an ideal of the Laurent polynomial ring
$K[\mathbb{Z}^n]$ and $t ∈ (K^×)^n$. For every point $p$ of the initial degeneration
$\mathrm{in}_t(I)$ with coordinates in the residue field of $v$: a point $x$ of $V(I)$ with
coordinates in $K$ and units $u_i$ of the valuation ring such that $x_i = t_i u_i$ and the
residue of $u_i$ is $p_i$ for every $i$ (`InitialPointLift`). -/
public def_wanted initialPointLift {K : Type} [Field K] [Valued K NNReal]
    [CompleteSpace K] [IsAlgClosed K]
    (_nontrivial : (Valued.v : Valuation K NNReal).IsNontrivial) {n : ℕ}
    (I : Ideal (CoordinateRing K n)) (t : Fin n → Kˣ)
    (p : Point (initialIdeal I t) (Residue (K := K))) : InitialPointLift I t p

end WantedExt.AlgebraicGeometry.GeometricTropicalizationWanted
