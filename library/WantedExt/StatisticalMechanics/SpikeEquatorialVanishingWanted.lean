/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

@[expose] public section

set_option autoImplicit false

namespace WantedExt.StatisticalMechanics.SphericalSpike

/-- **Equatorial vanishing obstruction for degree-$p$ rank-one spikes.** Let $p\ge3$ be an
integer, let $\lambda>0$ be a fixed scalar, and let $u$ be the spike direction. On the unit
sphere, put $s(\sigma)=\lambda\langle\sigma,u\rangle^p$ and $m=\langle\sigma,u\rangle$.
At an equatorial point ($m=0$), the value $s(\sigma)$, the spherical gradient
$\lambda p m^{p-1}Qu$, and the spherical Hessian
$\lambda p(p-1)m^{p-2}(Qu)(Qu)^\top-p\lambda m^p I_T$ are all zero. Here
$T=(\mathbb R\sigma)^\perp$ and $Q$ projects orthogonally onto $T$.

As in `spherical_riemannian_derivatives`, the spherical gradient and Hessian are computed
from $G(x)=s((1/\|x\|)x)$ as $Q\nabla G(\sigma)$ and $QD(\nabla G)(\sigma)i$, where
$i:T\hookrightarrow\mathbb R^N$ is inclusion. Lean's division convention gives $G(0)=s(0)$;
the derivatives are evaluated on the unit sphere. The premise `_hAmplitude` records positive
signal amplitude in the landscape model; the equatorial equalities do not use its sign.

Source: G. Ben Arous, S. Mei, A. Montanari, and M. Nica, *The Landscape of the Spiked Tensor
Model*, CPAM 72 (2019), 2282–2330, [published edition](https://par.nsf.gov/servlets/purl/10122318),
§1, p. 2284, Eq. (1.4) defines the spike, and the following paragraph states the equatorial
vanishing of its spherical gradient and Hessian for $p\ge3$ and a unit signal direction.
Section 4.3, Eqs. (4.24), (4.30)–(4.31), gives the spike and projected derivative terms. The
source does not prove this statement in the radially constant extension encoding or state it
for a possibly non-unit signal direction. -/
theorem_wanted rankOneSpike_equatorial_vanishing (N p : ℕ) (hp : 3 ≤ p)
    (amplitude : ℝ) (_hAmplitude : 0 < amplitude)
    (u σ : EuclideanSpace ℝ (Fin N)) (hσ : ‖σ‖ = 1) (heq : inner ℝ σ u = 0) :
    let E := EuclideanSpace ℝ (Fin N)
    let s := fun x : E => amplitude * (inner ℝ x u) ^ p
    let T : Submodule ℝ E := (ℝ ∙ σ)ᗮ
    let Q := T.orthogonalProjectionOnto
    let G := fun x : E => s ((1 / ‖x‖) • x)
    let g := Q (gradient G σ)
    let H𝕊 := Q.comp ((fderiv ℝ (gradient G) σ).comp T.subtypeL)
    let m := inner ℝ σ u
    let uT := Q u
    s σ = 0 ∧
      (g = (amplitude * (p : ℝ) * m ^ (p - 1)) • uT ∧ g = 0) ∧
      (H𝕊 = (amplitude * (p : ℝ) * ((p : ℝ) - 1) * m ^ (p - 2)) •
          (innerSL ℝ uT).smulRight uT -
        ((p : ℝ) * amplitude * m ^ p) • ContinuousLinearMap.id ℝ T ∧ H𝕊 = 0)

end WantedExt.StatisticalMechanics.SphericalSpike
