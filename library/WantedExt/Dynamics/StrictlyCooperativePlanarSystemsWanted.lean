/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Dynamics.PoincareBendixson
public import MathlibExt.Analysis.Calculus.Jacobian

@[expose] public section

namespace WantedExt.Dynamics

open MathlibExt.Dynamics.PoincareBendixsonWanted.Dynamics

/-- **Strictly cooperative planar systems.** Let `M : Set Plane` be open and
`F : Plane → Plane` be continuously differentiable on `M`. Writing `F = (f, g)`,
the system `ẋ = f(x, y)`, `ẏ = g(x, y)` is strictly cooperative on `M` exactly when
`∂ᵧf(x, y) > 0` and `∂ₓg(x, y) > 0` at every point of `M`.

The subtype's value is this proposition. Coordinates `0` and `1` denote `x` and
`y`; `WithLp.toLp` and `WithLp.ofLp` identify the Euclidean plane with its raw
coordinates. The cross partials are entries `(0, 1)` and `(1, 0)` of
`MetaMathlibExt.jacobianMatrix`, with output rows and input columns.

Source: Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems*,
AMS Graduate Studies in Mathematics 140, author's preliminary version, §7.1,
p. 213, (7.16)–(7.17); §6.2, p. 188, standing hypotheses following (6.7),
<https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=224>. -/
def_wanted strictlyCooperativePlanarSystem (M : Set Plane) (_hM : IsOpen M)
    (F : Plane → Plane) (_hF : ContDiffOn ℝ 1 F M) :
    let Fcoord : (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
      fun q => WithLp.ofLp (F (WithLp.toLp 2 q))
    { P : Prop // P ↔ ∀ p ∈ M,
      0 < MetaMathlibExt.jacobianMatrix Fcoord (WithLp.ofLp p) 0 1 ∧
      0 < MetaMathlibExt.jacobianMatrix Fcoord (WithLp.ofLp p) 1 0 }

end WantedExt.Dynamics
