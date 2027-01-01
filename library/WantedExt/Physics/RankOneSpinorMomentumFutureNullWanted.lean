/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace
import MathlibExt.Physics.TwistorIncidenceMinkowskiHermitianParametrisation

@[expose] public section

namespace WantedExt.Physics.RankOneSpinorMomentumFutureNullWanted

open Matrix

/-- **Spinor momentum matrix.** $P = \bar\pi\,\pi^{\mathsf T}$ is the $2 \times 2$ complex matrix
with entries $P_{ij} = \bar\pi_i \pi_j$, where the bar denotes entrywise complex conjugation. -/
public def spinorMomentum (π : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.vecMulVec (fun i => star (π i)) π

/-- **Rank-one spinor momentum is future null.** Let $\pi = (\pi_0, \pi_1)^{\mathsf T} \in
\mathbb{C}^2$ be a nonzero column, let the bar denote entrywise complex conjugation, and let
${\mathsf T}$ denote transpose. Then $P = \bar\pi\,\pi^{\mathsf T}$ is Hermitian of rank one, with
$\det P = 0$ and $\operatorname{tr} P = |\pi_0|^2 + |\pi_1|^2 > 0$. In particular, $P$ represents a
nonzero future-pointing null covector in signature $(+,-,-,-)$ under the Hermitian parametrisation
of real Minkowski space, with positive trace corresponding to positive time component.

Sources: I. Bars and M. Picón, “Single twistor description of massless, massive, AdS, and other
interacting particles,” Physical Review D 73 (2006), 064002, doi:10.1103/PhysRevD.73.064002;
arXiv:hep-th/0512091v1, Section 2, equations (10)–(11), and Section 3, item 3 immediately before
equation (23). -/
public theorem_wanted rank_one_spinor_momentum_future_null (π : Fin 2 → ℂ) (hπ : π ≠ 0) :
    (spinorMomentum π).IsHermitian ∧
    (spinorMomentum π).rank = 1 ∧
    (spinorMomentum π).det = 0 ∧
    (spinorMomentum π).trace = ((‖π 0‖ ^ 2 + ‖π 1‖ ^ 2 : ℝ) : ℂ) ∧
    0 < ‖π 0‖ ^ 2 + ‖π 1‖ ^ 2 ∧
    spinorMomentum π ≠ 0 ∧
    (∃ t x y z : ℝ,
      spinorMomentum π =
        ((Real.sqrt 2 : ℂ))⁻¹ • !![(t : ℂ) + z, x + y * Complex.I; x - y * Complex.I, t - z] ∧
      t ^ 2 - x ^ 2 - y ^ 2 - z ^ 2 = 0 ∧ 0 < t)

end WantedExt.Physics.RankOneSpinorMomentumFutureNullWanted
