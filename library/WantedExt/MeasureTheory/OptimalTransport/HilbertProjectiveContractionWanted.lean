/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.LinearAlgebra.Matrix.WeakErgodicityHilbertMetricForwardProductLe
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Real.Sqrt

/-!
# The Birkhoff–Hopf contraction theorem
-/

public section

namespace WantedExt.MeasureTheory.OptimalTransport.HilbertProjectiveContractionWanted

open Matrix
open WantedExt.Biology.Ecology.WeakErgodicityWanted (hilbertMetric)

variable {n m : ℕ}

/-- **Projective diameter of the image of a matrix.** For a real $n \times m$ matrix $K$ with
strictly positive entries, the projective diameter $\Delta(K)$ of the image
$K(\mathbb{R}^m_{>0})$ of the open positive orthant is the supremum of the Hilbert projective
distances $d_H(Kx, Ky)$ over all pairs of vectors $x, y \in \mathbb{R}^m_{>0}$, where
$d_H(u, v) = \log \max_i (u_i / v_i) + \log \max_i (v_i / u_i)$ is the Hilbert projective
metric.

Source: as defined on the repository page
[Birkhoff–Hopf contraction theorem in Hilbert's projective metric](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/MeasureTheory/optimal-transport/computational-and-inverse-optimal-transport/birkhoff-hopf-contraction-theorem.md),
which credits [G. Birkhoff, *Extensions of Jentzsch's theorem*][birkhoff1957extensions] (not
read; unverified), [E. Hopf, *An inequality for positive linear integral
operators*][hopf1963inequality] (not read; unverified), and [J. Franklin and J. Lorenz, *On the
scaling of multidimensional matrices* (Section 2)][franklin1989scaling] (not read;
unverified). -/
@[nolint unusedArguments]
noncomputable def projectiveDiameter [NeZero n] [NeZero m]
    (K : {K : Matrix (Fin n) (Fin m) ℝ // ∀ i j, 0 < K i j}) : ℝ :=
  sSup {d | ∃ x y : Fin m → ℝ, (∀ j, 0 < x j) ∧ (∀ j, 0 < y j) ∧
    d = hilbertMetric (K.val *ᵥ x) (K.val *ᵥ y)}

/-- **Birkhoff–Hopf contraction theorem.** Let $n, m \ge 1$ and let $K$ be a real $n \times m$
matrix with strictly positive entries, acting on the open positive orthants
$\mathbb{R}^m_{>0}$ and $\mathbb{R}^n_{>0}$ with the Hilbert projective metric $d_H$,
and let $\Delta(K)$ be the projective diameter of the image $K(\mathbb{R}^m_{>0})$. The
repository page states that

$$
\Delta(K) = \max_{i, i', j, j'} \log \frac{K_{ij} K_{i'j'}}{K_{ij'} K_{i'j}} < \infty,
$$

the maximum over $1 \le i, i' \le n$ and $1 \le j, j' \le m$, so that the distances
$d_H(Kx, Ky)$ for $x, y \in \mathbb{R}^m_{>0}$ are bounded above, and that for all
$x, y \in \mathbb{R}^m_{>0}$

$$
d_H(Kx, Ky) \le \lambda(K) \, d_H(x, y),
$$

where $\lambda(K) = \tanh(\Delta(K)/4) = (\sqrt{\eta(K)} - 1)/(\sqrt{\eta(K)} + 1) < 1$ with
$\eta(K) = e^{\Delta(K)} = \max_{i, i', j, j'} K_{ij} K_{i'j'} / (K_{ij'} K_{i'j}) \ge 1$.

Source: as stated on the repository page
[Birkhoff–Hopf contraction theorem in Hilbert's projective metric](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/MeasureTheory/optimal-transport/computational-and-inverse-optimal-transport/birkhoff-hopf-contraction-theorem.md),
which credits [G. Birkhoff, *Extensions of Jentzsch's theorem*][birkhoff1957extensions] (not
read; unverified), [E. Hopf, *An inequality for positive linear integral
operators*][hopf1963inequality] (not read; unverified), and [J. Franklin and J. Lorenz, *On the
scaling of multidimensional matrices* (Section 2)][franklin1989scaling] (not read;
unverified). -/
theorem_wanted hilbertMetric_mulVec_le_tanh_projectiveDiameter [NeZero n] [NeZero m]
    (K : {K : Matrix (Fin n) (Fin m) ℝ // ∀ i j, 0 < K i j}) :
    projectiveDiameter K = ⨆ (i : Fin n) (i' : Fin n) (j : Fin m) (j' : Fin m),
        Real.log (K.val i j * K.val i' j' / (K.val i j' * K.val i' j)) ∧
      BddAbove {d | ∃ x y : Fin m → ℝ, (∀ j, 0 < x j) ∧ (∀ j, 0 < y j) ∧
        d = hilbertMetric (K.val *ᵥ x) (K.val *ᵥ y)} ∧
      (∀ x y : Fin m → ℝ, (∀ j, 0 < x j) → (∀ j, 0 < y j) →
        hilbertMetric (K.val *ᵥ x) (K.val *ᵥ y) ≤
          Real.tanh (projectiveDiameter K / 4) * hilbertMetric x y) ∧
      Real.tanh (projectiveDiameter K / 4) =
        (Real.sqrt (Real.exp (projectiveDiameter K)) - 1) /
          (Real.sqrt (Real.exp (projectiveDiameter K)) + 1) ∧
      Real.tanh (projectiveDiameter K / 4) < 1 ∧
      Real.exp (projectiveDiameter K) = ⨆ (i : Fin n) (i' : Fin n) (j : Fin m) (j' : Fin m),
        K.val i j * K.val i' j' / (K.val i j' * K.val i' j) ∧
      1 ≤ Real.exp (projectiveDiameter K)

end WantedExt.MeasureTheory.OptimalTransport.HilbertProjectiveContractionWanted
