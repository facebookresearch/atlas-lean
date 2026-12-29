/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.PNat.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.Connected.Clopen
public import MathlibExt.Geometry.Manifold.Riemannian.Laplacian

/-!
# Nodal sets in a Dirichlet eigenspace of the square

`Manifold.laplacian_vectorSpace` gives the directional derivative formula for the operator
on the Euclidean plane. The boundary values are imposed directly: the variational predicate
`NonnegativeDiscreteSpectrum.IsDirichletSpectrum` describes a whole sequence, not an
eigenfunction. For the separated modes, the one-dimensional identity
`MathlibExt.Analysis.ODE.DirichletSineEigenfunctions.dirichletSine_iteratedDeriv_two`
uses the unit-interval normalisation $\sqrt{2}\sin(k\pi x)$, with the derivative identity
valid for all real $x$.
-/

public section

open Real Set
open scoped Manifold

namespace DirichletLaplacian

/-- **Opening a nodal crossing in the square.** Put $I=(0,\pi)$, $Q=I^2$ and
$u_{pq}(x,y)=\sin(px)\sin(qy)$ for positive integers $p,q$. Each of $u_{31}$, $u_{13}$,
$v=u_{31}-u_{13}$ and $w=u_{31}-u_{13}/3$ is a Dirichlet eigenfunction of eigenvalue $10$:
it is nonzero somewhere in $Q$, continuous on the closed square, zero on its boundary and
of class $C^2$ in $Q$, where it satisfies $-\Delta f=10f$ for the Euclidean Laplacian.

Only zeros in $Q$ count. For $v$ these form the two diagonals $y=x$ and $y=\pi-x$,
whose intersection is the singleton consisting of $c=(\pi/2,\pi/2)$. For $w$ they are
exactly the points satisfying $\cos^2 x=\cos^2 y/3+1/6$. Define
$g(y)=\arccos\sqrt{\cos^2 y/3+1/6}$. On $I$ this function is continuous and takes values
in $(\pi/4,\arccos(1/\sqrt{6})]\subseteq(\pi/4,\pi/2)$. The nodal set of $w$ omits $c$
and has exactly two connected components: the graphs $x=g(y)$ and $x=\pi-g(y)$ for $y\in I$,
lying respectively in $x<\pi/2$ and $x>\pi/2$.

Source: The ATLAS account of the crossing credits the choice of combinations and their
illustration to [Victor Ivrii, *Partial Differential Equations* (7 June 2021 snapshot,
§13.3, Example 13.3.1(c), (13.3.1), p. 373, and Figure 13.5(d)–(e),
p. 374)][ivrii2021pde] (not read; unverified). The exact nodal equations, graph bounds
and component description are the ATLAS formulation, not attributed to the figure.
The trigonometric facts used there are `Real.sin_three_mul`, `Real.sin_pos_of_pos_of_lt_pi`
and `Real.strictAntiOn_cos`. -/
theorem_wanted square_nodal_crossing :
    let I := Ioo (0 : ℝ) π
    let Q := {z : EuclideanSpace ℝ (Fin 2) | z 0 ∈ I ∧ z 1 ∈ I}
    let u (p q : ℕ+) (z : EuclideanSpace ℝ (Fin 2)) :=
      sin ((p : ℕ) * z 0) * sin ((q : ℕ) * z 1)
    let eigen (f : EuclideanSpace ℝ (Fin 2) → ℝ) :=
      (∃ z ∈ Q, f z ≠ 0) ∧ ContinuousOn f (closure Q) ∧ EqOn f 0 (frontier Q) ∧
        ContDiffOn ℝ 2 f Q ∧
        ∀ z ∈ Q, -Manifold.laplacian 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) f z = 10 * f z
    let nodal (f : EuclideanSpace ℝ (Fin 2) → ℝ) := {z ∈ Q | f z = 0}
    let v := u 3 1 - u 1 3
    let w := u 3 1 - (1 / 3 : ℝ) • u 1 3
    let c : EuclideanSpace ℝ (Fin 2) := !₂[π / 2, π / 2]
    let D := {z ∈ Q | z 1 = z 0}
    let D' := {z ∈ Q | z 1 = π - z 0}
    let g (y : ℝ) := arccos (√(cos y ^ 2 / 3 + 1 / 6))
    let L := (fun y : ℝ => !₂[g y, y]) '' I
    let R := (fun y : ℝ => !₂[π - g y, y]) '' I
    eigen (u 3 1) ∧ eigen (u 1 3) ∧ eigen v ∧ eigen w ∧
      nodal v = D ∪ D' ∧ D ∩ D' = {c} ∧
      nodal w = {z ∈ Q | cos (z 0) ^ 2 = cos (z 1) ^ 2 / 3 + 1 / 6} ∧
      ContinuousOn g I ∧ MapsTo g I (Ioc (π / 4) (arccos (1 / √6))) ∧
      Ioc (π / 4) (arccos (1 / √6)) ⊆ Ioo (π / 4) (π / 2) ∧
      nodal w = L ∪ R ∧ IsConnected L ∧ IsConnected R ∧
      (∀ z ∈ L, z 0 < π / 2) ∧ (∀ z ∈ R, π / 2 < z 0) ∧
      Nat.card (ConnectedComponents ↥(nodal w)) = 2 ∧ c ∉ nodal w

end DirichletLaplacian
