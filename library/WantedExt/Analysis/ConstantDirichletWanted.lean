/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.PDE.HarmonicDecay
public import MathlibExt.Geometry.Manifold.SmoothBoundary

/-!
# Constant Dirichlet data on a bounded smooth set

Among real functions of class $C^2$ up to the boundary of a bounded open set with smooth boundary
in $\mathbb R^n$ ($n \ge 1$), the Dirichlet problem with constant boundary data has precisely the
constant solution.

## Main declarations

* `constantDirichlet_of_smoothBoundary`: being harmonic in the set with constant boundary values
  holds exactly for the functions constant on the closure.

Sources:
- J. Kinnunen, _Partial Differential Equations_, Aalto University, 2025, §4.3, pp. 101–102
  (https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=104): bounded open set, smooth boundary and
  classical regularity up to the boundary; Definition 4.1, p. 97
  (https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=100): harmonicity.
- Kinnunen, §4.3, Example 4.10, p. 103
  (https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=106): constant boundary data, via
  Remarks 4.8(1)–(2), pp. 102–103 (https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=105).
-/

@[expose] public section

open scoped Manifold

namespace WantedExt.Analysis.ConstantDirichletWanted

open Set MathlibExt.Analysis.AMR22Problem3027Wanted

/-- **Constant Dirichlet data on a bounded smooth set.** Let $\Omega\subset\mathbb R^n$ be bounded
and open with smooth boundary, where $n\ge1$, and fix $c\in\mathbb R$.
Among real functions of class $C^2(\overline\Omega)$, $u$ is harmonic in $\Omega$ and equal
to $c$ on $\partial\Omega$ if and only if $u$ is equal to $c$ on $\overline\Omega$: the Dirichlet
problem with constant boundary data has precisely the constant solution $u\equiv c$.

Source: J. Kinnunen, _Partial Differential Equations_, Aalto University, 2025, §4.3, Example 4.10,
p. 103 (https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=106), with uniqueness from
Remarks 4.8(1)–(2), pp. 102–103 (https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=105). -/
theorem_wanted constantDirichlet_of_smoothBoundary {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {c : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ} (hn : 1 ≤ n) (hΩ : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω)
    (hsmooth : Manifold.HasSmoothBoundary (𝓘(ℝ, EuclideanSpace ℝ (Fin n))) Ω)
    (hreg : ContDiffOn ℝ 2 u (closure Ω)) :
    (IsHarmonicOn Ω u ∧ EqOn u (fun _ => c) (frontier Ω)) ↔
      EqOn u (fun _ => c) (closure Ω)

end WantedExt.Analysis.ConstantDirichletWanted
