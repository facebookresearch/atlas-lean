/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.Basic
public import MathlibExt.Analysis.PDE.HarmonicDecay
public import MathlibExt.Dynamics.PoincareBendixson

/-!
# Zero-edge Dirichlet data in a sector

The data of the zero-edge Dirichlet problem on a sector: the sector geometry (opening and
radial range), a function harmonic on the sector with zero limits on the radial edges, and
prescribed values on the circular arcs.
-/

@[expose] public section

namespace WantedExt.Analysis.ZeroEdgeDirichletDataWanted

open Filter
open scoped Topology
open MathlibExt.Dynamics.PoincareBendixsonWanted.Dynamics (Plane)
open MathlibExt.Analysis.AMR22Problem3027Wanted (IsHarmonicOn)

-- The polar point of radius r and angle θ: (r * cos θ, r * sin θ) in the plane.
private noncomputable def polarPoint (r θ : ℝ) : Plane :=
  EuclideanSpace.single 0 (r * Real.cos θ) + EuclideanSpace.single 1 (r * Real.sin θ)

/-- **Zero-edge Dirichlet data in a sector.** In polar coordinates
$(x,y) = (r\cos\theta, r\sin\theta)$, a sector with opening $0 < \alpha \le 2\pi$ has
$0 < \theta < \alpha$ and $a > 0$. The radial interval is chosen by an optional outer radius $b$
and an interior or exterior choice: without $b$ it is $0 < r < a$ (interior) or $a < r < \infty$
(exterior); with $b$ it is $a < r < b$, which requires $b > a$, and the exterior choice together
with $b$ never holds. Given $g : \mathbb{R}^2 \to \mathbb{R}$, the functions $u$ and $g$ form
zero-edge Dirichlet data when $u$ is harmonic on the sector (twice continuously differentiable
there, with vanishing Laplacian), tends to $0$ at each point of the two open radial edges
$\theta = 0, \alpha$, and tends to $g(p)$ at each point $p$ of the open circular arc $r = a$ and,
in the annular case, of the arc $r = b$, all as limits from within the sector. When
$\alpha = 2\pi$ the two edges coincide as sets, forming the two sides of a cut.

Source: Victor Ivrii, *Partial Differential Equations*, University of Toronto APM346, §6.3.1,
(6.3.3), p. 219; §6.5.2, (6.5.10)–(6.5.12) and the three radial intervals following (6.5.14),
pp. 232–233; cut disk in Example 6.5.2, p. 234
(https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=242). -/
public def_wanted IsZeroEdgeDirichletData (α a : ℝ) (b : Option ℝ)
    (isExterior : Bool) (u g : Plane → ℝ) : { P : Prop //
    P ↔ 0 < α ∧ α ≤ 2 * Real.pi ∧
      0 < a ∧
      (match b, isExterior with
        | none, _ => True
        | some b0, false => a < b0
        | some _, true => False) ∧
      IsHarmonicOn
        ({x | ∃ r θ, (match b, isExterior with
            | none, false => r ∈ Set.Ioo 0 a
            | none, true => r ∈ Set.Ioi a
            | some b0, false => r ∈ Set.Ioo a b0
            | some _, true => False) ∧ θ ∈ Set.Ioo 0 α ∧
          x = polarPoint r θ} : Set Plane) u ∧
      (∀ p ∈ ({x | ∃ r, (match b, isExterior with
            | none, false => r ∈ Set.Ioo 0 a
            | none, true => r ∈ Set.Ioi a
            | some b0, false => r ∈ Set.Ioo a b0
            | some _, true => False) ∧ x = polarPoint r 0} : Set Plane),
        Tendsto u (𝓝[{x | ∃ r θ, (match b, isExterior with
            | none, false => r ∈ Set.Ioo 0 a
            | none, true => r ∈ Set.Ioi a
            | some b0, false => r ∈ Set.Ioo a b0
            | some _, true => False) ∧ θ ∈ Set.Ioo 0 α ∧
          x = polarPoint r θ}] p) (𝓝 0)) ∧
      (∀ p ∈ ({x | ∃ r, (match b, isExterior with
            | none, false => r ∈ Set.Ioo 0 a
            | none, true => r ∈ Set.Ioi a
            | some b0, false => r ∈ Set.Ioo a b0
            | some _, true => False) ∧ x = polarPoint r α} : Set Plane),
        Tendsto u (𝓝[{x | ∃ r θ, (match b, isExterior with
            | none, false => r ∈ Set.Ioo 0 a
            | none, true => r ∈ Set.Ioi a
            | some b0, false => r ∈ Set.Ioo a b0
            | some _, true => False) ∧ θ ∈ Set.Ioo 0 α ∧
          x = polarPoint r θ}] p) (𝓝 0)) ∧
      ∀ p ∈ ({x | ∃ c θ, (match b, isExterior with
          | none, _ => c = a
          | some b0, false => c = a ∨ c = b0
          | some _, true => False) ∧
          θ ∈ Set.Ioo 0 α ∧ x = polarPoint c θ} : Set Plane),
        Tendsto u (𝓝[{x | ∃ r θ, (match b, isExterior with
            | none, false => r ∈ Set.Ioo 0 a
            | none, true => r ∈ Set.Ioi a
            | some b0, false => r ∈ Set.Ioo a b0
            | some _, true => False) ∧ θ ∈ Set.Ioo 0 α ∧
          x = polarPoint r θ}] p) (𝓝 (g p)) }

end WantedExt.Analysis.ZeroEdgeDirichletDataWanted
