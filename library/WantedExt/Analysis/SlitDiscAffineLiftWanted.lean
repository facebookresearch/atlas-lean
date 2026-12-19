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
public import Mathlib.Topology.Defs.Filter
public import MathlibExt.Dynamics.PoincareBendixson
public import MathlibExt.Analysis.PDE.HarmonicDecay

/-!
# Affine lift of equal data on the two slit faces

Statement of the affine reduction in Ivrii's slit-disc example: under $u=1+x+w$,
the Dirichlet problem with equal data on both faces of the cut becomes a harmonic
problem with homogeneous data on the cut.
-/

public section

namespace WantedExt.Analysis.SlitDiscAffineLiftWanted

open MathlibExt.Analysis.AMR22Problem3027Wanted
open MathlibExt.Dynamics.PoincareBendixsonWanted.Dynamics
open Topology Filter

-- Slit unit disc: open unit disc minus the nonpositive x-axis.
private def slitDisc : Set Plane :=
  {p | ‖p‖ < 1 ∧ ¬(p 1 = 0 ∧ p 0 ≤ 0)}

-- Polar coordinate map.
private noncomputable def polar (r θ : ℝ) : Plane :=
  EuclideanSpace.single 0 (r * Real.cos θ) +
    EuclideanSpace.single 1 (r * Real.sin θ)

/-- **Affine lift of equal data on the two slit faces.** Let $D=\{(x,y):x^2+y^2<1\}\setminus\{(x,0):x\le0\}$ and write $(x,y)=(r\cos\theta,r\sin\theta)$. Let $u,w:\mathbb R^2\to\mathbb R$ satisfy $u=1+x+w$ on $D$. Then $u$ is harmonic on $D$, with $u(r\cos\theta,r\sin\theta)\to1-r$ as $\theta\to\pi^-$ and as $\theta\to-\pi^+$ for every $0<r<1$ and $u(r\cos\theta,r\sin\theta)\to0$ as $r\to1^-$ for every $-\pi<\theta<\pi$, if and only if $w$ is harmonic on $D$ with the same two face limits equal to $0$ and $w(r\cos\theta,r\sin\theta)\to-1-\cos\theta$ as $r\to1^-$. Source: V. Ivrii, Partial Differential Equations (https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf), §6.5.2, Example 6.5.2, problem and affine reduction, p. 234; polar coordinates in §6.3.1, p. 219. -/
theorem_wanted affine_lift_slit_faces (u w : Plane → ℝ)
    (hrel : ∀ p ∈ slitDisc, u p = 1 + p 0 + w p) :
    (IsHarmonicOn slitDisc u
      ∧ (∀ r : ℝ, 0 < r → r < 1 →
          Tendsto (fun θ => u (polar r θ)) (𝓝[<] Real.pi) (𝓝 (1 - r)))
      ∧ (∀ r : ℝ, 0 < r → r < 1 →
          Tendsto (fun θ => u (polar r θ)) (𝓝[>] (-Real.pi)) (𝓝 (1 - r)))
      ∧ (∀ θ : ℝ, -Real.pi < θ → θ < Real.pi →
          Tendsto (fun r => u (polar r θ)) (𝓝[<] 1) (𝓝 0)))
    ↔
    (IsHarmonicOn slitDisc w
      ∧ (∀ r : ℝ, 0 < r → r < 1 →
          Tendsto (fun θ => w (polar r θ)) (𝓝[<] Real.pi) (𝓝 0))
      ∧ (∀ r : ℝ, 0 < r → r < 1 →
          Tendsto (fun θ => w (polar r θ)) (𝓝[>] (-Real.pi)) (𝓝 0))
      ∧ (∀ θ : ℝ, -Real.pi < θ → θ < Real.pi →
          Tendsto (fun r => w (polar r θ)) (𝓝[<] 1) (𝓝 (-1 - Real.cos θ))))

end WantedExt.Analysis.SlitDiscAffineLiftWanted
