/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import MathlibExt.Analysis.Fourier.HalfSpaceLaplaceDecayEstimate
public import MathlibExt.Analysis.Normed.Series.NormalConvergence
public import MathlibExt.Analysis.SobolevMorrey

/-!
# Hadamard instability of harmonic Cauchy data
-/

public section

namespace WantedExt.Analysis.HadamardInstability

open Filter InnerProductSpace Laplacian
open scoped Topology
open MathlibExt.Analysis.Fourier.HalfSpaceLaplaceDecayEstimateWanted (R2)
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)

/-- **Hadamard instability of harmonic Cauchy data.** The roadmap attributes the following
example to Kinnunen. For each positive integer $j$, let $u_j(x,y)=j^{-2}\sin(jx)\sinh(jy)$.
The claim is that $u_j$ is harmonic for $y>0$ and vanishes at $x=0$. On $y=0$ its value is
zero and its derivative in the increasing $y$ direction is $j^{-1}\sin(jx)$. Their supremum
norms are $0$ and $1/j$, respectively, and both traces converge uniformly to zero as
$j\to\infty$. For every fixed $b>0$, the supremum of $|u_j|$ on $y=b$ equals
$j^{-2}\sinh(jb)$ and tends to $+\infty$.

The wave equation claim is that in every spatial dimension $n\ge 2$ the functions
$U_j(x,t)=u_j(x_1,x_2)$ satisfy $\partial_t^2 U_j-\Delta_x U_j=0$ on
$\mathbb R^n\times(0,\infty)$. Both $U_j$ and $\partial_{x_2} U_j$ converge uniformly to
zero on $x_2=0$ over all positive times. For every fixed $b>0$, the supremum of $|U_j|$
over $x_2=b$ and $t>0$ is again $j^{-2}\sinh(jb)$ and tends to $+\infty$.

Source: [J. Kinnunen, *Partial Differential Equations* (Aalto University, 2025,
§4.10, Example 4.55, p. 134; §6.2, Example 6.10,
pp. 173–174)][kinnunen2025partial] (not read; unverified). -/
theorem_wanted hadamard_instability_of_harmonic_cauchy_data :
    let u (j : ℕ+) (p : R2) := ((j : ℝ) ^ 2)⁻¹ * Real.sin (j * p 0) * Real.sinh (j * p 1)
    let line (b : ℝ) := {p : R2 | p 1 = b}
    let unstable {X : Type} (v dv : ℕ+ → X → ℝ) (slice : ℝ → Set X) :=
      TendstoUniformlyOn v 0 atTop (slice 0) ∧ TendstoUniformlyOn dv 0 atTop (slice 0) ∧
      ∀ b : ℝ, 0 < b →
        (∀ j : ℕ+, supNormOn (v j) (slice b) =
          ENNReal.ofReal (((j : ℝ) ^ 2)⁻¹ * Real.sinh (j * b))) ∧
        Tendsto (fun j => supNormOn (v j) (slice b)) atTop (𝓝 ⊤)
    (∀ j : ℕ+, HarmonicOnNhd (u j) {p | 0 < p 1} ∧
      (∀ p : R2, p 0 = 0 → u j p = 0) ∧
      (∀ p ∈ line 0, u j p = 0 ∧ partialDeriv 1 (u j) p = (j : ℝ)⁻¹ * Real.sin (j * p 0)) ∧
      supNormOn (u j) (line 0) = 0 ∧
      supNormOn (partialDeriv 1 (u j)) (line 0) = ENNReal.ofReal (j : ℝ)⁻¹) ∧
    unstable u (fun j => partialDeriv 1 (u j)) line ∧
    ∀ d : ℕ,
      let U (j : ℕ+) (p : E (d + 2) × ℝ) := u j !₂[p.1 0, p.1 1]
      let slice (b : ℝ) := {p : E (d + 2) × ℝ | p.1 1 = b ∧ 0 < p.2}
      (∀ (j : ℕ+) (x : E (d + 2)) (t : ℝ), 0 < t →
        iteratedDeriv 2 (fun s => U j (x, s)) t - Δ (fun y => U j (y, t)) x = 0) ∧
      unstable U (fun j p => partialDeriv 1 (fun y => U j (y, p.2)) p.1) slice

end WantedExt.Analysis.HadamardInstability
