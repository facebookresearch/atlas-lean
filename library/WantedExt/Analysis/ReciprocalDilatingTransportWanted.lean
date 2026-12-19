/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Topology.Algebra.Order.Field
public import MathlibExt.Analysis.Calculus.Jacobian
public import MathlibExt.Analysis.ODE.ExponentialGrowth
public import MathlibExt.Analysis.ODE.SteadyCableTransfer

@[expose] public section

namespace WantedExt.Analysis.ReciprocalDilatingTransportWanted

open Set Filter
open scoped Topology
open MathlibExt.Analysis.ODE.ExponentialGrowth (expGrowthPath)

/-- **Reciprocal amplitude on dilating transport characteristics.** A classical solution is a
real-valued $C^1$ function on an open region satisfying $u_t+xu_x=-u^2$. Along a characteristic
$x=se^t$, on any nonempty open time interval contained in the region where the solution never
vanishes, there is a constant $c$ such that $1/u(se^t,t)=t+c$ throughout that interval.

For open sets of labels $S$ and a nonempty open time interval $J$, write
$\Omega_{S,J}=\{(x,t):xe^{-t}\in S,\ t\in J\}$. A function nonzero on this region is a
classical solution if and only if there is a $C^1$ function $F$ on $S$ with
$t+F(xe^{-t})\ne0$ on the region, $1/u(se^t,t)=t+F(s)$ for $s\in S$, $t\in J$, and
$u(x,t)=1/(t+F(xe^{-t}))$ there.

The constant profile $F(s)=-1$ gives the classical solution $u(x,t)=1/(t-1)$ for $t<1$,
with $u(x,0)=-1$ and $u(x,t)\to-\infty$ as $t\uparrow1$. Every classical solution on
$\mathbb R\times(-\infty,1)$ with these initial values agrees with that profile. The
identically zero function is also a classical solution.

Source: Victor Ivrii, *Partial Differential Equations*, University of Toronto APM346,
snapshot of 7 June 2021, §2.1.5, Example 2.1.6, p. 31, with the characteristic reduction
on p. 30, https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=41.
The source gives the general solution $u=(t+\varphi(xe^{-t}))^{-1}$ and, for $u(x,0)=-1$, the
solution $u=(t-1)^{-1}$, which blows up at $t=1$; the characterization on $\Omega_{S,J}$, the
uniqueness on $\mathbb R\times(-\infty,1)$ and the zero solution are this formalization's. -/
theorem_wanted reciprocal_amplitude_dilating_transport :
    let solves (u : ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ)) : Prop :=
      ContDiffOn ℝ 1 u Ω ∧
        ∀ p ∈ Ω,
          deriv (fun t => u (p.1, t)) p.2 +
            p.1 * deriv (fun x => u (x, p.2)) p.1 = -(u p) ^ 2
    let region (S J : Set ℝ) : Set (ℝ × ℝ) :=
      {p | expGrowthPath p.1 (-1) p.2 ∈ S ∧ p.2 ∈ J}
    let profile (F : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
      1 / (p.2 + F (expGrowthPath p.1 (-1) p.2))
    (∀ (Ω : Set (ℝ × ℝ)) (hΩ : IsOpen Ω) (u : ℝ × ℝ → ℝ)
        (hu : solves u Ω) (s : ℝ) (J : Set ℝ) (hJ : IsOpen J)
        (hJ_interval : OrdConnected J) (hJ_nonempty : J.Nonempty)
        (hpath : ∀ t ∈ J, (expGrowthPath s 1 t, t) ∈ Ω)
        (hu_nonzero : ∀ t ∈ J, u (expGrowthPath s 1 t, t) ≠ 0),
      ∃ c : ℝ, ∀ t ∈ J, 1 / u (expGrowthPath s 1 t, t) = t + c) ∧
    (∀ (S J : Set ℝ) (hS : IsOpen S) (hJ : IsOpen J)
        (hJ_interval : OrdConnected J) (hJ_nonempty : J.Nonempty)
        (u : ℝ × ℝ → ℝ) (hu_nonzero : ∀ p ∈ region S J, u p ≠ 0),
      solves u (region S J) ↔
        ∃ F : ℝ → ℝ, ContDiffOn ℝ 1 F S ∧
          (∀ p ∈ region S J, p.2 + F (expGrowthPath p.1 (-1) p.2) ≠ 0) ∧
          (∀ s ∈ S, ∀ t ∈ J, 1 / u (expGrowthPath s 1 t, t) = t + F s) ∧
          (∀ p ∈ region S J, u p = profile F p)) ∧
    (solves (profile (fun _ => -1)) (Set.univ ×ˢ Iio 1) ∧
      (∀ x : ℝ, profile (fun _ => -1) (x, 0) = -1) ∧
      (∀ (x t : ℝ), t < 1 → profile (fun _ => -1) (x, t) = 1 / (t - 1)) ∧
      (∀ (u : ℝ × ℝ → ℝ) (hu : solves u (Set.univ ×ˢ Iio 1))
          (hinitial : ∀ x : ℝ, u (x, 0) = -1),
        ∀ (x t : ℝ), t < 1 → u (x, t) = 1 / (t - 1)) ∧
      (∀ x : ℝ, Tendsto (fun t => profile (fun _ => -1) (x, t))
        (𝓝[<] (1 : ℝ)) atBot)) ∧
    solves (fun _ => 0) Set.univ

end WantedExt.Analysis.ReciprocalDilatingTransportWanted
