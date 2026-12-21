/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.CahnHilliardEarlyStates
public import Domains.Biology.CancerGenomics.ElasticPhaseFieldTumourControl
public import Domains.Biology.SystemsBiology.CoreShellOxygen
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual

/-!
# Oxygen transport in a core–shell transplant

The transformed oxygen profile evolves by diffusion in both regions and a bounded reaction
in the core. The target combines well-posedness with uniqueness and global stability of the
stationary profile. All spatial profiles are real $L^2$ classes, not pointwise representatives.
-/

public section

namespace WantedExt.Biology.CoreShellOxygenWanted

open MeasureTheory Set Filter Topology
open Domains.Biology.CancerGenomics.CahnHilliardEarlyStates (HasC2Boundary)
open Domains.Biology.CancerGenomics.ElasticPhaseFieldTumourControl (HasC11Boundary)
open Domains.Biology.SystemsBiology.CoreShellOxygen (oxygenResponse)
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.CylinderSobolev (MemSobolevOn)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted
  (IsWeakPartialDerivOn IsWeakSolutionOn MemH10On laplacianCoeff)

local notation "L²(" U ")" => Lp ℝ 2 (volume.restrict U)

open Classical in
/-- **Oxygen evolution rate across the core–shell interface.** For a core $\Omega_1$ in a
transplant $\Omega\subset\mathbb R^n$, write $\Omega_2=\Omega\setminus\overline{\Omega_1}$.
Let $b$ be $b_1$ on the closed core and $b_2$ elsewhere. The response $\varphi(z)$ is
$(c_0-z)/(c_1-z)$ for $z\le c_0$ and zero otherwise. The four parameters are real; division by
zero gives zero, a case excluded by $0<c_0<c_1$ in the model.

For $u,v\in L^2(\Omega)$ the rate relation $v=-A(u)$ requires $u\in H^1_0(\Omega)$ with
$u|_{\Omega_i}\in H^2(\Omega_i)$ in both regions. For every smooth test function $w$ compactly
supported in $\Omega$ it requires

$$\int_\Omega b\nabla u\cdot\nabla w=\int_{\Omega_1}\varphi(u)w-\int_\Omega vw.$$

The single Sobolev profile imposes matching concentration traces and zero outer trace.
The identity on the whole domain imposes matching normal flux as well as the two interior
equations. A stationary profile has rate zero.

Source: [T. G. de Jong, G. Prokert and A. E. Sterk, *Reaction-diffusion transport into core-shell
geometry: Well-posedness and stability of stationary solutions* (model (1)–(7), Lemmas 3–4)
(not read; unverified)][deJong2023coreShell]. -/
def IsOxygenRate {n : ℕ} (Ω Ω₁ : Set (E n)) (b₁ b₂ c₀ c₁ : ℝ) (u v : L²(Ω)) : Prop :=
  MemH10On Ω u ∧ MemSobolevOn 2 2 Ω₁ u ∧ MemSobolevOn 2 2 (Ω \ closure Ω₁) u ∧
    IsWeakSolutionOn Ω
      (fun i j x => (if x ∈ closure Ω₁ then b₁ else b₂) * laplacianCoeff i j x) 0 0
      (fun x => (if x ∈ Ω₁ then oxygenResponse c₀ c₁ (u x) else 0) - v x) u

/-- **Strong trajectory of the transplant oxygen equation.** Fix a transplant $\Omega$ with core
$\Omega_1$, diffusivities $b_1,b_2$, response parameters $c_0,c_1$ and time horizon $T$. Write
$H=L^2(\Omega)$ and let $D(A)$ consist of profiles admitting an oxygen evolution rate $-A(u)$.
On $[0,T]$ the path is continuous in $H$. On $(0,T)$ it takes values in $D(A)$ and is Lipschitz
for the metric inherited from $H$. Its time derivative has a weakly continuous representative
$v\in L^2((0,T);H)$: at almost every interior time the strong derivative exists and equals both
$v(t)$ and the oxygen evolution rate at $u(t)$. The initial value is specified separately.

Source: [T. G. de Jong, G. Prokert and A. E. Sterk, *Reaction-diffusion transport into
core-shell geometry: Well-posedness and stability of stationary solutions*
(model (1)–(7) and Theorem 2) (not read; unverified)][deJong2023coreShell]. -/
def IsOxygenTrajectory {n : ℕ} (Ω Ω₁ : Set (E n)) (b₁ b₂ c₀ c₁ T : ℝ)
    (u : ℝ → L²(Ω)) : Prop :=
  ContinuousOn u (Icc 0 T) ∧ (∃ K, LipschitzOnWith K u (Ioo 0 T)) ∧
    (∀ t ∈ Ioo 0 T, ∃ v, IsOxygenRate Ω Ω₁ b₁ b₂ c₀ c₁ (u t) v) ∧
    ∃ v : ℝ → L²(Ω), MemLp v 2 (volume.restrict (Ioo 0 T)) ∧
      ContinuousOn (fun t => toWeakSpace ℝ _ (v t)) (Ioo 0 T) ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 T), HasDerivAt u (v t) t ∧
        IsOxygenRate Ω Ω₁ b₁ b₂ c₀ c₁ (u t) (v t)

/-- **Unique globally stable oxygen profile in a core–shell transplant.** In dimension $n\ge 2$,
let $\Omega$ be bounded and open with $C^{1,1}$ outer boundary. The core $\Omega_1$ has a
connected $C^2$ boundary and its closure lies inside $\Omega$. The rest of $\Omega$ outside
this closed core is the shell. Let both diffusivities be positive and $0<c_0<c_1$.

Every initial profile admitting an oxygen rate has a unique strong trajectory on each $[0,T]$
with $T>0$. Uniqueness concerns only times in this interval. At each such time the solution map
is continuous from $D(A)$ to itself, using the inherited $L^2$ metric as for time Lipschitz
continuity. There is exactly one zero-rate profile $u_*$ in $L^2(\Omega)$. For every global
trajectory from $D(A)$ there is a $\beta>0$ such that
$e^{\beta t}\|u(t)-u_*\|_{L^2}\to 0$ as $t\to\infty$. Convergence is also weak in $H^1_0$:
alongside convergence of the profiles in $L^2$, each first weak partial derivative converges
weakly in $L^2$ to the corresponding derivative of $u_*$.

Source: [T. G. de Jong, G. Prokert and A. E. Sterk, *Reaction-diffusion transport into core-shell
geometry: Well-posedness and stability of stationary solutions* (model (1)–(7), Theorem 2,
Theorems 5–6 and Corollary 7) (not read; unverified)][deJong2023coreShell]. -/
public theorem_wanted wellPosed_unique_globallyStable_oxygenProfile {n : ℕ} (hn : 2 ≤ n)
    (Ω Ω₁ : Set (E n)) (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hS : HasC11Boundary Ω)
    (hcore : HasC2Boundary Ω₁) (hΓ : IsConnected (frontier Ω₁)) (hsub : closure Ω₁ ⊆ Ω)
    (b₁ b₂ c₀ c₁ : ℝ) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hc₀ : 0 < c₀) (hc₁ : c₀ < c₁) :
    let rate := IsOxygenRate Ω Ω₁ b₁ b₂ c₀ c₁
    let D := {u | ∃ v, rate u v}
    let solves := IsOxygenTrajectory Ω Ω₁ b₁ b₂ c₀ c₁
    (∀ T : ℝ, 0 < T → ∃ F : L²(Ω) → ℝ → L²(Ω),
      (∀ u₀ ∈ D, F u₀ 0 = u₀ ∧ solves T (F u₀) ∧
        ∀ u, u 0 = u₀ → solves T u → EqOn u (F u₀) (Icc 0 T)) ∧
      ∀ t ∈ Icc 0 T, MapsTo (fun u₀ => F u₀ t) D D ∧ ContinuousOn (fun u₀ => F u₀ t) D) ∧
    ∃ star : L²(Ω), rate star 0 ∧ (∀ w, rate w 0 → w = star) ∧
      ∀ u : ℝ → L²(Ω), u 0 ∈ D → (∀ T : ℝ, 0 < T → solves T u) →
        (∃ β : ℝ, 0 < β ∧ Tendsto (fun t => Real.exp (β * t) * ‖u t - star‖) atTop (𝓝 0)) ∧
        ∀ i : Fin n, ∃ (g : ℝ → L²(Ω)) (gStar : L²(Ω)),
          (∀ t : ℝ, 0 < t → IsWeakPartialDerivOn Ω i (u t) (g t)) ∧
          IsWeakPartialDerivOn Ω i star gStar ∧
          Tendsto (fun t => toWeakSpace ℝ _ (g t)) atTop (𝓝 (toWeakSpace ℝ _ gStar))

end WantedExt.Biology.CoreShellOxygenWanted
