/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.NonlinearIncidenceGlobalStability
public import Domains.Biology.Epidemiology.SterileFemaleContamination

/-!
# Release thresholds with sterile-female contamination

The target combines wild mosquito dynamics with the disease-free comparison of female
vector densities. The release-free equilibrium and the scalar comparison are proved in
`Domains.Biology.Epidemiology.SterileFemaleContamination`.
-/

public section

open Filter Set Topology
open Domains.Biology.Epidemiology.SterileFemaleContamination
open Domains.Biology.Epidemiology.NonlinearIncidenceGlobalStability (GloballyStable)

namespace WantedExt.Biology.Epidemiology.SterileFemaleContaminationWanted

/-- **Release thresholds for the wild population and the virus reproduction number.**
Let $N>1$ be the basic offspring number and $ε$ the residual fertility. A total rate $L≥0$
with female fraction $c∈[0,1]$ gives male rate $m=(1-c)L$. Put
$Q=μ_2μ_M/((γ+μ_1)(1-r)γ)$ and $C_M=(μ_{MS}/Q)(\sqrt{N(1-ε)}-\sqrt{1-Nε})^2$ for $Nε≤1$.

* If $Nε<1$ and $m>C_M$, extinction is globally asymptotically stable. For $0<m<C_M$
  there are exactly two positive equilibria, ordered strictly in each coordinate. Extinction
  and the upper equilibrium are Lyapunov stable and attract, respectively, states below and
  above the lower equilibrium in the product order, excluding that equilibrium itself.
* For $Nε>1$ there is exactly one positive equilibrium at every release rate.
* If $Nε≤1$ and $m>C_M$, the wild population tends to zero. Write $A^*=(γ+μ_1)(N-1)/μ_2$,
  $W=rγA^*$ and let $B>0$ be the squared virus reproduction number at wild female density
  $W/μ_S$. With the squared number proportional to density, the reproduction number at sterile
  female density $cL/μ_S$ is below one iff $cL<W/B$, equivalently $c<(W/B)/L$. This upper
  bound decreases strictly to zero with increasing positive total rate. The comparison excludes
  $B=0$ because the female release threshold divides by $B$.

Stability and attraction are relative to the nonnegative orthant, with forward solutions
there from every initial state in the indicated dynamical regimes. The separate assertion of
an endemic equilibrium in humans and sterile females requires infection equations and is not
part of this density comparison.

Source: [Y. Dumont and V. I. Yatat-Djeumen, *About contamination by sterile females and residual
male fertility on the effectiveness of the sterile insect technique* (§2, Theorems 1–6; §3,
Propositions 1–2 and remarks on the female release threshold)
(not read; unverified)][dumont2023contamination]. -/
theorem_wanted release_thresholds (p : WildMosquitoParams)
    (hN : 1 < p.wildOffspringNumber) :
    let N := p.wildOffspringNumber
    let Q := p.μ₂ * p.μM / ((p.γ + p.μ₁) * (1 - p.r) * p.γ)
    let CM := p.μMS / Q * (Real.sqrt (N * (1 - p.ε)) - Real.sqrt (1 - N * p.ε)) ^ 2
    let A := (p.γ + p.μ₁) * (N - 1) / p.μ₂
    let W := p.r * p.γ * A
    ∀ L : ℝ, 0 ≤ L → ∀ c ∈ Icc (0 : ℝ) 1,
      let m := (1 - c) * L
      let f := p.wildMosquitoField m
      let D := Ici (0 : Fin 3 → ℝ)
      let positive := fun x : Fin 3 → ℝ => (∀ i, 0 < x i) ∧ f x = 0
      let sol := fun u : ℝ → Fin 3 → ℝ =>
        IsIntegralCurveOn u (fun _ => f) (Ici 0) ∧ ∀ t ≥ 0, u t ∈ D
      let forward := ∀ x ∈ D, ∃ u, sol u ∧ u 0 = x
      (N * p.ε < 1 → CM < m → f 0 = 0 ∧ GloballyStable f D D 0) ∧
      (N * p.ε < 1 → 0 < m → m < CM → forward ∧ f 0 = 0 ∧
        ∃ e₁ e₂, positive e₁ ∧ positive e₂ ∧ (∀ i, e₁ i < e₂ i) ∧
          (∀ x, positive x → x = e₁ ∨ x = e₂) ∧
          GloballyStable f D (Ico 0 e₁) 0 ∧ GloballyStable f D (Ioi e₁) e₂) ∧
      (1 < N * p.ε → ∃! x, positive x) ∧
      (N * p.ε ≤ 1 → CM < m → forward ∧ (∀ u, sol u → Tendsto u atTop (𝓝 0)) ∧
        ∀ B : ℝ, 0 < B →
          let CF := W / B
          (Real.sqrt (B * (c * L / p.μS / (W / p.μS))) < 1 ↔ c * L < CF) ∧
          (c * L < CF ↔ c < CF / L) ∧ StrictAntiOn (fun l : ℝ => CF / l) (Ioi 0) ∧
          Tendsto (fun l : ℝ => CF / l) atTop (𝓝 0))

end WantedExt.Biology.Epidemiology.SterileFemaleContaminationWanted
