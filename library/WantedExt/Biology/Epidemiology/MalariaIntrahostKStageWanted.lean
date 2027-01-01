/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.MalariaIntrahostKStage

/-!
# Global stability in the k-stage malaria intrahost model

The repository page states that, in the $k$-stage malaria intrahost model, the disease-free
equilibrium is globally asymptotically stable on the nonnegative orthant exactly when
$\mathcal R_0 \le 1$ (the direction from stability to $\mathcal R_0 \le 1$ is proved with the
model), and that for $\mathcal R_0 > 1$ the endemic equilibrium is globally
asymptotically stable off the healthy-cell axis under a condition on the net red-cell production;
that the same holds with a gametocyte compartment; and that in the classical Anderson–May–Gupta
model the endemic equilibrium is globally asymptotically stable under an explicit bound. It also
states that for $\mathcal R_0 > 1$ the disease-free equilibrium is unstable, with or without the
gametocyte compartment. The model and the stability notions (`IsLyapunovStableOn`,
`IsGloballyAsymptoticallyStableOn`) are those of the module
`Domains.Biology.Epidemiology.MalariaIntrahostKStage`, where the threshold, the instability of the
linearized infected subsystem for $\mathcal R_0 > 1$ and the existence and uniqueness of the
endemic equilibrium are proved. Solutions are the library's forward solutions,
`MathlibExt.Analysis.ODE.IsForwardSolution`: functions of time with the derivative given by the
vector field at every time $t \ge 0$.
-/

public section

open Set

namespace WantedExt.Biology.Epidemiology.MalariaIntrahostKStageWanted

open Domains.Biology.Epidemiology.MalariaIntrahost

/-- **Global stability of the disease-free equilibrium below the threshold.** Take the $k$-stage
malaria intrahost model with at least one class of parasitized cells. The repository page states
that the disease-free equilibrium $(x^*, 0, \dots, 0)$ is globally asymptotically stable on the
nonnegative orthant $\mathbb R_+^{k+2}$ if and only if $\mathcal R_0 \le 1$, and in particular the
following. If $\mathcal R_0 \le 1$, the disease-free equilibrium is globally asymptotically stable
on $\mathbb R_+^{k+2}$.

Source: as stated on the repository page [Global threshold dynamics of the k-stage malaria intrahost model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/multi-strain-models/multistrain-malaria-intrahost-models/global-threshold-dynamics-of-the-k-stage-malaria-intrahost-model.md),
which credits [A. Iggidr, J.-C. Kamgang, G. Sallet and J.-J. Tewa, *Global analysis of new
malaria intrahost models with a competitive exclusion principle* (Theorem 2.1)][iggidr2011global]
(not read; unverified). -/
theorem_wanted dfe_isGloballyAsymptoticallyStableOn {k : ℕ} [NeZero k] (p : Params k)
    (h : p.reproductionNumber ≤ 1) :
    IsGloballyAsymptoticallyStableOn p.field {x | ∀ i, 0 ≤ x i} p.dfe

/-- **Instability of the disease-free equilibrium above the threshold.** Take the $k$-stage malaria
intrahost model with at least one class of parasitized cells. The repository page states the
following. If $\mathcal R_0 > 1$, the disease-free equilibrium $(x^*, 0, \dots, 0)$ is unstable:
it is not Lyapunov stable relative to the nonnegative orthant $\mathbb R_+^{k+2}$.

Source: as stated on the repository page [Global threshold dynamics of the k-stage malaria intrahost model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/multi-strain-models/multistrain-malaria-intrahost-models/global-threshold-dynamics-of-the-k-stage-malaria-intrahost-model.md),
which credits [A. Iggidr, J.-C. Kamgang, G. Sallet and J.-J. Tewa, *Global analysis of new
malaria intrahost models with a competitive exclusion principle* (Theorem 2.1)][iggidr2011global]
(not read; unverified). -/
theorem_wanted dfe_not_isLyapunovStableOn {k : ℕ} [NeZero k] (p : Params k)
    (h : 1 < p.reproductionNumber) :
    ¬ IsLyapunovStableOn p.field {x | ∀ i, 0 ≤ x i} p.dfe

/-- **Instability of the disease-free equilibrium with gametocytes.** Take the $k$-stage malaria
intrahost model with at least one class of parasitized cells and add a gametocyte compartment
$\dot y_{k+1} = \rho\gamma_k y_k - \alpha_{k+1} y_{k+1}$ with $\rho > 0$ and $\alpha_{k+1} > 0$. The
repository page states the following. If $\mathcal R_0 > 1$, the disease-free equilibrium
$(x^*, 0, \dots, 0)$ of the extended model is unstable: it is not Lyapunov stable relative to the
nonnegative orthant $\mathbb R_+^{k+3}$.

Source: as stated on the repository page [Global threshold dynamics of the k-stage malaria intrahost model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/multi-strain-models/multistrain-malaria-intrahost-models/global-threshold-dynamics-of-the-k-stage-malaria-intrahost-model.md),
which credits [A. Iggidr, J.-C. Kamgang, G. Sallet and J.-J. Tewa, *Global analysis of new
malaria intrahost models with a competitive exclusion principle* (Theorem 2.1)][iggidr2011global]
(not read; unverified). -/
theorem_wanted gametocyte_dfe_not_isLyapunovStableOn {k : ℕ} [NeZero k] (p : Params k)
    {ρ αg : ℝ} (hρ : 0 < ρ) (hαg : 0 < αg) (h : 1 < p.reproductionNumber) :
    ¬ IsLyapunovStableOn (p.fieldGametocyte ρ αg) {x | ∀ i, 0 ≤ x i} (Fin.snoc p.dfe 0)

/-- **Global stability of the endemic equilibrium.** Take the $k$-stage malaria intrahost model
with at least one class of parasitized cells and $\mathcal R_0 > 1$, and let $\bar x$ be the
healthy-cell level of its equilibrium in the positive orthant. With
$\alpha^* = -\max_{x \in [0, x^*]} \varphi'(x)$, the condition
$u\beta\varphi(\bar x) \le \alpha^*\mu_m$ says that $u\beta\varphi(\bar x) \le -\varphi'(x)\mu_m$
for every $x \in [0, x^*]$. The repository page states the following. If
$u\beta\varphi(\bar x) \le \alpha^*\mu_m$, the endemic equilibrium is globally asymptotically
stable on the nonnegative orthant minus the healthy-cell axis, the states with a positive infected
coordinate.

Source: as stated on the repository page [Global threshold dynamics of the k-stage malaria intrahost model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/multi-strain-models/multistrain-malaria-intrahost-models/global-threshold-dynamics-of-the-k-stage-malaria-intrahost-model.md),
which credits [A. Iggidr, J.-C. Kamgang, G. Sallet and J.-J. Tewa, *Global analysis of new
malaria intrahost models with a competitive exclusion principle* (Theorem 2.1)][iggidr2011global]
(not read; unverified). -/
theorem_wanted endemic_isGloballyAsymptoticallyStableOn {k : ℕ} [NeZero k] (p : Params k)
    (h : 1 < p.reproductionNumber) {E : Fin (k + 2) → ℝ} (hE : ∀ i, 0 < E i)
    (hfE : p.field E = 0)
    (hcond : ∀ x ∈ Icc 0 p.xstar, p.u * p.β * p.φ (E 0) ≤ -deriv p.φ x * p.μm) :
    IsGloballyAsymptoticallyStableOn p.field {x | (∀ i, 0 ≤ x i) ∧ ∃ i, i ≠ 0 ∧ 0 < x i} E

/-- **Global stability of the disease-free equilibrium with gametocytes.** Take the $k$-stage
malaria intrahost model with at least one class of parasitized cells and add a gametocyte
compartment $\dot y_{k+1} = \rho\gamma_k y_k - \alpha_{k+1} y_{k+1}$ with $\rho > 0$ and
$\alpha_{k+1} > 0$. The repository page states that the disease-free equilibrium
$(x^*, 0, \dots, 0)$ of the extended model is globally asymptotically stable on the nonnegative
orthant $\mathbb R_+^{k+3}$ if and only if $\mathcal R_0 \le 1$, and in particular the following.
If $\mathcal R_0 \le 1$, that equilibrium is globally asymptotically stable on
$\mathbb R_+^{k+3}$.

Source: as stated on the repository page [Global threshold dynamics of the k-stage malaria intrahost model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/multi-strain-models/multistrain-malaria-intrahost-models/global-threshold-dynamics-of-the-k-stage-malaria-intrahost-model.md),
which credits [A. Iggidr, J.-C. Kamgang, G. Sallet and J.-J. Tewa, *Global analysis of new
malaria intrahost models with a competitive exclusion principle* (Theorem 2.1)][iggidr2011global]
(not read; unverified). -/
theorem_wanted gametocyte_dfe_isGloballyAsymptoticallyStableOn {k : ℕ} [NeZero k]
    (p : Params k) {ρ αg : ℝ} (hρ : 0 < ρ) (hαg : 0 < αg) (h : p.reproductionNumber ≤ 1) :
    IsGloballyAsymptoticallyStableOn (p.fieldGametocyte ρ αg) {x | ∀ i, 0 ≤ x i}
      (Fin.snoc p.dfe 0)

/-- **Global stability of the endemic equilibrium with gametocytes.** Take the $k$-stage malaria
intrahost model with at least one class of parasitized cells and $\mathcal R_0 > 1$, add a
gametocyte compartment $\dot y_{k+1} = \rho\gamma_k y_k - \alpha_{k+1} y_{k+1}$ with $\rho > 0$ and
$\alpha_{k+1} > 0$, and let $\bar x$ be the healthy-cell level of the equilibrium of the extended
model in the positive orthant. With $\alpha^* = -\max_{x \in [0, x^*]} \varphi'(x)$, the repository
page states the following. If $u\beta\varphi(\bar x) \le \alpha^*\mu_m$, that is,
$u\beta\varphi(\bar x) \le -\varphi'(x)\mu_m$ for every $x \in [0, x^*]$, the endemic equilibrium
of the extended model is globally asymptotically stable on the nonnegative orthant minus the
healthy-cell axis.

Source: as stated on the repository page [Global threshold dynamics of the k-stage malaria intrahost model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/multi-strain-models/multistrain-malaria-intrahost-models/global-threshold-dynamics-of-the-k-stage-malaria-intrahost-model.md),
which credits [A. Iggidr, J.-C. Kamgang, G. Sallet and J.-J. Tewa, *Global analysis of new
malaria intrahost models with a competitive exclusion principle* (Theorem 2.1)][iggidr2011global]
(not read; unverified). -/
theorem_wanted gametocyte_endemic_isGloballyAsymptoticallyStableOn {k : ℕ} [NeZero k]
    (p : Params k) {ρ αg : ℝ} (hρ : 0 < ρ) (hαg : 0 < αg) (h : 1 < p.reproductionNumber)
    {E : Fin (k + 3) → ℝ} (hE : ∀ i, 0 < E i) (hfE : p.fieldGametocyte ρ αg E = 0)
    (hcond : ∀ x ∈ Icc 0 p.xstar, p.u * p.β * p.φ (E 0) ≤ -deriv p.φ x * p.μm) :
    IsGloballyAsymptoticallyStableOn (p.fieldGametocyte ρ αg)
      {x | (∀ i, 0 ≤ x i) ∧ ∃ i, i ≠ 0 ∧ 0 < x i} E

/-- **Global stability in the classical Anderson–May–Gupta model.** Take the model with one class
of parasitized cells, the page's three-dimensional model, and the net red-cell production
$\varphi(x) = \Lambda - \mu_x x$. The repository page states the following. Whenever
$\mathcal R_0 > 1$ and $\beta\Lambda \le (\sqrt r + \sqrt{r - 1})^2\mu_x\mu_m$, the endemic
equilibrium is globally asymptotically stable on the nonnegative orthant minus the healthy-cell
axis. The hypothesis $r \ge 1$ is ours: the bound involves $\sqrt{r - 1}$.

Source: as stated on the repository page [Global threshold dynamics of the k-stage malaria intrahost model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/multi-strain-models/multistrain-malaria-intrahost-models/global-threshold-dynamics-of-the-k-stage-malaria-intrahost-model.md),
which credits [A. Iggidr, J.-C. Kamgang, G. Sallet and J.-J. Tewa, *Global analysis of new
malaria intrahost models with a competitive exclusion principle*
(Proposition 2.3)][iggidr2011global] (not read; unverified). -/
theorem_wanted andersonMayGupta_endemic_isGloballyAsymptoticallyStableOn (p : Params 1)
    {Λ μx : ℝ} (hφ : ∀ x, p.φ x = Λ - μx * x) (hr : 1 ≤ p.r) (h : 1 < p.reproductionNumber)
    (hcond : p.β * Λ ≤ (Real.sqrt p.r + Real.sqrt (p.r - 1)) ^ 2 * μx * p.μm)
    {E : Fin (1 + 2) → ℝ} (hE : ∀ i, 0 < E i) (hfE : p.field E = 0) :
    IsGloballyAsymptoticallyStableOn p.field {x | (∀ i, 0 ≤ x i) ∧ ∃ i, i ≠ 0 ∧ 0 < x i} E

end WantedExt.Biology.Epidemiology.MalariaIntrahostKStageWanted
