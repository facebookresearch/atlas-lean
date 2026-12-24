/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.AwarenessSISThreshold
public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import MathlibExt.Analysis.ODE.LocalExponentialStability

import MathlibExt.LinearAlgebra.Matrix.MetzlerGershgorin
import MathlibExt.LinearAlgebra.Matrix.SpectralRadiusMulComm
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.IntermediateValue

/-!
# Network SIVS model with imperfect vaccination and backward bifurcation

On an uncorrelated network whose nodes have degrees `1, …, n`, the nodes of each degree are
susceptible, infected or vaccinated. Infection spreads along edges at degree-dependent rates,
more slowly to vaccinated nodes; infected nodes recover to susceptible, susceptible nodes are
vaccinated, and vaccine protection wanes.

* `Params.field`: the model, in the infected and vaccinated fractions of each degree class, the
  susceptible fraction being one minus the other two.
* `Params.reproductionNumber`, `Params.R1`, `Params.endemicFunction`: the reproduction number
  `R₀`, the indices `R₁(k)` of the degree classes and the function `f` whose roots in `(0, 1)`
  are the edge prevalences `Θ` of the endemic equilibria.
* `Params.threshold`: `R₀` is the next-generation reproduction number; the disease-free
  equilibrium is locally exponentially stable when `R₀ < 1`; `Θ` is a bijection from the endemic
  equilibria onto the roots of `f` in `(0, 1)`, with `f(0) = R₀ - 1` and `f(1) < 0`; and when
  every `R₁(k) ≤ 1` there is exactly one endemic equilibrium if `R₀ > 1` and none if `R₀ ≤ 1`.
* `exists_two_isEndemicEquilibrium`: some parameters with an index `R₁(k) > 1` and `R₀ < 1`
  have two endemic equilibria, a backward bifurcation.
-/

public section

namespace Domains.Biology.Epidemiology.NetworkSIVS

open Matrix Set
open MathlibExt.Biology.Epidemiology.NextGenerationMatrix (R0)
open MathlibExt.Analysis.ODE (IsLocallyExponentiallyStable)
open WantedExt.Biology.Epidemiology.AwarenessSISThresholdWanted (edgePrevalence meanDegree)
open scoped NNReal

/-- **Parameters of the network SIVS model.** On an uncorrelated network whose nodes have degrees
$1, \dots, n$: the degree distribution $P(k)$, the transmission rates $\beta_S(k)$ and
$\beta_V(k)$ of unvaccinated and vaccinated nodes of degree $k$, the vaccination rates
$\varphi_k$, the waning rate $\phi$ of vaccine protection and the recovery rate $\gamma$, with
the page's conditions: $P$ is a probability distribution, $0 < \beta_V(k) < \beta_S(k)$ and
$\varphi_k \ge 0$ for every degree $k$, $\phi > 0$ and $\gamma > 0$. The class of index
$i \in \{0, \dots, n - 1\}$ is the class of degree $k = i + 1$; this indexing is introduced
here.

Source: as defined on the repository page [Network SIVS model with imperfect vaccination and
backward bifurcation](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/Biology/epidemiology/epidemics-on-networks/mean-field-and-pair-approximations/heterogeneous-mean-field-epidemics-on-networks/network-sivs-model-with-imperfect-vaccination-and-backward-bifurcation.md),
which credits [W. Lv, Q. Ke and K. Li, *Dynamical analysis and control strategies of an SIVS
epidemic model with imperfect vaccination on scale-free networks* (model (1), Section 3.1
(Eqs. (2)–(10), Theorem 1, Remark 4), Theorem 2 and Appendix A)][lv2020dynamical] (not read;
unverified). -/
structure Params (n : ℕ) where
  /-- The fraction of nodes of each degree. -/
  p : Fin n → ℝ
  /-- The transmission rate of unvaccinated nodes of each degree. -/
  βS : Fin n → ℝ
  /-- The transmission rate of vaccinated nodes of each degree. -/
  βV : Fin n → ℝ
  /-- The vaccination rate of susceptible nodes of each degree. -/
  vacc : Fin n → ℝ
  /-- The waning rate of vaccine protection. -/
  wane : ℝ
  /-- The recovery rate. -/
  γ : ℝ
  /-- The degree fractions are nonnegative. -/
  p_nonneg : ∀ k, 0 ≤ p k
  /-- The degree fractions sum to one. -/
  sum_p : ∑ k, p k = 1
  /-- Vaccinated nodes are infected at a positive rate. -/
  βV_pos : ∀ k, 0 < βV k
  /-- Vaccinated nodes are infected more slowly than unvaccinated ones. -/
  βV_lt_βS : ∀ k, βV k < βS k
  /-- The vaccination rates are nonnegative. -/
  vacc_nonneg : ∀ k, 0 ≤ vacc k
  /-- Vaccine protection wanes at a positive rate. -/
  wane_pos : 0 < wane
  /-- Infected nodes recover at a positive rate. -/
  γ_pos : 0 < γ

variable {n : ℕ}

/-- **Probability that an edge points to an infected node.** The library's edge prevalence
$\Theta = \langle k\rangle^{-1} \sum_{k} k P(k) I_k$ of the infected fractions $I_k$ of a state,
with $\langle k\rangle = \sum_k k P(k)$ the mean degree. A state of the model is a vector indexed
by two copies of the degree classes whose first copy holds the infected fractions $I_k$ and whose
second holds the vaccinated fractions $V_k$.

Source: as defined on the repository page [Network SIVS model with imperfect vaccination and
backward bifurcation](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/Biology/epidemiology/epidemics-on-networks/mean-field-and-pair-approximations/heterogeneous-mean-field-epidemics-on-networks/network-sivs-model-with-imperfect-vaccination-and-backward-bifurcation.md),
which credits [W. Lv, Q. Ke and K. Li, *Dynamical analysis and control strategies of an SIVS
epidemic model with imperfect vaccination on scale-free networks* (model (1), Section 3.1
(Eqs. (2)–(10), Theorem 1, Remark 4), Theorem 2 and Appendix A)][lv2020dynamical] (not read;
unverified). -/
noncomputable def Params.theta (P : Params n) (x : Fin n ⊕ Fin n → ℝ) : ℝ :=
  edgePrevalence n P.p fun k => x (.inl k)

/-- **The network SIVS model.** A state is a vector indexed by two copies of the degree classes:
the first holds the infected fractions $I_k$, the second the vaccinated fractions $V_k$, and the
susceptible fraction is $S_k = 1 - I_k - V_k$, so that $S_k + I_k + V_k = 1$. The model is

$$I_k' = \big[\beta_S(k) S_k + \beta_V(k) V_k\big]\Theta - \gamma I_k, \qquad
V_k' = \varphi_k S_k - \beta_V(k) V_k \Theta - \phi V_k,$$

and the page's equation $S_k' = \gamma I_k - \beta_S(k) S_k \Theta + \phi V_k - \varphi_k S_k$
is minus the sum of these two. Recording $(I_k, V_k)$ and eliminating $S_k$ is introduced here.

Source: as defined on the repository page [Network SIVS model with imperfect vaccination and
backward bifurcation](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/Biology/epidemiology/epidemics-on-networks/mean-field-and-pair-approximations/heterogeneous-mean-field-epidemics-on-networks/network-sivs-model-with-imperfect-vaccination-and-backward-bifurcation.md),
which credits [W. Lv, Q. Ke and K. Li, *Dynamical analysis and control strategies of an SIVS
epidemic model with imperfect vaccination on scale-free networks* (model (1), Section 3.1
(Eqs. (2)–(10), Theorem 1, Remark 4), Theorem 2 and Appendix A)][lv2020dynamical] (not read;
unverified). -/
noncomputable def Params.field (P : Params n) (x : Fin n ⊕ Fin n → ℝ) : Fin n ⊕ Fin n → ℝ :=
  Sum.elim
    (fun k => (P.βS k * (1 - x (.inl k) - x (.inr k)) + P.βV k * x (.inr k)) * P.theta x -
      P.γ * x (.inl k))
    (fun k => P.vacc k * (1 - x (.inl k) - x (.inr k)) - P.βV k * x (.inr k) * P.theta x -
      P.wane * x (.inr k))

/-- **The disease-free equilibrium.** $I_k^0 = 0$ and $V_k^0 = \varphi_k / (\varphi_k + \phi)$,
so that $S_k^0 = \phi / (\varphi_k + \phi)$.

Source: as defined on the repository page [Network SIVS model with imperfect vaccination and
backward bifurcation](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/Biology/epidemiology/epidemics-on-networks/mean-field-and-pair-approximations/heterogeneous-mean-field-epidemics-on-networks/network-sivs-model-with-imperfect-vaccination-and-backward-bifurcation.md),
which credits [W. Lv, Q. Ke and K. Li, *Dynamical analysis and control strategies of an SIVS
epidemic model with imperfect vaccination on scale-free networks* (model (1), Section 3.1
(Eqs. (2)–(10), Theorem 1, Remark 4), Theorem 2 and Appendix A)][lv2020dynamical] (not read;
unverified). -/
noncomputable def Params.diseaseFree (P : Params n) : Fin n ⊕ Fin n → ℝ :=
  Sum.elim (fun _ => 0) (fun k => P.vacc k / (P.vacc k + P.wane))

/-- **Endemic equilibria.** A state is an endemic equilibrium when it is feasible
($I_k \ge 0$, $V_k \ge 0$ and $S_k = 1 - I_k - V_k \ge 0$ for every $k$), the model's right
side vanishes there, and some infected fraction $I_k$ is positive. This reading of the page's
endemic equilibria is introduced here.

Source: as used on the repository page [Network SIVS model with imperfect vaccination and
backward bifurcation](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/Biology/epidemiology/epidemics-on-networks/mean-field-and-pair-approximations/heterogeneous-mean-field-epidemics-on-networks/network-sivs-model-with-imperfect-vaccination-and-backward-bifurcation.md),
which credits [W. Lv, Q. Ke and K. Li, *Dynamical analysis and control strategies of an SIVS
epidemic model with imperfect vaccination on scale-free networks* (model (1), Section 3.1
(Eqs. (2)–(10), Theorem 1, Remark 4), Theorem 2 and Appendix A)][lv2020dynamical] (not read;
unverified). -/
def Params.IsEndemicEquilibrium (P : Params n) (x : Fin n ⊕ Fin n → ℝ) : Prop :=
  (∀ k, 0 ≤ x (.inl k) ∧ 0 ≤ x (.inr k) ∧ x (.inl k) + x (.inr k) ≤ 1) ∧ P.field x = 0 ∧
    ∃ k, 0 < x (.inl k)

/-- **Reproduction number of the network SIVS model.**

$$R_0 = \frac{1}{\gamma \langle k\rangle} \sum_{k=1}^{n}
\frac{k P(k) \big[\phi \beta_S(k) + \varphi_k \beta_V(k)\big]}{\varphi_k + \phi}.$$

Source: as defined on the repository page [Network SIVS model with imperfect vaccination and
backward bifurcation](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/Biology/epidemiology/epidemics-on-networks/mean-field-and-pair-approximations/heterogeneous-mean-field-epidemics-on-networks/network-sivs-model-with-imperfect-vaccination-and-backward-bifurcation.md),
which credits [W. Lv, Q. Ke and K. Li, *Dynamical analysis and control strategies of an SIVS
epidemic model with imperfect vaccination on scale-free networks* (model (1), Section 3.1
(Eqs. (2)–(10), Theorem 1, Remark 4), Theorem 2 and Appendix A)][lv2020dynamical] (not read;
unverified). -/
noncomputable def Params.reproductionNumber (P : Params n) : ℝ :=
  (∑ k : Fin n, ((k : ℕ) + 1 : ℝ) * P.p k * (P.wane * P.βS k + P.vacc k * P.βV k) /
    (P.vacc k + P.wane)) / (P.γ * meanDegree n P.p)

/-- **New infections at the disease-free equilibrium.** The matrix
$F_{kj} = \big[\beta_S(k) S_k^0 + \beta_V(k) V_k^0\big]\, j P(j) / \langle k\rangle$, with
$S_k^0 = \phi / (\varphi_k + \phi)$ and $V_k^0 = \varphi_k / (\varphi_k + \phi)$: at the
disease-free state, new infections enter class $k$ at rate
$\big[\beta_S(k) S_k^0 + \beta_V(k) V_k^0\big]\Theta$.

Source: as defined on the repository page [Network SIVS model with imperfect vaccination and
backward bifurcation](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/Biology/epidemiology/epidemics-on-networks/mean-field-and-pair-approximations/heterogeneous-mean-field-epidemics-on-networks/network-sivs-model-with-imperfect-vaccination-and-backward-bifurcation.md),
which credits [W. Lv, Q. Ke and K. Li, *Dynamical analysis and control strategies of an SIVS
epidemic model with imperfect vaccination on scale-free networks* (model (1), Section 3.1
(Eqs. (2)–(10), Theorem 1, Remark 4), Theorem 2 and Appendix A)][lv2020dynamical] (not read;
unverified). -/
noncomputable def Params.infectionMatrix (P : Params n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun k j => (P.wane * P.βS k + P.vacc k * P.βV k) / (P.vacc k + P.wane) *
    (((j : ℕ) + 1 : ℝ) * P.p j / meanDegree n P.p)

/-- **The index $R_1(k)$ of a degree class.**

$$R_1(k) = \frac{\gamma \varphi_k \beta_V(k) \big[\beta_S(k) - \beta_V(k)\big]}
{\big[\phi \beta_S(k) + \varphi_k \beta_V(k)\big]^2}.$$

Source: as defined on the repository page [Network SIVS model with imperfect vaccination and
backward bifurcation](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/Biology/epidemiology/epidemics-on-networks/mean-field-and-pair-approximations/heterogeneous-mean-field-epidemics-on-networks/network-sivs-model-with-imperfect-vaccination-and-backward-bifurcation.md),
which credits [W. Lv, Q. Ke and K. Li, *Dynamical analysis and control strategies of an SIVS
epidemic model with imperfect vaccination on scale-free networks* (model (1), Section 3.1
(Eqs. (2)–(10), Theorem 1, Remark 4), Theorem 2 and Appendix A)][lv2020dynamical] (not read;
unverified). -/
noncomputable def Params.R1 (P : Params n) (k : Fin n) : ℝ :=
  P.γ * P.vacc k * P.βV k * (P.βS k - P.βV k) / (P.wane * P.βS k + P.vacc k * P.βV k) ^ 2

/-- **The function whose roots locate the endemic equilibria.** For $\Theta \ge 0$,

$$f(\Theta) = \frac{1}{\langle k\rangle} \sum_{k}
\frac{k P(k) \big\{\beta_S(k) \big[\beta_V(k)\Theta + \phi\big] + \varphi_k \beta_V(k)\big\}}
{\big[\beta_S(k)\Theta + \gamma\big]\big[\beta_V(k)\Theta + \phi\big] +
\varphi_k\big[\beta_V(k)\Theta + \gamma\big]} - 1,$$

whose denominators are positive. Taking $\Theta \ge 0$ is introduced here.

Source: as defined on the repository page [Network SIVS model with imperfect vaccination and
backward bifurcation](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/Biology/epidemiology/epidemics-on-networks/mean-field-and-pair-approximations/heterogeneous-mean-field-epidemics-on-networks/network-sivs-model-with-imperfect-vaccination-and-backward-bifurcation.md),
which credits [W. Lv, Q. Ke and K. Li, *Dynamical analysis and control strategies of an SIVS
epidemic model with imperfect vaccination on scale-free networks* (model (1), Section 3.1
(Eqs. (2)–(10), Theorem 1, Remark 4), Theorem 2 and Appendix A)][lv2020dynamical] (not read;
unverified). -/
noncomputable def Params.endemicFunction (P : Params n) (θ : ℝ≥0) : ℝ :=
  (∑ k : Fin n, ((k : ℕ) + 1 : ℝ) * P.p k *
      (P.βS k * (P.βV k * θ + P.wane) + P.vacc k * P.βV k) /
      ((P.βS k * θ + P.γ) * (P.βV k * θ + P.wane) + P.vacc k * (P.βV k * θ + P.γ))) /
    meanDegree n P.p - 1

theorem Params.reproductionNumber_eq (P : Params n) :
    P.reproductionNumber = (∑ k : Fin n, ((k : ℕ) + 1 : ℝ) * P.p k *
      (P.wane * P.βS k + P.vacc k * P.βV k) / (P.vacc k + P.wane)) / (P.γ * meanDegree n P.p) := by
  rw [Params.reproductionNumber]

theorem Params.R1_eq (P : Params n) (k : Fin n) :
    P.R1 k = P.γ * P.vacc k * P.βV k * (P.βS k - P.βV k) /
      (P.wane * P.βS k + P.vacc k * P.βV k) ^ 2 := by
  rw [Params.R1]

namespace Params

variable {P : Params n}

/-! ### Weights, numerators and denominators -/

-- The weight `k P(k) / ⟨k⟩` of a degree class in `Θ` and in `f`.
private noncomputable def weight (P : Params n) (k : Fin n) : ℝ :=
  ((k : ℕ) + 1 : ℝ) * P.p k / meanDegree n P.p

-- The numerator `β_S (β_V θ + φ) + φ_k β_V` of the term of class `k` in `f`.
private noncomputable def num (P : Params n) (k : Fin n) (θ : ℝ) : ℝ :=
  P.βS k * (P.βV k * θ + P.wane) + P.vacc k * P.βV k

-- The denominator `(β_S θ + γ)(β_V θ + φ) + φ_k (β_V θ + γ)` of the term of class `k` in `f`.
private noncomputable def den (P : Params n) (k : Fin n) (θ : ℝ) : ℝ :=
  (P.βS k * θ + P.γ) * (P.βV k * θ + P.wane) + P.vacc k * (P.βV k * θ + P.γ)

-- The stationary state with edge prevalence `θ`: `I_k = θ N_k / D_k`, `V_k = φ_k γ / D_k`.
private noncomputable def eqState (P : Params n) (θ : ℝ) : Fin n ⊕ Fin n → ℝ :=
  Sum.elim (fun k => θ * P.num k θ / P.den k θ) (fun k => P.vacc k * P.γ / P.den k θ)

private theorem meanDegree_pos (P : Params n) : 0 < meanDegree n P.p := by
  obtain ⟨k, -, hk⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := fun _ => (0 : ℝ))
    (g := P.p) (by simp [P.sum_p])
  unfold meanDegree
  exact Finset.sum_pos' (fun j _ => mul_nonneg (P.p_nonneg j) (by positivity))
    ⟨k, Finset.mem_univ _, mul_pos hk (by positivity)⟩

private theorem weight_nonneg (P : Params n) (k : Fin n) : 0 ≤ P.weight k :=
  div_nonneg (mul_nonneg (by positivity) (P.p_nonneg k)) (meanDegree_pos P).le

private theorem sum_weight (P : Params n) : ∑ k, P.weight k = 1 := by
  rw [show ∑ k, P.weight k = (∑ k : Fin n, ((k : ℕ) + 1 : ℝ) * P.p k) / meanDegree n P.p by
    simp only [weight, Finset.sum_div], div_eq_one_iff_eq (meanDegree_pos P).ne', meanDegree]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

private theorem exists_weight_pos (P : Params n) : ∃ k, 0 < P.weight k := by
  obtain ⟨k, -, hk⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := fun _ => (0 : ℝ))
    (g := P.p) (by simp [P.sum_p])
  exact ⟨k, div_pos (mul_pos (by positivity) hk) (meanDegree_pos P)⟩

private theorem theta_eq (x : Fin n ⊕ Fin n → ℝ) :
    P.theta x = ∑ k, P.weight k * x (.inl k) := by
  simp only [theta, edgePrevalence, weight, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

-- `f` on all of `ℝ`, through the weights, numerators and denominators.
private noncomputable def endemicReal (P : Params n) (θ : ℝ) : ℝ :=
  ∑ k, P.weight k * (P.num k θ / P.den k θ) - 1

private theorem endemicFunction_eq (θ : ℝ≥0) : P.endemicFunction θ = P.endemicReal θ := by
  simp only [endemicFunction, endemicReal, weight, num, den, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private theorem βS_pos (P : Params n) (k : Fin n) : 0 < P.βS k :=
  (P.βV_pos k).trans (P.βV_lt_βS k)

private theorem den_pos (P : Params n) (k : Fin n) {θ : ℝ} (hθ : 0 ≤ θ) :
    0 < P.den k θ := by
  have := βS_pos P k
  have := P.βV_pos k
  have := P.vacc_nonneg k
  have := P.wane_pos
  have := P.γ_pos
  unfold den
  positivity

private theorem num_pos (P : Params n) (k : Fin n) {θ : ℝ} (hθ : 0 ≤ θ) :
    0 < P.num k θ := by
  have := βS_pos P k
  have := P.βV_pos k
  have := P.vacc_nonneg k
  have := P.wane_pos
  unfold num
  positivity

-- `D_k - θ N_k = γ (β_V θ + φ + φ_k)`.
private theorem den_sub_mul_num (k : Fin n) (θ : ℝ) :
    P.den k θ - θ * P.num k θ = P.γ * (P.βV k * θ + P.wane + P.vacc k) := by
  unfold den num
  ring

private theorem theta_nonneg (P : Params n) {x : Fin n ⊕ Fin n → ℝ}
    (hx : ∀ k, 0 ≤ x (.inl k)) : 0 ≤ P.theta x := by
  rw [theta_eq]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (weight_nonneg P k) (hx k)

/-! ### Equilibria and the roots of `f` -/

private theorem theta_eqState (θ : ℝ) :
    P.theta (P.eqState θ) = θ * (P.endemicReal θ + 1) := by
  rw [theta_eq, endemicReal, sub_add_cancel, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [eqState, Sum.elim_inl]
  ring

private theorem field_eqState (P : Params n) {θ : ℝ} (hθ : 0 ≤ θ)
    (hfix : P.theta (P.eqState θ) = θ) : P.field (P.eqState θ) = 0 := by
  funext i
  simp only [field, hfix]
  cases i with
  | inl k =>
    have hD := (den_pos P k hθ).ne'
    simp only [Sum.elim_inl, eqState, Sum.elim_inr, Pi.zero_apply]
    field_simp
    unfold num den
    ring
  | inr k =>
    have hD := (den_pos P k hθ).ne'
    simp only [Sum.elim_inr, eqState, Sum.elim_inl, Pi.zero_apply]
    field_simp
    unfold num den
    ring

private theorem eq_eqState (P : Params n) {x : Fin n ⊕ Fin n → ℝ} (hx : P.field x = 0)
    (hθ : 0 ≤ P.theta x) : x = P.eqState (P.theta x) := by
  have h1 (k : Fin n) : (P.βS k * (1 - x (.inl k) - x (.inr k)) + P.βV k * x (.inr k)) *
      P.theta x - P.γ * x (.inl k) = 0 := by
    simpa [field] using congrFun hx (.inl k)
  have h2 (k : Fin n) : P.vacc k * (1 - x (.inl k) - x (.inr k)) -
      P.βV k * x (.inr k) * P.theta x - P.wane * x (.inr k) = 0 := by
    simpa [field] using congrFun hx (.inr k)
  funext i
  cases i with
  | inl k =>
    have hD := (den_pos P k hθ).ne'
    simp only [eqState, Sum.elim_inl]
    rw [eq_div_iff hD]
    unfold den num
    linear_combination (-(P.vacc k + P.βV k * P.theta x + P.wane)) * h1 k +
      ((P.βS k - P.βV k) * P.theta x) * h2 k
  | inr k =>
    have hD := (den_pos P k hθ).ne'
    simp only [eqState, Sum.elim_inr]
    rw [eq_div_iff hD]
    unfold den
    linear_combination P.vacc k * h1 k - (P.βS k * P.theta x + P.γ) * h2 k

private theorem bijOn_theta (P : Params n) :
    Set.BijOn (fun x => (P.theta x).toNNReal) {x | P.IsEndemicEquilibrium x}
      {θ : ℝ≥0 | θ ∈ Ioo 0 1 ∧ P.endemicFunction θ = 0} := by
  refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_, fun θ hθ => ?_⟩
  · obtain ⟨hfeas, hzero, k₀, hk₀⟩ := hx
    have hθ0 := theta_nonneg P fun k => (hfeas k).1
    have hxe := eq_eqState P hzero hθ0
    have hfix : P.theta (P.eqState (P.theta x)) = P.theta x := by rw [← hxe]
    have hne : P.theta x ≠ 0 := by
      intro h0
      have := congrFun hxe (.inl k₀)
      simp only [eqState, Sum.elim_inl, h0, zero_mul, zero_div] at this
      linarith
    have hpos : 0 < P.theta x := lt_of_le_of_ne hθ0 (Ne.symm hne)
    have hlt1 : P.theta x < 1 := by
      -- `Θ = ∑ w_k I_k` with every `I_k < 1`
      have hlt (k : Fin n) : x (.inl k) < 1 := by
        rw [congrFun hxe (.inl k)]
        simp only [eqState, Sum.elim_inl]
        rw [div_lt_one (den_pos P k hθ0)]
        have h := den_sub_mul_num (P := P) k (P.theta x)
        have := P.γ_pos
        have := P.βV_pos k
        have := P.vacc_nonneg k
        have := P.wane_pos
        have : 0 < P.γ * (P.βV k * P.theta x + P.wane + P.vacc k) := by positivity
        linarith
      obtain ⟨k₁, hk₁⟩ := exists_weight_pos P
      calc P.theta x = ∑ k, P.weight k * x (.inl k) := theta_eq x
        _ < ∑ k, P.weight k := Finset.sum_lt_sum
            (fun k _ => mul_le_of_le_one_right (weight_nonneg P k) (hlt k).le)
            ⟨k₁, Finset.mem_univ _, mul_lt_of_lt_one_right hk₁ (hlt k₁)⟩
        _ = 1 := sum_weight P
    have hroot : P.endemicReal (P.theta x) = 0 := by
      have h := theta_eqState (P := P) (P.theta x)
      rw [hfix] at h
      have : P.theta x * P.endemicReal (P.theta x) = 0 := by linear_combination -h
      exact (mul_eq_zero.1 this).resolve_left hne
    refine ⟨⟨Real.toNNReal_pos.2 hpos, Real.toNNReal_lt_one.2 hlt1⟩, ?_⟩
    rw [endemicFunction_eq, Real.coe_toNNReal _ hθ0, hroot]
  · have hx0 := theta_nonneg P fun k => (hx.1 k).1
    have hy0 := theta_nonneg P fun k => (hy.1 k).1
    have h : P.theta x = P.theta y := (Real.toNNReal_eq_toNNReal_iff hx0 hy0).1 hxy
    rw [eq_eqState P hx.2.1 hx0, eq_eqState P hy.2.1 hy0, h]
  · obtain ⟨⟨hθ0, hθ1⟩, hf⟩ := hθ
    have hθ0' : (0 : ℝ) < θ := NNReal.coe_pos.2 hθ0
    rw [endemicFunction_eq] at hf
    have hfix : P.theta (P.eqState θ) = θ := by rw [theta_eqState, hf, zero_add, mul_one]
    obtain ⟨k₀, -⟩ := exists_weight_pos P
    refine ⟨P.eqState θ, ⟨fun k => ⟨?_, ?_, ?_⟩, field_eqState P hθ0'.le hfix, k₀, ?_⟩, ?_⟩
    · simp only [eqState, Sum.elim_inl]
      exact div_nonneg (mul_nonneg hθ0'.le (num_pos P k hθ0'.le).le) (den_pos P k hθ0'.le).le
    · simp only [eqState, Sum.elim_inr]
      exact div_nonneg (mul_nonneg (P.vacc_nonneg k) P.γ_pos.le) (den_pos P k hθ0'.le).le
    · simp only [eqState, Sum.elim_inl, Sum.elim_inr]
      rw [← add_div, div_le_one (den_pos P k hθ0'.le)]
      have key : P.den k θ - (θ * P.num k θ + P.vacc k * P.γ) =
          P.γ * (P.βV k * θ + P.wane) := by
        unfold den num
        ring
      have := P.γ_pos
      have := P.βV_pos k
      have := P.wane_pos
      have : 0 ≤ P.γ * (P.βV k * θ + P.wane) := by positivity
      linarith
    · simp only [eqState, Sum.elim_inl]
      exact div_pos (mul_pos hθ0' (num_pos P k₀ hθ0'.le)) (den_pos P k₀ hθ0'.le)
    · simp only [hfix, Real.toNNReal_coe]

/-! ### The values and the monotonicity of `f` -/

private theorem endemicFunction_zero (P : Params n) :
    P.endemicFunction 0 = P.reproductionNumber - 1 := by
  have hγ := P.γ_pos
  simp only [endemicFunction, reproductionNumber, NNReal.coe_zero, mul_zero, zero_add,
    div_mul_eq_div_div, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : P.vacc k + P.wane ≠ 0 := by
    have := P.vacc_nonneg k
    have := P.wane_pos
    positivity
  have h2 : P.γ * P.wane + P.vacc k * P.γ ≠ 0 := by
    have := P.vacc_nonneg k
    have := P.wane_pos
    positivity
  have h1' : P.wane + P.vacc k ≠ 0 := by rwa [add_comm]
  have hm := (meanDegree_pos P).ne'
  field_simp
  ring

private theorem num_lt_den_one (P : Params n) (k : Fin n) : P.num k 1 < P.den k 1 := by
  have h := den_sub_mul_num (P := P) k 1
  rw [one_mul] at h
  have := P.γ_pos
  have := P.βV_pos k
  have := P.vacc_nonneg k
  have := P.wane_pos
  have : 0 < P.γ * (P.βV k * 1 + P.wane + P.vacc k) := by positivity
  linarith

private theorem endemicFunction_one_neg (P : Params n) : P.endemicFunction 1 < 0 := by
  rw [endemicFunction_eq, NNReal.coe_one, endemicReal, sub_neg]
  have hlt (k : Fin n) : P.num k 1 / P.den k 1 < 1 :=
    (div_lt_one (den_pos P k zero_le_one)).2 (num_lt_den_one P k)
  obtain ⟨k₁, hk₁⟩ := exists_weight_pos P
  calc ∑ k, P.weight k * (P.num k 1 / P.den k 1) < ∑ k, P.weight k := Finset.sum_lt_sum
        (fun k _ => mul_le_of_le_one_right (weight_nonneg P k) (hlt k).le)
        ⟨k₁, Finset.mem_univ _, mul_lt_of_lt_one_right hk₁ (hlt k₁)⟩
    _ = 1 := sum_weight P

-- `N_k(s) D_k(t) - N_k(t) D_k(s) = (t - s) (a² s t + a b (s + t) + b² - γ φ_k β_V (β_S - β_V))`
-- with `a = β_S β_V` and `b = φ β_S + φ_k β_V`.
private theorem ratio_strictAntiOn (P : Params n) {k : Fin n} (hk : P.R1 k ≤ 1) :
    StrictAntiOn (fun θ => P.num k θ / P.den k θ) (Ici 0) := by
  intro s hs t ht hst
  simp only [Set.mem_Ici] at hs ht
  have hS := βS_pos P k
  have hV := P.βV_pos k
  have hvac := P.vacc_nonneg k
  have hw := P.wane_pos
  have hb : 0 < P.wane * P.βS k + P.vacc k * P.βV k := by positivity
  have hg : P.γ * P.vacc k * P.βV k * (P.βS k - P.βV k) ≤
      (P.wane * P.βS k + P.vacc k * P.βV k) ^ 2 := by
    rwa [R1, div_le_one (by positivity)] at hk
  have key : P.num k s * P.den k t - P.num k t * P.den k s = (t - s) *
      ((P.βS k * P.βV k) ^ 2 * s * t +
        P.βS k * P.βV k * (P.wane * P.βS k + P.vacc k * P.βV k) * (s + t) +
        ((P.wane * P.βS k + P.vacc k * P.βV k) ^ 2 -
          P.γ * P.vacc k * P.βV k * (P.βS k - P.βV k))) := by
    unfold num den
    ring
  have hpos : 0 < (t - s) *
      ((P.βS k * P.βV k) ^ 2 * s * t +
        P.βS k * P.βV k * (P.wane * P.βS k + P.vacc k * P.βV k) * (s + t) +
        ((P.wane * P.βS k + P.vacc k * P.βV k) ^ 2 -
          P.γ * P.vacc k * P.βV k * (P.βS k - P.βV k))) := by
    have ht' : 0 < t := hs.trans_lt hst
    have h1 : 0 ≤ (P.βS k * P.βV k) ^ 2 * s * t := by positivity
    have h2 : 0 < P.βS k * P.βV k * (P.wane * P.βS k + P.vacc k * P.βV k) * (s + t) := by
      positivity
    exact mul_pos (sub_pos.2 hst) (by linarith)
  change P.num k t / P.den k t < P.num k s / P.den k s
  rw [div_lt_div_iff₀ (den_pos P k ht) (den_pos P k hs)]
  linarith

private theorem endemicReal_strictAntiOn (P : Params n) (hR : ∀ k, P.R1 k ≤ 1) :
    StrictAntiOn P.endemicReal (Ici 0) := by
  intro s hs t ht hst
  simp only [endemicReal]
  apply sub_lt_sub_right
  obtain ⟨k₁, hk₁⟩ := exists_weight_pos P
  exact Finset.sum_lt_sum
    (fun k _ => mul_le_mul_of_nonneg_left (ratio_strictAntiOn P (hR k) hs ht hst).le
      (weight_nonneg P k))
    ⟨k₁, Finset.mem_univ _, mul_lt_mul_of_pos_left (ratio_strictAntiOn P (hR k₁) hs ht hst) hk₁⟩

private theorem endemicFunction_strictAnti (P : Params n) (hR : ∀ k, P.R1 k ≤ 1) :
    StrictAnti P.endemicFunction := fun s t hst => by
  rw [endemicFunction_eq, endemicFunction_eq]
  exact endemicReal_strictAntiOn P hR (Set.mem_Ici.2 s.2) (Set.mem_Ici.2 t.2) hst

private theorem endemicFunction_continuous (P : Params n) : Continuous P.endemicFunction := by
  have h : ContinuousOn P.endemicReal (Ici 0) := by
    refine ContinuousOn.sub (continuousOn_finsetSum _ fun k _ => ?_) continuousOn_const
    refine continuousOn_const.mul (ContinuousOn.div ?_ ?_ fun θ hθ => (den_pos P k hθ).ne')
    · exact (by unfold num; fun_prop : Continuous fun θ => P.num k θ).continuousOn
    · exact (by unfold den; fun_prop : Continuous fun θ => P.den k θ).continuousOn
  rw [show P.endemicFunction = P.endemicReal ∘ (fun θ : ℝ≥0 => (θ : ℝ)) from
    funext endemicFunction_eq]
  exact h.comp_continuous NNReal.continuous_coe fun θ => θ.2

/-! ### The reproduction number and the disease-free equilibrium -/

private theorem reproductionNumber_nonneg (P : Params n) : 0 ≤ P.reproductionNumber := by
  have hm := meanDegree_pos P
  have hγ := P.γ_pos
  unfold reproductionNumber
  refine div_nonneg (Finset.sum_nonneg fun k _ => ?_) (by positivity)
  have := βS_pos P k
  have := P.βV_pos k
  have := P.vacc_nonneg k
  have := P.wane_pos
  have := P.p_nonneg k
  positivity

private theorem reproductionNumber_eq_R0 (P : Params n) :
    P.reproductionNumber = R0 P.infectionMatrix (P.γ • 1) := by
  classical
  have hγ := P.γ_pos
  have hInv : (P.γ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = P.γ⁻¹ • 1 := by
    apply Matrix.inv_eq_left_inv
    rw [smul_mul_smul, mul_one, inv_mul_cancel₀ hγ.ne', one_smul]
  -- the next-generation matrix `F V⁻¹` is the column `L` times the row `B`
  let L : Matrix (Fin n) Unit ℝ := Matrix.of fun k _ =>
    (P.wane * P.βS k + P.vacc k * P.βV k) / (P.vacc k + P.wane)
  let B : Matrix Unit (Fin n) ℝ := Matrix.of fun _ j => P.weight j / P.γ
  have hLB : P.infectionMatrix * (P.γ • 1)⁻¹ = L * B := by
    rw [hInv, Matrix.mul_smul, mul_one]
    ext k j
    rw [Matrix.mul_apply, Fintype.sum_unique]
    simp only [Matrix.smul_apply, infectionMatrix, Matrix.of_apply, smul_eq_mul, L, B, weight]
    ring
  have hBL : B * L = P.reproductionNumber • (1 : Matrix Unit Unit ℝ) := by
    ext i j
    rw [Matrix.mul_apply, Subsingleton.elim i j]
    simp only [B, L, weight, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, reproductionNumber, div_mul_eq_div_div, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [R0, hLB, Matrix.map_mul, Matrix.spectralRadius_mul_comm, ← Matrix.map_mul, hBL]
  simpa [R0] using
    (MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0_smul_one_of_nonneg (ι := Unit)
      (reproductionNumber_nonneg P) (γ := 1) one_pos).symm

private theorem theta_diseaseFree : P.theta P.diseaseFree = 0 := by
  simp [theta, diseaseFree, edgePrevalence]

private theorem field_diseaseFree (P : Params n) : P.field P.diseaseFree = 0 := by
  funext i
  have hθ := theta_diseaseFree (P := P)
  cases i with
  | inl k =>
    simp only [field, hθ, Sum.elim_inl, mul_zero, zero_sub, Pi.zero_apply, neg_eq_zero]
    simp [diseaseFree]
  | inr k =>
    have h : P.vacc k + P.wane ≠ 0 := by
      have := P.vacc_nonneg k
      have := P.wane_pos
      positivity
    simp only [field, hθ, Sum.elim_inr, mul_zero, sub_zero, Pi.zero_apply]
    simp only [diseaseFree, Sum.elim_inl, Sum.elim_inr]
    field_simp
    ring

/-! ### Linearization at the disease-free equilibrium -/

-- The block of the Jacobian at the disease-free equilibrium giving the vaccinated equations'
-- dependence on the infected fractions.
private noncomputable def jacobianC (P : Params n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun k j => -(if k = j then P.vacc k else 0) -
    P.βV k * (P.vacc k / (P.vacc k + P.wane)) * P.weight j

-- The (diagonal) block of the vaccinated equations' dependence on the vaccinated fractions.
private noncomputable def jacobianD (P : Params n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun k => -(P.vacc k + P.wane)

private theorem hasFDerivAt_theta (x : Fin n ⊕ Fin n → ℝ) :
    HasFDerivAt P.theta (∑ k : Fin n, P.weight k •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ⊕ Fin n => ℝ) (.inl k)) x := by
  have h : P.theta = fun y : Fin n ⊕ Fin n → ℝ => ∑ k, P.weight k * y (.inl k) :=
    funext theta_eq
  rw [h]
  exact HasFDerivAt.fun_sum fun k _ => (hasFDerivAt_apply (.inl k) x).const_mul (P.weight k)

-- The rows of the Jacobian at the disease-free equilibrium applied to a vector.
private theorem toLin'_jacobian_inl (v : Fin n ⊕ Fin n → ℝ) (k : Fin n) :
    Matrix.toLin' (fromBlocks (P.infectionMatrix - P.γ • 1) 0 P.jacobianC P.jacobianD) v
      (.inl k) = ∑ j, P.infectionMatrix k j * v (.inl j) - P.γ * v (.inl k) := by
  rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul,
    Finset.sum_const_zero, add_zero, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, sub_mul, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, ite_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private theorem toLin'_jacobian_inr (v : Fin n ⊕ Fin n → ℝ) (k : Fin n) :
    Matrix.toLin' (fromBlocks (P.infectionMatrix - P.γ • 1) 0 P.jacobianC P.jacobianD) v
      (.inr k) = -(P.vacc k * v (.inl k)) -
        P.βV k * (P.vacc k / (P.vacc k + P.wane)) * ∑ j, P.weight j * v (.inl j) -
        (P.vacc k + P.wane) * v (.inr k) := by
  rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  simp only [fromBlocks_apply₂₁, fromBlocks_apply₂₂, jacobianC, jacobianD, Matrix.of_apply,
    Matrix.diagonal_apply, sub_mul, neg_mul, ite_mul, zero_mul, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
  have h : ∑ j, P.βV k * (P.vacc k / (P.vacc k + P.wane)) * P.weight j * v (.inl j) =
      ∑ j, P.βV k * (P.vacc k / (P.vacc k + P.wane)) * (P.weight j * v (.inl j)) :=
    Finset.sum_congr rfl fun j _ => by ring
  rw [h]
  ring

private theorem hasFDerivAt_field (P : Params n) :
    HasFDerivAt P.field (LinearMap.toContinuousLinearMap (Matrix.toLin'
      (fromBlocks (P.infectionMatrix - P.γ • 1) 0 P.jacobianC P.jacobianD))) P.diseaseFree := by
  have hden (k : Fin n) : P.vacc k + P.wane ≠ 0 := by
    have := P.vacc_nonneg k
    have := P.wane_pos
    positivity
  have hθ := hasFDerivAt_theta (P := P) P.diseaseFree
  have hθ0 := theta_diseaseFree (P := P)
  rw [hasFDerivAt_pi']
  intro i
  cases i with
  | inl k =>
    have hI := hasFDerivAt_apply (𝕜 := ℝ) (Sum.inl k : Fin n ⊕ Fin n) P.diseaseFree
    have hV := hasFDerivAt_apply (𝕜 := ℝ) (Sum.inr k : Fin n ⊕ Fin n) P.diseaseFree
    have hc := ((((hasFDerivAt_const (1 : ℝ) P.diseaseFree).sub hI).sub hV).const_mul
      (P.βS k)).add (hV.const_mul (P.βV k))
    refine ((hc.mul hθ).sub (hI.const_mul P.γ)).congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      LinearMap.coe_toContinuousLinearMap', toLin'_jacobian_inl, _root_.sub_apply,
      _root_.add_apply, _root_.smul_apply, smul_eq_mul, hθ0, zero_mul, add_zero,
      _root_.sum_apply, Pi.add_apply, Pi.sub_apply]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [infectionMatrix, Matrix.of_apply, weight, diseaseFree, Sum.elim_inl,
      Sum.elim_inr]
    have hk := hden k
    have hm := (meanDegree_pos P).ne'
    field_simp
    ring
  | inr k =>
    have hI := hasFDerivAt_apply (𝕜 := ℝ) (Sum.inl k : Fin n ⊕ Fin n) P.diseaseFree
    have hV := hasFDerivAt_apply (𝕜 := ℝ) (Sum.inr k : Fin n ⊕ Fin n) P.diseaseFree
    refine (((((hasFDerivAt_const (1 : ℝ) P.diseaseFree).sub hI).sub hV).const_mul
      (P.vacc k)).sub ((hV.const_mul (P.βV k)).mul hθ)).sub (hV.const_mul P.wane)
      |>.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      LinearMap.coe_toContinuousLinearMap', toLin'_jacobian_inr, _root_.sub_apply,
      _root_.add_apply, _root_.smul_apply, smul_eq_mul, hθ0, zero_mul, add_zero,
      _root_.sum_apply, _root_.zero_apply]
    simp only [diseaseFree, Sum.elim_inr]
    ring

private theorem jacobianD_isHurwitz (P : Params n) : P.jacobianD.IsHurwitz := by
  refine Matrix.isHurwitz_of_sum_row_neg (fun i j hij => by simp [jacobianD, hij]) fun i => ?_
  have := P.vacc_nonneg i
  have := P.wane_pos
  simp only [jacobianD, Matrix.diagonal_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  linarith

private theorem infectionMatrix_nonneg (P : Params n) (k j : Fin n) :
    0 ≤ P.infectionMatrix k j := by
  have := βS_pos P k
  have := P.βV_pos k
  have := P.vacc_nonneg k
  have := P.wane_pos
  have := P.p_nonneg j
  have := meanDegree_pos P
  simp only [infectionMatrix, Matrix.of_apply]
  positivity

end Params

/-- **Network SIVS model: reproduction number, stability of the disease-free equilibrium and
endemic equilibria.**

1. Writing $S_k = 1 - I_k - V_k$, minus the sum of the infected and vaccinated equations is the
   susceptible equation $S_k' = \gamma I_k - \beta_S(k) S_k \Theta + \phi V_k - \varphi_k S_k$.
2. The disease-free state $I_k = 0$, $V_k = \varphi_k / (\varphi_k + \phi)$ is an equilibrium,
   with $S_k = \phi / (\varphi_k + \phi)$.
3. $R_0$ is the next-generation reproduction number, the spectral radius of $F (\gamma I)^{-1}$
   for the new-infection matrix
   $F_{kj} = \big[\beta_S(k) S_k^0 + \beta_V(k) V_k^0\big]\, j P(j) / \langle k\rangle$.
4. If $R_0 < 1$, the disease-free equilibrium is locally exponentially stable.
5. $\Theta$ maps the endemic equilibria bijectively onto the roots of $f$ in $(0, 1)$, and
   $f(0) = R_0 - 1$, $f(1) < 0$.
6. If $R_1(k) \le 1$ for every $k$ and $R_0 > 1$, there is exactly one endemic equilibrium.
7. If $R_1(k) \le 1$ for every $k$ and $R_0 \le 1$, there is no endemic equilibrium.

Stating the page's local asymptotic stability as local exponential stability, relative to the
solutions defined for all times $t \ge 0$, is introduced here.

Source: derived here from the repository page [Network SIVS model with imperfect vaccination and
backward bifurcation](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/Biology/epidemiology/epidemics-on-networks/mean-field-and-pair-approximations/heterogeneous-mean-field-epidemics-on-networks/network-sivs-model-with-imperfect-vaccination-and-backward-bifurcation.md),
which credits [W. Lv, Q. Ke and K. Li, *Dynamical analysis and control strategies of an SIVS
epidemic model with imperfect vaccination on scale-free networks* (Section 3.1 (Eqs. (2)–(10),
Theorem 1, Remark 4), Theorem 2 and Appendix A)][lv2020dynamical] (not read; unverified). -/
theorem Params.threshold (P : Params n) :
    (∀ (x : Fin n ⊕ Fin n → ℝ) (k : Fin n),
      -(P.field x (.inl k) + P.field x (.inr k)) =
        P.γ * x (.inl k) - P.βS k * (1 - x (.inl k) - x (.inr k)) * P.theta x +
          P.wane * x (.inr k) - P.vacc k * (1 - x (.inl k) - x (.inr k))) ∧
    P.field P.diseaseFree = 0 ∧
    (∀ k, 1 - P.diseaseFree (.inl k) - P.diseaseFree (.inr k) =
      P.wane / (P.vacc k + P.wane)) ∧
    P.reproductionNumber = R0 P.infectionMatrix (P.γ • 1) ∧
    (P.reproductionNumber < 1 → IsLocallyExponentiallyStable P.field P.diseaseFree) ∧
    Set.BijOn (fun x => (P.theta x).toNNReal) {x | P.IsEndemicEquilibrium x}
      {θ : ℝ≥0 | θ ∈ Ioo 0 1 ∧ P.endemicFunction θ = 0} ∧
    P.endemicFunction 0 = P.reproductionNumber - 1 ∧ P.endemicFunction 1 < 0 ∧
    ((∀ k, P.R1 k ≤ 1) → 1 < P.reproductionNumber → ∃! x, P.IsEndemicEquilibrium x) ∧
    ((∀ k, P.R1 k ≤ 1) → P.reproductionNumber ≤ 1 → ∀ x, ¬ P.IsEndemicEquilibrium x) := by
  have hbij := bijOn_theta P
  have hf0 := endemicFunction_zero P
  have hf1 := endemicFunction_one_neg P
  have hR := reproductionNumber_eq_R0 P
  refine ⟨fun x k => ?_, field_diseaseFree P, fun k => ?_, hR, fun hlt => ?_, hbij, hf0, hf1,
    fun hR1 hgt => ?_, fun hR1 hle x hx => ?_⟩
  · simp only [field, Sum.elim_inl, Sum.elim_inr]
    ring
  · have h : P.vacc k + P.wane ≠ 0 := by
      have := P.vacc_nonneg k
      have := P.wane_pos
      positivity
    simp only [diseaseFree, Sum.elim_inl, Sum.elim_inr]
    field_simp
    ring
  · obtain ⟨δ, K, α, hδ, hK, hα, h⟩ :=
      MathlibExt.Biology.Epidemiology.NextGenerationMatrix.globalSolution_decay_of_R0_lt_one
        (field_diseaseFree P) (hasFDerivAt_field P) (infectionMatrix_nonneg P)
        (Matrix.isNonsingularMMatrix_smul_one P.γ_pos) (jacobianD_isHurwitz P) (hR ▸ hlt)
    exact ⟨δ, K, α, hδ, hK, hα, fun x hx h0 t ht => h x hx h0 t ht⟩
  · -- a root of `f` in `(0, 1)` by the intermediate value theorem, unique by monotonicity
    have hanti := endemicFunction_strictAnti P hR1
    obtain ⟨θ, hθ, hfθ⟩ := intermediate_value_Ioo' zero_le_one
      (endemicFunction_continuous P).continuousOn
      (show (0 : ℝ) ∈ Ioo (P.endemicFunction 1) (P.endemicFunction 0) by
        rw [hf0]
        exact ⟨hf1, by linarith⟩)
    obtain ⟨x, hx, -⟩ := hbij.surjOn ⟨hθ, hfθ⟩
    refine ⟨x, hx, fun y hy => hbij.injOn hy hx ?_⟩
    exact hanti.injective ((hbij.mapsTo hy).2.trans (hbij.mapsTo hx).2.symm)
  · obtain ⟨⟨hθ0, -⟩, hfθ⟩ := hbij.mapsTo hx
    have := endemicFunction_strictAnti P hR1 hθ0
    linarith

/-- **Backward bifurcation in the network SIVS model.** There are parameters with an index
$R_1(k) > 1$ and $R_0 < 1$ for which the model has two distinct endemic equilibria: bringing
$R_0$ below $1$ does not by itself make the infection die out. Reading the page's statement that
the model can have two endemic equilibria with $R_0 < 1$ as the existence of such parameters is
introduced here.

Source: derived here from the repository page [Network SIVS model with imperfect vaccination and
backward bifurcation](https://github.com/facebookresearch/atlas-lean/blob/7498ee4815af2f3e81214856ed624b3d4efc6377/graph/roadmap/Biology/epidemiology/epidemics-on-networks/mean-field-and-pair-approximations/heterogeneous-mean-field-epidemics-on-networks/network-sivs-model-with-imperfect-vaccination-and-backward-bifurcation.md),
which credits [W. Lv, Q. Ke and K. Li, *Dynamical analysis and control strategies of an SIVS
epidemic model with imperfect vaccination on scale-free networks* (Section 3.1 (Eqs. (2)–(10),
Theorem 1, Remark 4), Theorem 2 and Appendix A)][lv2020dynamical] (not read; unverified). -/
theorem exists_two_isEndemicEquilibrium :
    ∃ (n : ℕ) (P : Params n), (∃ k, 1 < P.R1 k) ∧ P.reproductionNumber < 1 ∧
      ∃ x y, x ≠ y ∧ P.IsEndemicEquilibrium x ∧ P.IsEndemicEquilibrium y := by
  let P : Params 1 :=
    ⟨fun _ => 1, fun _ => 7, fun _ => 1, fun _ => 1, 1 / 7, 2, fun _ => zero_le_one, by simp,
      fun _ => one_pos, fun _ => by norm_num, fun _ => zero_le_one, by norm_num, by norm_num⟩
  have hbij := (P.threshold).2.2.2.2.2.1
  have hroot (θ : ℝ≥0) (hθ : θ = 1 / 7 ∨ θ = 2 / 7) :
      θ ∈ Ioo 0 1 ∧ P.endemicFunction θ = 0 := by
    have h1 : (0 : ℝ≥0) < 1 / 7 := by positivity
    have h2 : (0 : ℝ≥0) < 2 / 7 := by positivity
    rcases hθ with rfl | rfl
    · refine ⟨⟨h1, ?_⟩, ?_⟩
      · rw [← NNReal.coe_lt_coe]
        norm_num
      · norm_num [Params.endemicFunction, meanDegree, P]
    · refine ⟨⟨h2, ?_⟩, ?_⟩
      · rw [← NNReal.coe_lt_coe]
        norm_num
      · norm_num [Params.endemicFunction, meanDegree, P]
  obtain ⟨x, hx, hxθ⟩ := hbij.surjOn (hroot (1 / 7) (.inl rfl))
  obtain ⟨y, hy, hyθ⟩ := hbij.surjOn (hroot (2 / 7) (.inr rfl))
  refine ⟨1, P, ⟨0, by norm_num [Params.R1, P]⟩, by
    norm_num [Params.reproductionNumber, meanDegree, P], x, y, ?_, hx, hy⟩
  rintro rfl
  have h := congrArg (fun t : ℝ≥0 => (t : ℝ)) (hxθ.symm.trans hyθ)
  norm_num at h

end Domains.Biology.Epidemiology.NetworkSIVS
