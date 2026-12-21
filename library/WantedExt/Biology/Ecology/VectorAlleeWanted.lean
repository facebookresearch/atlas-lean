/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Ecology.VectorAllee
public import MathlibExt.Analysis.ODE.LocalExponentialStability
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Topology.Order.Basic

/-!
# Vector Allee effect in a mating and blood-meal mosquito model: dynamics

The model, its parameters, the set $\Omega$ and the equilibria $\mathbf x^*(A)$ are those of
`Domains.Biology.Ecology.VectorAllee`.

* `WantedExt.Biology.Ecology.VectorAlleeWanted.omegaSet_invariant`: the set $\Omega$ is positively
  invariant for the reduced model.
* `WantedExt.Biology.Ecology.VectorAlleeWanted.below_threshold`: if $\rho \mathcal D < N^*$, the
  extinction state is globally asymptotically stable on $\Omega$.
* `WantedExt.Biology.Ecology.VectorAlleeWanted.at_threshold`: if $\rho \mathcal D = N^*$, the
  extinction state attracts the order interval below the positive equilibrium, except that
  equilibrium, which attracts the states of $\Omega$ above it and is unstable.
* `WantedExt.Biology.Ecology.VectorAlleeWanted.above_threshold`: if $\rho \mathcal D > N^*$, the
  order interval below the lower positive equilibrium and the states of $\Omega$ above it are
  positively invariant, the extinction state and the upper positive equilibrium are globally
  asymptotically stable on the two, and the lower positive equilibrium is unstable.
* `WantedExt.Biology.Ecology.VectorAlleeWanted.asymptotic_equivalence`: solutions of the full
  model are within $O(\varepsilon)$ of those of the reduced model, uniformly in time, for initial
  data whose reduced solution converges to a locally exponentially stable equilibrium.
-/

@[expose] public section

namespace WantedExt.Biology.Ecology.VectorAlleeWanted

open Filter Topology Domains.Biology.Ecology.VectorAllee MathlibExt.Analysis.ODE

/-- **Invariance of $\Omega$.** For the parameters of the mosquito model, let $\Omega$ be the set of
states of the reduced model $x' = f(x)$ with every coordinate nonnegative, $A \le L_P$ and
$F_B \le \theta \mu_{M_B} / S$. The repository page states that $\Omega$ is invariant: every forward
solution starting in $\Omega$ stays in $\Omega$ at every time $t \ge 0$.

Source: as stated on the repository page [Vector Allee effect in a mating and blood-meal mosquito model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/ecological-stochastic-and-evolutionary-models/ecological-interaction-models/allee-dynamics-in-gonotrophic-cycle-mosquito-models/vector-allee-effect-in-a-mating-and-blood-meal-mosquito-model.md),
which credits [J. Banasiak, Bime M. Ghakanyuy and Gideon A. Ngwa, *A vector Allee effect in
mosquito dynamics* (numbering as in arXiv:2411.06551: Section 2.1, Lemma 3.1, Theorems 3.1–3.4,
Corollary 3.1 and Theorem 4.1)][banasiak2025vector] (not read; unverified). -/
public theorem_wanted omegaSet_invariant (P : Params) (x : ℝ → Fin 7 → ℝ)
    (hx : IsForwardSolution (reducedField P) x) (h0 : x 0 ∈ omegaSet P) :
    ∀ t, 0 ≤ t → x t ∈ omegaSet P

/-- **Extinction below the Allee threshold.** For the parameters of the mosquito model with
$\mathcal R < 1$, let $\rho \mathcal D$ be the recruitment threshold parameter and $N^*$ the Allee
threshold, and suppose $\rho \mathcal D < N^*$. The repository page states that the extinction state
$\mathbf 0$ of the reduced model is globally asymptotically stable on $\Omega$: it is Lyapunov
stable, and every forward solution starting in $\Omega$ converges to $\mathbf 0$.

Source: as stated on the repository page [Vector Allee effect in a mating and blood-meal mosquito model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/ecological-stochastic-and-evolutionary-models/ecological-interaction-models/allee-dynamics-in-gonotrophic-cycle-mosquito-models/vector-allee-effect-in-a-mating-and-blood-meal-mosquito-model.md),
which credits [J. Banasiak, Bime M. Ghakanyuy and Gideon A. Ngwa, *A vector Allee effect in
mosquito dynamics* (numbering as in arXiv:2411.06551: Section 2.1, Lemma 3.1, Theorems 3.1–3.4,
Corollary 3.1 and Theorem 4.1)][banasiak2025vector] (not read; unverified). -/
public theorem_wanted below_threshold (P : Params) (hR : P.R < 1) (h : P.rhoD hR < P.Nstar) :
    IsLyapunovStable (reducedField P) 0 ∧
      ∀ x : ℝ → Fin 7 → ℝ, IsForwardSolution (reducedField P) x → x 0 ∈ omegaSet P →
        Tendsto x atTop (𝓝 0)

/-- **Dynamics at the Allee threshold.** For the parameters of the mosquito model with
$\mathcal R < 1$ and $\rho \mathcal D = N^*$, let $A_{12}$ be the root in $(0, L_P)$ of the
equilibrium quadratic $(l \rho \mathcal D + 1) A^2 + (\Gamma + \Delta - \rho \mathcal D) A +
\Gamma \Delta$, with $l = 1 / L_P$, and $\mathbf x^*(A_{12})$ the positive equilibrium of the
reduced model. Order states coordinatewise, with $x < y$ meaning $x \le y$ and $x \ne y$. The
repository page states that every forward solution starting in the order interval
$[\mathbf 0, \mathbf x^*(A_{12})]$ other than at $\mathbf x^*(A_{12})$ converges to $\mathbf 0$,
that every forward solution starting at a state $x \in \Omega$ with $x > \mathbf x^*(A_{12})$
converges to $\mathbf x^*(A_{12})$, and that $\mathbf x^*(A_{12})$ is unstable, that is, not
Lyapunov stable.

Source: as stated on the repository page [Vector Allee effect in a mating and blood-meal mosquito model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/ecological-stochastic-and-evolutionary-models/ecological-interaction-models/allee-dynamics-in-gonotrophic-cycle-mosquito-models/vector-allee-effect-in-a-mating-and-blood-meal-mosquito-model.md),
which credits [J. Banasiak, Bime M. Ghakanyuy and Gideon A. Ngwa, *A vector Allee effect in
mosquito dynamics* (numbering as in arXiv:2411.06551: Section 2.1, Lemma 3.1, Theorems 3.1–3.4,
Corollary 3.1 and Theorem 4.1)][banasiak2025vector] (not read; unverified). -/
public theorem_wanted at_threshold (P : Params) (hR : P.R < 1) (h : P.rhoD hR = P.Nstar)
    (A : ℝ) (hA : 0 < A) (hAL : A < P.LP)
    (hq : (1 / P.LP * P.rhoD hR + 1) * A ^ 2 + (P.Gamma + P.Delta - P.rhoD hR) * A +
      P.Gamma * P.Delta = 0) :
    (∀ x : ℝ → Fin 7 → ℝ, IsForwardSolution (reducedField P) x →
        x 0 ∈ Set.Icc 0 (equilibrium P hR A hA.le) → x 0 ≠ equilibrium P hR A hA.le →
        Tendsto x atTop (𝓝 0)) ∧
      (∀ x : ℝ → Fin 7 → ℝ, IsForwardSolution (reducedField P) x → x 0 ∈ omegaSet P →
        equilibrium P hR A hA.le < x 0 → Tendsto x atTop (𝓝 (equilibrium P hR A hA.le))) ∧
      ¬ IsLyapunovStable (reducedField P) (equilibrium P hR A hA.le)

/-- **Bistability above the Allee threshold.** For the parameters of the mosquito model with
$\mathcal R < 1$ and $\rho \mathcal D > N^*$, let $A_1 < A_2$ be the roots in $(0, L_P)$ of the
equilibrium quadratic $(l \rho \mathcal D + 1) A^2 + (\Gamma + \Delta - \rho \mathcal D) A +
\Gamma \Delta$, with $l = 1 / L_P$, and $\mathbf x^*(A_1)$, $\mathbf x^*(A_2)$ the positive
equilibria of the reduced model. Order states coordinatewise, with $x < y$ meaning $x \le y$ and
$x \ne y$. The repository page states that the order interval $[\mathbf 0, \mathbf x^*(A_1)]$ and
the set of states $x \in \Omega$ with $x \ge \mathbf x^*(A_1)$ are positively invariant; that
$\mathbf 0$ is globally asymptotically stable on $[\mathbf 0, \mathbf x^*(A_1)]$ without
$\mathbf x^*(A_1)$, that is, Lyapunov stable and attracting every forward solution starting there;
that $\mathbf x^*(A_2)$ is globally asymptotically stable on the set of states $x \in \Omega$ with
$x > \mathbf x^*(A_1)$; and that $\mathbf x^*(A_1)$ is unstable.

Source: as stated on the repository page [Vector Allee effect in a mating and blood-meal mosquito model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/ecological-stochastic-and-evolutionary-models/ecological-interaction-models/allee-dynamics-in-gonotrophic-cycle-mosquito-models/vector-allee-effect-in-a-mating-and-blood-meal-mosquito-model.md),
which credits [J. Banasiak, Bime M. Ghakanyuy and Gideon A. Ngwa, *A vector Allee effect in
mosquito dynamics* (numbering as in arXiv:2411.06551: Section 2.1, Lemma 3.1, Theorems 3.1–3.4,
Corollary 3.1 and Theorem 4.1)][banasiak2025vector] (not read; unverified). -/
public theorem_wanted above_threshold (P : Params) (hR : P.R < 1) (h : P.Nstar < P.rhoD hR)
    (A₁ A₂ : ℝ) (h₁ : 0 < A₁) (h₂ : 0 < A₂) (h12 : A₁ < A₂) (hAL : A₂ < P.LP)
    (hq₁ : (1 / P.LP * P.rhoD hR + 1) * A₁ ^ 2 + (P.Gamma + P.Delta - P.rhoD hR) * A₁ +
      P.Gamma * P.Delta = 0)
    (hq₂ : (1 / P.LP * P.rhoD hR + 1) * A₂ ^ 2 + (P.Gamma + P.Delta - P.rhoD hR) * A₂ +
      P.Gamma * P.Delta = 0) :
    (∀ x : ℝ → Fin 7 → ℝ, IsForwardSolution (reducedField P) x →
        x 0 ∈ Set.Icc 0 (equilibrium P hR A₁ h₁.le) →
        ∀ t, 0 ≤ t → x t ∈ Set.Icc 0 (equilibrium P hR A₁ h₁.le)) ∧
      (∀ x : ℝ → Fin 7 → ℝ, IsForwardSolution (reducedField P) x → x 0 ∈ omegaSet P →
        equilibrium P hR A₁ h₁.le ≤ x 0 →
        ∀ t, 0 ≤ t → x t ∈ omegaSet P ∧ equilibrium P hR A₁ h₁.le ≤ x t) ∧
      (IsLyapunovStable (reducedField P) 0 ∧
        ∀ x : ℝ → Fin 7 → ℝ, IsForwardSolution (reducedField P) x →
          x 0 ∈ Set.Icc 0 (equilibrium P hR A₁ h₁.le) → x 0 ≠ equilibrium P hR A₁ h₁.le →
          Tendsto x atTop (𝓝 0)) ∧
      (IsLyapunovStable (reducedField P) (equilibrium P hR A₂ h₂.le) ∧
        ∀ x : ℝ → Fin 7 → ℝ, IsForwardSolution (reducedField P) x → x 0 ∈ omegaSet P →
          equilibrium P hR A₁ h₁.le < x 0 → Tendsto x atTop (𝓝 (equilibrium P hR A₂ h₂.le))) ∧
      ¬ IsLyapunovStable (reducedField P) (equilibrium P hR A₁ h₁.le)

/-- **Asymptotic equivalence of the full and reduced models.** For the parameters of the mosquito
model with $\mathcal R < 1$, let $e$ be an equilibrium of the reduced model at which it is locally
exponentially stable, let $x_0 \in \Omega$ be an initial state whose forward solution $x$ of the
reduced model converges to $e$, and let $M_B(0) \ge 0$. The repository page states that there are
$\varepsilon_0 > 0$ and $C$ such that, for every $\varepsilon \in (0, \varepsilon_0)$, every forward
solution $z$ of the full model with $z(0) = (x_0, M_B(0))$, with $M_B(0)$ inserted as the second
coordinate, satisfies $\lVert z_{\mathrm{slow}}(t) - x(t) \rVert \le C \varepsilon$ for all
$t \ge 0$, where $z_{\mathrm{slow}}$ omits the coordinate $M_B$; and that for every $t_0 > 0$ there
is $C'$ such that $\lvert M_B(t) - \xi \gamma A(t) / \mu_{M_B} \rvert \le C' \varepsilon$ for all
$t \ge t_0$, with $M_B(t)$ the coordinate $M_B$ of $z(t)$ and $A(t)$ that of $x(t)$. The reading of
the page's basins as those of locally exponentially stable equilibria is introduced here.

Source: as stated on the repository page [Vector Allee effect in a mating and blood-meal mosquito model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/ecological-stochastic-and-evolutionary-models/ecological-interaction-models/allee-dynamics-in-gonotrophic-cycle-mosquito-models/vector-allee-effect-in-a-mating-and-blood-meal-mosquito-model.md),
which credits [J. Banasiak, Bime M. Ghakanyuy and Gideon A. Ngwa, *A vector Allee effect in
mosquito dynamics* (numbering as in arXiv:2411.06551: Section 2.1, Lemma 3.1, Theorems 3.1–3.4,
Corollary 3.1 and Theorem 4.1)][banasiak2025vector] (not read; unverified). -/
public theorem_wanted asymptotic_equivalence (P : Params) (_hR : P.R < 1) (e : Fin 7 → ℝ)
    (he : reducedField P e = 0) (hes : IsLocallyExponentiallyStable (reducedField P) e)
    (x₀ : Fin 7 → ℝ) (hx₀ : x₀ ∈ omegaSet P) (m₀ : ℝ) (hm₀ : 0 ≤ m₀) (x : ℝ → Fin 7 → ℝ)
    (hx : IsForwardSolution (reducedField P) x) (hx0 : x 0 = x₀) (hconv : Tendsto x atTop (𝓝 e)) :
    ∃ ε₀ > 0, ∃ C : ℝ,
      (∀ ε (hε : 0 < ε), ε < ε₀ → ∀ z : ℝ → Fin 8 → ℝ, IsForwardSolution (fullField P ε hε) z →
        z 0 = Fin.insertNth 1 m₀ x₀ →
        ∀ t, 0 ≤ t → ‖(fun i => z t (Fin.succAbove 1 i)) - x t‖ ≤ C * ε) ∧
      ∀ t₀ > 0, ∃ C' : ℝ, ∀ ε (hε : 0 < ε), ε < ε₀ → ∀ z : ℝ → Fin 8 → ℝ,
        IsForwardSolution (fullField P ε hε) z → z 0 = Fin.insertNth 1 m₀ x₀ →
        ∀ t, t₀ ≤ t → |z t 1 - P.xi * P.gam * x t 0 / P.muMB| ≤ C' * ε

end WantedExt.Biology.Ecology.VectorAlleeWanted
