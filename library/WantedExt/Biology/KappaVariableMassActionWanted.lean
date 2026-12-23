/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Dynamics.PolynomialNetworks.MassActionTiers

namespace WantedExt.Biology.KappaVariableMassActionWanted

/-- **$\kappa$-variable mass-action system.** Let $N$ be a chemical reaction network on
$d$ ordered species with a finite reaction set $\mathcal R$, where reaction $r$ has source
$P_r$ and product $P'_r$. Define the system predicate and its concentration-trajectory
predicate as follows. The system predicate holds for $\kappa$ exactly when there is
$0 < \eta < 1$ such that $\eta < \kappa_r(t) < 1/\eta$ for every $t \ge 0$ and every
$r \in \mathcal R$, and $\kappa$ is piecewise differentiable on $[0,\infty)$.
Here piecewise differentiability means continuity on $[0,\infty)$ and differentiability
outside finitely many points of $(0,T)$ for each $T > 0$.

The concentration-trajectory predicate holds for $(\kappa,c^0,c)$ exactly when the system
predicate holds, $c^0 \in \mathbb R_{\ge 0}^d$, $c(t) \in \mathbb R_{\ge 0}^d$ for every
$t \ge 0$, $c(0)=c^0$, and
$\dot c(t)=\sum_{r \in \mathcal R}\kappa_r(t)c(t)^{P_r}(P'_r-P_r)$ for every $t \ge 0$.
The derivative is taken within $[0,\infty)$, so it is a right derivative at $0$.
The monomial is $c^P=\prod_{i:P_i>0}c_i^{P_i}$, with empty product $1$; natural powers
use $0^0=1$. Initial coordinates may vanish. Empty species and reaction sets are allowed;
an empty reaction sum is $0$. Values at negative times play no role.

Source: G. Craciun, F. Nazarov and C. Pantea, *Persistence and permanence of mass-action
and power-law dynamical systems*, SIAM J. Appl. Math. 73 (2013), 305–329,
doi:10.1137/100812355, Section 2.2, Definition 2.6 and equation (2.1)
(arXiv:1010.3050, PDF p. 4). -/
def_wanted kappaVariableMassActionSystem (d : ℕ) {ρ : Type*} [Fintype ρ]
    (N : MathlibExt.Biology.Dynamics.ComplexBalanced.ReactionNetwork (Fin d) ρ) :
    { predicates : ((ℝ → ρ → ℝ) → Prop) ×
        ((ℝ → ρ → ℝ) → (Fin d → ℝ) → (ℝ → Fin d → ℝ) → Prop) //
      (∀ κ, predicates.1 κ ↔
        (∃ η : ℝ, 0 < η ∧ η < 1 ∧
          ∀ t : ℝ, 0 ≤ t → ∀ r, η < κ t r ∧ κ t r < 1 / η) ∧
        ContinuousOn κ (Set.Ici 0) ∧
        ∀ T : ℝ, 0 < T → ∃ E : Set ℝ, E.Finite ∧
          ∀ t ∈ Set.Ioo 0 T, t ∉ E → DifferentiableAt ℝ κ t) ∧
      (∀ κ c₀ c, predicates.2 κ c₀ c ↔
        predicates.1 κ ∧
        (∀ i, 0 ≤ c₀ i) ∧
        (∀ t : ℝ, 0 ≤ t → ∀ i, 0 ≤ c t i) ∧
        N.IsMassActionTrajectory κ c₀ c) }

end WantedExt.Biology.KappaVariableMassActionWanted
