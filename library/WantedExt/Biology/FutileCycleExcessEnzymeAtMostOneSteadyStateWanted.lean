/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Biophysics.FutileCycleSteadyStates

/-!
# At most one positive steady state of the futile cycle when the enzymes are in excess

For the $n$-site sequential distributive phosphorylation–dephosphorylation cycle ($n \ge 1$)
with mass-action kinetics, positive rate constants $\kappa$ and totals
$\mathcal C = (E_{tot}, F_{tot}, S_{tot})$ of kinase, phosphatase and substrate, Wang and
Sontag's Theorem 5 bounds the number of positive steady states when the enzymes are in
excess: for each $\gamma > 0$ with $\varphi_1^\kappa(\gamma) \ne \varphi_2^\kappa(\gamma)$ and
each $E_{tot} > 0$, there is $\varepsilon_3 > 0$ such that the cycle has at most one positive
steady state with totals $\mathcal C$ whenever
$F_{tot} = E_{tot}/\gamma > S_{tot}/(\varepsilon_3\gamma)$.

Sources: L. Wang, E. D. Sontag, "On the number of steady states in a multiple futile cycle",
J. Math. Biol. 57 (2008) 29–52, Theorem 5 and equations (6)–(7) (arXiv:0704.0036).
-/

@[expose] public section

namespace WantedExt.Biology.FutileCycleExcessEnzymeAtMostOneSteadyStateWanted

open WantedExt.Biology.Biophysics.FutileCycleSteadyStatesWanted

/-- **Kinase Michaelis–Menten constant.** For rate constants $\kappa$ of the $n$-site futile
cycle, $K_{M_i} = (k_{\mathrm{cat}_i} + k_{\mathrm{off}_i})/k_{\mathrm{on}_i}$ at site $i$.

Source: L. Wang, E. D. Sontag, J. Math. Biol. 57 (2008) 29–52, equations (6)–(7)
(arXiv:0704.0036). -/
noncomputable def kinaseMM {n : ℕ} (κ : Rates n) (j : Fin n) : ℝ :=
  (κ.kcat j + κ.koff j) / κ.kon j

/-- **Phosphatase Michaelis–Menten constant.** For rate constants $\kappa$ of the $n$-site
futile cycle, $L_{M_i} = (l_{\mathrm{cat}_i} + l_{\mathrm{off}_i})/l_{\mathrm{on}_i}$ at
site $i$.

Source: L. Wang, E. D. Sontag, J. Math. Biol. 57 (2008) 29–52, equations (6)–(7)
(arXiv:0704.0036). -/
noncomputable def phosphataseMM {n : ℕ} (κ : Rates n) (j : Fin n) : ℝ :=
  (κ.lcat j + κ.loff j) / κ.lon j

/-- **Kinase–phosphatase ratio.** For rate constants $\kappa$ of the $n$-site futile cycle,
$\lambda_i = k_{\mathrm{cat}_i}L_{M_i}/(K_{M_i}l_{\mathrm{cat}_i})$ at site $i$, where $K_{M_i}$
and $L_{M_i}$ are the kinase and phosphatase Michaelis–Menten constants.

Source: L. Wang, E. D. Sontag, J. Math. Biol. 57 (2008) 29–52, equations (6)–(7)
(arXiv:0704.0036). -/
noncomputable def lambdaRatio {n : ℕ} (κ : Rates n) (j : Fin n) : ℝ :=
  κ.kcat j * phosphataseMM κ j / (kinaseMM κ j * κ.lcat j)

/-- **First auxiliary polynomial.** For rate constants $\kappa$ of the $n$-site futile cycle,
$\varphi_1^\kappa(u) = \sum_{i=0}^{n-1}\frac{\lambda_0\cdots\lambda_{i-1}}{K_{M_i}}u^i$, where
$K_{M_i} = (k_{\mathrm{cat}_i} + k_{\mathrm{off}_i})/k_{\mathrm{on}_i}$,
$\lambda_i = k_{\mathrm{cat}_i}L_{M_i}/(K_{M_i}l_{\mathrm{cat}_i})$ and
$L_{M_i} = (l_{\mathrm{cat}_i} + l_{\mathrm{off}_i})/l_{\mathrm{on}_i}$, with empty products
equal to $1$.

Source: L. Wang, E. D. Sontag, J. Math. Biol. 57 (2008) 29–52, equations (6)–(7)
(arXiv:0704.0036). -/
noncomputable def phi1 {n : ℕ} (κ : Rates n) (u : ℝ) : ℝ :=
  ∑ i : Fin n, (∏ j ∈ Finset.univ.filter (fun j : Fin n => j < i), lambdaRatio κ j) /
    kinaseMM κ i * u ^ i.val

/-- **Second auxiliary polynomial.** For rate constants $\kappa$ of the $n$-site futile cycle,
$\varphi_2^\kappa(u) = \sum_{i=1}^{n}\frac{\lambda_0\cdots\lambda_{i-1}}{L_{M_{i-1}}}u^i$,
with $K_{M_i}$, $L_{M_i}$ and $\lambda_i$ as for the first auxiliary polynomial and empty
products equal to $1$.

Source: L. Wang, E. D. Sontag, J. Math. Biol. 57 (2008) 29–52, equations (6)–(7)
(arXiv:0704.0036). -/
noncomputable def phi2 {n : ℕ} (κ : Rates n) (u : ℝ) : ℝ :=
  ∑ j : Fin n, (∏ k ∈ Finset.univ.filter (fun k : Fin n => k ≤ j), lambdaRatio κ k) /
    phosphataseMM κ j * u ^ (j.val + 1)

/-- **At most one positive steady state when the enzymes are in excess.** Let $n \ge 1$ and
consider the $n$-site sequential distributive phosphorylation–dephosphorylation cycle with
mass-action kinetics. For each $\gamma > 0$ and positive rate constants $\kappa$ with
$\varphi_1^\kappa(\gamma) \ne \varphi_2^\kappa(\gamma)$, and each $E_{tot} > 0$, there is
$\varepsilon_3 > 0$ such that for all positive $F_{tot}$ and $S_{tot}$ with
$F_{tot} = E_{tot}/\gamma > S_{tot}/(\varepsilon_3\gamma)$, the cycle with rate constants
$\kappa$ has at most one positive steady state with totals
$(E_{tot}, F_{tot}, S_{tot})$.

Source: L. Wang, E. D. Sontag, J. Math. Biol. 57 (2008) 29–52, Theorem 5
(arXiv:0704.0036). -/
theorem_wanted exists_eps_atMostOne_positiveSteadyStates {n : ℕ} (hn : 1 ≤ n)
    (κ : Rates n)
    (hkon : ∀ j, 0 < κ.kon j) (hkoff : ∀ j, 0 < κ.koff j)
    (hkcat : ∀ j, 0 < κ.kcat j) (hlon : ∀ j, 0 < κ.lon j)
    (hloff : ∀ j, 0 < κ.loff j) (hlcat : ∀ j, 0 < κ.lcat j)
    {γ : ℝ} (hγ : 0 < γ) (hphi : phi1 κ γ ≠ phi2 κ γ)
    {Etot : ℝ} (hE : 0 < Etot) :
    ∃ ε3 : ℝ, 0 < ε3 ∧ ∀ Ftot Stot : ℝ, 0 < Ftot → 0 < Stot →
      Ftot = Etot / γ → Etot / γ > Stot / (ε3 * γ) →
      (positiveSteadyStates κ Etot Ftot Stot).encard ≤ 1

end WantedExt.Biology.FutileCycleExcessEnzymeAtMostOneSteadyStateWanted
