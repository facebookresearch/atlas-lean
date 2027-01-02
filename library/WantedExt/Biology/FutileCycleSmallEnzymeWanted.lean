/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Biophysics.FutileCycleSteadyStates
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# At most $n+1$ positive steady states for small enzyme totals

For small enzyme totals with a fixed ratio, the $n$-site futile cycle has at most $n+1$ positive
steady states (Wang–Sontag 2008, Theorem 4).
-/

@[expose] public section

namespace WantedExt.Biology.FutileCycleSmallEnzymeWanted

open WantedExt.Biology.Biophysics.FutileCycleSteadyStatesWanted

/-- **First auxiliary sum.** $\varphi_1^\kappa(u) =
\sum_{i=0}^{n-1}\frac{\lambda_0\cdots\lambda_{i-1}}{K_{M_i}}u^i$,
where $K_{M_i} = (k_{\mathrm{cat}_i}+k_{\mathrm{off}_i})/k_{\mathrm{on}_i}$ and
$\lambda_i = k_{\mathrm{cat}_i}L_{M_i}/(K_{M_i}l_{\mathrm{cat}_i})$ with
$L_{M_i} = (l_{\mathrm{cat}_i}+l_{\mathrm{off}_i})/l_{\mathrm{on}_i}$, and empty products equal $1$.
-/
noncomputable def phi1 {n : ℕ} (κ : Rates n) (u : ℝ) : ℝ :=
  let KM := fun j : Fin n => (κ.kcat j + κ.koff j) / κ.kon j
  let LM := fun j : Fin n => (κ.lcat j + κ.loff j) / κ.lon j
  let lam := fun j : Fin n => κ.kcat j * LM j / (KM j * κ.lcat j)
  ∑ j : Fin n, (∏ k ∈ Finset.univ.filter (fun k : Fin n => k.val < j.val), lam k) / KM j * u ^ j.val

/-- **Second auxiliary sum.** $\varphi_2^\kappa(u) =
\sum_{i=1}^{n}\frac{\lambda_0\cdots\lambda_{i-1}}{L_{M_{i-1}}}u^i$,
with $K_{M_i}$, $L_{M_i}$ and $\lambda_i$ as in the first auxiliary sum, and empty products equal
$1$. -/
noncomputable def phi2 {n : ℕ} (κ : Rates n) (u : ℝ) : ℝ :=
  let KM := fun j : Fin n => (κ.kcat j + κ.koff j) / κ.kon j
  let LM := fun j : Fin n => (κ.lcat j + κ.loff j) / κ.lon j
  let lam := fun j : Fin n => κ.kcat j * LM j / (KM j * κ.lcat j)
  ∑ j : Fin n, (∏ k ∈ Finset.univ.filter (fun k : Fin n => k.val ≤ j.val), lam k) / LM j *
    u ^ (j.val + 1)

/-- **At most $n+1$ positive steady states for small enzyme totals.** For every $n \ge 1$, every
choice of the $6n$ rate constants $\kappa$ with all of them positive, every $\gamma > 0$ with
$\varphi_1^\kappa(\gamma) \ne \varphi_2^\kappa(\gamma)$, and every total substrate $S_{tot} > 0$,
there is $\varepsilon_2 > 0$ such that for all totals $E_{tot} > 0$ and $F_{tot} > 0$ with
$F_{tot} = E_{tot}/\gamma < \varepsilon_2 S_{tot}/\gamma$, the $n$-site futile cycle with rate
constants $\kappa$ has at most $n+1$ positive steady states with totals $(E_{tot}, F_{tot},
S_{tot})$
(in particular there are finitely many). Here $K_{M_i} = (k_{\mathrm{cat}_i}+k_{\mathrm{off}_i})/
k_{\mathrm{on}_i}$, $L_{M_i} = (l_{\mathrm{cat}_i}+l_{\mathrm{off}_i})/l_{\mathrm{on}_i}$,
$\lambda_i = k_{\mathrm{cat}_i}L_{M_i}/(K_{M_i}l_{\mathrm{cat}_i})$,
$\varphi_1^\kappa(u) = \sum_{i=0}^{n-1}(\lambda_0\cdots\lambda_{i-1})u^i/K_{M_i}$ and
$\varphi_2^\kappa(u) = \sum_{i=1}^{n}(\lambda_0\cdots\lambda_{i-1})u^i/L_{M_{i-1}}$, with empty
products equal to $1$.

Source: L. Wang and E. D. Sontag, On the number of steady states in a multiple futile cycle,
J. Math. Biol. 57 (2008), 29–52, Theorem 4 and equations (6)–(7); theorem and equation numbers as in
the arXiv version, arXiv:0704.0036v2. -/
theorem_wanted encard_positiveSteadyStates_smallEnzyme_le {n : ℕ} (hn : 1 ≤ n)
    (κ : Rates n)
    (hkon : ∀ j, 0 < κ.kon j) (hkoff : ∀ j, 0 < κ.koff j) (hkcat : ∀ j, 0 < κ.kcat j)
    (hlon : ∀ j, 0 < κ.lon j) (hloff : ∀ j, 0 < κ.loff j) (hlcat : ∀ j, 0 < κ.lcat j)
    (γ : ℝ) (hγ : 0 < γ) (hphi : phi1 κ γ ≠ phi2 κ γ)
    {Stot : ℝ} (hS : 0 < Stot) :
    ∃ ε₂ : ℝ, 0 < ε₂ ∧ ∀ (Etot Ftot : ℝ), 0 < Etot → 0 < Ftot →
      Ftot = Etot / γ → Ftot < ε₂ * Stot / γ →
      (positiveSteadyStates κ Etot Ftot Stot).encard ≤ (n + 1 : ℕ)

end WantedExt.Biology.FutileCycleSmallEnzymeWanted
