/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.SIRIncidenceFit

/-!
# Final size of whole-line SIR epidemics

The final size of a nontrivial whole-line epidemic depends only on its reproduction number.
The time symmetries and multigroup rescaling are proved in
`Domains.Biology.Epidemiology.SIRIncidenceFit`.
-/

public section

open Filter Topology

namespace MathlibExt.Biology.Epidemiology.SIR.IncidenceFit

/-- **Common final size of nontrivial whole-line SIR epidemics.** Two whole-line SIR
epidemics with the same reproduction number $\rho$ have the same limiting susceptible
fraction $q$ and final size $1-q$, even if their infectious periods differ.
The disease-free solution is excluded.

Source: [B. Shayak, S. Jahedi and J. A. Yorke, *Ambiguity in identifying parameters of an SIR
model when fitting epidemic incidence data*
(Theorem 1, Proposition 1 and Theorem 2) (not read; unverified)][shayak2024ambiguity]. -/
theorem_wanted commonFinalSize {ρ τ₁ τ₂ : ℝ} {S₁ I₁ S₂ I₂ : ℝ → ℝ}
    (h₁ : IsWholeLineEpidemic ρ τ₁ S₁ I₁) (h₂ : IsWholeLineEpidemic ρ τ₂ S₂ I₂) :
    ∃ q : ℝ, Tendsto S₁ atTop (𝓝 q) ∧ Tendsto S₂ atTop (𝓝 q)

end MathlibExt.Biology.Epidemiology.SIR.IncidenceFit
