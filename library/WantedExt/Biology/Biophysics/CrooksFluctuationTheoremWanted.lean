/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# The Crooks entropy-production fluctuation theorem

Crooks (1999) considers a system with stochastic, Markovian dynamics driven by a time-dependent
protocol and coupled to a heat bath at inverse temperature `β`. Here the dynamics run in discrete
time on a finite state space `σ`: a path is `x = (x_0, …, x_n)`, the forward process starts from
the density `ρ_F` and uses the transition matrices `M_0, …, M_{n-1}` of the forward protocol,
and the reverse process starts from `ρ_R` and uses the matrices `M^R_0, …, M^R_{n-1}` of the
time-reversed protocol. The time reversal of a path is `x̄(-t)`, `(x̄_n, …, x̄_0)`, where
`x ↦ x̄` is an involution of `σ` (reversing momenta). The heat absorbed from the bath is a
functional of the path and of the protocol: `Q_F[x]` under the forward protocol and `Q_R[y]`
under the time-reversed protocol, odd under time reversal in the sense
`Q_R[x̄(-t)] = -Q_F[x]`. The dynamics are **microscopically reversible** (Eq. (5)):

  `P[x | λ] = e^{-β Q_F[x]} P[x̄(-t) | λ̄]`,

relating the conditional path probabilities of the two protocols. For arbitrary positive initial
densities `ρ_F`, `ρ_R`, as here, the statements use the path functionals
`ω_F[x] = ln ρ_F(x_0) - ln ρ_R(x̄_n) - β Q_F[x]` of the forward process and
`ω_R[y] = ln ρ_R(y_0) - ln ρ_F(ȳ_n) - β Q_R[y]` of the reverse process. By microscopic
reversibility, `ω_F[x]` agrees with the log-ratio `ln (P_F[x] / P_R[x̄(-t)])` of the path
probabilities where these are positive (they vanish together), and extends it to the paths of
probability zero in both directions, where the ratio is undefined: transitions need only be
nonnegative, and with identity transitions every path that changes state is such a path.
`ω_F` is Crooks's entropy production (Eq. (6)) when the initial density of the reverse process
is the time reversal of the final density of the forward process. The fluctuation theorem
(Eq. (2)) is `P_F(+ω) = e^{ω} P_R(-ω)` for the distributions of `ω_F` and `ω_R`.
When both processes start in equilibrium (`ρ_F ∝ e^{-β E_0}`, `ρ_R(x̄) ∝ e^{-β E_1(x)}`),
`ω_F = β (W - ΔF)` with the work `W = E_1(x_n) - E_0(x_0) - Q_F[x]` (Eq. (10)), and summing the
theorem gives the nonequilibrium work relation `⟨e^{-β W}⟩ = e^{-β ΔF}` (Eq. (3)). Canonical
initial densities do not make the final forward density that of `E_1` (identity transitions keep
`ρ_F`), so `β (W - ΔF)` is the entropy production of Eq. (6) only when the forward process ends
in the equilibrium of `E_1`, as in the source, where the system relaxes to it after the driving;
the work relation holds without this.
The continuous-time version and the steady-state case of the source are not stated.

Sources: G. E. Crooks, "Entropy production fluctuation theorem and the nonequilibrium work
relation for free energy differences", Phys. Rev. E 60 (1999) 2721–2726, Eqs. (2), (3), (5), (6)
and (10) (arXiv:cond-mat/9901352).
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Biophysics.CrooksWorkRelation

@[expose] public section

namespace WantedExt.Biology.Biophysics.CrooksFluctuationTheoremWanted

open Finset

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {n : ℕ}

/-- **Crooks fluctuation theorem.** Assume the setting `MicroReversible` (`bar` an involution;
positive initial probability vectors `ρ_F`, `ρ_R`; stochastic matrices `M`, `MR`; forward and
reverse heats with `QR[x̄(-t)] = -QF[x]`; microscopic reversibility with `QF`). Then for every
real `ω`, the probabilities `P_F(ω) = ∑_{x : ω_F[x] = ω} P_F[x]` and
`P_R(-ω) = ∑_{y : ω_R[y] = -ω} P_R[y]` satisfy `P_F(+ω) = e^{ω} P_R(-ω)` (Crooks 1999, Eq. (2)),
where `ω_F[x] = ln ρ_F(x_0) - ln ρ_R(x̄_n) - β QF[x]` and
`ω_R[y] = ln ρ_R(y_0) - ln ρ_F(ȳ_n) - β QR[y]` are the path functionals of the forward and
reverse processes (`entropyProduction`), for arbitrary positive initial laws `ρ_F`, `ρ_R`. Each
agrees with the log-ratio of the probabilities of a path and of its time reversal on their common
positive support, and extends it to the paths where both probabilities vanish. They are Crooks's
entropy productions when `ρ_R` is the time reversal of the final density of the forward process
(and `ρ_F` that of the reverse process), as in the source.

Source: G. E. Crooks, "Entropy production fluctuation theorem and the nonequilibrium work
relation for free energy differences", Phys. Rev. E 60 (1999) 2721–2726, Eq. (2)
(arXiv:cond-mat/9901352). -/
theorem_wanted fluctuation_theorem (bar : σ → σ) (β : ℝ) (ρF ρR : σ → ℝ)
    (M MR : Fin n → σ → σ → ℝ) (QF QR : Path σ n → ℝ)
    (h : MicroReversible bar β ρF ρR M MR QF QR) (ω : ℝ) :
    ∑ x ∈ univ.filter (fun x => entropyProduction bar ρF ρR β QF x = ω), pathProb ρF M x =
      Real.exp ω *
        ∑ y ∈ univ.filter (fun y => entropyProduction bar ρR ρF β QR y = -ω), pathProb ρR MR y

end WantedExt.Biology.Biophysics.CrooksFluctuationTheoremWanted
