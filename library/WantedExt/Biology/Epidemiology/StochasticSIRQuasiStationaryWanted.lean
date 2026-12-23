/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.StochasticSIRChain

/-!
# Quasi-stationarity of the stochastic SIR epidemic

The population argument of `sirChannels` is the entire population, here `N + 1`. Multiplying
its transmission parameter by that size cancels the denominator in its infection rate.
For a transient set `S`, we restrict the generator to `S` **before** exponentiating. This
keeps the full exit rates on the diagonal, including jumps that kill the process. The sum
of the resulting row vector is the survival probability, positive at every finite time
for an initial probability law (the chain can make no jump).
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.StochasticSIRQuasiStationaryWanted

open MathlibExt.Biology.Epidemiology.StochasticSIR
open ProbabilityTheory Matrix Filter Topology

/-- **Quasi-stationary laws for two stopping rules in the SIR epidemic.** Start with `N ≥ 1`
susceptibles and one infective in a closed population. From `(s, i)` the rates of infection
and removal are `β s i` and `μ i`, respectively, with `β, μ > 0`. A quasi-stationary law
is a probability vector unchanged at every nonnegative time after conditioning on survival.

* With absorption at extinction, each jump decreases `2s + i`, and the only quasi-stationary
  law is the point mass at `(0, 1)`.
* Instead, retain `(N, 1)` and the feasible states with at least two infectives. This kills
  the chain on a direct removal from `(N, 1)` as well as on a drop from two infectives to
  one. A quasi-stationary law positive throughout this set exists exactly when `β N < μ`.
  In that case the conditional law from `(N, 1)` tends to that law, whereas from any initial
  law assigning zero mass to `(N, 1)` it tends to the point mass at `(0, 2)`.

Source: ATLAS article `af_3ee8e21d2369bc66cfb9ce41`, Statement 1–2, including its correction
of the stopping rule. The article cites [I. Ben-Ari, E. Lebensztayn and L. Sousa Santos,
*On quasi-stationary distributions for stochastic rumor models* (arXiv:2511.23390, 2025,
Theorem 5.2)][benari2025quasi] (not read; unverified). -/
theorem_wanted sir_quasiStationary (N : ℕ) (hN : 0 < N) (β μ : ℝ) (hβ : 0 < β) (hμ : 0 < μ) :
    let Q := (sirChannels (β * (N + 1 : ℝ)) μ (N + 1)).rateMatrix
    let start : SIRState (N + 1) := (⟨N, by omega⟩, 1)
    let natural : Finset (SIRState (N + 1)) :=
      Finset.univ.filter fun x => x.1.val + x.2.val ≤ N + 1 ∧ 0 < x.2.val
    let modified : Finset (SIRState (N + 1)) := insert start (natural.filter fun x => 2 ≤ x.2.val)
    let lastOne : ↥natural := ⟨(0, 1), by simp [natural]⟩
    let seed : ↥modified := ⟨start, Finset.mem_insert_self _ _⟩
    let lastTwo : ↥modified := ⟨(0, ⟨2, by omega⟩), by
      apply Finset.mem_insert_of_mem
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ?_, Nat.zero_lt_succ 1⟩, le_rfl⟩
      change 0 + 2 ≤ N + 1
      omega⟩
    let law (S : Finset (SIRState (N + 1))) (p : ↥S → ℝ) :=
      (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1
    let conditioned (S : Finset (SIRState (N + 1))) (p : ↥S → ℝ) (t : ℝ) :=
      let v := p ᵥ* ctmcTransition (Q.submatrix (fun x : ↥S => x.val) (fun x : ↥S => x.val)) t
      fun x => v x / ∑ y, v y
    let qsd (S : Finset (SIRState (N + 1))) (p : ↥S → ℝ) :=
      law S p ∧ ∀ t ≥ 0, conditioned S p t = p
    let full (p : ↥modified → ℝ) := qsd modified p ∧ ∀ x, 0 < p x
    (∀ x ∈ natural, ∀ y, 0 < Q x y → 2 * y.1.val + y.2.val < 2 * x.1.val + x.2.val) ∧
    (∀ p, qsd natural p ↔ p = Pi.single lastOne 1) ∧
    ((∃ p, full p) ↔ β * N < μ) ∧
    (β * N < μ →
      (∀ p, full p → ∀ x, Tendsto (fun t => conditioned modified (Pi.single seed 1) t x)
        atTop (𝓝 (p x))) ∧
      ∀ ρ, law modified ρ → ρ seed = 0 → ∀ x,
        Tendsto (fun t => conditioned modified ρ t x) atTop (𝓝 (if x = lastTwo then 1 else 0)))

end WantedExt.Biology.Epidemiology.StochasticSIRQuasiStationaryWanted
