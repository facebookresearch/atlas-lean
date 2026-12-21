/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import PhyslibExt.Chemistry.Thermodynamics.Entropy

/-! # Equivalence of the Kelvin–Planck and Clausius statements -/

namespace WantedExt.Physics

/-- No cycle converts positive heat from one reservoir entirely into delivered work.
Equality with a single supported exchange specifies that every other exchange vanishes. -/
public def KelvinPlanckStatement {Reservoir Cycle : Type*}
    (heat : Cycle → Reservoir →₀ ℝ) (work : Cycle → ℝ) : Prop :=
  ¬ ∃ (d : Cycle) (r : Reservoir) (Q : ℝ),
    0 < Q ∧ heat d = Finsupp.single r Q ∧ work d = Q

/-- For reservoirs with 0 < T_cold < T_hot, no cycle transfers equal positive heat from cold
to hot with zero delivered work.
The two supported exchanges specify the cycle's sole effect. -/
public def ClausiusStatement {Reservoir Cycle : Type*}
    (temperature : Reservoir → ℝ) (heat : Cycle → Reservoir →₀ ℝ)
    (work : Cycle → ℝ) : Prop :=
  ¬ ∃ (d : Cycle) (cold hot : Reservoir) (Q : ℝ),
    0 < temperature cold ∧ temperature cold < temperature hot ∧ 0 < Q ∧
    heat d = Finsupp.single cold Q - Finsupp.single hot Q ∧ work d = 0

/-- For a prescribed cold-side rejection Qc there exist Qh > Qc > 0 and a reverse cycle.
The forward heat vector is +Qh at hot minus Qc at cold, with no other exchanges. The forward
work is W = Qh - Qc > 0 and W/Qh = 1 - Tcold/Thot. The reverse has the negated heat vector
and the negated work. -/
public def IsReversibleCarnotCycle {Reservoir Cycle : Type*}
    (temperature : Reservoir → ℝ) (heat : Cycle → Reservoir →₀ ℝ)
    (work : Cycle → ℝ) (cold hot : Reservoir) (d : Cycle) (Qc : ℝ) : Prop :=
  ∃ (Qh : ℝ) (reverse : Cycle),
    0 < Qc ∧ Qc < Qh ∧
    heat d = Finsupp.single hot Qh - Finsupp.single cold Qc ∧
    work d = Qh - Qc ∧ 0 < work d ∧
    work d / Qh = Chemistry.Thermodynamics.carnotEfficiency
      (temperature cold) (temperature hot) ∧
    heat reverse = -heat d ∧ work reverse = -work d

/-- For cyclic macroscopic devices obeying the first law, the Kelvin–Planck statement
holds if and only if the Clausius statement holds, provided reversible Carnot engines
exist for every positive-temperature pair and can match any positive cold-side heat
or reverse-cycle work input.

Every reservoir has positive absolute temperature, and at least two have different
temperatures. Any two admissible cycles can be composed into an admissible cycle whose
heat exchange at each reservoir and whose delivered work are the respective sums.
`Cycle` represents devices returning to their initial state; their only net effects are
reservoir heat exchanges and mechanical work. Finitely supported exchanges make each
first-law sum finite without restricting the number of available reservoirs. The positive
reservoir pair ensures that a second temperature is available even for a single-reservoir
KP violation. Closure under composition, with additive heat and work, makes explicit the
combined-device construction in Fermi's equivalence argument: the sources run the two
devices together as one physical step, while the formal statement records this as an
explicit composition hypothesis (the first law alone does not provide it). Only Carnot
cycles are required to operate in reverse; negative delivered work is refrigerator work
input.

Sources: R. Clausius, “Über eine veränderte Form des zweiten Hauptsatzes der mechanischen
Wärmetheorie”, Annalen der Physik 169 (1854), pp. 481–506,
https://doi.org/10.1002/andp.18541691202; E. Fermi, Thermodynamics (1937; Dover, 1956),
Chapter 3, pp. 30–34; H. B. Callen, Thermodynamics and an Introduction to Thermostatistics,
2nd edition (1985), Chapter 4. -/
public theorem_wanted kelvinPlanck_iff_clausius
    (Reservoir Cycle : Type*) (temperature : Reservoir → ℝ)
    (heat : Cycle → Reservoir →₀ ℝ) (work : Cycle → ℝ)
    (hPositive : ∀ r, 0 < temperature r)
    (hReservoirPair : ∃ cold hot, temperature cold < temperature hot)
    (hFirstLaw : ∀ d, work d = (heat d).sum (fun _ Q => Q))
    (hCompose : ∀ d₁ d₂, ∃ d,
      heat d = heat d₁ + heat d₂ ∧ work d = work d₁ + work d₂)
    (hCarnotHeat : ∀ cold hot, 0 < temperature cold → temperature cold < temperature hot →
      ∀ Qc : ℝ, 0 < Qc → ∃ d,
        IsReversibleCarnotCycle temperature heat work cold hot d Qc)
    (hCarnotWork : ∀ cold hot, 0 < temperature cold → temperature cold < temperature hot →
      ∀ W : ℝ, 0 < W → ∃ (d : Cycle) (Qc : ℝ),
        IsReversibleCarnotCycle temperature heat work cold hot d Qc ∧ work d = W) :
    KelvinPlanckStatement heat work ↔ ClausiusStatement temperature heat work

end WantedExt.Physics
