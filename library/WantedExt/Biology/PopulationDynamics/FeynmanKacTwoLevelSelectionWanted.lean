/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationDynamics.FeynmanKacTwoLevelSelection
public import Domains.Biology.PopulationGenetics.Diffusion.KimuraFixationProcess
public import Domains.Biology.PopulationGenetics.TwoScaleSelectionLimit.Model

/-!
# The deterministic two-level selection limit with continuous group fitness

Unlike the Fleming–Viot scaling, the group clock is fixed and the empirical law has a
**deterministic** limit. Only the configuration, empirical measure and path-space definitions
are shared with that scaling; its stochastic-limit target is not an assumption.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open WantedExt.Biology.TwoScaleSelectionFlemingViotWanted
open MathlibExt.Biology.PopulationGenetics.Diffusion.KimuraFixationProcess (IsWrightFisherSolution)

namespace TwoLevelSelection

/-- For fixed group clock `wG>0` and continuous fitness `r≥-1`, let both positive population
sizes tend to infinity. Positive individual clocks and nonnegative costs, including exact
neutrality `s k = 0`, satisfy `wI/n → ω>0` and `n s → σ≥0`. The configuration processes `X k`
are strongly adapted to their filtrations and have càdlàg sample paths. Their initial group
compositions are independent with a common law converging weakly to `ν₀`; their full
configuration martingale problems use the unaccelerated rates (3)–(4). For each finite horizon,
the map `E k T` assigning its empirical path to an outcome is a.e. measurable under `P k`.
These empirical path laws converge weakly in the Skorokhod J1 topology on every such interval
to the Dirac law of the unique continuous solution of (5).
For any unit-clock Wright–Fisher martingale solution with selection `-σ/2` and initial law `ν₀`,
the limit marginal is the time-`2ωt` diffusion tilted by the fitness accumulated on the original
clock. Continuity of `r` is an explicit restriction: weak convergence need not preserve the
fitness integrals for bounded measurable fitness alone.

Sources: A. Velleret, arXiv:1912.00921v2, Theorem 2.1 and Proposition 2.1.1;
arXiv:1903.10161v3, (1.1)–(1.6), Theorem 1.1 and Proposition 1.2.1. -/
theorem_wanted empiricalMeasures_converge_to_selectedLaw
    (m n : ℕ → ℕ+) (hm : Tendsto (fun k => (m k : ℕ)) atTop atTop)
    (hn : Tendsto (fun k => (n k : ℕ)) atTop atTop)
    (wI s : ℕ → ℝ) (hwI : ∀ k, 0 < wI k) (hs : ∀ k, 0 ≤ s k)
    (ω : ℝ≥0) (hω : 0 < ω) (σ wG : ℝ) (hσ : 0 ≤ σ) (hwG : 0 < wG)
    (hclock : Tendsto (fun k => wI k / (n k : ℝ)) atTop (𝓝 (ω : ℝ)))
    (hcost : Tendsto (fun k => (n k : ℝ) * s k) atTop (𝓝 σ))
    (r : C(unitInterval, ℝ)) (hr : ∀ x, -1 ≤ r x)
    (init : ℕ → State) (ν₀ : State) (hinit : Tendsto init atTop (𝓝 ν₀))
    (Ω : ℕ → Type*) [∀ k, MeasurableSpace (Ω k)] (P : (k : ℕ) → ProbabilityMeasure (Ω k))
    (ℱ : (k : ℕ) → Filtration ℝ≥0 (inferInstance : MeasurableSpace (Ω k)))
    (X : (k : ℕ) → ℝ≥0 → Ω k → Configuration (m k) (n k))
    (hadapt : ∀ k, StronglyAdapted (ℱ k) (X k)) (hcàd : ∀ k a, IsCadlag (fun t => X k t a))
    (hind : ∀ k, iIndepFun (fun i a => position (n k) (X k 0 a i)) (P k : Measure (Ω k)))
    (hlaw : ∀ k i, HasLaw (fun a => position (n k) (X k 0 a i))
      (init k).toMeasure (P k : Measure (Ω k)))
    (hgen : ∀ k (F : Configuration (m k) (n k) → ℝ),
      Martingale (fun t a => F (X k t a) - F (X k 0 a) - ∫ z in (0 : ℝ)..(t : ℝ),
        nestedMoranGenerator (m k) (n k) (wI k) (s k) wG (fun j => r (position (n k) j)) F
          (X k z.toNNReal a))
        (ℱ k) (P k : Measure (Ω k)))
    (E : (k : ℕ) → (T : ℝ≥0) → Ω k → DPath T)
    (hemp : ∀ k T a (t : Icc (0 : ℝ≥0) T),
      (E k T a).val t = empirical (m k) (n k) (X k t a))
    (hmeas : ∀ k T, AEMeasurable (E k T) (P k : Measure (Ω k))) :
    ∃ ν : CPath, SolvesSelectionEquation ω σ wG r ν₀.toMeasure (fun t => (ν t).toMeasure) ∧
      (∀ ν' : CPath, SolvesSelectionEquation ω σ wG r ν₀.toMeasure (fun t => (ν' t).toMeasure) →
        ν' = ν) ∧
      (∀ T, Tendsto (fun k => (P k).map (E k T)) atTop
        (𝓝 (⟨Measure.dirac (restrictPath T ν), inferInstance⟩ : ProbabilityMeasure (DPath T)))) ∧
      ∀ {A : Type} [mA : MeasurableSpace A] (Q : Measure A) [IsProbabilityMeasure Q]
        (G : Filtration ℝ≥0 mA) (Y : ℝ≥0 → A → unitInterval),
        IsWrightFisherSolution (-σ / 2) G Q (fun t a => (Y t a : ℝ)) →
        HasLaw (Y 0) ν₀.toMeasure Q → ∀ t,
        ((ν t).toMeasure : Measure unitInterval) = selectedLaw Q (fun x => wG * r x)
          (fun u => Y (2 * ω * u)) t

end TwoLevelSelection
