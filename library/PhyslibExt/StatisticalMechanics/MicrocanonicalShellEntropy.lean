/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.ConditionalProbability
public import MathlibExt.Probability.LDPSpeed
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.Monotone

/-!
# Microcanonical energy-shell measure and Boltzmann entropy density

## i. Overview

A shell of positive finite mass carries a conditional measure. For the entropy densities we
allow all shell masses, including zero and infinity, and take the volume limit before shrinking
the shell.

## ii. Key results

* `WantedExt.StatisticalMechanics.microcanonicalShellEntropy` constructs the measure and both
  densities and identifies their common value under a large deviation principle.

## iii. Table of contents

* A. Large deviations on shrinking balls
* B. The microcanonical construction
-/

open MeasureTheory Filter Topology
open scoped ENNReal
open MathlibExt.Probability.LargeDeviationPrinciple

namespace WantedExt.StatisticalMechanics

/-! ## A. Large deviations on shrinking balls -/

private lemma shellLimits_of_ldp {V : ℕ → ℝ} {μ : ℕ → Measure ℝ} {I : ℝ → ℝ≥0∞}
    (hV : ∀ n, 0 < V n) (hLDP : SatisfiesLDPAtSpeed V μ I) (u : ℝ) :
    let g := fun δ n => ((V n : ℝ) : EReal)⁻¹ * ENNReal.log (μ n (Metric.closedBall u δ))
    (⨅ δ > (0 : ℝ), liminf (g δ) atTop) = -(I u : EReal) ∧
      (⨅ δ > (0 : ℝ), limsup (g δ) atTop) = -(I u : EReal) := by
  intro g
  -- Every open ball contains its center and lies in the corresponding closed ball.
  have hl : -(I u : EReal) ≤ ⨅ δ > (0 : ℝ), liminf (g δ) atTop := by
    refine le_iInf₂ fun δ hδ => ?_
    refine le_trans ?_ ((hLDP.lower_bound (Metric.ball u δ) Metric.isOpen_ball).trans ?_)
    · exact EReal.neg_le_neg_iff.mpr (iInf₂_le u (Metric.mem_ball_self hδ))
    · refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
      exact mul_le_mul_of_nonneg_left
        (ENNReal.log_monotone (measure_mono Metric.ball_subset_closedBall))
        (EReal.inv_nonneg_of_nonneg (EReal.coe_nonneg.mpr (hV n).le))
  -- The closed balls form a neighborhood basis. Lower semicontinuity recovers the rate
  -- from their infima, including when the rate is infinite.
  have hu : (⨅ δ > (0 : ℝ), limsup (g δ) atTop) ≤ -(I u : EReal) := by
    have hI : LowerSemicontinuous (fun x => (I x : EReal)) :=
      continuous_coe_ennreal_ereal.comp_lowerSemicontinuous hLDP.isRateFunction.lowerSemicontinuous
        EReal.coe_ennreal_strictMono.monotone
    refine EReal.le_neg.mpr ((hI.le_liminf u).trans ?_)
    rw [Metric.nhds_basis_closedBall.liminf_eq_iSup_iInf]
    refine iSup₂_le fun δ hδ => EReal.le_neg.mpr ?_
    exact iInf₂_le_of_le δ hδ (hLDP.upper_bound (Metric.closedBall u δ) Metric.isClosed_closedBall)
  have hle : (⨅ δ > (0 : ℝ), liminf (g δ) atTop) ≤ ⨅ δ > (0 : ℝ), limsup (g δ) atTop :=
    iInf₂_mono fun _ _ => liminf_le_limsup
  exact ⟨le_antisymm (hle.trans hu) hl, le_antisymm hu (hl.trans hle)⟩

/-! ## B. The microcanonical construction -/

noncomputable section

/-- **Microcanonical energy-shell measure and Boltzmann entropy density.** Sequences are indexed
by `ℕ`: index `n` here is the page's `n + 1`. The shell measure is defined at every index with a
valid shell; only the entropy and large-deviation limits ignore a finite initial segment. Take
measure spaces `(Ω n, ν n)` with `ν n` σ-finite (probability and finite measures included), scales
`V n > 0` with `V n → ∞`, measurable Hamiltonians `H n` and mean energies `h n = H n / V n`. The
energy shell at energy density `u` of half-width `δ` is
$\Sigma_{n,\delta}(u) = \{\omega : |h_n(\omega) - u| \le \delta\}$. The specification has four
parts.

* `microcanonical n u δ` takes proofs that `δ > 0` and
  $0 < \nu_n(\Sigma_{n,\delta}(u)) < \infty$. On that domain it returns the normalized restriction
  of `ν n` to the shell, Mathlib's conditioned measure `ν n[|Σ]`, which gives a measurable `A`
  the mass $\nu_n(A \cap \Sigma)/\nu_n(\Sigma)$. There is no measure output outside that domain.
* `upper u` and `lower u` are the limits as `δ ↓ 0` of the lim sup and the lim inf in `n` of the
  growth rate $V_n^{-1} \log \nu_n(\Sigma_{n,\delta}(u))$, taken in $[-\infty, \infty]$ with
  $\log 0 = -\infty$ and $\log \infty = \infty$ (`ENNReal.log`).
* `entropy` is `some s` exactly when `lower u = s u` and `upper u = s u` for every `u`, and
  `none` otherwise: `s` is the microcanonical Boltzmann entropy density, in units with
  $k_B = 1$.
* If every `ν n` is a probability measure and the laws of the `h n` satisfy the large deviation
  principle at speed `V` with a rate function `I : ℝ → [0, ∞]` (`SatisfiesLDPAtSpeed`), then
  `entropy = some (-I)`: the entropy density exists and $I(u) = -s(u)$.

The underscored hypotheses are the page's setting, and the type can be formed without them. A
construction needs `_hV`, which makes the growth rates monotone in `δ` so that both limits exist,
and `_hH`, which makes each shell the preimage of a closed interval under the measurable `h n`, as
the last part needs. The last part does not need `_hprob`, and no part needs `_hVlim` or `_hν`.

Source: H. Touchette, "Equivalence and nonequivalence of ensembles: Thermodynamic, macrostate,
and measure levels", J. Stat. Phys. 159 (2015), 987–1016, §2, read in arXiv:1403.6608v2. Section
II.B gives the microcanonical measure as the prior conditioned on the thickened shell
$[u - r, u + r]$, $r > 0$ (Eqs. (5)–(7)). Section II.E gives the entropy
$s(u) = \lim_{r \to 0} \lim_{N \to \infty} N^{-1} \ln P_N\{h_N \in [u - r, u + r]\}$
(Eq. (18)) and states that this definition amounts to a large deviation principle for $h_N$ under
the prior (Eq. (20)). Touchette works at scale `N` and assumes the limits exist; the scale `V n`,
the separate upper and lower densities and the measure-space setting are this formulation's, as
on the page. The source does not prove the last part. -/
public def microcanonicalShellEntropy
    (Ω : ℕ → Type*) [∀ n, MeasurableSpace (Ω n)] (ν : ∀ n, Measure (Ω n))
    [_hν : ∀ n, SigmaFinite (ν n)] (V : ℕ → ℝ) (_hV : ∀ n, 0 < V n)
    (_hVlim : Tendsto V atTop atTop) (H : ∀ n, Ω n → ℝ) (_hH : ∀ n, Measurable (H n)) :
    let h : ∀ n, Ω n → ℝ := fun n ω => H n ω / V n
    let shell : ∀ n, ℝ → ℝ → Set (Ω n) := fun n u δ => {ω | |h n ω - u| ≤ δ}
    let growth : ℝ → ℝ → ℕ → EReal := fun u δ n =>
      ((V n : ℝ) : EReal)⁻¹ * ENNReal.log (ν n (shell n u δ))
    let ShellMeasure := ∀ (n : ℕ) (u δ : ℝ), 0 < δ → 0 < ν n (shell n u δ) →
      ν n (shell n u δ) < ∞ → Measure (Ω n)
    { spec : ShellMeasure × (ℝ → EReal) × (ℝ → EReal) × Option (ℝ → EReal) //
      let (microcanonical, upper, lower, entropy) := spec
      (∀ n u δ (hδ : 0 < δ) (hpos : 0 < ν n (shell n u δ)) (hfin : ν n (shell n u δ) < ∞),
        microcanonical n u δ hδ hpos hfin = ProbabilityTheory.cond (ν n) (shell n u δ)) ∧
      (∀ u, Tendsto (fun δ => limsup (growth u δ) atTop) (𝓝[>] 0) (𝓝 (upper u))) ∧
      (∀ u, Tendsto (fun δ => liminf (growth u δ) atTop) (𝓝[>] 0) (𝓝 (lower u))) ∧
      (∀ s, entropy = some s ↔ ∀ u, lower u = s u ∧ upper u = s u) ∧
      (∀ (_hprob : ∀ n, IsProbabilityMeasure (ν n)) (I : ℝ → ℝ≥0∞),
        MathlibExt.Probability.LargeDeviationPrinciple.SatisfiesLDPAtSpeed V
          (fun n => (ν n).map (h n)) I →
        entropy = some (fun u => -(I u : EReal))) } := by
  classical
  intro h shell growth ShellMeasure
  let microcanonical : ShellMeasure := fun n u δ _ _ _ => ProbabilityTheory.cond (ν n) (shell n u δ)
  let upper (u : ℝ) := ⨅ δ > (0 : ℝ), limsup (growth u δ) atTop
  let lower (u : ℝ) := ⨅ δ > (0 : ℝ), liminf (growth u δ) atTop
  let entropy := if lower = upper then some lower else none
  have hEntropy (s : ℝ → EReal) : entropy = some s ↔ ∀ u, lower u = s u ∧ upper u = s u := by
    constructor
    · dsimp only [entropy]
      split
      next heq =>
        intro hsome u
        have hs := Option.some.inj hsome
        exact ⟨congrFun hs u, congrFun (heq.symm.trans hs) u⟩
      next => simp
    · intro hs
      have hl := funext fun u => (hs u).1
      have hu := funext fun u => (hs u).2
      exact (ite_eq_left (hl.trans hu.symm)).trans (congrArg some hl)
  have hmono (u : ℝ) : Monotone (growth u) := by
    intro δ ε hδε n
    refine mul_le_mul_of_nonneg_left (ENNReal.log_monotone (measure_mono ?_))
      (EReal.inv_nonneg_of_nonneg (EReal.coe_nonneg.mpr (_hV n).le))
    exact fun _ hω => le_trans hω hδε
  refine ⟨(microcanonical, upper, lower, entropy), fun _ _ _ _ _ _ => rfl, ?_, ?_, hEntropy, ?_⟩
  · intro u
    have hm : Monotone (fun δ => limsup (growth u δ) atTop) :=
      fun _ _ hδε => limsup_le_limsup (Eventually.of_forall (hmono u hδε))
    simpa only [sInf_image, Set.mem_Ioi, upper] using hm.tendsto_nhdsGT 0
  · intro u
    have hm : Monotone (fun δ => liminf (growth u δ) atTop) :=
      fun _ _ hδε => liminf_le_liminf (Eventually.of_forall (hmono u hδε))
    simpa only [sInf_image, Set.mem_Ioi, lower] using hm.tendsto_nhdsGT 0
  · intro _ I hLDP
    apply (hEntropy _).mpr
    intro u
    have hmap (n : ℕ) (δ : ℝ) :
        (ν n).map (h n) (Metric.closedBall u δ) = ν n (shell n u δ) := by
      have hmeas : Measurable (h n) := (_hH n).div_const (V n)
      exact Measure.map_apply hmeas Metric.isClosed_closedBall.measurableSet
    simpa only [hmap, lower, upper, growth] using shellLimits_of_ldp _hV hLDP u

end

end WantedExt.StatisticalMechanics
