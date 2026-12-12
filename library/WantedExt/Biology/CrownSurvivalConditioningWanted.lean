/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import WantedExt.Biology.RateShiftBirthDeathWanted

@[expose] public section

namespace WantedExt.Biology.CrownSurvivalConditioningWanted

open MeasureTheory Set Filter
open WantedExt.Biology.RateShiftBirthDeathWanted
open scoped unitInterval NNReal

/-- A finite planar descendant tree with extant tips, observed speciations, and specified
regime shifts. Ages are measured backward from the present; a shift changes the regime
on its younger side. -/
inductive AugmentedTree (Regime : Type*) where
  | tip
  | shift (age : ℝ) (regime : Regime) (child : AugmentedTree Regime)
  | speciation (age : ℝ) (left right : AugmentedTree Regime)

/-- Event ages lie between the present and the age at the older end of their branch. -/
def AugmentedTree.Valid {Regime : Type*} : AugmentedTree Regime → ℝ → Prop
  | .tip, t => 0 ≤ t
  | .shift a _ child, t => 0 ≤ a ∧ a ≤ t ∧ child.Valid a
  | .speciation a left right, t =>
      0 ≤ a ∧ a ≤ t ∧ left.Valid a ∧ right.Valid a

/-- **Augmented tree likelihood.** Branchwise likelihood assembled from a supplied function `B i a
t`, in the wanted statement a unit-terminal backward solution, from younger age `a` to older age
`t`. Tips have likelihood `1` (complete sampling), shifts pass the boundary likelihood to the
new regime, and speciations multiply the two daughter likelihoods by the birth rate of the
parent regime. -/
noncomputable def AugmentedTree.likelihood {Regime : Type*} (birth : Regime → ℝ≥0)
    (B : Regime → ℝ → ℝ → ℝ) : AugmentedTree Regime → Regime → ℝ → ℝ
  | .tip, i, t => B i 0 t
  | .shift a j child, i, t => B i a t * child.likelihood birth B j a
  | .speciation a left right, i, t =>
      B i a t * birth i * left.likelihood birth B i a * right.likelihood birth B i a

/-- A reconstructed crown tree starts with two daughter lineages in its root regime. -/
structure CrownHistory (Regime : Type*) where
  rootRegime : Regime
  crownAge : ℝ
  left : AugmentedTree Regime
  right : AugmentedTree Regime

def CrownHistory.Valid {Regime : Type*} (h : CrownHistory Regime) : Prop :=
  0 ≤ h.crownAge ∧ h.left.Valid h.crownAge ∧ h.right.Valid h.crownAge

/-- **Crown history likelihood.** Unconditioned likelihood, including the speciation factor at the
crown node. -/
noncomputable def CrownHistory.likelihood {Regime : Type*} (birth : Regime → ℝ≥0)
    (B : Regime → ℝ → ℝ → ℝ) (h : CrownHistory Regime) : ℝ :=
  birth h.rootRegime * h.left.likelihood birth B h.rootRegime h.crownAge *
    h.right.likelihood birth B h.rootRegime h.crownAge

/-- The survival divisor of a crown history, `(1 - E_R(t₀))²`: `E_R(t₀)` is the probability
that a lineage started in the root regime at the crown age leaves no sampled descendant under
complete sampling (`f = 1`), with the rates, the background shift rate and the shift law
fixed. -/
noncomputable def survivalDivisor {Regime : Type*} [MeasurableSpace Regime]
    (ν : Measure Regime) (birth death : Regime → ℝ≥0) (η : ℝ≥0)
    (h : CrownHistory Regime) : ℝ :=
  (1 - E ν birth death η 1 h.rootRegime h.crownAge) ^ 2

/-- Force a shift to `j` at age `a` on one continuing lineage. Before `a`, at a birth the
first daughter continues this lineage and the second starts an ordinary independent subtree.
If the continuing lineage dies before `a`, its side descendants can still survive. At the
forced shift, fresh descendant noise supplies the ordinary process in regime `j`. The outer
`none` means unresolved; `some none` means resolved extinction under complete sampling. -/
noncomputable def truncatedForcedShiftSample {Regime : Type*}
    (birth death : Regime → ℝ≥0) (η : ℝ≥0) (f : unitInterval) (u : Noise Regime)
    (a : ℝ) (j : Regime) : ℕ → ℕ → Regime → ℝ → Option Sample
  | 0, _, _, _ => none
  | d + 1, v, i, t =>
      let r : ℝ := birth i + death i + η
      let w := -Real.log (u v).1 / r
      if r = 0 ∨ t - a < w then
        (truncatedSample birth death η f u d (2 * v + 1) j a).map markShift
      else if ((u v).2.1 : ℝ) < (birth i : ℝ) / r then
        match truncatedForcedShiftSample birth death η f u a j d (2 * v + 1) i (t - w),
          truncatedSample birth death η f u d (2 * v + 2) i (t - w) with
        | some l, some r => some (joinSamples (t - w) l r)
        | _, _ => none
      else if ((u v).2.1 : ℝ) < ((birth i : ℝ) + death i) / r then some none
      else (truncatedForcedShiftSample birth death η f u a j d
        (2 * v + 1) (u v).2.2.2 (t - w)).map markShift

/-- The resolved genealogy with one forced shift; unresolved noise defaults to empty.
The wanted comparison includes almost-sure resolution, making this a null-set convention. -/
noncomputable def forcedShiftGenealogy {Regime : Type*} (birth death : Regime → ℝ≥0)
    (η : ℝ≥0) (f : unitInterval) (i j : Regime) (t a : ℝ) (u : Noise Regime) : Sample := by
  classical
  exact if h : ∃ g : Sample, ∃ d,
      truncatedForcedShiftSample birth death η f u a j d 0 i t = some g then
    h.choose else none

/-- Probability that the crown lineage with the forced shift has an extant descendant. -/
noncomputable def forcedShiftSurvival {Regime : Type*} [MeasurableSpace Regime]
    (ν : Measure Regime) (birth death : Regime → ℝ≥0) (η : ℝ≥0)
    (i j : Regime) (t a : ℝ) : ℝ :=
  (noiseLaw ν {u | forcedShiftGenealogy birth death η 1 i j t a u ≠ none}).toReal

/-- Probability that both independent crown lineages survive when only the first has the
specified forced shift. The second follows the ordinary root-regime process. -/
noncomputable def forcedShiftCrownSurvival {Regime : Type*} [MeasurableSpace Regime]
    (ν : Measure Regime) (birth death : Regime → ℝ≥0) (η : ℝ≥0)
    (i j : Regime) (t a : ℝ) : ℝ :=
  ((noiseLaw ν).prod (noiseLaw ν)
    {u | forcedShiftGenealogy birth death η 1 i j t a u.1 ≠ none ∧
      sampledGenealogy birth death η 1 i t u.2 ≠ none}).toReal

/-- A crown history with a specified shift on its first crown lineage. -/
def singleShiftHistory {Regime : Type*} (i j : Regime) (t a : ℝ) : CrownHistory Regime :=
  ⟨i, t, .shift a j .tip, .tip⟩

/-- **Crown-survival conditioning of a rate-shift likelihood.** The MEA scheme (the source's
Equation (3)) divides the branchwise likelihood, including speciation factors, by `(1 -
E_R(t₀))²`, computed from the root regime, the background shift rate and the shift law, not from
the shifts placed on the history. Every valid augmentation with the same root regime and crown
age gets the same positive divisor whenever `1 - E_R(t₀) > 0`.

The divisor ignores the augmentation, even for a history with a shift to a regime with high
extinction on one crown lineage. For a precise sufficient case, assume no background shifts, equal
birth rates in the root and shifted regimes, a strictly larger death rate in the shifted regime, and
`0 < a < t₀`. The forced shift follows the first daughter at each earlier birth, leaving side
daughters unshifted. Its survival probability is defined by the branching noise, is strictly below
`1 - E_R(t₀)`, and gives a strictly smaller probability of both crown lineages surviving than the
unchanged divisor. Almost-sure resolution of the forced construction is included in this comparison,
rather than assuming the survival inequality.

Complete sampling identifies the prerequisite's no-sampled-descendant probability with extinction.
Regime law, rates, and background shift rate are fixed; rates are measurable and the ordinary
construction resolves almost surely at finite horizons. `B i a` is a nonnegative unit-terminal
backward solution; multiplying by the younger boundary likelihood gives a branch's `D`. The
normalization is required on valid histories with positive reference survival.

Sources: D. L. Rabosky, J. S. Mitchell and J. Chang, "Is BAMM flawed? Theoretical and practical
concerns in the analysis of multi-rate diversification models", Systematic Biology (2017),
https://doi.org/10.1093/sysbio/syx037, section "Likelihoods of Rate-Shift Models", subsection
"Likelihood of Rate Shifts under MEA", equations (1)–(3), Table 2; S. Nee, R. M. May and P. H.
Harvey, "The reconstructed evolutionary process", Philosophical Transactions of the Royal Society B
(1994). -/
public def_wanted crown_survival_conditioning {Regime : Type*} [MeasurableSpace Regime]
    (ν : Measure Regime) [IsProbabilityMeasure ν] (birth death : Regime → ℝ≥0) (η : ℝ≥0)
    (hbirth : Measurable birth) (hdeath : Measurable death)
    (hfinite : ∀ i t, 0 ≤ t → ∀ᵐ u ∂noiseLaw ν,
      ∃ d g, truncatedSample birth death η 1 u d 0 i t = some g)
    (B : Regime → ℝ → ℝ → ℝ)
    (hB : ∀ i a t, 0 ≤ a → a ≤ t →
      HasDerivWithinAt (B i a)
        (-((birth i : ℝ) + death i + η) * B i a t +
          2 * birth i * B i a t * E ν birth death η 1 i t) (Ici a) t)
    (hterminal : ∀ i a, 0 ≤ a → B i a a = 1)
    (hnonneg : ∀ i a t, 0 ≤ a → a ≤ t → 0 ≤ B i a t) :
    { Lc : CrownHistory Regime → ℝ //
      (∀ h, h.Valid → 0 < 1 - E ν birth death η 1 h.rootRegime h.crownAge →
        0 < survivalDivisor ν birth death η h ∧
        Lc h = h.likelihood birth B /
          (1 - E ν birth death η 1 h.rootRegime h.crownAge) ^ 2) ∧
      (∀ h₁ h₂, h₁.Valid → h₂.Valid →
        0 < 1 - E ν birth death η 1 h₁.rootRegime h₁.crownAge →
        h₁.rootRegime = h₂.rootRegime → h₁.crownAge = h₂.crownAge →
        survivalDivisor ν birth death η h₁ = survivalDivisor ν birth death η h₂ ∧
        Lc h₂ = h₂.likelihood birth B / survivalDivisor ν birth death η h₁) ∧
      (η = 0 → ∀ i j a t, 0 < a → a < t → birth i = birth j → death i < death j →
        0 < 1 - E ν birth death η 1 i t →
        (∀ᵐ u ∂noiseLaw ν, ∃ d g,
          truncatedForcedShiftSample birth death η 1 u a j d 0 i t = some g) ∧
        forcedShiftSurvival ν birth death η i j t a < 1 - E ν birth death η 1 i t ∧
        forcedShiftCrownSurvival ν birth death η i j t a =
          forcedShiftSurvival ν birth death η i j t a * (1 - E ν birth death η 1 i t) ∧
        forcedShiftCrownSurvival ν birth death η i j t a <
          survivalDivisor ν birth death η (singleShiftHistory i j t a)) }

end WantedExt.Biology.CrownSurvivalConditioningWanted
