/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.BranchingProcess.LinearBirthDeath
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Logic.Relation

@[expose] public section

namespace WantedExt.Biology.MultitypeResistanceWanted

open MeasureTheory Filter Set
open scoped BigOperators ENNReal Topology

/-- A bit is true precisely when the cell resists the corresponding drug. -/
abbrev Resistance (k : ℕ) := Fin k → Bool

/-- Mutation counts for resistance to drug 1 only, drug 2 only, or both simultaneously. -/
def twoDrugMutationCounts (n₁ n₂ n₁₂ : ℕ) (a : Resistance 2) : ℕ :=
  if a 0 then (if a 1 then n₁₂ else n₁) else (if a 1 then n₂ else 0)

/-- The mutation mask adds resistance irreversibly; existing resistance is retained. -/
def mutate {k : ℕ} (x a : Resistance k) : Resistance k := fun i => x i || a i

/-- Newborn distribution: one mutation mask, or no mutation. Counts for the empty mask
must be zero, and `u * ∑ a, N a ≤ 1` makes the residual probability nonnegative. -/
noncomputable def offspringProb {k : ℕ} (u : ℝ) (N : Resistance k → ℕ)
    (x y : Resistance k) : ℝ := by
  classical
  exact (if x = y then 1 - u * ∑ a, (N a : ℝ) else 0) +
    ∑ a, if mutate x a = y then u * (N a : ℝ) else 0

/-- Birth history keeps parent labels and types; `alive` contains the living labels.
The treatment flag is permanent once the threshold has been reached. -/
structure Population (k : ℕ) where
  cells : List (ℕ × Resistance k)
  alive : Finset ℕ
  treated : Bool

/-- `none` is the cemetery event; `some (i, none)` kills cell `i`, and
`some (i, some y)` gives it a newborn of type `y`. -/
abbrev Event (k : ℕ) := Option (ℕ × Option (Resistance k))

instance (k : ℕ) : MeasurableSpace (Event k) := ⊤

/-- A jump path lists holding times and events, including cemetery steps after extinction. -/
abbrev Path (k : ℕ) := ℕ → ℝ × Event k

/-- One founder, with immediate treatment when the threshold is one. -/
def initialPopulation {k : ℕ} (x : Resistance k) (M : ℕ) : Population k :=
  ⟨[(0, x)], {0}, decide (M = 1)⟩

/-- A birth appends a fresh child without removing its parent. Death removes only its victim.
Events involving a nonliving label leave the state unchanged and have rate zero. -/
def nextPopulation {k : ℕ} (M : ℕ) (s : Population k) : Event k → Population k
  | none => s
  | some (i, none) =>
      { s with alive := s.alive.erase i }
  | some (i, some y) =>
      if i ∈ s.alive then
        let alive := insert s.cells.length s.alive
        ⟨s.cells ++ [(i, y)], alive, s.treated || decide (alive.card = M)⟩
      else s

/-- Population after the first `n` jumps. -/
def population {k : ℕ} (x : Resistance k) (M : ℕ) (ω : Path k) : ℕ → Population k
  | 0 => initialPopulation x M
  | n + 1 => nextPopulation M (population x M ω n) (ω n).2

/-- Time of the `n`th jump; time zero is the initial state. -/
def jumpTime {k : ℕ} (ω : Path k) (n : ℕ) : ℝ := ∑ j ∈ Finset.range n, (ω j).1

/-- First total-population threshold time, with value infinity if it is never reached. -/
noncomputable def treatmentTime {k : ℕ} (x : Resistance k) (M : ℕ)
    (ω : Path k) : ℝ≥0∞ :=
  ⨅ n : ℕ, if (population x M ω n).alive.card = M
    then ENNReal.ofReal (jumpTime ω n) else ⊤

/-- Per-cell rates; only full resistance escapes the treatment rates. -/
noncomputable def cellRates {k : ℕ} (b d b' d' : ℝ) (s : Population k)
    (i : ℕ) : ℝ × ℝ := by
  classical
  exact if s.treated = true ∧ (s.cells.getD i (0, fun _ => false)).2 ≠ (fun _ => true)
    then (b', d') else (b, d)

/-- Total rate of all independent cell clocks in the current population. -/
noncomputable def totalRate {k : ℕ} (b d b' d' : ℝ) (s : Population k) : ℝ :=
  ∑ i ∈ s.alive, ((cellRates b d b' d' s i).1 + (cellRates b d b' d' s i).2)

/-- Event rates use the same newborn distribution in both phases. -/
noncomputable def eventRate {k : ℕ} (u : ℝ) (N : Resistance k → ℕ)
    (b d b' d' : ℝ) (s : Population k) : Event k → ℝ
  | none => 0
  | some (i, y) =>
      if i ∈ s.alive then
        match y with
        | none => (cellRates b d b' d' s i).2
        | some z => (cellRates b d b' d' s i).1 *
            offspringProb u N (s.cells.getD i (0, fun _ => false)).2 z
      else 0

/-- Joint tail of an exponential holding time and the following event. For a nonempty population
under the assumptions of the model (positive rates, `N` zero at the empty mask, `u > 0` and
`u * ∑ a, N a ≤ 1`) and a threshold `r ≥ 0`, it is the probability that the holding time
exceeds `r` and the next event is `e`. At extinction, unit holding times with cemetery events
encode the absorbing empty population. -/
noncomputable def jumpTail {k : ℕ} (u : ℝ) (N : Resistance k → ℕ)
    (b d b' d' : ℝ) (s : Population k) (r : ℝ) (e : Event k) : ℝ≥0∞ := by
  classical
  exact if s.alive = ∅ then (if e = none ∧ r < 1 then 1 else 0)
    else ENNReal.ofReal (eventRate u N b d b' d' s e / totalRate b d b' d' s *
      Real.exp (-totalRate b d b' d' s * r))

/-- The first `n` holding times and events, so conditioning includes the entire past. -/
def history {k : ℕ} (n : ℕ) (ω : Path k) : Fin n → ℝ × Event k := fun j => ω j

/-- Conditional jump law expressed against every measurable finite-history event.
It specifies the independent exponential race with the stated per-cell event rates. -/
def IsJumpLaw {k : ℕ} (P : Measure (Path k)) (x : Resistance k) (M : ℕ)
    (u : ℝ) (N : Resistance k → ℕ) (b d b' d' : ℝ) : Prop :=
  (∀ᵐ ω ∂P, (∀ n, 0 < (ω n).1) ∧ Tendsto (jumpTime ω) atTop atTop) ∧
  (∀ (n : ℕ) (A : Set (Fin n → ℝ × Event k)), MeasurableSet A →
    ∀ (r : ℝ), 0 ≤ r → ∀ e : Event k,
      P {ω | history n ω ∈ A ∧ r < (ω n).1 ∧ (ω n).2 = e} =
        ∫⁻ ω in (history n) ⁻¹' A,
          jumpTail u N b d b' d' (population x M ω n) r e ∂P)

/-- Ancestry is the reflexive transitive closure of the recorded parent-child relation. -/
def IsDescendant {k : ℕ} (s : Population k) (i j : ℕ) : Prop :=
  Relation.ReflTransGen (fun a c => 0 < c ∧ c < s.cells.length ∧
    (s.cells.getD c (0, fun _ => false)).1 = a) i j

/-- A lineage survives if it has living descendants at arbitrarily late jumps. -/
def LineageSurvives {k : ℕ} (x : Resistance k) (M : ℕ) (ω : Path k) (i : ℕ) : Prop :=
  ∀ n : ℕ, ∃ m : ℕ, n ≤ m ∧ ∃ j ∈ (population x M ω m).alive,
    IsDescendant (population x M ω m) i j

/-- Eradication is hitting the empty population; this definition does not refer to lineage
survival. -/
def Eradicated {k : ℕ} (x : Resistance k) (M : ℕ) (ω : Path k) : Prop :=
  ∃ n : ℕ, (population x M ω n).alive = ∅

/-- Every fully resistant cell ever born, before or during therapy, has an extinct lineage. -/
def NoResistantLineageSurvives {k : ℕ} (x : Resistance k) (M : ℕ)
    (ω : Path k) : Prop :=
  ∀ (n i : ℕ), i < (population x M ω n).cells.length →
    ((population x M ω n).cells.getD i (0, fun _ => false)).2 = (fun _ => true) →
      ¬ LineageSurvives x M ω i

/-- Kendall's supercritical extinction limit gives the complementary survival probability. -/
theorem tendsto_survival_probability (b d : ℝ) (hd : 0 ≤ d) (hdb : d < b) :
    Tendsto (fun t => 1 - MathlibExt.Probability.LinearBirthDeath.extinctionProb b d t)
      atTop (𝓝 (1 - d / b)) :=
  tendsto_const_nhds.sub
    (MathlibExt.Probability.LinearBirthDeath.tendsto_extinctionProb_of_lt hd hdb)

/-- **Multitype birth–death model of resistance to combination therapy.** Construct a
nonexplosive probability law of genealogical jump paths with `k` resistance bits, mutation
rate `u > 0`, and point-mutation counts `N` indexed by resistance masks. A mutation adds its
mask to the newborn, retaining the parent. The zero mask has count zero, and
`u * ∑ a, N a ≤ 1` is the necessary probability-normalization condition.

For two drugs, instantiate `k = 2`, `x = fun _ => false`, and
`N = twoDrugMutationCounts n₁ n₂ n₁₂`. The newborn probabilities are respectively
`00 → 10 : u n₁`, `00 → 01 : u n₂`, `00 → 11 : u n₁₂`,
`10 → 11 : u (n₂ + n₁₂)`, and `01 → 11 : u (n₁ + n₁₂)`;
the residual probability retains the parental type, and `11` breeds true.
For arbitrary `k`, the same construction uses masks in `{0,1}^k`.

Initially there is one cell of type `x`; the page's founder is `00`. Every cell has rates
`b,d`, with `0 < d < b`, until the total population first reaches `M ≥ 1`.
Then all types except full resistance have rates `b',d'`, with `0 < b' < d'`;
fully resistant cells retain `b,d`. Mutations continue unchanged in both phases.
`treatmentTime` is infinity on paths that die before reaching `M`; the empty population
is absorbing. The threshold-one case starts therapy at time zero.

The coefficients satisfy `s = 1 - d/b ∈ (0,1)` and `s' = 1 - d'/b' < 0`;
`s'` is a growth coefficient, not a probability. For a fully resistant founder,
its lineage survives with probability `s`, consistently with the existing Kendall
extinction limit (`tendsto_survival_probability`). Almost surely the lesion is eradicated
if and only if no fully resistant lineage survives, including mutants born during therapy.
The positive treatment birth rate and mutation-probability bound make the source's
ratios and offspring probabilities well-defined.

Source: I. Bozic, J. G. Reiter, B. Allen, T. Antal, K. Chatterjee, P. Shah et al.,
"Evolutionary dynamics of cancer in response to targeted combination therapy",
eLife 2 (2013), e00747, Materials and methods, Model,
https://doi.org/10.7554/eLife.00747. -/
def_wanted multitype_birth_death_model (k : ℕ) (x : Resistance k) (M : ℕ)
    (u : ℝ) (N : Resistance k → ℕ) (b d b' d' : ℝ)
    (hk : 0 < k) (hM : 1 ≤ M) (hu : 0 < u)
    (hN₀ : N (fun _ => false) = 0)
    (hmutation : u * ∑ a, (N a : ℝ) ≤ 1)
    (hd : 0 < d) (hdb : d < b) (hb' : 0 < b') (hb'd' : b' < d') :
    {P : Measure (Path k) //
      IsProbabilityMeasure P ∧
      IsJumpLaw P x M u N b d b' d' ∧
      (1 - d / b ∈ Ioo (0 : ℝ) 1 ∧ 1 - d' / b' < 0) ∧
      (x = (fun _ => true) →
        MeasurableSet {ω | LineageSurvives x M ω 0} ∧
        P {ω | LineageSurvives x M ω 0} = ENNReal.ofReal (1 - d / b)) ∧
      (∀ᵐ ω ∂P, Eradicated x M ω ↔ NoResistantLineageSurvives x M ω)}

end WantedExt.Biology.MultitypeResistanceWanted
