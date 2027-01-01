/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.HellySelection
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
public import Mathlib.Probability.Kernel.Integral
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Basic.ENNReal.Basic

/-!
# Matching contests with costly signals

Men and women with private attributes send costly signals and are matched assortatively by their
signals (`matchingContest` bundles the model): the contest data and their admissibility
(`AdmissibleMatchingContest`), the assortative matchings of given signals
(`IsAssortativeMatching`), the interim expected payoffs of a man and of a woman
(`interimPayoffM`, `interimPayoffW`) and Bayesian equilibrium (`IsBayesNashContest`).

## Implementation notes

The definitions realize the wanted definition of Matching contests with costly signals with its
signature and docstring unchanged; the namespace is this module's.

## References

* H. C. Hoppe, B. Moldovanu and A. Sela, *The theory of assortative matching based on costly
  signals*, Review of Economic Studies 76 (2009), 253–281, Section 2 and Section 3.1.
-/

@[expose] public section

namespace MathlibExt.GameTheory.Matching.MatchingContest

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

structure MatchingContestData where
  /-- The number `n` of men. -/
  n : ℕ
  /-- The number `k` of women. -/
  k : ℕ
  /-- The upper end `τF` of the support `[0, τF]` of the men's attributes. -/
  τF : ENNReal
  /-- The upper end `τG` of the support `[0, τG]` of the women's attributes. -/
  τG : ENNReal
  /-- The distribution function `F` of the men's attributes. -/
  F : StieltjesFunction ℝ
  /-- The distribution function `G` of the women's attributes. -/
  G : StieltjesFunction ℝ
  /-- The density `f` of the men's attributes. -/
  f : ℝ → ℝ
  /-- The density `g` of the women's attributes. -/
  g : ℝ → ℝ
  /-- The matching lottery: for the men's signals `bm` and the women's signals `bw`, the law
  `matchLaw bm bw` of the map sending each woman to the man she is matched with. -/
  matchLaw : (Fin n → ℝ) → (Fin k → ℝ) → PMF (Fin k → Fin n)

def supportF (C : MatchingContestData) : Set ℝ :=
  {x | 0 ≤ x ∧ ENNReal.ofReal x ≤ C.τF}

def supportG (C : MatchingContestData) : Set ℝ :=
  {x | 0 ≤ x ∧ ENNReal.ofReal x ≤ C.τG}

def interiorF (C : MatchingContestData) : Set ℝ :=
  {x | 0 < x ∧ ENNReal.ofReal x < C.τF}

def interiorG (C : MatchingContestData) : Set ℝ :=
  {x | 0 < x ∧ ENNReal.ofReal x < C.τG}

def IsAssortativeMatching (n k : ℕ) (bm : Fin n → ℝ) (bw : Fin k → ℝ)
    (m : Fin k → Fin n) : Prop :=
  Function.Injective m ∧
  (∀ j1 j2 : Fin k, bw j1 < bw j2 → bm (m j1) ≤ bm (m j2)) ∧
  (∀ j1 j2 : Fin k, bm (m j1) < bm (m j2) → bw j1 ≤ bw j2) ∧
  (∀ i : Fin n, (∀ j : Fin k, m j ≠ i) → ∀ j : Fin k, bm i ≤ bm (m j))

noncomputable def interimPayoffM (C : MatchingContestData) (β γ : ℝ → ℝ)
    (x b : ℝ) (i : Fin C.n) : ℝ :=
  let μFn : Measure (Fin C.n → ℝ) := Measure.pi (fun _ => C.F.measure)
  let μGk : Measure (Fin C.k → ℝ) := Measure.pi (fun _ => C.G.measure)
  ∫ xm, (∫ xw,
    ∑ m : Fin C.k → Fin C.n,
      (C.matchLaw (Function.update (fun j => β (xm j)) i b)
        (fun j => γ (xw j)) m).toReal *
        ((∑ j : Fin C.k, (if (m j = i) then x * xw j else 0)) - b)
    ∂μGk) ∂μFn

noncomputable def interimPayoffW (C : MatchingContestData) (β γ : ℝ → ℝ)
    (y b : ℝ) (j : Fin C.k) : ℝ :=
  let μFn : Measure (Fin C.n → ℝ) := Measure.pi (fun _ => C.F.measure)
  let μGk : Measure (Fin C.k → ℝ) := Measure.pi (fun _ => C.G.measure)
  ∫ xm, (∫ xw,
    ∑ m : Fin C.k → Fin C.n,
      (C.matchLaw (fun i => β (xm i))
        (Function.update (fun j' => γ (xw j')) j b) m).toReal *
        (y * xm (m j) - b)
    ∂μGk) ∂μFn

def IsBayesNashContest (C : MatchingContestData) (β γ : ℝ → ℝ) : Prop :=
  (∀ x ∈ supportF C, 0 ≤ β x) ∧
  (∀ y ∈ supportG C, 0 ≤ γ y) ∧
  (∀ (i : Fin C.n) (x : ℝ), x ∈ supportF C → ∀ b' : ℝ, 0 ≤ b' →
    interimPayoffM C β γ x b' i ≤ interimPayoffM C β γ x (β x) i) ∧
  (∀ (j : Fin C.k) (y : ℝ), y ∈ supportG C → ∀ b' : ℝ, 0 ≤ b' →
    interimPayoffW C β γ y b' j ≤ interimPayoffW C β γ y (γ y) j)

def AdmissibleMatchingContest : Type :=
  {C : MatchingContestData //
    1 ≤ C.k ∧ C.k ≤ C.n ∧
    IsDistributionFunction C.F ∧ IsDistributionFunction C.G ∧
    C.F 0 = 0 ∧ C.G 0 = 0 ∧
    C.F.measure (supportF C)ᶜ = 0 ∧ C.G.measure (supportG C)ᶜ = 0 ∧
    C.F.measure {0} = 0 ∧ C.G.measure {0} = 0 ∧
    (∀ t : ℝ, ENNReal.ofReal t = C.τF → C.F.measure {t} = 0) ∧
    (∀ t : ℝ, ENNReal.ofReal t = C.τG → C.G.measure {t} = 0) ∧
    ContinuousOn C.f (supportF C) ∧ ContinuousOn C.g (supportG C) ∧
    (∀ x ∈ interiorF C, 0 < C.f x) ∧ (∀ y ∈ interiorG C, 0 < C.g y) ∧
    (∀ x ∈ interiorF C, HasDerivAt (⇑C.F) (C.f x) x) ∧
    (∀ y ∈ interiorG C, HasDerivAt (⇑C.G) (C.g y) y) ∧
    Integrable (fun x => x) C.F.measure ∧ Integrable (fun x => x ^ 2) C.F.measure ∧
    Integrable (fun y => y) C.G.measure ∧ Integrable (fun y => y ^ 2) C.G.measure ∧
    (∀ (bm : Fin C.n → ℝ) (bw : Fin C.k → ℝ) (m : Fin C.k → Fin C.n),
      C.matchLaw bm bw m ≠ 0 → IsAssortativeMatching C.n C.k bm bw m) ∧
    (∀ (bm : Fin C.n → ℝ) (bw : Fin C.k → ℝ) (m1 m2 : Fin C.k → Fin C.n),
      IsAssortativeMatching C.n C.k bm bw m1 →
      IsAssortativeMatching C.n C.k bm bw m2 →
      C.matchLaw bm bw m1 = C.matchLaw bm bw m2)}

/-- **Matching contests with costly signals.** There are `n` men and `k` women with
`1 ≤ k ≤ n`; women are indexed by `Fin k` (the source's `{1, …, k}`). Each man draws a
private attribute `x` and each woman `y`, independently, from distributions `F` on
`[0, τF]` and `G` on `[0, τG]` with `τF, τG : ENNReal` (so `≤ ∞`). The CDFs satisfy
`F 0 = G 0 = 0`, have strictly positive densities `f` on `(0, τF)` and `g` on
`(0, τG)` with `F' = f` and `G' = g` on those interiors (as `HasDerivAt` at every
interior point), continuous on the supports `[0, τF]` and `[0, τG]` (as `ContinuousOn`),
with no atoms at the endpoints, and have finite first and second moments (as
`Integrable` of `x` and `x ^ 2`); the measures put no mass outside the supports. A match
of `x` to `y` yields gross value `x * y` to each side.

Every agent simultaneously sends a signal `b ≥ 0`. Signals on each side are ranked and
matched assortatively — highest with highest, and so on — so all `k` women are matched
and `n - k` men (those with the lowest signals) stay unmatched; ties are broken at
random, formalized as a `PMF` matching lottery supported on assortative matchings and
uniform among them. A matched man nets `x * y - b` and an unmatched man `-b`; women's
net payoffs are symmetric.

Admissible contest data (populations, distributions, densities and matching lottery) are
bundled into the subtype `AdmissibleMatchingContest`, and `matchingContest` is the
symmetric strictly separating equilibrium predicate over that validated domain: a
Bayesian equilibrium (interim expected-utility maximization over independent draws via
product measures and the matching lottery, with deviations restricted to `b' ≥ 0`) in
which all men share one strictly increasing differentiable signalling function `β` and
all women share one `γ` (as `StrictMonoOn` and `DifferentiableOn` on the supports).

Source: Heidrun C. Hoppe, Benny Moldovanu and Aner Sela, "The theory of assortative
matching based on costly signals", Review of Economic Studies 76 (2009), 253–281,
Section 2 and the opening of Section 3.1, whose maximization problem gives an unmatched
agent `-b`. https://doi.org/10.1111/j.1467-937X.2008.00517.x -/
def matchingContest :
    {IsSymm : AdmissibleMatchingContest → (ℝ → ℝ) → (ℝ → ℝ) → Prop //
      ∀ C β γ, IsSymm C β γ ↔
        (IsBayesNashContest C.val β γ ∧
        StrictMonoOn β (supportF C.val) ∧ StrictMonoOn γ (supportG C.val) ∧
        DifferentiableOn ℝ β (supportF C.val) ∧ DifferentiableOn ℝ γ (supportG C.val))} :=
  ⟨fun C β γ => IsBayesNashContest C.val β γ ∧
      StrictMonoOn β (supportF C.val) ∧ StrictMonoOn γ (supportG C.val) ∧
      DifferentiableOn ℝ β (supportF C.val) ∧ DifferentiableOn ℝ γ (supportG C.val),
    fun _ _ _ => Iff.rfl⟩

end MathlibExt.GameTheory.Matching.MatchingContest
