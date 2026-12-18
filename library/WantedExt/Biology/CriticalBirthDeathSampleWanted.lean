/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace WantedExt.Biology.CriticalBirthDeathSampleWanted

open MeasureTheory ProbabilityTheory
open scoped unitInterval

/-- Noise space with three unit-interval coordinates at each vertex: an event clock,
a birth/death choice and a sampling mark. Vertices use the binary-heap enumeration rooted at `0`.
Independence and uniform distributions are supplied by `noiseLaw`. -/
abbrev BirthDeathNoise := (ℕ × Fin 3) → unitInterval

/-- The infinite product of unit-interval volume measures for all vertex coordinates.
This is the probability measure supplying independent uniforms to the tree construction. -/
noncomputable def noiseLaw : Measure BirthDeathNoise :=
  Measure.infinitePi (fun _ : ℕ × Fin 3 => (volume : Measure unitInterval))

/-- Combine optional ordered lists of consecutive divergence depths. An empty sampled
genealogy is `none`; `some H` represents `H.length + 1` sampled leaves. A missing daughter list
is omitted; when both lists are present, insert `h` between them. -/
def joinGenealogies (h : ℝ) : Option (List ℝ) → Option (List ℝ) → Option (List ℝ)
  | none, right => right
  | left, none => left
  | some left, some right => some (left ++ [h] ++ right)

/-- Generation-truncated sampled genealogy. For `r > 0`, `0 ≤ q ≤ 1` and `h ≥ 0`, the
source interpretation is a critical birth–death tree observed for time `h`, with independent
Bernoulli-`q` sampling of its extant leaves. A clock has exponential rate `2 * r`, the event is
birth/death with equal probability, and a birth creates independent ordered daughter branches.
At depth cutoff `0`, unresolved branches are omitted. The real logarithm and division remain
totalized on endpoint noise and outside the source parameter domain. -/
noncomputable def truncatedGenealogy (u : BirthDeathNoise) (r q : ℝ) :
    ℕ → ℕ → ℝ → Option (List ℝ)
  | 0, _, _ => none
  | d + 1, a, h =>
      let lifetime := -Real.log (u (a, 0) : ℝ) / (2 * r)
      if h < lifetime then
        if (u (a, 2) : ℝ) < q then some [] else none
      else if (u (a, 1) : ℝ) < 1 / 2 then
        joinGenealogies (h - lifetime)
          (truncatedGenealogy u r q d (2 * a + 1) (h - lifetime))
          (truncatedGenealogy u r q d (2 * a + 2) (h - lifetime))
      else none

/-- The eventual stabilized value of `truncatedGenealogy u r q d 0 h` as the generation
cutoff `d` increases, if it exists; otherwise `none`. This specifies the value on noise without
an eventual genealogy. The source uses `r > 0`, `0 ≤ q ≤ 1` and `h ≥ 0`; the definition retains
its totalized value for all real inputs. -/
noncomputable def genealogy (r q h : ℝ) (u : BirthDeathNoise) : Option (List ℝ) := by
  classical
  exact if hs : ∃ g, ∃ d₀ : ℕ, ∀ d ≥ d₀, truncatedGenealogy u r q d 0 h = g then
    hs.choose else none

/-- Count leaves in an optional sampled-genealogy representation: `none` gives `0`,
and `some H` gives `H.length + 1`. -/
def sampleCount : Option (List ℝ) → ℕ
  | none => 0
  | some H => H.length + 1

/-- The measure `noiseLaw` conditioned on the event that `sampleCount (genealogy r q h u)`
equals `n`. Under the source parameters and positive event mass, this is the birth–death law
conditioned on exactly `n` sampled extant individuals. Conditioning on a zero-mass event gives
the zero measure, as specified by the conditional-measure API. -/
noncomputable def conditionedLaw (r q h : ℝ) (n : ℕ) : Measure BirthDeathNoise :=
  noiseLaw[|{u | sampleCount (genealogy r q h u) = n}]

/-- The `i.val` entry of the sampled genealogy's depth list, with default `0`, divided
by `N`. On the event of sample size `n ≥ 1`, `i : Fin (n - 1)` indexes the consecutive leaves
`i.val + 1` and `i.val + 2`; for `N > 0` the division rescales time. List defaults off that event
and real division at `N = 0` are totalized. -/
noncomputable def nodeDepths (r q h N : ℝ) (n : ℕ) (u : BirthDeathNoise) :
    Fin (n - 1) → ℝ :=
  fun i => ((genealogy r q h u).getD []).getD i.val 0 / N

/-- The measure with density `p / (1 + p * x)^2 * (1 + p * t) / (p * t)` on `(0,t)`.
For `p > 0` and `t > 0`, this is the fixed-origin probability law of a node depth. Outside that
parameter domain the definition still uses real division, `ENNReal.ofReal` and the open-interval
indicator; no probability-law interpretation is asserted there. -/
noncomputable def nodeDepthLaw (p t : ℝ) : Measure ℝ :=
  volume.withDensity (fun x => if x ∈ Set.Ioo 0 t then
    ENNReal.ofReal (p / (1 + p * x) ^ 2 * ((1 + p * t) / (p * t))) else 0)

/-- **Achaz–Delaporte–Lambert, arXiv:1407.7720v1, Theorem 2.1 and Remark 2.2.**
Start a planar critical birth–death tree with birth and death rates `1` at time `N * t` before
observation, independently sample its extant individuals with probability `p / N`, divide times
by `N`, and condition on sample size `n`. For `N,t > 0`, `0 < p < N`, and `n ≥ 1`, the consecutive
divergence depths are mutually independent with common density
`p / (1 + p*x)^2 * (1 + p*t) / (p*t)` on `(0,t)`. Their joint law equals that of the full extant
genealogy of a rate-`p` critical birth–death tree at time `t`, conditioned on `n` extant
individuals.
In particular, this joint law is independent of `N`.

Preprint: G. Achaz, C. Delaporte and A. Lambert, "Sample genealogy and mutational patterns for
critical branching populations", arXiv:1407.7720v1, Section 1.2 (model) and Section 2.1,
Theorem 2.1 and Remark 2.2, https://arxiv.org/abs/1407.7720v1.
Published article: C. Delaporte, G. Achaz and A. Lambert, "Mutational pattern of a sample from a
critical branching population", Journal of Mathematical Biology 73 (2016), 627–664,
https://doi.org/10.1007/s00285-015-0964-2. -/
public theorem_wanted nodeDepths_iid (N p t : ℝ) (n : ℕ) (hN : 0 < N) (hp : 0 < p)
    (hpN : p < N) (ht : 0 < t) (hn : 1 ≤ n) :
    iIndepFun (fun i : Fin (n - 1) => fun u => nodeDepths 1 (p / N) (N * t) N n u i)
      (conditionedLaw 1 (p / N) (N * t) n) ∧
    (∀ i : Fin (n - 1),
      HasLaw (fun u => nodeDepths 1 (p / N) (N * t) N n u i) (nodeDepthLaw p t)
        (conditionedLaw 1 (p / N) (N * t) n)) ∧
    Measure.map (nodeDepths 1 (p / N) (N * t) N n)
        (conditionedLaw 1 (p / N) (N * t) n) =
      Measure.map (nodeDepths p 1 t 1 n) (conditionedLaw p 1 t n)

end WantedExt.Biology.CriticalBirthDeathSampleWanted
