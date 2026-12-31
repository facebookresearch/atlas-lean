/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Process.HittingTime
public import MathlibExt.Probability.BranchingProcess.GaltonWatson
public import MathlibExt.Probability.Distributions.Gumbel
public import MathlibExt.Probability.Distributions.MaximumDomainOfAttraction
public import MathlibExt.Probability.MarkovChainConstruction

/-!
# Extinction time of bisexual branching processes

We state the growth-rate limit, geometric survival bound and almost sure extinction for a
size-dependent bisexual Galton–Watson process. The other targets concern the right endpoint,
exclusion from maximum domains of attraction, and the Gumbel lower bound for the maximum of
independent extinction times. We distinguish the limit at a fixed threshold from the limit at
the shifted threshold. No Gumbel limit for the integer-valued extinction time is asserted.

## References

* [E. M. Martín-González, C. Galván-Galván and E. Calvo-Martínez, *How fast extinction occurs
  in bisexual populations with size-depending mating dynamics?*
  (arXiv:2501.14879v1, §§1–2)][martinGonzalezEtAl2025Extinction].
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open MathlibExt.Probability.MarkovChainConstruction (markovChainMeasure)
open WantedExt.Probability (maximumDomainOfAttraction)
open scoped ENNReal NNReal Topology

namespace BisexualGaltonWatson

/-- The two probability laws on natural numbers give the numbers of daughters and sons per
mating unit. For each current size $k$, the mating function $L_k$ on pairs of nonnegative reals
is nondecreasing in each coordinate, takes natural values on natural inputs and satisfies
$L_k(x,y)\le xy$. In particular it vanishes if either coordinate is zero.

Source: [E. M. Martín-González, C. Galván-Galván and E. Calvo-Martínez, *How fast extinction
occurs in bisexual populations with size-depending mating dynamics?*
(§1.1, pp. 3–5)][martinGonzalezEtAl2025Extinction]. -/
structure Model where
  /-- The law of the number of daughters per mating unit. -/
  daughters : ProbabilityMeasure ℕ
  /-- The law of the number of sons per mating unit. -/
  sons : ProbabilityMeasure ℕ
  /-- The mating function $L_k$ at each current size $k$, on pairs of nonnegative reals. -/
  L : ℕ → ℝ≥0 × ℝ≥0 → ℝ≥0
  mono : ∀ k, Monotone (L k)
  natural : ∀ k (x y : ℕ), ∃ z : ℕ, L k (x, y) = z
  le_mul : ∀ k x y, L k (x, y) ≤ x * y

/-- The first generation with no mating units, including generation zero. The value is
infinity if the path never visits zero.

Source: [E. M. Martín-González, C. Galván-Galván and E. Calvo-Martínez, *How fast extinction
occurs in bisexual populations with size-depending mating dynamics?*
(§1.2, p. 5)][martinGonzalezEtAl2025Extinction]. -/
noncomputable def extinctionTime : (ℕ → ℕ) → WithTop ℕ :=
  hittingAfter (fun n ω ↦ ω n) {0} 0

namespace Model

/-- From $k$ mating units draw $k$ independent pairs of offspring counts, each with the product
of the daughter and son laws. Sum the pairs coordinatewise to obtain $(F_{n+1},M_{n+1})$ and
apply $L_k$ to obtain $Z_{n+1}$. The zeroth convolution power gives the empty sum $(0,0)$.
The floor only converts the natural value of the mating function to a count.

Source: [E. M. Martín-González, C. Galván-Galván and E. Calvo-Martínez, *How fast extinction
occurs in bisexual populations with size-depending mating dynamics?*
(§1.1 and proof of Proposition 1, pp. 8–9)][martinGonzalezEtAl2025Extinction]. The generation
indices here follow the proof's conditional transition from $Z_n=k$. -/
noncomputable def transition (B : Model) : Kernel ℕ ℕ where
  toFun k := ((B.daughters.toMeasure.prod B.sons.toMeasure).convPow k).map
    (fun xy ↦ ⌊B.L k (xy.1, xy.2)⌋₊)
  measurable' := measurable_of_countable _

/-- Each row of the mating-unit transition kernel is a probability measure. -/
instance instIsMarkovKernelTransition (B : Model) : IsMarkovKernel B.transition where
  isProbabilityMeasure k := by
    change IsProbabilityMeasure (Measure.map _ ((B.daughters.toMeasure.prod
      B.sons.toMeasure).convPow k))
    exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).2
      (Measure.isProbabilityMeasure_convPow k)

/-- Law of the mating-unit counts starting with $Z_0=N$. The same transition kernel at each
step draws fresh offspring conditional on the current count; it uses $L_{Z_n}$, not $L_n$.

Source: [E. M. Martín-González, C. Galván-Galván and E. Calvo-Martínez, *How fast extinction
occurs in bisexual populations with size-depending mating dynamics?*
(§§1.1–1.2 and proof of Proposition 1)][martinGonzalezEtAl2025Extinction]. -/
noncomputable abbrev pathLaw (B : Model) (N : ℕ) : Measure (ℕ → ℕ) :=
  markovChainMeasure B.transition (Measure.dirac N)

/-- CDF of the real-valued generation of extinction starting from $N$ units, with zero assigned
on paths that never hit zero. This convention only changes a null set under subcriticality.

Source: [E. M. Martín-González, C. Galván-Galván and E. Calvo-Martínez, *How fast extinction
occurs in bisexual populations with size-depending mating dynamics?*
(§2, opening paragraph, p. 8)][martinGonzalezEtAl2025Extinction]. -/
noncomputable def extinctionCDF (B : Model) (N : ℕ) : StieltjesFunction ℝ :=
  cdf ((B.pathLaw N).map fun ω ↦ (((extinctionTime ω).untopD 0 : ℕ) : ℝ))

/-- Superadditivity across sizes: pooling the offspring of groups of sizes $k$ and $j$ and
using $L_{k+j}$ gives at least the sum obtained using $L_k$ and $L_j$ separately. The inputs
are arbitrary nonnegative real pairs, and either size may be zero.

Source: [E. M. Martín-González, C. Galván-Galván and E. Calvo-Martínez, *How fast extinction
occurs in bisexual populations with size-depending mating dynamics?*
(Hypothesis 1(2) and proof of Proposition 1, p. 8)][martinGonzalezEtAl2025Extinction]. This
uses the cross-size inequality rather than superadditivity at a fixed size. -/
def IsSuperadditive (B : Model) : Prop :=
  ∀ (k j : ℕ) (u v : ℝ≥0 × ℝ≥0), B.L k u + B.L j v ≤ B.L (k + j) (u + v)

/-- The expected number of next-generation units per current unit at size $k>0$, computed
from the transition row even at unreachable sizes. Expectations may be infinite. At zero the
row is concentrated at zero and the quotient $0/0$ is defined as zero.

Source: [E. M. Martín-González, C. Galván-Galván and E. Calvo-Martínez, *How fast extinction
occurs in bisexual populations with size-depending mating dynamics?*
(§1.2, p. 5, definition of $r_k$)][martinGonzalezEtAl2025Extinction]. -/
noncomputable def rateAt (B : Model) (k : ℕ) : ℝ≥0∞ :=
  MathlibExt.Probability.GaltonWatson.mean (B.transition k) / k

/-- The supremum $r$ of the per-unit reproduction rates over all positive sizes.

Source: [E. M. Martín-González, C. Galván-Galván and E. Calvo-Martínez, *How fast extinction
occurs in bisexual populations with size-depending mating dynamics?*
(§1.2, pp. 5–6)][martinGonzalezEtAl2025Extinction]. -/
noncomputable def rate (B : Model) : ℝ≥0∞ := ⨆ k : ℕ, B.rateAt (k + 1)

/-- Let $p_m,p_f$ be the probabilities that a unit produces no sons and no daughters,
respectively. Both lie in $(0,1)$ and their product is below $1/2$. Mating is superadditive
across sizes, the supremum $r$ of per-unit reproduction rates is below one, and for some
$C,D>0$ either $L_k(x,y)\le Cx$ for all sizes and inputs or $L_k(x,y)\le Dy$ for all of them.

Source: [E. M. Martín-González, C. Galván-Galván and E. Calvo-Martínez, *How fast extinction
occurs in bisexual populations with size-depending mating dynamics?*
(Hypothesis 1, p. 6)][martinGonzalezEtAl2025Extinction], with cross-size superadditivity and
one uniform choice of the coordinate bound. -/
def Hypotheses (B : Model) : Prop :=
  let pm := B.sons.toMeasure.real {0}
  let pf := B.daughters.toMeasure.real {0}
  pm ∈ Set.Ioo 0 1 ∧ pf ∈ Set.Ioo 0 1 ∧ B.IsSuperadditive ∧
    (∃ C D : ℝ≥0, 0 < C ∧ 0 < D ∧
      ((∀ k x y, B.L k (x, y) ≤ C * x) ∨ (∀ k x y, B.L k (x, y) ≤ D * y))) ∧
    B.rate < 1 ∧ pm * pf < 1 / 2

/-- Under cross-size superadditivity the means $k r_k$ are superadditive and $r_k$ tends to
its supremum in the extended nonnegative reals.

Source: [E. M. Martín-González, C. Galván-Galván and E. Calvo-Martínez, *How fast extinction
occurs in bisexual populations with size-depending mating dynamics?*
(§1.2, p. 5)][martinGonzalezEtAl2025Extinction] for the rate limit. The explicit inequality
uses the cross-size formulation above. -/
theorem_wanted superadditive_and_tendsto_rateAt (B : Model) (h : B.IsSuperadditive) :
    (∀ k j : ℕ, k * B.rateAt k + j * B.rateAt j ≤ (↑(k + j) : ℝ≥0∞) * B.rateAt (k + j)) ∧
      Tendsto B.rateAt atTop (𝓝 B.rate)

/-- If $r<1$, starting from any fixed finite number $j$ of mating units, the probability of
surviving past generation $t$ is at most $jr^t$, and extinction occurs almost surely.

Source: [E. M. Martín-González, C. Galván-Galván and E. Calvo-Martínez, *How fast extinction
occurs in bisexual populations with size-depending mating dynamics?*
(§1.2 and proof of Proposition 2, p. 10)][martinGonzalezEtAl2025Extinction]. -/
theorem_wanted survival_le_and_ae_extinction (B : Model) (hr : B.rate < 1) (j : ℕ) :
    (∀ t : ℕ, B.pathLaw j {ω | (t : WithTop ℕ) < extinctionTime ω} ≤ j * B.rate ^ t) ∧
      ∀ᵐ ω ∂B.pathLaw j, extinctionTime ω < ⊤

/-- Assume cross-size superadditivity, a uniform bound by a positive multiple of one
coordinate, and subcriticality $r<1$. Suppose the probabilities of no sons and of no daughters
per unit are in $(0,1)$ with product below $1/2$. Start with $N\ge1$ units. If one unit has
positive probability of producing at least one new unit, the extinction time has infinite
right endpoint: its CDF $F_\tau(x)$ is below one at every real $x$. At each fixed $x$, the
probability that all $m$ independent copies are extinct by $x$ tends to zero as $m\to\infty$.

Source: [E. M. Martín-González, C. Galván-Galván and E. Calvo-Martínez, *How fast extinction
occurs in bisexual populations with size-depending mating dynamics?*
(Proposition 1 and its proof, (3)–(4), pp. 8–10)][martinGonzalezEtAl2025Extinction]. The
one-unit positivity used in the proof is made explicit here; it is not part of the printed
hypotheses. The fixed-threshold limit is a consequence, not part of Proposition 1. -/
theorem_wanted extinctionCDF_lt_one_and_tendsto_pow (B : Model) (h : B.Hypotheses)
    (h₁ : 0 < B.transition 1 (Set.Ici 1)) (N : ℕ) (hN : 1 ≤ N) (x : ℝ) :
    B.extinctionCDF N x < 1 ∧ Tendsto (fun m : ℕ ↦ B.extinctionCDF N x ^ m) atTop (𝓝 0)

/-- When the supremum $r$ of the per-unit reproduction rates is below one, for any fixed
finite starting size the extinction-time CDF belongs to no maximum domain of attraction of
an extreme value law. We quantify over all nondegenerate CDFs: by the Fisher–Tippett theorem
only extreme value laws can occur as such limits of normalized maxima. This concerns the
integer-valued extinction time itself, not an interpolation.

Source: [E. M. Martín-González, C. Galván-Galván and E. Calvo-Martínez, *How fast extinction
occurs in bisexual populations with size-depending mating dynamics?*
(§1.3 and proof of Proposition 2)][martinGonzalezEtAl2025Extinction] for the maximum-domain
definition, classification of limits and geometric tail estimate. Those passages do not prove
this exclusion. -/
theorem_wanted extinctionCDF_notMem_maximumDomainOfAttraction (B : Model) (hr : B.rate < 1)
    (N : ℕ) (H : StieltjesFunction ℝ) (hH : IsDistributionFunction H)
    (hnd : ∀ c : ℝ, H ≠ cdf (Measure.dirac c)) :
    B.extinctionCDF N ∉ (maximumDomainOfAttraction H hH hnd).val

/-- Assume cross-size superadditivity, a uniform bound by a positive multiple of one
coordinate, and subcriticality $r<1$. Suppose the probabilities $p_m,p_f$ of no sons and of
no daughters per unit are in $(0,1)$ with product below $1/2$. Write $\theta=-\log(p_m p_f)$.
For fixed initial size $N$ let $F_\tau$ be the extinction-time CDF. For every integer $k\ge1$,
the liminf as $m\to\infty$ of $F_\tau(k+1+m)^m$ is at least $\exp(-\exp(-\theta k))$.
In fact these shifted maximum probabilities tend to one.

Source: [E. M. Martín-González, C. Galván-Galván and E. Calvo-Martínez, *How fast extinction
occurs in bisexual populations with size-depending mating dynamics?*
(Theorem 1, (7), and proof of Proposition 2)][martinGonzalezEtAl2025Extinction]. The limit
one is the correction from the geometric tail bound, not a claim of Theorem 1. Its upper
bound (8) is not asserted here. -/
theorem_wanted gumbelCDF_le_liminf_and_tendsto_shifted (B : Model) (h : B.Hypotheses)
    (N k : ℕ) (hk : 1 ≤ k) :
    let θ := -Real.log (B.sons.toMeasure.real {0} * B.daughters.toMeasure.real {0})
    let p := fun m : ℕ ↦ B.extinctionCDF N ((k : ℝ) + 1 + m) ^ m
    gumbelCDF 0 1 (θ * k) ≤ liminf p atTop ∧ Tendsto p atTop (𝓝 1)

end Model

end BisexualGaltonWatson
