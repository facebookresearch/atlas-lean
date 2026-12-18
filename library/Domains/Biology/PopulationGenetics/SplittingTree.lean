/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.ProductMeasure
public import MathlibExt.Analysis.LaplaceTransform.Basic
public import MathlibExt.Probability.Process.PoissonProcess

/-!
# Splitting trees with neutral Poissonian mutations

A **splitting tree** (Geiger and Kersting 1997; Lambert 2010) is the genealogy of a branching
population started from one individual born at time `0`, in which individuals have i.i.d.
lifetimes with a law `PV` on `(0, ∞]`, not necessarily exponential, and each individual gives
birth to single offspring at the points of a Poisson process of rate `b` during its life. Its
population size `N_t` is a homogeneous binary Crump–Mode–Jagers process. Neutral mutations fall
along each lifetime at the points of an independent Poisson process of rate `ν` per unit time,
and each mutation gives its carrier a new allele, which it passes on to the children it bears
afterwards (infinitely-many-alleles model). Individuals are haploid and reproduce asexually:
each carries one allele and passes it on to each child it bears. Champagnat and Lambert (2012)
write `θ` for `ν`; time is the calendar time of the tree, in the units of `b` and `ν`, and there is
no population size here, so `ν` is not the scaled rate `θ = 4Nu` of the coalescent conventions of
`Domains/Biology/README.md`.

## The model

Individuals carry Ulam–Harris labels `u : List ℕ`: `[]` is the ancestor and `j :: u` is the
`(j + 1)`-th child of `u` (the word lists the birth ranks from the individual up to the
ancestor). The sample space `Sample` gives each label `u` a lifetime in `ℝ≥0∞`, the interarrival
times of its births and the interarrival times of its mutations. Under `measure PV hb hν` the
data of distinct labels are independent; the lifetime has law `PV`, and the two sequences of
interarrival times are independent of it and of each other, i.i.d. exponential of rates `b` and
`ν`, so the births and the mutations of `u` occur at the arrival times
(`ProbabilityTheory.PoissonProcess.arrivalTime`) of two independent Poisson processes run along
its life. The data of a label that is never born are not used.

The child `j :: u` is born when `u` is born and the `(j + 1)`-th birth age of `u` is less than the
lifetime of `u` (`IsBorn`); its birth time is that of `u` plus that age (`birthTime`). An
individual is alive at time `t` when it is born at a time `σ ≤ t` and `t - σ` is at most its
lifetime (`IsAlive`): an individual that dies exactly at time `t` is counted at `t`, as in the
contour of the tree truncated at `t`, which starts at the ancestor's lifetime capped at `t`
(Lambert 2010). The two readings differ only on the event that the ancestor's lifetime
equals `t`, and on events of probability zero. The allele carried by an individual at age `a`
(`allele`) is that of its latest mutation up to age `a`, or, when it has none, the allele its
parent carried when giving birth to it; the ancestor without mutation carries the ancestral
allele `none`. An allele other than `none` is named by the mutation that created it: `some (v, i)`
for the `(i + 1)`-th mutation of `v`.

At time `t`, `popSize ω t` is the number `N_t` of individuals alive, `ancestralCount ω t` the
number `Z_0(t)` of them that carry the ancestral allele, and `derivedAlleleCount ω t k` the number
`A_θ(k, t)` of derived alleles (those other than the ancestral one) carried by exactly `k` of
them. The counts are `Set.ncard`, which is `0` on infinite sets: for `k ≥ 1` the sets are finite
whenever finitely many individuals are alive at time `t`. Given survival up to time `t`, `N_t` is
geometric (Champagnat and Lambert 2012, Section 2), so this holds almost surely.

## Scale functions

The lifespan measure is `Λ = b PV`, a finite measure on `(0, ∞]`. Its Laplace exponent is
`ψ(x) = x - ∫_{(0, ∞]} (1 - e^{-r x}) Λ(dr)` (`laplaceExponent`), with `e^{-∞ x} = 0`. The
scale function `W` is the function whose Laplace transform is `1 / ψ` on the half-line where
`ψ` stays positive, that is beyond the largest root `α` of `ψ` (`IsScaleFunction`). Lambert
(2010) shows that the population alive at time `t` has the genealogy of a coalescent point
process with i.i.d. branch lengths of tail `P(H > s) = 1 / W(s)`, so that, given survival up to
time `t`, `N_t` is geometric with mean `W(t)` (Champagnat and Lambert 2012, Section 2). The
**clonal** splitting tree kills each lifetime at its first mutation; its scale function is
`W_ν(x) = e^{-ν x} W(x) + ν ∫_0^x W(y) e^{-ν y} dy` (`clonalScale`; Champagnat and Lambert
2012, Theorem 3.1 with `γ = 1` and Section 5, after Lambert 2009).

## Main definitions

* `Sample`, `individualLaw`, `measure`: the probability space of a splitting tree with
  mutations.
* `IsBorn`, `birthTime`, `IsAlive`, `popSize`: the tree and its population size `N_t`.
* `allele`, `carriedAllele`, `ancestralCount`, `carrierCount`, `derivedAlleleCount`: the
  allelic partition of the population alive at time `t`: `Z_0(t)` and `A_θ(k, t)`.
* `laplaceExponent`, `IsScaleFunction`, `clonalScale`: `ψ`, the scale function `W` and the
  clonal scale function `W_ν`.

## References

* N. Champagnat and A. Lambert, *Splitting trees with neutral Poissonian mutations I: Small
  families*, Stochastic Process. Appl. 122 (2012), 1003–1033; numbering of arXiv:1009.0680:
  Section 2, Theorem 3.1, Section 5.
* A. Lambert, *The contour of splitting trees is a Lévy process*, Ann. Probab. 38 (2010),
  348–395.
* A. Lambert, *The allelic partition for coalescent point processes*, Markov Process. Related
  Fields 15 (2009), 359–386.
* J. Geiger and G. Kersting, *Depth-first search of random trees, and Poisson point processes*,
  in *Classical and Modern Branching Processes*, IMA Vol. Math. Appl. 84, Springer (1997).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Domains.Biology.PopulationGenetics.SplittingTree

/-! ### The probability space -/

/-- The **data of one individual** of a splitting tree with mutations: its lifetime in `ℝ≥0∞`
(`∞` for an individual that never dies), the interarrival times of its births and the
interarrival times of its mutations, both counted from its birth. -/
abbrev Data := ℝ≥0∞ × (ℕ → ℝ) × (ℕ → ℝ)

/-- The **sample space** of a splitting tree with mutations: the data of every Ulam–Harris label
`u : List ℕ`, where `[]` is the ancestor and `j :: u` is the `(j + 1)`-th child of `u`. -/
abbrev Sample := List ℕ → Data

/-- The **law of the data of one individual**, for a lifetime law `PV` on `ℝ≥0∞`, a birth rate
`b > 0` and a mutation rate `ν > 0`: the lifetime has law `PV`; independently of it and of each
other, the interarrival times of the births are i.i.d. exponential of rate `b` and those of the
mutations are i.i.d. exponential of rate `ν`. -/
def individualLaw (PV : Measure ℝ≥0∞) [IsProbabilityMeasure PV] {b ν : ℝ} (hb : 0 < b)
    (hν : 0 < ν) : Measure Data :=
  haveI := isProbabilityMeasure_expMeasure hb
  haveI := isProbabilityMeasure_expMeasure hν
  PV.prod ((Measure.infinitePi fun _ : ℕ => expMeasure b).prod
    (Measure.infinitePi fun _ : ℕ => expMeasure ν))

instance isProbabilityMeasure_individualLaw (PV : Measure ℝ≥0∞) [IsProbabilityMeasure PV]
    {b ν : ℝ} (hb : 0 < b) (hν : 0 < ν) : IsProbabilityMeasure (individualLaw PV hb hν) := by
  have := isProbabilityMeasure_expMeasure hb
  have := isProbabilityMeasure_expMeasure hν
  unfold individualLaw
  infer_instance

/-- The **law of a splitting tree with neutral Poissonian mutations** with lifetime law `PV`,
birth rate `b > 0` and mutation rate `ν > 0`: the data of the labels are independent, each with
law `individualLaw PV hb hν`. -/
def measure (PV : Measure ℝ≥0∞) [IsProbabilityMeasure PV] {b ν : ℝ} (hb : 0 < b)
    (hν : 0 < ν) : Measure Sample :=
  Measure.infinitePi fun _ : List ℕ => individualLaw PV hb hν

instance isProbabilityMeasure_measure (PV : Measure ℝ≥0∞) [IsProbabilityMeasure PV] {b ν : ℝ}
    (hb : 0 < b) (hν : 0 < ν) : IsProbabilityMeasure (measure PV hb hν) := by
  unfold measure
  infer_instance

/-! ### The tree -/

/-- The **lifetime** of the individual with label `u`. -/
def life (ω : Sample) (u : List ℕ) : ℝ≥0∞ := (ω u).1

/-- The **age at which the individual `u` bears its `(j + 1)`-th child**: the `(j + 1)`-th arrival
time of its births. The child is born only if this age is less than the lifetime of `u`. -/
def birthAge (ω : Sample) (u : List ℕ) (j : ℕ) : ℝ :=
  PoissonProcess.arrivalTime (fun i ω => (ω u).2.1 i) (j + 1) ω

/-- The **number of mutations of the individual `u` up to age `a`**: the number of arrival
times of its mutations that are at most `max a 0`. When the interarrival times are positive, as
they are almost surely, it is the number of mutations in `[0, a]`, and `0` for `a < 0`. -/
def mutCount (ω : Sample) (u : List ℕ) (a : ℝ) : ℕ :=
  PoissonProcess.count (fun i ω => (ω u).2.2 i) a.toNNReal ω

/-- The individual `u` **is born**: the ancestor `[]` is, and the child `j :: u` is when `u` is
and bears its `(j + 1)`-th child before the end of its life. -/
def IsBorn (ω : Sample) : List ℕ → Prop
  | [] => True
  | j :: u => IsBorn ω u ∧ ENNReal.ofReal (birthAge ω u j) < life ω u

/-- The **birth time** of the individual `u`: `0` for the ancestor, and for the child `j :: u`
the birth time of `u` plus the age at which `u` bears it. -/
def birthTime (ω : Sample) : List ℕ → ℝ
  | [] => 0
  | j :: u => birthTime ω u + birthAge ω u j

/-- The individual `u` **is alive at time `t`**: it is born, at a time `σ ≤ t`, and `t - σ` is at
most its lifetime. An individual that dies exactly at time `t` counts as alive at `t`. -/
def IsAlive (ω : Sample) (t : ℝ) (u : List ℕ) : Prop :=
  IsBorn ω u ∧ birthTime ω u ≤ t ∧ ENNReal.ofReal (t - birthTime ω u) ≤ life ω u

/-- The **population size** `N_t`: the number of individuals alive at time `t` (`0` if there are
infinitely many). -/
def popSize (ω : Sample) (t : ℝ) : ℕ := {u | IsAlive ω t u}.ncard

/-! ### Alleles -/

/-- The **allele carried by the individual `u` at age `a`**, under the infinitely-many-alleles
model: if `u` has `m ≥ 1` mutations up to age `a`, the allele `some (u, m - 1)` created by the
latest of them; otherwise the allele its parent carried when bearing it, and for the ancestor
the ancestral allele `none`. -/
def allele (ω : Sample) : List ℕ → ℝ → Option (List ℕ × ℕ)
  | [], a => if mutCount ω [] a = 0 then none else some ([], mutCount ω [] a - 1)
  | j :: u, a =>
    if mutCount ω (j :: u) a = 0 then allele ω u (birthAge ω u j)
    else some (j :: u, mutCount ω (j :: u) a - 1)

/-- The **allele carried at time `t` by the individual `u`**, of age `t - σ` when born at
time `σ`. -/
def carriedAllele (ω : Sample) (t : ℝ) (u : List ℕ) : Option (List ℕ × ℕ) :=
  allele ω u (t - birthTime ω u)

/-- The **number `Z_0(t)` of individuals alive at time `t` that carry the ancestral allele**. -/
def ancestralCount (ω : Sample) (t : ℝ) : ℕ :=
  {u | IsAlive ω t u ∧ carriedAllele ω t u = none}.ncard

/-- The **number of individuals alive at time `t` that carry the derived allele `x`**. -/
def carrierCount (ω : Sample) (t : ℝ) (x : List ℕ × ℕ) : ℕ :=
  {u | IsAlive ω t u ∧ carriedAllele ω t u = some x}.ncard

/-- The **allelic frequency spectrum** `A_θ(k, t)`: the number of derived alleles (alleles other
than the ancestral one) carried by exactly `k` individuals alive at time `t`. It is meant for
`k ≥ 1`; for `k = 0` the set counted is infinite and the count is `0`. -/
def derivedAlleleCount (ω : Sample) (t : ℝ) (k : ℕ) : ℕ :=
  {x | carrierCount ω t x = k}.ncard

/-! ### Scale functions -/

/-- The **Laplace exponent** `ψ(x) = x - ∫_{(0, ∞]} (1 - e^{-r x}) Λ(dr)` of a lifespan
measure `Λ` on `ℝ≥0∞`, with `e^{-∞ x} = 0`; for the splitting tree with lifetime law `PV` and
birth rate `b`, `Λ = b PV` (Champagnat and Lambert 2012, Section 2). -/
def laplaceExponent (Λ : Measure ℝ≥0∞) (x : ℝ) : ℝ :=
  x - ∫ r, (if r = ∞ then 1 else 1 - Real.exp (-(x * r.toReal))) ∂Λ

/-- `W` is **the scale function** of the lifespan measure `Λ`: `W` is continuous on `[0, ∞)`, and
for every `x > 0` such that the Laplace exponent `ψ` is positive on `[x, ∞)`, that is for every
`x` larger than the largest root of `ψ`, `W` has the Laplace transform `1 / ψ(x)` at `x`
(`HasLaplace`: `r ↦ e^{-x r} W(r)` is integrable on `(0, ∞)` and
`∫_0^∞ e^{-x r} W(r) dr = 1 / ψ(x)`; Champagnat and Lambert 2012, Section 2). The
Laplace transform determines `W` on `[0, ∞)` up to a null set, and continuity singles out the
scale function: by the same section, `W(x) = exp (b ∫_0^x P(J > s) ds)`, with `J` the
extinction time of the population. The values of `W` on `(-∞, 0)` are not constrained. -/
def IsScaleFunction (Λ : Measure ℝ≥0∞) (W : ℝ → ℝ) : Prop :=
  ContinuousOn W (Ici 0) ∧
    ∀ x, 0 < x → (∀ y, x ≤ y → 0 < laplaceExponent Λ y) →
      HasLaplace (fun r => (W r : ℂ)) x ((1 / laplaceExponent Λ x : ℝ) : ℂ)

/-- The **clonal scale function** `W_ν(x) = e^{-ν x} W(x) + ν ∫_0^x W(y) e^{-ν y} dy` built from
a function `W` and a mutation rate `ν`. When `W` is the scale function of a splitting tree and `ν`
its mutation rate, this is the scale function of the clonal splitting tree, whose lifetimes are
killed at their first mutation (Champagnat and Lambert 2012, Theorem 3.1 with `γ = 1`, and
Section 5, after Lambert 2009); they write `W_θ`. -/
def clonalScale (W : ℝ → ℝ) (ν x : ℝ) : ℝ :=
  Real.exp (-(ν * x)) * W x + ν * ∫ y in 0..x, W y * Real.exp (-(ν * y))

-- At `x = 0` the clonal scale function is `W 0`.
theorem clonalScale_zero (W : ℝ → ℝ) (ν : ℝ) : clonalScale W ν 0 = W 0 := by
  simp [clonalScale]

end Domains.Biology.PopulationGenetics.SplittingTree
