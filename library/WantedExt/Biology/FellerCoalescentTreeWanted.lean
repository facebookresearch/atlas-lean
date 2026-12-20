/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Coalescent.PolyaAeppliFeller
public import MathlibExt.Probability.BranchingProcess.LinearBirthDeath
public import MathlibExt.Probability.BranchingProcess.FellerGenealogy
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The Feller diffusion coalescent tree as an inhomogeneous pure-birth process
-/

@[expose] public section

namespace WantedExt.Biology.FellerCoalescentTreeWanted

open MeasureTheory ProbabilityTheory Set Filter Topology
open WantedExt.Biology.PolyaAeppliFellerWanted
open MathlibExt.Probability.LinearBirthDeath
open scoped NNReal ENNReal BigOperators

/-- The birth rate per ancestral lineage at time $u$, for $0 \le u < t$:
$\alpha / (1 - e^{-\alpha (t - u)})$ when $\alpha \ne 0$ and $1 / (t - u)$ when $\alpha = 0$, that
is, `birthRate α (t - u)`. -/
noncomputable def coalescentBirthRate (α t u : ℝ) : ℝ :=
  MathlibExt.Probability.FellerGenealogy.birthRate α (t - u)

/-- Population masses, terminal family measures, ancestral labels and parent maps; the genealogy
predicate orders the labels. Active indices at time `u` are the natural numbers below its lineage
count. -/
abbrev GenealogySample := (ℝ → ℝ≥0) × (ℝ → FiniteMeasure ℝ) ×
  (ℝ → ℕ → ℝ) × (ℝ → ℝ → ℕ → ℕ)

/-- Population mass at time `u`. -/
abbrev populationMass (u : ℝ) (ω : GenealogySample) : ℝ≥0 := ω.1 u

/-- Terminal descendant masses indexed by ancestral labels at time `u`. -/
abbrev descendantFamilies (u : ℝ) (ω : GenealogySample) : FiniteMeasure ℝ := ω.2.1 u

/-- The real label of lineage `i` at time `u`. -/
abbrev lineageLabel (u : ℝ) (i : ℕ) (ω : GenealogySample) : ℝ := ω.2.2.1 u i

/-- The ancestor at time `u` of lineage `j` at time `v`. -/
abbrev parentIndex (u v : ℝ) (j : ℕ) (ω : GenealogySample) : ℕ := ω.2.2.2 u v j

/-- The number of positive terminal families at time `u`, and `0` when there are infinitely many;
the genealogy predicate requires finiteness. -/
noncomputable def lineageCount (u : ℝ) (ω : GenealogySample) : ℕ :=
  wholeAncestorCount (descendantFamilies u ω)

/-- All population and branching-family information completed by time `u`.
`F r s` records masses at `s` descended from labels at `r`, for `r < s`.
This history contains no terminal-family information from times after `u`. -/
abbrev branchingHistory {Ω : Type*} (X : ℝ → Ω → ℝ≥0)
    (F : ℝ → ℝ → Ω → FiniteMeasure ℝ) (u : ℝ) : MeasurableSpace Ω :=
  MeasurableSpace.comap
    (fun ω =>
      ((fun r : Icc (0 : ℝ) u => X r ω),
       (fun rs : {rs : ℝ × ℝ // 0 ≤ rs.1 ∧ rs.1 < rs.2 ∧ rs.2 ≤ u} =>
         F rs.1.1 rs.1.2 ω))) inferInstance

/-- The spatial branching flow of the Feller diffusion. Its conditional Laplace
functional, with exponent `fellerLaplaceExponent`, is specified against the entire branching
history through each time. The population has continuous paths and generator `x f'' / 2 + α x f'`.
Only positive elapsed times are used; no diagonal family measure is prescribed. -/
def IsFellerBranchingFlow {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ → Ω → ℝ≥0) (F : ℝ → ℝ → Ω → FiniteMeasure ℝ)
    (α x₀ t : ℝ) : Prop :=
  IsProbabilityMeasure P ∧
  Measurable (fun ω => (fun u => X u ω, fun u v => F u v ω)) ∧
  (∀ᵐ ω ∂P, ContinuousOn (fun u => (X u ω : ℝ)) (Icc 0 t) ∧
    (X 0 ω : ℝ) = x₀ ∧
    (∀ u ∈ Icc 0 t, ∀ v ∈ Ioc u t,
      (F u v ω).mass = X v ω ∧
      (ancestorLabels (F u v ω)).Finite ∧
      ancestorLabels (F u v ω) ⊆ Ioc 0 (X u ω : ℝ) ∧
      (F u v ω : Measure ℝ) (ancestorLabels (F u v ω))ᶜ = 0) ∧
    (∀ u ∈ Icc 0 t, ∀ v ∈ Ioc u t, ∀ w ∈ Ioc v t,
      ∀ a ∈ Icc 0 (X u ω : ℝ),
        (F u w ω : Measure ℝ) (Ioc 0 a) =
          (F v w ω : Measure ℝ) (Ioc 0 ((F u v ω : Measure ℝ) (Ioc 0 a)).toReal))) ∧
  (∀ u ∈ Icc 0 t, ∀ v ∈ Ioc u t,
    ∀ (f : ℝ → ℝ≥0), Measurable f → (∃ C : ℝ≥0, ∀ a, f a ≤ C) →
    ∀ H : Set Ω, MeasurableSet[branchingHistory X F u] H →
      (∫ ω in H, Real.exp (-(∫ a, (f a : ℝ) ∂(F u v ω : Measure ℝ))) ∂P) =
        ∫ ω in H, Real.exp (-(∫ a in Ioc 0 (X u ω : ℝ),
          fellerLaplaceExponent α (v - u) (f a))) ∂P)

/-- A terminal genealogy derived from a Feller branching flow. Terminal families
are exactly `F u t`; labels enumerate their atoms in increasing order. Ancestry is
determined by the spatial interval occupied by each intermediate family. The count
uses its càdlàg version on `[0,t)`. No offspring distribution or birth-rate assumption
occurs here. -/
def IsFellerGenealogy {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (G : Ω → GenealogySample) (α x₀ t : ℝ) : Prop :=
  Measurable G ∧
  ∃ F : ℝ → ℝ → Ω → FiniteMeasure ℝ,
    IsFellerBranchingFlow P (fun u ω => populationMass u (G ω)) F α x₀ t ∧
    (∀ u ∈ Ico 0 t,
      IsFellerFamilyLaw P (fun ω => populationMass u (G ω))
        (fun ω => descendantFamilies u (G ω)) α x₀ u (t - u)) ∧
    (∀ᵐ ω ∂P,
      (∀ u ∈ Ico 0 t,
        descendantFamilies u (G ω) = F u t ω ∧
        StrictMonoOn (fun i => lineageLabel u i (G ω)) (Iio (lineageCount u (G ω))) ∧
        (∀ i < lineageCount u (G ω),
          lineageLabel u i (G ω) ∈ ancestorLabels (descendantFamilies u (G ω))) ∧
        (∀ a ∈ ancestorLabels (descendantFamilies u (G ω)),
          ∃ i < lineageCount u (G ω), lineageLabel u i (G ω) = a) ∧
        ContinuousWithinAt (fun v => lineageCount v (G ω)) (Ico u t) u) ∧
      (∀ v ∈ Ioo 0 t, ∃ n : ℕ,
        ∀ᶠ u in 𝓝[Ico 0 v] v, lineageCount u (G ω) = n) ∧
      (∀ u ∈ Ico 0 t, ∀ i < lineageCount u (G ω), parentIndex u u i (G ω) = i) ∧
      (∀ u ∈ Ico 0 t, ∀ v ∈ Ioo u t,
        ∀ j < lineageCount v (G ω),
          let i := parentIndex u v j (G ω)
          let a := lineageLabel u i (G ω)
          i < lineageCount u (G ω) ∧
          lineageLabel v j (G ω) ∈
            Ioc ((F u v ω : Measure ℝ) (Ioo 0 a)).toReal
              ((F u v ω : Measure ℝ) (Ioc 0 a)).toReal) ∧
      (∀ u ∈ Ico 0 t, ∀ v ∈ Ico u t,
        ∀ i < lineageCount u (G ω),
          (descendantFamilies u (G ω) : Measure ℝ) {lineageLabel u i (G ω)} =
            ∑ j ∈ Finset.range (lineageCount v (G ω)),
              if parentIndex u v j (G ω) = i then
                (descendantFamilies v (G ω) : Measure ℝ) {lineageLabel v j (G ω)} else 0) ∧
      (∀ u ∈ Ico 0 t, ∀ v ∈ Ico u t, ∀ w ∈ Ico v t,
        ∀ k < lineageCount w (G ω),
          parentIndex u w k (G ω) = parentIndex u v (parentIndex v w k (G ω)) (G ω)))

/-- The full unmarked tree history at times in `I` up to `u`, including active parent maps.
Inactive parent coordinates are set to zero. Population and terminal family masses,
and real spatial labels, are excluded from this conditioning σ-algebra. -/
noncomputable abbrev treeHistory {Ω : Type*} (G : Ω → GenealogySample)
    (I : Set ℝ) (u : ℝ) : MeasurableSpace Ω := by
  classical
  exact MeasurableSpace.comap
    (fun ω =>
      ((fun w : {w : ℝ // w ∈ I ∧ w ≤ u} => lineageCount w (G ω)),
       (fun rs : {rs : ℝ × ℝ // rs.1 ∈ I ∧ rs.2 ∈ I ∧ rs.1 ≤ rs.2 ∧ rs.2 ≤ u} =>
         fun j : ℕ => if j < lineageCount rs.1.2 (G ω) then
           parentIndex rs.1.1 rs.1.2 j (G ω) else 0))) inferInstance

/-- Counts of children at `v` of each of the first `n` lineages at `u`.
The transition law uses this vector on the event `lineageCount u = n`. -/
noncomputable def offspringVector (u v : ℝ) (n : ℕ) (ω : GenealogySample) : Fin n → ℕ := by
  classical
  exact fun i => ((Finset.range (lineageCount v ω)).filter
    (fun j => parentIndex u v j ω = i.val)).card

/-- `n` independent offspring counts on `{1, 2, …}`, each taking the value `m` with probability
`p (1 - p)^(m - 1)`: Mathlib's `geometricMeasure` counts failures before success, so each coordinate
is shifted by one. -/
noncomputable def pureBirthOffspring (p : unitInterval) (n : ℕ) : Measure (Fin n → ℕ) :=
  Measure.map (fun k : Fin n → ℕ => fun i => k i + 1)
    (Measure.pi fun _ : Fin n => geometricMeasure p)

/-- A pure-birth tree law with per-lineage rate `rate`. Conditional on the whole
unmarked history and the current count `n`, the child-count vector has the product
law of `n` shifted geometric variables with `p = exp (-∫ rate)`. This constrains
each lineage independently, including its parent assignment. The rate is continuous and
nonnegative on `I`, and the counts are measurable. Count paths are nondecreasing and càdlàg, with
single births; zero stays zero. -/
def IsPureBirthLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (G : Ω → GenealogySample) (rate : ℝ → ℝ) (I : Set ℝ) : Prop :=
  (∀ u ∈ I, Measurable (fun ω => lineageCount u (G ω))) ∧
  ContinuousOn rate I ∧ (∀ u ∈ I, 0 ≤ rate u) ∧
  (∀ᵐ ω ∂P,
    MonotoneOn (fun u => lineageCount u (G ω)) I ∧
    (∀ u ∈ I, ContinuousWithinAt (fun v => lineageCount v (G ω)) (I ∩ Ici u) u) ∧
    (∀ v ∈ I, 0 < v → ∃ n : ℕ,
      (∀ᶠ u in 𝓝[I ∩ Iio v] v, lineageCount u (G ω) = n) ∧
      (lineageCount v (G ω) = n ∨ lineageCount v (G ω) = n + 1)) ∧
    (∀ u ∈ I, ∀ v ∈ I, u ≤ v →
      (∀ j < lineageCount v (G ω), parentIndex u v j (G ω) < lineageCount u (G ω)) ∧
      MonotoneOn (fun j => parentIndex u v j (G ω)) (Iio (lineageCount v (G ω))))) ∧
  (∀ u ∈ I, ∀ v ∈ I, u ≤ v → ∃ p : unitInterval,
    0 < (p : ℝ) ∧ (p : ℝ) = Real.exp (-(∫ w in u..v, rate w)) ∧
    ∀ n : ℕ, ∀ H : Set Ω, MeasurableSet[treeHistory G I u] H →
    ∀ C : Set (Fin n → ℕ), MeasurableSet C →
      P {ω | ω ∈ H ∧ lineageCount u (G ω) = n ∧ offspringVector u v n (G ω) ∈ C} =
        P (H ∩ {ω | lineageCount u (G ω) = n}) * pureBirthOffspring p n C)

/-- A sample space with its measurable sets, a measure on it, and the population and genealogy
coordinates of each sample point. -/
structure GenealogyRealization where
  /-- Sample space. -/
  SampleSpace : Type
  /-- Measurable sets on the sample space. -/
  measurableSpace : MeasurableSpace SampleSpace
  /-- Probability law. -/
  law : @Measure SampleSpace measurableSpace
  /-- Population and genealogy coordinates. -/
  genealogy : SampleSpace → GenealogySample

/-- The coalescent-tree conclusions for a genealogy with drift $\alpha$ observed at time $t$: on
$[0, t)$ the tree is a pure-birth process with per-lineage rate `coalescentBirthRate α t`; that rate
tends to infinity as $u \uparrow t$; the terminal mass is positive with positive probability, and
conditional on that event the number of lineages tends to infinity almost surely as $u \uparrow t$;
and for every $0 < s < t$, with $b$ = `birthRate α s` and $d$ = `deathRate α s`, the rates satisfy
$b, d > 0$, $b - d = \alpha$ and $d / b = e^{-\alpha s}$, these relations determine $b$ and $d$
when $\alpha \ne 0$, both rates tend to $1/s$ as $\alpha \to 0$, and on $[0, t - s]$ the
per-lineage rate equals $b (1 - p_0(t - s - u))$, with $p_0$ the extinction probability of the
linear birth–death process with rates $b$ and $d$, and the tree is a pure-birth process with that
rate. -/
def FellerCoalescentTreeLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (G : Ω → GenealogySample) (α t : ℝ) : Prop :=
  IsPureBirthLaw P G (coalescentBirthRate α t) (Ico 0 t) ∧
  Tendsto (coalescentBirthRate α t) (𝓝[<] t) atTop ∧
  0 < P {ω | 0 < populationMass t (G ω)} ∧
  (∀ᵐ ω ∂cond P {ω | 0 < populationMass t (G ω)},
    Tendsto (fun u => lineageCount u (G ω)) (𝓝[<] t) atTop) ∧
  (∀ s : ℝ, 0 < s → s < t →
    let b := MathlibExt.Probability.FellerGenealogy.birthRate α s
    let d := MathlibExt.Probability.FellerGenealogy.deathRate α s
    0 < b ∧ 0 < d ∧ b - d = α ∧ d / b = Real.exp (-α * s) ∧
    (α ≠ 0 → ∀ b' d' : ℝ,
      b' - d' = α → d' / b' = Real.exp (-α * s) → b' = b ∧ d' = d) ∧
    Tendsto (fun β => MathlibExt.Probability.FellerGenealogy.birthRate β s) (𝓝 0) (𝓝 (1 / s)) ∧
    Tendsto (fun β => MathlibExt.Probability.FellerGenealogy.deathRate β s) (𝓝 0) (𝓝 (1 / s)) ∧
    (∀ u ∈ Icc 0 (t - s),
      coalescentBirthRate α t u = b * (1 - extinctionProb b d (t - s - u))) ∧
    IsPureBirthLaw P G
      (fun u => b * (1 - extinctionProb b d (t - s - u))) (Icc 0 (t - s)))

/-- **Feller diffusion coalescent tree.** For drift `α ∈ ℝ`, finite initial mass
`x₀ > 0`, and observation time `t > 0`, a Feller branching genealogy exists, and
every such genealogy is a time-inhomogeneous pure-birth tree. Its per-lineage rate
at `0 ≤ u < t` is `α / (1 - exp (-α * (t - u)))` when `α ≠ 0`, and `1 / (t - u)`
when `α = 0`. Offspring of all current lineages have the independent shifted-geometric
transition law conditional on the entire unmarked tree history.

The rate diverges at `t`, and the lineage count tends almost surely to infinity
conditional on positive terminal mass. This conditioning has positive probability;
extinct trees are empty. For `0 < s < t`, the restriction to `[0,t-s]` is the
reconstructed linear birth–death tree with the same founders, effective rates
`birthRate α s` and `deathRate α s`, and per-lineage rate
`b * (1 - extinctionProb b d (t - s - u))`. Both rates are positive, their difference
is `α`, and their ratio is `exp (-α*s)`. These relations determine the rates uniquely
for `α ≠ 0`; the critical rates are `1/s`, the limits as `α → 0`.

`IsFellerGenealogy` uses the spatial branching construction and the càdlàg version
of the unmarked tree, with generator `x f''/2 + α x f'`. Terminal family masses
are decorations and are not included in the pure-birth conditioning history.
Existence is separate from the universal law assertion.

Source: Conrad J. Burden and Robert C. Griffiths, "Coalescence and sampling distributions
for Feller diffusions", Theoretical Population Biology 155 (2024), 67–76,
https://doi.org/10.1016/j.tpb.2023.12.001; arXiv:2210.12894v2,
https://arxiv.org/abs/2210.12894v2, Section 5, Lemma 2 and Theorem 3. -/
theorem_wanted feller_coalescent_tree (α x₀ t : ℝ) (hx₀ : 0 < x₀) (ht : 0 < t) :
    (∃ R : GenealogyRealization,
      letI := R.measurableSpace
      IsFellerGenealogy R.law R.genealogy α x₀ t) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (G : Ω → GenealogySample),
      IsFellerGenealogy P G α x₀ t → FellerCoalescentTreeLaw P G α t)

end WantedExt.Biology.FellerCoalescentTreeWanted
