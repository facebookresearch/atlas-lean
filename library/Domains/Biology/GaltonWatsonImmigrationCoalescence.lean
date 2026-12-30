/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.GaltonWatsonImmigrationCoalescence.CohortAsymptotics
public import Domains.Biology.GaltonWatsonImmigrationCoalescence.CohortExtinction
public import Domains.Biology.GaltonWatsonImmigrationCoalescence.CountTransforms
public import Domains.Biology.GaltonWatsonImmigrationCoalescence.CutKernel
public import Domains.Biology.GaltonWatsonImmigrationCoalescence.CutScales
public import Domains.Biology.GaltonWatsonImmigrationCoalescence.FounderTransforms
public import Domains.Biology.GaltonWatsonImmigrationCoalescence.LaplaceParameter
public import Domains.Biology.GaltonWatsonImmigrationCoalescence.SubtreeLaw
public import Domains.Biology.GaltonWatsonImmigrationCoalescence.TreePaths
public import Mathlib.Data.ENat.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import MathlibExt.Probability.BranchingProcess.GaltonWatson
public import MathlibExt.Probability.Distributions.NegativeBinomialSplitting
import Domains.Biology.GaltonWatsonImmigrationCoalescence.LaplaceCutoff
import Domains.Biology.GaltonWatsonImmigrationCoalescence.LimitRatio
import Domains.Biology.GaltonWatsonImmigrationCoalescence.MarkedProduct
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Independence.Process.Basic
import MathlibExt.Probability.BranchingProcess.CriticalYaglom

/-!
# Coalescence in critical Galton–Watson processes with immigration

Offspring and immigration counts are jointly independent, with respective common laws `p` and `b`.
The offspring mean is one, its second moment is finite, and `0 < p₀ + p₁ < 1`. Immigration has
finite mean and `b₀ < 1`. Under these hypotheses the module gives limits for pairwise and
whole-population coalescence and for the arrival time of the oldest surviving family.

## References

* [R.-L. Liu, Y.-X. Ren and Y. Wang, *Coalescence times for critical Galton–Watson processes
  with immigration* (Assumption 1, Theorems 1.1–1.2 and Corollary 2.6)][liu2023coalescence]
-/

namespace WantedExt.Biology.GaltonWatsonImmigrationCoalescenceWanted

@[expose] public section Model

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

/-- An immigrant founder, identified by its arrival generation and index, and a descendant's
path of child indices. Different immigrants, including simultaneous arrivals, have distinct
roots. -/
structure Individual where
  arrival : ℕ
  immigrant : ℕ
  lineage : List ℕ
  deriving DecidableEq

/-- The generation in which an individual is born. -/
def birthGeneration (a : Individual) : ℕ := a.arrival + a.lineage.length

/-- The `count` immigrants arriving in generation `n`, indexed by `0, …, count - 1`. -/
def immigrants (n count : ℕ) : Finset Individual :=
  (Finset.range count).image (fun i => ⟨n, i, []⟩)

/-- The `count` children of `a`, with distinct child indices `0, …, count - 1`. -/
def children (a : Individual) (count : ℕ) : Finset Individual :=
  (Finset.range count).image (fun i => ⟨a.arrival, a.immigrant, a.lineage ++ [i]⟩)

/-- The pathwise population recursion for supplied offspring counts `ξ` and immigration
counts `I`: generation zero consists of its immigrants; each subsequent population consists
of the previous generation's children and the new immigrants. Its size satisfies `Z₀ = I₀`
and `Zₙ₊₁ = (∑ a ∈ population n, ξ n a) + Iₙ₊₁`, including when `Zₙ = 0`.
It is a genealogical GWPI when the offspring counts have a common probability law, the
immigration counts have a common probability law, and all these counts are jointly independent.
The recursion itself imposes no distributional or measurability conditions. -/
def population {Ω : Type*} (ξ : ℕ → Individual → Ω → ℕ) (I : ℕ → Ω → ℕ) :
    ℕ → Ω → Finset Individual
  | 0, η => immigrants 0 (I 0 η)
  | n + 1, η =>
      (population ξ I n η).biUnion (fun a => children a (ξ n a η)) ∪
        immigrants (n + 1) (I (n + 1) η)

/-- All ancestors of an individual, including itself and its immigrant founder. -/
def ancestors (a : Individual) : Finset Individual :=
  (Finset.range (a.lineage.length + 1)).image
    (fun j => ⟨a.arrival, a.immigrant, a.lineage.take j⟩)

/-- The generation of the most recent common ancestor of a finite population, with infinity
when no common ancestor exists (also for the empty population). -/
noncomputable def coalescenceGeneration (G : Finset Individual) : ℕ∞ := by
  classical
  let common := (G.biUnion ancestors).filter (fun a => ∀ b ∈ G, a ∈ ancestors b)
  exact if common.Nonempty then ((common.sup birthGeneration : ℕ) : ℕ∞) else ⊤

/-- The arrival generation of the oldest immigrant family surviving in `G`, with infinity
if no family survives. -/
noncomputable def oldestImmigration (G : Finset Individual) : ℕ∞ :=
  G.inf (fun a => (a.arrival : ℕ∞))

/-- The fraction of ordered distinct pairs whose MRCA generation satisfies `event`.
The denominator is `|G| (|G| - 1)`, so sampling is uniform without replacement. The fraction
is zero when there are fewer than two individuals. -/
noncomputable def pairFraction (G : Finset Individual) (event : ℕ∞ → Prop) : ℝ := by
  classical
  let pairs := (G.product G).filter (fun ab => ab.1 ≠ ab.2)
  exact ((pairs.filter (fun ab => event (coalescenceGeneration {ab.1, ab.2}))).card : ℝ) /
    (pairs.card : ℝ)

/-- The raw quotient `(∫ η, pairFraction (population ξ I n η) event ∂P) /
P.real {η | 1 < (population ξ I n η).card}`. For a measurable population under a probability
law, with positive probability of size greater than one, this is the conditional probability
of `event` for the MRCA of a uniformly chosen ordered distinct pair. The integrand is zero
outside that conditioning event. Real division returns zero when the denominator is zero;
then the formula does not describe a conditional draw. A nonintegrable real integral is also
totalized to zero. -/
noncomputable def pairProbability {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ξ : ℕ → Individual → Ω → ℕ) (I : ℕ → Ω → ℕ) (n : ℕ) (event : ℕ∞ → Prop) : ℝ :=
  (∫ η, pairFraction (population ξ I n η) event ∂P) /
    P.real {η | 1 < (population ξ I n η).card}

/-- The raw real integral `∫ j, j² ∂p`, minus one. For a critical probability law `p` with
mean one and finite second moment, this is the offspring variance `σ²`. Without integrability
the integral is totalized to zero, so this expression is `-1`, not an infinite variance. -/
noncomputable def offspringVariance (p : Measure ℕ) : ℝ :=
  (∫ j : ℕ, (j : ℝ) ^ 2 ∂p) - 1

/-- The raw real integral `∫ j, j ∂b`. For a probability law `b` with finite first moment,
this is the immigration mean `β`; arbitrary measures need not be normalized. A nonintegrable
real integral is totalized to zero. -/
noncomputable def immigrationMean (b : Measure ℕ) : ℝ := ∫ j : ℕ, (j : ℝ) ∂b

/-- The raw quotient `2 * immigrationMean b / offspringVariance p`, with real division
returning zero at a zero denominator. Under the source's Assumption 1 (critical probability
offspring law, `0 < p₀ + p₁ < 1`, finite second moment; probability immigration law,
`b₀ < 1`, finite first moment), `σ² > 0`, `β > 0`, and this is the parameter `γ = 2β/σ² > 0`. -/
noncomputable def immigrationRatio (p b : Measure ℕ) : ℝ :=
  2 * immigrationMean b / offspringVariance p

/-- The measure on the positive half-line with density
`ENNReal.ofReal (γ / r * exp (-(2 * r / sigmaSq)))` against Lebesgue measure, and zero outside
that half-line. Thus the implemented density is the nonnegative part of the displayed real
expression. For `sigmaSq > 0` and `γ ≥ 0` it is `γ exp(-2r/sigmaSq)/r dr`; for `γ < 0` the
measure is zero. Real division is totalized also at `sigmaSq = 0`. In the source model both
parameters are positive: the intensity is sigma-finite but its total mass is infinite. -/
noncomputable def familyIntensity (sigmaSq γ : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Ioi 0)).withDensity
    (fun r => ENNReal.ofReal (γ / r * Real.exp (-(2 * r / sigmaSq))))

/-- A Poisson random measure on the positive half-line, specified by an a.e. measurable
measure-valued map supported there and a sigma-finite intensity restricted to that half-line.
Every finite-intensity measurable subset has a natural-number-valued Poisson count, and
disjoint such sets have jointly independent counts. Sigma-finiteness gives a countable cover
by finite-intensity sets, preventing untested infinite-intensity regions from carrying
arbitrary non-counting mass. Neither the total intensity nor the total number of atoms is
required to be finite. The probability-law interpretation assumes `Q` is a probability measure. -/
def IsFamilyPoissonMeasure {Θ : Type*} [MeasurableSpace Θ] (Q : Measure Θ)
    (W : Θ → Measure ℝ) (ν : Measure ℝ) : Prop :=
  SigmaFinite (ν.restrict (Set.Ioi 0)) ∧
  AEMeasurable W Q ∧
  (∀ᵐ θ ∂Q, W θ (Set.Ioi (0 : ℝ)).compl = 0) ∧
  (∀ s : Set ℝ, MeasurableSet s → s ⊆ Set.Ioi 0 → ν s < ⊤ →
    HasLaw (fun θ => W θ s)
      (Measure.map (fun j : ℕ => (j : ℝ≥0∞))
        (poissonMeasure ⟨(ν s).toReal, ENNReal.toReal_nonneg⟩)) Q) ∧
  (∀ m : ℕ, ∀ s : Fin m → Set ℝ,
    (∀ i, MeasurableSet (s i) ∧ s i ⊆ Set.Ioi 0 ∧ ν (s i) < ⊤) →
    Pairwise (fun i j => Disjoint (s i) (s j)) →
    iIndepFun (fun i θ => W θ (s i)) Q)

/-- The raw measure functional `(∫ r, r² ∂μ) / (∫ r, r ∂μ)²`, defined for any measure `μ`.
For a realized counting measure of positive family sizes with finite first and second size
sums and positive first sum, it is the sum of squared family shares. Arbitrary measures need
not give a ratio in `[0,1]`. Nonintegrable real integrals and division by zero are totalized
to zero. The coalescence theorem applies it to a Poisson random measure of the stated intensity. -/
noncomputable def poissonFamilyRatio (μ : Measure ℝ) : ℝ :=
  (∫ r : ℝ, r ^ 2 ∂μ) / (∫ r : ℝ, r ∂μ) ^ 2

/-- The raw `Q`-integral of
`((∑ i < j, (ω i θ)²) + ∫ r, r² ∂μ) / ((∑ i < j, ω i θ) + ∫ r, r ∂μ)²`, with `j` and `μ`
fixed. Index zero denotes the source's first exponential variable. For a probability law `Q`
and i.i.d. exponential `ω i` of positive rate, this is the source's expectation `φ(j, μ)`
whenever the integrals make sense; the theorem uses rate `2/σ²` and realized Poisson family
measures. The definition imposes none of these laws, independence, or measurability conditions.
Nonintegrable real integrals and division by zero are totalized to zero. -/
noncomputable def phi {Θ : Type*} [MeasurableSpace Θ] (Q : Measure Θ)
    (ω : ℕ → Θ → ℝ) (j : ℕ) (μ : Measure ℝ) : ℝ :=
  ∫ θ, ((∑ i ∈ Finset.range j, (ω i θ) ^ 2) + ∫ r : ℝ, r ^ 2 ∂μ) /
    ((∑ i ∈ Finset.range j, ω i θ) + ∫ r : ℝ, r ∂μ) ^ 2 ∂Q

/-- Generation in which the immigrant founder arrived. -/
add_decl_doc Individual.arrival

/-- Index distinguishing founders that arrived in the same generation. -/
add_decl_doc Individual.immigrant

/-- Child indices from the immigrant founder to this individual, in chronological order. -/
add_decl_doc Individual.lineage

end Model

@[expose] public section Families

/-! ## Families at a generation cut -/

/-- Ancestor in generation `k`, or the founder if immigration occurred after `k`.
For an individual already born before `k`, this returns the individual itself. -/
def cutAncestor (k : ℕ) (a : Individual) : Individual :=
  ⟨a.arrival, a.immigrant, a.lineage.take (k - a.arrival)⟩

private theorem mem_ancestors_iff {x a : Individual} : x ∈ ancestors a ↔
    ∃ j ≤ a.lineage.length, x = ⟨a.arrival, a.immigrant, a.lineage.take j⟩ := by
  simp only [ancestors, Finset.mem_image, Finset.mem_range, Nat.lt_succ_iff, eq_comm]

private theorem cutAncestor_mem (k : ℕ) (a : Individual) : cutAncestor k a ∈ ancestors a := by
  refine mem_ancestors_iff.mpr ⟨min (k - a.arrival) a.lineage.length, Nat.min_le_right .., ?_⟩
  by_cases h : k - a.arrival ≤ a.lineage.length
  · simp [cutAncestor, min_eq_left h]
  · simp [cutAncestor, min_eq_right (le_of_not_ge h), List.take_of_length_le (le_of_not_ge h)]

/-- The population recursion only produces individuals born in the selected generation. -/
theorem birthGeneration_of_mem_population {Ω : Type*} (ξ : ℕ → Individual → Ω → ℕ)
    (I : ℕ → Ω → ℕ) (n : ℕ) (η : Ω) {a : Individual} (h : a ∈ population ξ I n η) :
    birthGeneration a = n := by
  induction n generalizing a with
  | zero =>
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
    rfl
  | succ n ih =>
    rcases Finset.mem_union.mp h with hc | hm
    · obtain ⟨b, hb, hchild⟩ := Finset.mem_biUnion.mp hc
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hchild
      simpa [birthGeneration, Nat.add_assoc] using
        (show b.arrival + b.lineage.length + 1 = n + 1 from congrArg Nat.succ (ih hb))
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hm
      rfl

private theorem generation_le_of_ancestor {x a : Individual} (hx : x ∈ ancestors a) :
    birthGeneration x ≤ birthGeneration a := by
  obtain ⟨j, hj, rfl⟩ := mem_ancestors_iff.mp hx
  simp [birthGeneration, hj]

private theorem eq_of_ancestor_of_generation {x a : Individual} (hx : x ∈ ancestors a)
    (he : birthGeneration x = birthGeneration a) : x = a := by
  obtain ⟨j, hj, rfl⟩ := mem_ancestors_iff.mp hx
  simp only [birthGeneration, List.length_take, Nat.min_eq_left hj, Nat.add_left_cancel_iff] at he
  simp [he]

private theorem cutAncestor_of_ancestor {x a : Individual} (hx : x ∈ ancestors a) {k : ℕ}
    (hk : k ≤ birthGeneration x) : cutAncestor k x = cutAncestor k a := by
  obtain ⟨j, hj, rfl⟩ := mem_ancestors_iff.mp hx
  simp only [birthGeneration, List.length_take, Nat.min_eq_left hj] at hk
  simp [cutAncestor, List.take_take, Nat.min_eq_left (show k - a.arrival ≤ j by omega)]

private theorem cutAncestor_generation {a : Individual} {k : ℕ} (hk : k ≤ birthGeneration a) :
    k ≤ birthGeneration (cutAncestor k a) := by
  simp only [birthGeneration, cutAncestor, List.length_take] at *
  omega

private theorem common_pair (a b : Individual) : coalescenceGeneration {a, b} =
    if (ancestors a ∩ ancestors b).Nonempty then
      (((ancestors a ∩ ancestors b).sup birthGeneration : ℕ) : ℕ∞) else ⊤ := by
  classical
  have hc : (({a, b} : Finset Individual).biUnion ancestors).filter
      (fun x => ∀ y ∈ ({a, b} : Finset Individual), x ∈ ancestors y) =
        ancestors a ∩ ancestors b := by
    ext x
    simp
    tauto
  simp only [coalescenceGeneration, hc]

/-- Distinct contemporaries coalesce between `k` (inclusive) and their birth (exclusive)
exactly when they have the same family label at the cut. This includes families of immigrants
who arrived strictly after `k`. -/
theorem coalescenceGeneration_pair_iff_cut {k n : ℕ} (hk : k ≤ n) {a b : Individual}
    (ha : birthGeneration a = n) (hb : birthGeneration b = n) (hab : a ≠ b) :
    ((k : ℕ∞) ≤ coalescenceGeneration {a, b} ∧ coalescenceGeneration {a, b} < (n : ℕ∞)) ↔
      cutAncestor k a = cutAncestor k b := by
  classical
  rw [common_pair]
  let C := ancestors a ∩ ancestors b
  by_cases h : C.Nonempty
  · rw [ite_eq_left h]
    obtain ⟨x, hx, hmax⟩ := Finset.exists_mem_eq_sup C h birthGeneration
    obtain ⟨hxa, hxb⟩ := Finset.mem_inter.mp hx
    have hlt : birthGeneration x < n := by
      have hle := (generation_le_of_ancestor hxa).trans_eq ha
      refine lt_of_le_of_ne hle fun he => hab ?_
      exact (eq_of_ancestor_of_generation hxa (he.trans ha.symm)).symm.trans
        (eq_of_ancestor_of_generation hxb (he.trans hb.symm))
    change ((k : ℕ∞) ≤ (C.sup birthGeneration : ℕ) ∧ ((C.sup birthGeneration : ℕ) : ℕ∞) < n) ↔ _
    simp only [ENat.natCast_le_natCast, ENat.natCast_lt_natCast]
    constructor
    · intro ⟨hlo, _⟩
      rw [hmax] at hlo
      exact (cutAncestor_of_ancestor hxa hlo).symm.trans (cutAncestor_of_ancestor hxb hlo)
    · intro he
      have hc : cutAncestor k a ∈ C := Finset.mem_inter.mpr
        ⟨cutAncestor_mem k a, he ▸ cutAncestor_mem k b⟩
      exact ⟨(cutAncestor_generation (hk.trans_eq ha.symm)).trans (Finset.le_sup hc), hmax ▸ hlt⟩
  · rw [ite_eq_right h]
    simp only [not_top_lt, and_false, false_iff]
    intro he
    exact h ⟨cutAncestor k a, Finset.mem_inter.mpr ⟨cutAncestor_mem k a, he ▸ cutAncestor_mem k b⟩⟩

private theorem card_pairs_same_label {α β : Type*} [DecidableEq β]
    (G : Finset α) (key : α → β) :
    (G.offDiag.filter (fun z => key z.1 = key z.2)).card =
      ∑ x ∈ G.image key, (G.filter (fun a => key a = x)).offDiag.card := by
  classical
  let S := G.offDiag.filter (fun z => key z.1 = key z.2)
  have hm : ∀ z ∈ S, key z.1 ∈ G.image key := fun z hz =>
    Finset.mem_image_of_mem _ (Finset.mem_offDiag.mp (Finset.mem_filter.mp hz).1).1
  rw [show (G.offDiag.filter fun z => key z.1 = key z.2) = S from rfl,
    Finset.card_eq_sum_card_fiberwise hm]
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  ext z
  simp only [S, Finset.mem_filter, Finset.mem_offDiag]
  grind

/-- Exact fraction of ordered pairs from the same family at `k`. The contribution of a
family of size `m` is `m * (m - 1)`, counting pairs without replacement. -/
theorem pairFraction_eq_sum_families (G : Finset Individual) {k n : ℕ} (hk : k ≤ n)
    (hG : ∀ a ∈ G, birthGeneration a = n) :
    pairFraction G (fun x => (k : ℕ∞) ≤ x ∧ x < (n : ℕ∞)) =
      (∑ c ∈ G.image (cutAncestor k), (let m := (G.filter (fun a => cutAncestor k a = c)).card;
        m * (m - 1)) : ℕ) / (G.card * (G.card - 1) : ℕ) := by
  classical
  have hp : (G.product G).filter (fun z => z.1 ≠ z.2) = G.offDiag := by
    ext z
    simp [Finset.mem_offDiag, and_assoc]
  have he : (G.offDiag.filter (fun z => (k : ℕ∞) ≤ coalescenceGeneration {z.1, z.2} ∧
      coalescenceGeneration {z.1, z.2} < n)) =
      G.offDiag.filter (fun z => cutAncestor k z.1 = cutAncestor k z.2) := by
    apply Finset.filter_congr
    intro z hz
    obtain ⟨ha, hb, hab⟩ := Finset.mem_offDiag.mp hz
    exact coalescenceGeneration_pair_iff_cut hk (hG _ ha) (hG _ hb) hab
  simp only [pairFraction, hp, he, card_pairs_same_label, Finset.offDiag_card, Nat.mul_sub,
    Nat.mul_one]

/-- Every pair fraction is in the unit interval, including for sets of size zero or one. -/
public theorem pairFraction_bounds (G : Finset Individual) (e : ℕ∞ → Prop) :
    0 ≤ pairFraction G e ∧ pairFraction G e ≤ 1 := by
  classical
  unfold pairFraction
  exact ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    div_le_one_of_le₀ (Nat.cast_le.mpr (Finset.card_filter_le ..)) (Nat.cast_nonneg _)⟩

/-- Sampling with replacement can change the coalescence fraction by at most `1 / G.card`,
uniformly in the cut. The bound also holds for singleton and empty populations. -/
public theorem abs_pairFraction_sub_shares_le (G : Finset Individual) {k n : ℕ} (hk : k ≤ n)
    (hG : ∀ a ∈ G, birthGeneration a = n) :
    |pairFraction G (fun x => (k : ℕ∞) ≤ x ∧ x < (n : ℕ∞)) -
      (∑ c ∈ G.image (cutAncestor k), ((G.filter (fun a => cutAncestor k a = c)).card : ℝ) ^ 2) /
        (G.card : ℝ) ^ 2| ≤ 1 / G.card := by
  classical
  let K := G.image (cutAncestor k)
  let m (c : Individual) := (G.filter (fun a => cutAncestor k a = c)).card
  let Z := G.card
  let H := ∑ c ∈ K, m c * (m c - 1)
  have hs : Z = ∑ c ∈ K, m c := Finset.card_eq_sum_card_fiberwise
    (fun a ha => Finset.mem_image_of_mem (cutAncestor k) ha)
  have he : H + Z = ∑ c ∈ K, (m c) ^ 2 := by
    change (∑ c ∈ K, m c * (m c - 1)) + Z = _
    rw [hs, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    cases m c with
    | zero => simp
    | succ j => simp; ring
  have hre : (H : ℝ) + Z = ∑ c ∈ K, (m c : ℝ) ^ 2 := by exact_mod_cast he
  let e (x : ℕ∞) := (k : ℕ∞) ≤ x ∧ x < (n : ℕ∞)
  have hpr := pairFraction_bounds G e
  have hrep : pairFraction G e = (H : ℝ) / ((Z * (Z - 1) : ℕ) : ℝ) :=
    pairFraction_eq_sum_families _ hk hG
  change |pairFraction G e - (∑ c ∈ K, (m c : ℝ) ^ 2) / (Z : ℝ) ^ 2| ≤ 1 / Z
  rw [← hre]
  rcases Nat.eq_zero_or_pos Z with hZ | hZ
  · simp [hrep, hZ]
  · have hz : (Z : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hZ.ne'
    have hh : (H : ℝ) = pairFraction G e * (Z : ℝ) * ((Z : ℝ) - 1) := by
      by_cases h1 : Z = 1
      · have hle : H ≤ Z * (Z - 1) := by
          have hsq := Finset.sum_sq_le_sq_sum_of_nonneg (s := K) (f := m) (fun _ _ => Nat.zero_le _)
          rw [← hs, ← he, h1] at hsq
          simp [h1] at *
          omega
        simp [h1] at hle
        simp [h1, hle]
      · rw [hrep, Nat.cast_mul, Nat.cast_sub hZ, Nat.cast_one]
        field_simp [hz, sub_ne_zero.mpr (by exact_mod_cast h1 : (Z : ℝ) ≠ 1)]
    rw [hh, show pairFraction G e - (pairFraction G e * (Z : ℝ) * (Z - 1) + Z) / (Z : ℝ) ^ 2 =
      (pairFraction G e - 1) / Z by field_simp; ring, abs_div, abs_of_nonpos (sub_nonpos.mpr hpr.2),
      Nat.abs_cast]
    exact div_le_div_of_nonneg_right (by linarith [hpr.1]) (Nat.cast_nonneg _)

/-- For distinct contemporaries a finite common ancestor is strictly older than either tip. -/
public theorem pairFraction_finite_eq_cut_zero (G : Finset Individual) (n : ℕ)
    (hG : ∀ a ∈ G, birthGeneration a = n) : pairFraction G (· < ⊤) =
      pairFraction G (fun x => ((0 : ℕ) : ℕ∞) ≤ x ∧ x < (n : ℕ∞)) := by
  classical
  simp only [pairFraction]
  congr 3
  apply Finset.filter_congr
  intro z hz
  obtain ⟨hm, hne⟩ := Finset.mem_filter.mp hz
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hm
  have hroot : coalescenceGeneration {z.1, z.2} < ⊤ → cutAncestor 0 z.1 = cutAncestor 0 z.2 := by
    rw [common_pair]
    split
    · rename_i h
      obtain ⟨x, hx⟩ := h
      obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hx
      exact fun _ => (cutAncestor_of_ancestor h1 (Nat.zero_le _)).symm.trans
        (cutAncestor_of_ancestor h2 (Nat.zero_le _))
    · exact fun h => (lt_irrefl _ h).elim
  exact ⟨fun h => (coalescenceGeneration_pair_iff_cut (Nat.zero_le n) (hG _ ha) (hG _ hb) hne).2
    (hroot h), fun h => h.2.trans_le le_top⟩

end Families

section MarkedPopulation

/-! ## Generating functions by immigration generation -/

open MathlibExt.Probability MathlibExt.Probability.GaltonWatson
open MeasureTheory ProbabilityTheory Set Filter

/-- A founder and a finite sequence of child indices form a countable label space. -/
public instance countableIndividual : Countable Individual :=
  Function.Injective.countable (f := fun a : Individual => (a.arrival, a.immigrant, a.lineage))
    (by rintro ⟨a, b, c⟩ ⟨d, e, f⟩ h; simpa using h)

/-- Immigration and potential offspring as one jointly indexed family. -/
@[expose] public def countInputs {Ω : Type*} (ξ : ℕ → Individual → Ω → ℕ) (I : ℕ → Ω → ℕ)
    (j : ℕ ⊕ (ℕ × Individual)) : Ω → ℕ :=
  match j with | .inl n => I n | .inr (n, a) => ξ n a

private abbrev J := ℕ ⊕ (ℕ × Individual)
private abbrev pop {Ω : Type*} (X : J → Ω → ℕ) :=
  population (fun n a => X (.inr (n, a))) (fun n => X (.inl n))

private def time : J → ℕ := Sum.elim id (fun x => x.1 + 1)

private theorem pop_congr {Ω Ω' : Type*} {X : J → Ω → ℕ} {Y : J → Ω' → ℕ} (n : ℕ) (x : Ω)
    (y : Ω') (h : ∀ i, time i ≤ n → X i x = Y i y) : pop X n x = pop Y n y := by
  induction n with
  | zero => exact congrArg (immigrants 0) (h (.inl 0) le_rfl)
  | succ n ih =>
    change (pop X n x).biUnion (fun a => children a (X (.inr (n, a)) x)) ∪
      immigrants (n + 1) (X (.inl (n + 1)) x) = (pop Y n y).biUnion
        (fun a => children a (Y (.inr (n, a)) y)) ∪ immigrants (n + 1) (Y (.inl (n + 1)) y)
    rw [show pop X n x = pop Y n y from ih (fun i hi => h i (Nat.le_succ_of_le hi)),
      h (.inl (n + 1)) le_rfl]
    congr 1
    apply Finset.biUnion_congr rfl
    intro a _
    rw [h (.inr (n, a)) le_rfl]

private theorem measurable_pop {Ω : Type*} [MeasurableSpace Ω] (X : J → Ω → ℕ)
    (hm : ∀ i, Measurable (X i)) (n : ℕ) : Measurable (pop X n) := by
  induction n with
  | zero => exact measurable_from_nat.comp (hm (.inl 0))
  | succ n ih =>
    change Measurable (fun x => (pop X n x).biUnion (fun a => children a (X (.inr (n, a)) x)) ∪
      immigrants (n + 1) (X (.inl (n + 1)) x))
    apply Measurable.union_finset _ (measurable_from_nat (f := immigrants (n + 1)) |>.comp (hm _))
    apply measurable_finset_iff.2
    intro b
    simp only [Finset.mem_biUnion]
    exact Measurable.exists fun a => ((measurable_finset_mem a).comp ih).and
      ((measurable_from_nat (f := fun j => b ∈ children a j)).comp (hm (.inr (n, a))))

private def past (n : ℕ) : Set J := {i | time i ≤ n}
private abbrev future (n : ℕ) := (past n)ᶜ
private abbrev nextI (n : ℕ) : future n := ⟨.inl (n + 1), Nat.not_succ_le_self n⟩
private abbrev nextX (n : ℕ) (a : Individual) : future n :=
  ⟨.inr (n, a), Nat.not_succ_le_self n⟩

private theorem indep_pop {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (X : J → Ω → ℕ) (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P) (n : ℕ) :
    IndepFun (pop X n) (fun η (i : future n) => X i η) P := by
  classical
  let Y (i : J) (z : past n → ℕ) : ℕ := if h : i ∈ past n then z ⟨i, h⟩ else 0
  have hY (i : J) : Measurable (Y i) := by
    by_cases h : i ∈ past n
    · simpa only [Y, dite_eq_left h] using (measurable_pi_apply (X := fun _ : past n => ℕ) ⟨i, h⟩)
    · simp only [Y, dite_eq_right h]; exact measurable_const
  have he : pop X n = (pop Y n) ∘ (fun η (i : past n) => X i η) := by
    funext η
    apply pop_congr
    exact fun i hi => by simp only [Y, dite_eq_left (show i ∈ past n from hi)]
  rw [he]
  exact (hi.indepFun_set _ _ disjoint_compl_right hm).comp (measurable_pop Y hY n) measurable_id

/-- The time-`k` population is independent of any tuple of later input coordinates: the
immigration indices must be strictly later, while time-`k` offspring have not yet been used. -/
public theorem population_indep_future {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (X : ℕ ⊕ (ℕ × Individual) → Ω → ℕ) (hm : ∀ j, AEMeasurable (X j) P)
    (hi : iIndepFun X P) (k : ℕ) (e : ι → ℕ ⊕ (ℕ × Individual))
    (he : ∀ i, (e i).elim (fun j => k < j) (fun z => k ≤ z.1)) :
    IndepFun (population (fun n a => X (.inr (n, a))) (fun n => X (.inl n)) k)
      (fun x i => X (e i) x) P := by
  let Y (i : J) := (hm i).mk (X i)
  have hY (i : J) : Measurable (Y i) := (hm i).measurable_mk
  have hXY (i : J) : X i =ᵐ[P] Y i := (hm i).ae_eq_mk
  have hy := indep_pop Y hY (hi.congr hXY) k
  have hindex (i : ι) : e i ∈ future k := by
    have hh := he i
    cases h : e i with
    | inl j =>
      change ¬ j ≤ k
      exact not_le_of_gt (by simpa only [h, Sum.elim_inl] using hh)
    | inr ij =>
      change ¬ ij.1 + 1 ≤ k
      simp only [h, Sum.elim_inr] at hh
      omega
  let f (x : future k → ℕ) (i : ι) := x ⟨e i, hindex i⟩
  have hy' : IndepFun (pop Y k) (fun x i => Y (e i) x) P := hy.comp measurable_id
    (show Measurable f by dsimp [f]; fun_prop)
  have ball := ae_all_iff.mpr hXY
  apply hy'.congr
  · exact ball.mono fun x hx => (pop_congr k x x (fun i _ => hx i)).symm
  · exact ball.mono fun x hx => funext (fun i => (hx (e i)).symm)

private abbrev weight (s : ℕ → ℝ) (G : Finset Individual) := ∏ a ∈ G, s a.arrival

private theorem weight_immigrants (s : ℕ → ℝ) (n i : ℕ) : weight s (immigrants n i) = s n ^ i := by
  unfold weight immigrants
  rw [Finset.prod_image]
  · simp
  · intro a _ b _ h
    exact congrArg Individual.immigrant h

private theorem weight_children (s : ℕ → ℝ) (a : Individual) (i : ℕ) :
    weight s (children a i) = s a.arrival ^ i := by
  unfold weight children
  rw [Finset.prod_image]
  · simp
  · intro x _ y _ h
    simpa using congrArg Individual.lineage h

private theorem parent_eq {a b z : Individual} {i j : ℕ}
    (ha : z ∈ children a i) (hb : z ∈ children b j) : a = b := by
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y, _, h⟩ := Finset.mem_image.mp hb
  have hl := congrArg (fun u : Individual => u.lineage.reverse) h
  cases a; cases b
  simp_all

private theorem weight_step (s : ℕ → ℝ) (G : Finset Individual) (y : Individual → ℕ) (n i : ℕ) :
    weight s ((G.biUnion (fun a => children a (y a))) ∪ immigrants n i) =
      (∏ a ∈ G, s a.arrival ^ y a) * s n ^ i := by
  classical
  have hd : Disjoint (G.biUnion fun a => children a (y a)) (immigrants n i) := by
    apply Finset.disjoint_left.mpr
    intro z hz hzi
    obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨l, _, h⟩ := Finset.mem_image.mp hzi
    simpa using congrArg Individual.lineage h
  rw [weight, Finset.prod_union hd, Finset.prod_biUnion]
  · simp only [← weight_immigrants s n i, weight, weight_children]
  · intro a _ b _ hab
    exact Finset.disjoint_left.mpr fun _ ha hb => hab (parent_eq ha hb)

private abbrev factor (n : ℕ) (s : ℕ → ℝ) (G : Finset Individual) (z : future n → ℕ) :=
  (∏ a ∈ G, s a.arrival ^ z (nextX n a)) * s (n + 1) ^ z (nextI n)

private theorem measurable_factor (n : ℕ) (s : ℕ → ℝ) :
    Measurable (fun yz : Finset Individual × (future n → ℕ) => factor n s yz.1 yz.2) := by
  apply measurable_from_prod_countable_right
  intro G
  simp only [factor]
  fun_prop

private theorem factor_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (p b : Measure ℕ) (X : J → Ω → ℕ) (hX : ∀ i, HasLaw (X i) (Sum.elim (fun _ => b)
      (fun _ => p) i) P) (hi : iIndepFun X P) (n : ℕ) (s : ℕ → ℝ) (G : Finset Individual) :
    (∫ x, factor n s G (fun i => X i x) ∂P) = weight (fun j => pgf id p (s j)) G *
      pgf id b (s (n + 1)) := by
  classical
  let ix : Option G → J := fun i => i.elim (.inl (n + 1)) (fun a => .inr (n, a.val))
  let r : Option G → ℝ := fun i => i.elim (s (n + 1)) (fun a => s a.val.arrival)
  have hinj : Function.Injective ix := by
    intro i j h
    cases i <;> cases j <;> simp_all [ix]
  have h := (hi.precomp hinj).integral_fun_prod_comp (f := fun i j => r i ^ j)
    (fun i => (hX (ix i)).aemeasurable) (fun _ => measurable_from_nat.aestronglyMeasurable)
  have he (i : Option G) : (∫ x, r i ^ X (ix i) x ∂P) =
      pgf id (Sum.elim (fun _ => b) (fun _ => p) (ix i)) (r i) :=
    (hX (ix i)).integral_comp (f := fun j => r i ^ j) measurable_from_nat.aestronglyMeasurable
  simp only [he, Fintype.prod_option] at h
  have hG (x : Ω) := Finset.prod_coe_sort G (fun a => s a.arrival ^ X (.inr (n, a)) x)
  have hG' := Finset.prod_coe_sort G (fun a => pgf id p (s a.arrival))
  simpa only [ix, r, factor, weight, Option.elim_none, Option.elim_some, Sum.elim_inl,
    Sum.elim_inr, hG, hG', nextX, nextI, mul_comm] using h

private theorem mean_weight_step {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (p b : Measure ℕ) (X : J → Ω → ℕ)
    (hX : ∀ i, HasLaw (X i) (Sum.elim (fun _ => b) (fun _ => p) i) P)
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P) (n : ℕ) (s : ℕ → ℝ)
    (hs : ∀ j, s j ∈ Icc (0 : ℝ) 1) :
    (∫ x, weight s (pop X (n + 1) x) ∂P) =
      (∫ x, weight (fun j => pgf id p (s j)) (pop X n x) ∂P) * pgf id b (s (n + 1)) := by
  let U := pop X n
  let V (x : Ω) (i : future n) := X i x
  let F (z : Finset Individual × (future n → ℕ)) := factor n s z.1 z.2
  have hU : Measurable U := measurable_pop X hm n
  have hV : Measurable V := measurable_pi_iff.2 fun i => hm i
  have hF : Measurable F := measurable_factor n s
  have hUV := (indep_pop X hm hi n).map_prod_eq_prod_map_map hU.aemeasurable hV.aemeasurable
  have hInt : Integrable F ((P.map U).prod (P.map V)) := by
    have hPU : IsProbabilityMeasure (P.map U) :=
      (Measure.isProbabilityMeasure_map_iff hU.aemeasurable).2 inferInstance
    have hPV : IsProbabilityMeasure (P.map V) :=
      (Measure.isProbabilityMeasure_map_iff hV.aemeasurable).2 inferInstance
    apply Integrable.of_bound hF.aestronglyMeasurable 1
    apply ae_of_all
    rintro ⟨G, z⟩
    have hn (j i : ℕ) : 0 ≤ s j ^ i := pow_nonneg (hs j).1 _
    have hl (j i : ℕ) : s j ^ i ≤ 1 := pow_le_one₀ (hs j).1 (hs j).2
    dsimp [F, factor]
    rw [abs_of_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => hn ..) (hn ..))]
    calc
      _ ≤ 1 * s (n + 1) ^ z (nextI n) := mul_le_mul_of_nonneg_right
        (Finset.prod_le_one₀ (fun _ _ => hn ..) (fun _ _ => hl ..)) (hn ..)
      _ ≤ 1 := by simpa using hl (n + 1) (z (nextI n))
  have hstep (x : Ω) : weight s (pop X (n + 1) x) = F (U x, V x) := weight_step ..
  simp_rw [hstep]
  rw [← integral_map (hU.prodMk hV).aemeasurable hF.aestronglyMeasurable, hUV, integral_prod F hInt]
  have hinner (G : Finset Individual) : (∫ z, F (G, z) ∂P.map V) =
      weight (fun j => pgf id p (s j)) G * pgf id b (s (n + 1)) := by
    rw [integral_map (f := fun z => F (G, z)) hV.aemeasurable
      ((hF.comp measurable_prodMk_left).aestronglyMeasurable)]
    exact factor_mean p b X hX hi n s G
  simp_rw [hinner]
  rw [integral_mul_const, integral_map hU.aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]

private theorem marked_pgf_meas {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (p b : Measure ℕ) [IsProbabilityMeasure p] (X : J → Ω → ℕ)
    (hX : ∀ i, HasLaw (X i) (Sum.elim (fun _ => b) (fun _ => p) i) P)
    (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P) (n : ℕ) (s : ℕ → ℝ)
    (hs : ∀ j, s j ∈ Icc (0 : ℝ) 1) :
    (∫ x, weight s (pop X n x) ∂P) = ∏ j ∈ Finset.range (n + 1),
      pgf id b ((pgf id p)^[n - j] (s j)) := by
  induction n generalizing s with
  | zero =>
    simp only [pop, population, weight_immigrants, Nat.zero_sub, Function.iterate_zero_apply,
      Nat.zero_add, Finset.prod_range_one]
    exact (hX (.inl 0)).integral_comp (f := fun i => s 0 ^ i)
      measurable_from_nat.aestronglyMeasurable
  | succ n ih =>
    rw [mean_weight_step p b X hX hm hi n s hs, ih, Finset.prod_range_succ _ (n + 1)]
    · simp only [Nat.sub_self, Function.iterate_zero_apply]
      congr 1
      apply Finset.prod_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [show n + 1 - j = (n - j) + 1 by omega, Function.iterate_succ_apply]
    · intro j
      simpa using iterate_pgf_mem_Icc p 1 (hs j)

private theorem marked_pgf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (p b : Measure ℕ) [IsProbabilityMeasure p] (X : J → Ω → ℕ)
    (hX : ∀ i, HasLaw (X i) (Sum.elim (fun _ => b) (fun _ => p) i) P)
    (hi : iIndepFun X P) (n : ℕ) (s : ℕ → ℝ) (hs : ∀ j, s j ∈ Icc (0 : ℝ) 1) :
    (∫ x, weight s (pop X n x) ∂P) = ∏ j ∈ Finset.range (n + 1),
      pgf id b ((pgf id p)^[n - j] (s j)) := by
  let Y (i : J) := (hX i).aemeasurable.mk (X i)
  have he (i : J) : X i =ᵐ[P] Y i := (hX i).aemeasurable.ae_eq_mk
  have hpop : pop X n =ᵐ[P] pop Y n := (ae_all_iff.mpr he).mono fun x hx =>
    pop_congr n x x (fun i _ => hx i)
  exact (integral_congr_ae (hpop.fun_comp (weight s))).trans <| marked_pgf_meas p b Y
    (fun i => (hX i).congr (he i).symm) (fun i => (hX i).aemeasurable.measurable_mk)
    (hi.congr he) n s hs

private theorem ae_pop {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (X : J → Ω → ℕ)
    (hm : ∀ i, AEMeasurable (X i) P) (n : ℕ) : AEMeasurable (pop X n) P := by
  let Y (i : J) := (hm i).mk (X i)
  refine ⟨pop Y n, measurable_pop Y (fun i => (hm i).measurable_mk) n, ?_⟩
  exact (ae_all_iff.mpr (fun i => (hm i).ae_eq_mk)).mono fun x hx =>
    pop_congr n x x (fun i _ => hx i)

/-- The labeled populations are almost everywhere measurable as soon as the count variables are.
Only countably many labels must be replaced by measurable versions. -/
public theorem aemeasurable_population {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ξ : ℕ → Individual → Ω → ℕ) (I : ℕ → Ω → ℕ) (hξ : ∀ n a, AEMeasurable (ξ n a) P)
    (hI : ∀ n, AEMeasurable (I n) P) (n : ℕ) : AEMeasurable (population ξ I n) P := by
  let X : J → Ω → ℕ := fun j => match j with | .inl i => I i | .inr (i, a) => ξ i a
  apply ae_pop X _ n
  rintro (i | ⟨i, a⟩)
  · exact hI i
  · exact hξ i a

/-- The probability that no member of generation `n` descends from any immigrant arriving on
one of the dates in `A`. Dates not in `A` contribute no factor. -/
public theorem prob_no_arrivals {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (p b : Measure ℕ) [IsProbabilityMeasure p] [IsProbabilityMeasure b]
    (ξ : ℕ → Individual → Ω → ℕ) (I : ℕ → Ω → ℕ)
    (hξ : ∀ n a, HasLaw (ξ n a) p P) (hI : ∀ n, HasLaw (I n) b P)
    (hind : iIndepFun (β := fun _ : ℕ ⊕ (ℕ × Individual) => ℕ)
      (fun j => match j with | .inl n => I n | .inr (n, a) => ξ n a) P)
    (A : Finset ℕ) (n : ℕ) :
    P.real {η | ∀ a ∈ population ξ I n η, a.arrival ∉ A} =
      ∏ j ∈ (Finset.range (n + 1)).filter (· ∈ A), pgf id b ((law p (n - j)).real {0}) := by
  classical
  let X : J → Ω → ℕ := fun j => match j with | .inl i => I i | .inr (i, a) => ξ i a
  have hX (i : J) : HasLaw (X i) (Sum.elim (fun _ => b) (fun _ => p) i) P := by
    rcases i with i | ⟨i, a⟩
    · exact hI i
    · exact hξ i a
  let s (j : ℕ) : ℝ := if j ∈ A then 0 else 1
  have hs (j : ℕ) : s j ∈ Icc (0 : ℝ) 1 := by by_cases h : j ∈ A <;> simp [s, h]
  let S : Set (Finset Individual) := {G | ∀ a ∈ G, a.arrival ∉ A}
  have hw : weight s = S.indicator 1 := by
    funext G
    by_cases h : G ∈ S
    · rw [indicator_of_mem h]
      exact Finset.prod_eq_one fun a ha => ite_eq_right (h a ha)
    · rw [indicator_of_notMem h]
      change ¬ ∀ a ∈ G, a.arrival ∉ A at h
      push Not at h
      obtain ⟨a, ha, hi⟩ := h
      exact Finset.prod_eq_zero ha (ite_eq_left hi)
  have hpop := ae_pop X (fun i => (hX i).aemeasurable) n
  have hS : MeasurableSet S := (Set.to_countable S).measurableSet
  have h := marked_pgf p b X hX hind n s hs
  change P.real ((pop X n) ⁻¹' S) = _
  rw [← map_measureReal_apply_of_aemeasurable hpop hS, ← integral_indicator_one hS, ← hw,
    integral_map hpop (measurable_of_countable _).aestronglyMeasurable, h, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro j _
  by_cases hj : j ∈ A
  · simp [s, hj, law_real_zero]
  · have he : Function.IsFixedPt (pgf id p) 1 := pgf_one _ _
    have he' : (pgf id p)^[n - j] 1 = 1 := he.iterate _
    simp [s, hj, he']

/-- Generating function of the entire population at an arbitrary finite generation. The
factors are indexed by the ages of the immigrant cohorts, including the age-zero cohort. -/
public theorem population_generating_function {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (p b : Measure ℕ) [IsProbabilityMeasure p]
    (ξ : ℕ → Individual → Ω → ℕ) (I : ℕ → Ω → ℕ)
    (hξ : ∀ n a, HasLaw (ξ n a) p P) (hI : ∀ n, HasLaw (I n) b P)
    (hind : iIndepFun (β := fun _ : ℕ ⊕ (ℕ × Individual) => ℕ)
      (fun j => match j with | .inl n => I n | .inr (n, a) => ξ n a) P)
    (n : ℕ) {z : ℝ} (hz : z ∈ Icc 0 1) :
    (∫ η, z ^ (population ξ I n η).card ∂P) =
      ∏ j ∈ Finset.range (n + 1), pgf id b ((pgf id p)^[j] z) := by
  let X : J → Ω → ℕ := fun j => match j with | .inl i => I i | .inr (i, a) => ξ i a
  have hX (i : J) : HasLaw (X i) (Sum.elim (fun _ => b) (fun _ => p) i) P := by
    rcases i with i | ⟨i, a⟩
    · exact hI i
    · exact hξ i a
  have h := marked_pgf p b X hX hind n (fun _ => z) (fun _ => hz)
  simp only [weight, Finset.prod_const] at h
  refine h.trans ?_
  simpa only [Nat.add_sub_cancel] using
    Finset.prod_range_reflect (fun j => pgf id b ((pgf id p)^[j] z)) (n + 1)

end MarkedPopulation

@[expose] public section Subtrees

/-! ## Descendants of the individual families at a cut -/

open Finset

/-- Append a relative path to an individual, retaining both parts of its founder label. -/
def Individual.extend (a : Individual) (q : List ℕ) : Individual :=
  ⟨a.arrival, a.immigrant, a.lineage ++ q⟩

private theorem extend_inj (a : Individual) : Function.Injective a.extend := by
  intro q r h
  simpa [Individual.extend] using congrArg Individual.lineage h

/-- The offspring array below a fixed root, using absolute generations and path labels. -/
def treeBelow {Ω : Type*} (ξ : ℕ → Individual → Ω → ℕ) (a : Individual) (x : Ω) (q : List ℕ) :=
  ξ (birthGeneration a + q.length) (a.extend q) x

/-- Descendants of one root at a prescribed depth, with their full population labels. -/
def subtreeGeneration {Ω : Type*} (ξ : ℕ → Individual → Ω → ℕ) (a : Individual) (h : ℕ) (x : Ω) :=
  (treePaths (treeBelow ξ a x) h).image a.extend

private theorem subtree_zero {Ω : Type*} (ξ : ℕ → Individual → Ω → ℕ) (a : Individual) (x : Ω) :
    subtreeGeneration ξ a 0 x = {a} := by simp [subtreeGeneration, treePaths, Individual.extend]

private theorem subtree_step {Ω : Type*} (ξ : ℕ → Individual → Ω → ℕ) (a : Individual) (m : ℕ)
    (x : Ω) : subtreeGeneration ξ a (m + 1) x = (subtreeGeneration ξ a m x).biUnion
      fun b => children b (ξ (birthGeneration a + m) b x) := by
  ext b
  simp only [subtreeGeneration, paths_step, mem_image, mem_biUnion, children, mem_range]
  constructor
  · rintro ⟨q, ⟨r, hr, j, hj, rfl⟩, rfl⟩
    refine ⟨a.extend r, ⟨r, hr, rfl⟩, j, ?_, ?_⟩
    · simpa only [treeBelow, path_len hr] using hj
    · simp [Individual.extend, List.append_assoc]
  · rintro ⟨b, ⟨r, hr, rfl⟩, j, hj, rfl⟩
    exact ⟨r ++ [j], ⟨r, hr, j, by simpa only [treeBelow, path_len hr] using hj, rfl⟩,
      by simp [Individual.extend, List.append_assoc]⟩

/-- A possible root at the cut is a generation-`k` individual or a later immigrant. -/
def IsCutRoot (k : ℕ) (c : Individual) : Prop :=
    birthGeneration c = k ∨ k < c.arrival ∧ c.lineage = []

/-- Every descendant of a possible root belongs to that same family at the cut. -/
public theorem cutAncestor_extend {k : ℕ} {c : Individual} (hc : IsCutRoot k c) (q : List ℕ) :
    cutAncestor k (c.extend q) = c := by
  rcases c with ⟨d, i, l⟩
  rcases hc with h | ⟨hd, hl⟩
  · change d + l.length = k at h
    subst k
    simp [cutAncestor, Individual.extend]
  · change l = [] at hl
    subst l
    simp [cutAncestor, Individual.extend, Nat.sub_eq_zero_of_le hd.le]

/-- Starting individuals at the cut, together with all later immigrant founders up through
`k + m`. A root remains in the roster even if its descendants die out. -/
def cutRoster (G : Finset Individual) (b : ℕ → ℕ) (k : ℕ) : ℕ → Finset Individual
  | 0 => G
  | m + 1 => cutRoster G b k m ∪ immigrants (k + m + 1) (b (k + m + 1))

private theorem immigrant_birth {j n : ℕ} {c : Individual} (h : c ∈ immigrants j n) :
    birthGeneration c = j ∧ c.arrival = j ∧ c.lineage = [] := by
  obtain ⟨i, _, rfl⟩ := mem_image.mp h
  exact ⟨rfl, rfl, rfl⟩

/-- The root's subtree coordinates start after the cut and its generation is not later than
the generation being sampled. -/
public theorem cutRoster_valid {G : Finset Individual} {b : ℕ → ℕ} {k m : ℕ}
    (hG : ∀ a ∈ G, birthGeneration a = k) {c : Individual} (h : c ∈ cutRoster G b k m) :
    IsCutRoot k c ∧ k ≤ birthGeneration c ∧ birthGeneration c ≤ k + m := by
  induction m with
  | zero => exact ⟨Or.inl (hG _ h), (hG _ h).ge, (hG _ h).le⟩
  | succ m ih =>
    rcases mem_union.mp h with h | h
    · obtain ⟨h1, h2, h3⟩ := ih h; exact ⟨h1, h2, by omega⟩
    · obtain ⟨he, ha, hl⟩ := immigrant_birth h
      exact ⟨Or.inr ⟨by omega, hl⟩, by omega, by omega⟩

variable {Ω : Type*} (ξ : ℕ → Individual → Ω → ℕ) (I : ℕ → Ω → ℕ)

/-- Pathwise decomposition over a generation cut, without any probability hypotheses. -/
public theorem population_eq_subtrees (k m : ℕ) (x : Ω) :
    population ξ I (k + m) x = (cutRoster (population ξ I k x) (fun j => I j x) k m).biUnion
      (fun c => subtreeGeneration ξ c (k + m - birthGeneration c) x) := by
  let G := population ξ I k x
  let b (j : ℕ) := I j x
  have hG (c) (hc : c ∈ G) := birthGeneration_of_mem_population ξ I k x hc
  induction m with
  | zero =>
    change G = G.biUnion _
    symm
    rw [← biUnion_singleton_eq_self (s := G)]
    conv_lhs => rw [biUnion_singleton_eq_self]
    apply biUnion_congr rfl
    exact fun c hc => by simp only [Nat.add_zero, hG c hc, Nat.sub_self, subtree_zero]
  | succ m ih =>
    change (population ξ I (k + m) x).biUnion (fun c => children c (ξ (k + m) c x)) ∪
      immigrants (k + m + 1) (b (k + m + 1)) = (cutRoster G b k m ∪ immigrants
        (k + m + 1) (b (k + m + 1))).biUnion _
    rw [ih, biUnion_biUnion, union_biUnion]
    congr 1
    · apply biUnion_congr rfl
      intro c hc
      have hle := (cutRoster_valid hG hc).2.2
      rw [show k + (m + 1) - birthGeneration c = (k + m - birthGeneration c) + 1 by omega,
        subtree_step,
        show birthGeneration c + (k + m - birthGeneration c) = k + m by omega]
    · symm
      trans (immigrants (k + m + 1) (b (k + m + 1))).biUnion singleton
      · apply biUnion_congr rfl
        intro c hc
        rw [(immigrant_birth hc).1, show k + (m + 1) - (k + m + 1) = 0 by omega, subtree_zero]
      · exact biUnion_singleton_eq_self

/-- The fiber of a roster label is exactly its descendant subtree; no other root can
contribute an individual to that fiber. -/
public theorem cut_filter_eq_subtree (k m : ℕ) (x : Ω) {c : Individual}
    (hc : c ∈ cutRoster (population ξ I k x) (fun j => I j x) k m) :
    (population ξ I (k + m) x).filter (fun a => cutAncestor k a = c) =
      subtreeGeneration ξ c (k + m - birthGeneration c) x := by
  let G := population ξ I k x
  let R := cutRoster G (fun j => I j x) k m
  let D (c : Individual) := subtreeGeneration ξ c (k + m - birthGeneration c) x
  have hroot (i : Individual) (hi : i ∈ R) (z : Individual) (hz : z ∈ D i) : cutAncestor k z =
    i := by
    obtain ⟨q, _, rfl⟩ := mem_image.mp hz
    exact cutAncestor_extend (cutRoster_valid (fun a ha =>
      birthGeneration_of_mem_population ξ I k x ha) hi).1 q
  rw [population_eq_subtrees]
  change (R.biUnion D).filter (fun a => cutAncestor k a = c) = D c
  ext z
  simp only [mem_filter, mem_biUnion]
  constructor
  · rintro ⟨⟨i, hi, hz⟩, he⟩
    exact ((hroot i hi z hz).symm.trans he) ▸ hz
  · intro hz
    exact ⟨⟨c, hc, hz⟩, hroot c hc z hz⟩

/-- The sum of any function of family size that vanishes at zero may be taken over the cut
roster, replacing surviving family sizes by single-tree generation sizes. -/
public theorem sum_family_fibers (k m : ℕ) (x : Ω) (g : ℕ → ℝ) (hg : g 0 = 0) :
    let G := population ξ I (k + m) x
    (∑ c ∈ G.image (cutAncestor k), g (G.filter (fun a => cutAncestor k a = c)).card) =
      ∑ c ∈ cutRoster (population ξ I k x) (fun j => I j x) k m,
        g (treeSize (treeBelow ξ c x) (k + m - birthGeneration c)) := by
  intro G
  let R := cutRoster (population ξ I k x) (fun j => I j x) k m
  have hsub : G.image (cutAncestor k) ⊆ R := by
    intro c hc
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hc
    change a ∈ population ξ I (k + m) x at ha
    rw [population_eq_subtrees] at ha
    obtain ⟨r, hr, hra⟩ := mem_biUnion.mp ha
    obtain ⟨q, _, rfl⟩ := mem_image.mp hra
    rw [cutAncestor_extend (cutRoster_valid (fun z hz =>
      birthGeneration_of_mem_population ξ I k x hz) hr).1]
    exact hr
  rw [sum_subset hsub]
  · apply sum_congr rfl
    intro c hc
    rw [show G.filter (fun a => cutAncestor k a = c) = _ from cut_filter_eq_subtree ξ I k m x hc]
    unfold subtreeGeneration treeSize
    rw [card_image_of_injective _ (extend_inj c)]
  · intro c _ hnot
    have he : G.filter (fun a => cutAncestor k a = c) = ∅ := by
      apply filter_eq_empty_iff.mpr
      exact fun a ha he => hnot (mem_image.mpr ⟨a, ha, he⟩)
    simp [he, hg]

end Subtrees

section CutInputs

/-! ## Independence across a cut in the labeled tree -/

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter Set

/-- Labels eligible to start an independent family at a given cut, whether present or not. -/
public abbrev CutLabel (k : ℕ) := {c : Individual // IsCutRoot k c}

private abbrev CutInputIndex := ℕ ⊕ (ℕ × Individual)
private abbrev treeIndex (k : ℕ) (w : Σ _ : CutLabel k, List ℕ) : CutInputIndex :=
  .inr (birthGeneration w.1.val + w.2.length, w.1.val.extend w.2)

private theorem treeIndex_injective (k : ℕ) : Function.Injective (treeIndex k) := by
  rintro ⟨c, q⟩ ⟨d, r⟩ he
  have hab : c.val.extend q = d.val.extend r := congrArg Prod.snd (Sum.inr.inj he)
  have hkey := congrArg (cutAncestor k) hab
  rw [cutAncestor_extend c.prop, cutAncestor_extend d.prop] at hkey
  have hroot : c = d := Subtype.ext hkey
  subst d
  have hqr : q = r := by simpa [Individual.extend] using congrArg Individual.lineage hab
  subst r; rfl

/-- Joint law of the actual cut population, the next `m` immigration counts, and the entire
array of potential descendant trees. The tree product is independent of the roster even
when the process can be empty. -/
public theorem hasLaw_cut_inputs {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (p b : Measure ℕ) [IsProbabilityMeasure p]
    (ξ : ℕ → Individual → Ω → ℕ) (I : ℕ → Ω → ℕ)
    (hξ : ∀ n a, HasLaw (ξ n a) p P) (hI : ∀ n, HasLaw (I n) b P)
    (hi : iIndepFun (β := fun _ : ℕ ⊕ (ℕ × Individual) => ℕ)
      (fun j => match j with | .inl n => I n | .inr (n, a) => ξ n a) P) (k m : ℕ) :
    HasLaw (fun x => (population ξ I k x, (fun i : Fin m => I (k + i + 1) x),
      fun c : CutLabel k => treeBelow ξ c.val x))
      ((P.map (population ξ I k)).prod ((Measure.pi fun _ : Fin m => b).prod
        (infinitePi fun _ : CutLabel k => treeLaw p))) P := by
  let X : CutInputIndex → Ω → ℕ := fun j => match j with | .inl n => I n | .inr (n, a) => ξ n a
  have hX (j : CutInputIndex) : AEMeasurable (X j) P := by
    rcases j with j | ⟨n, a⟩
    · exact (hI j).aemeasurable
    · exact (hξ n a).aemeasurable
  let G := population ξ I k
  let V (x : Ω) (i : Fin m) := I (k + i + 1) x
  let T (x : Ω) (c : CutLabel k) := treeBelow ξ c.val x
  let e (i : Fin m) : CutInputIndex := .inl (k + i + 1)
  have he : Function.Injective e := by
    intro i j h
    have he := Sum.inl.inj h
    exact Fin.ext (by omega)
  change iIndepFun X P at hi
  have hV : HasLaw V (Measure.pi fun _ : Fin m => b) P :=
    (hi.precomp he).hasLaw_pi (fun i => hI (k + i + 1))
  have hT : HasLaw T (infinitePi fun _ : CutLabel k => treeLaw p) P :=
    independent_tree_blocks (X := X) hi (treeIndex k) (treeIndex_injective k) (fun w => hξ ..)
  have hVT : IndepFun V T P := by
    let U := Set.range e
    let R := Set.range (treeIndex k)
    have hd : Disjoint U R := Set.disjoint_left.mpr (by rintro _ ⟨i, rfl⟩ ⟨w, h⟩; cases h)
    have H := hi.indepFun_set₀ hd hX
    let v (y : U → ℕ) (i : Fin m) := y ⟨_, Set.mem_range_self i⟩
    let t (y : R → ℕ) (c : CutLabel k) (q : List ℕ) := y ⟨_, Set.mem_range_self ⟨c, q⟩⟩
    exact H.comp (show Measurable v by dsimp [v]; fun_prop)
      (show Measurable t by dsimp [t]; fun_prop)
  let g : Fin m ⊕ (Σ _ : CutLabel k, List ℕ) → CutInputIndex := Sum.elim e (treeIndex k)
  have hg (i) : (g i).elim (fun j => k < j) (fun z => k ≤ z.1) := by
    rcases i with i | ⟨c, q⟩
    · change k < k + i.val + 1; omega
    · change k ≤ birthGeneration c.val + q.length
      rcases c.prop with he | ⟨ha, _⟩
      · omega
      · unfold birthGeneration; omega
  have H := population_indep_future X hX hi k g hg
  let split (y : (Fin m ⊕ (Σ _ : CutLabel k, List ℕ)) → ℕ) :=
    ((fun i : Fin m => y (.inl i)), fun (c : CutLabel k) (q : List ℕ) => y (.inr ⟨c, q⟩))
  have hG : HasLaw G (P.map G) P := ⟨aemeasurable_population ξ I
    (fun n a => (hξ n a).aemeasurable) (fun n => (hI n).aemeasurable) k, rfl⟩
  exact IndepFun.hasLaw_prod hG (IndepFun.hasLaw_prod hV hT hVT) (H.comp measurable_id
    (show Measurable split by dsimp [split]; fun_prop))

end CutInputs

section Roster

/-! ## Finite rosters and their generation weights -/

open Finset

private theorem birth_imm {j i : ℕ} {c : Individual}
    (hc : c ∈ immigrants j i) : birthGeneration c = j := by
  obtain ⟨a, _, rfl⟩ := mem_image.mp hc
  rfl

private theorem immigrant_card (j i : ℕ) : (immigrants j i).card = i := by
  rw [immigrants, card_image_of_injective _ (fun x y h => congrArg Individual.immigrant h),
    card_range]

/-- Multiplying a birth-generation weight over the cut roster amounts to multiplying by
one factor per individual at the cut and per immigrant at each later date. -/
@[to_additive /-- A sum over the cut roster grouped by founding date. -/]
public theorem cutRoster_prod {M : Type*} [CommMonoid M] (w : ℕ → M) (G : Finset Individual)
    (b : ℕ → ℕ) (k m : ℕ) (hG : ∀ a ∈ G, birthGeneration a = k) :
    (∏ a ∈ cutRoster G b k m, w (birthGeneration a)) =
      w k ^ G.card * ∏ j ∈ range m, w (k + j + 1) ^ b (k + j + 1) := by
  induction m with
  | zero =>
    simp only [cutRoster, range_zero, prod_empty, mul_one]
    exact (prod_congr rfl fun a ha => congrArg w (hG a ha)).trans (prod_const _)
  | succ m ih =>
    have hd : Disjoint (cutRoster G b k m) (immigrants (k + m + 1) (b (k + m + 1))) := by
      apply disjoint_left.mpr
      intro c hc hi
      have hb := (cutRoster_valid hG hc).2.2
      have hbirth := birth_imm hi
      omega
    rw [cutRoster, prod_union hd, ih, prod_range_succ, mul_assoc]
    congr 2
    exact (prod_congr rfl fun a ha => congrArg w (birth_imm ha)).trans (by rw [prod_const,
      immigrant_card])

/-- Immigration counts supplied as the finite tuple of dates after `k`. Values outside the
selected dates are immaterial to the roster. -/
public def unpackCounts {m : ℕ} (k : ℕ) (v : Fin m → ℕ) (j : ℕ) : ℕ :=
  if h : j - (k + 1) < m then v ⟨j - (k + 1), h⟩ else 0

/-- Decoding at an offset returns exactly that component. -/
public theorem unpackCounts_at {m : ℕ} (k : ℕ) (v : Fin m → ℕ) (i : Fin m) :
    unpackCounts k v (k + i + 1) = v i := by
      simp [unpackCounts, show k + i.val + 1 - (k + 1) = i.val by omega]

private theorem roster_congr (G : Finset Individual) (k m : ℕ) {b c : ℕ → ℕ}
    (h : ∀ i < m, b (k + i + 1) = c (k + i + 1)) : cutRoster G b k m = cutRoster G c k m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [cutRoster, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)),
      h m (Nat.lt_succ_self m)]

/-- The roster is unchanged when later immigration is stored as a finite vector. -/
public theorem cutRoster_unpack (G : Finset Individual) (b : ℕ → ℕ) (k m : ℕ) :
    cutRoster G (unpackCounts k (fun i : Fin m => b (k + i + 1))) k m = cutRoster G b k m :=
  roster_congr _ _ _ fun i hi => unpackCounts_at k (fun l : Fin m => b (k + l + 1)) ⟨i, hi⟩

/-- The cardinality of the population is the sum of its family sizes, including zero sizes
for extinct roster members. -/
public theorem card_eq_sum_treeSize {Ω : Type*} (ξ : ℕ → Individual → Ω → ℕ) (I : ℕ → Ω → ℕ)
    (k m : ℕ) (x : Ω) : ((population ξ I (k + m) x).card : ℝ) =
      ∑ c ∈ cutRoster (population ξ I k x) (fun j => I j x) k m,
        (treeSize (treeBelow ξ c x) (k + m - birthGeneration c) : ℝ) := by
  let G := population ξ I (k + m) x
  have he : G.card = ∑ c ∈ G.image (cutAncestor k), (G.filter (fun a =>
    cutAncestor k a = c)).card :=
    card_eq_sum_card_fiberwise (fun a ha => mem_image_of_mem _ ha)
  have h' := sum_family_fibers ξ I k m x (fun i => (i : ℝ)) (by simp)
  refine Eq.trans ?_ h'
  exact_mod_cast he

end Roster

@[expose] public section TiltedTrees

/-! ## Exact tilted squared family sizes at a generation cut -/

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Real Set Filter Finset
open MathlibExt.Probability.GaltonWatson

/-- Sum of squared rescaled sizes of the families actually present. -/
noncomputable def familySquares (G : Finset Individual) (k : ℕ) (d : ℝ) :=
  ∑ c ∈ G.image (cutAncestor k), (((G.filter (fun a => cutAncestor k a = c)).card : ℝ) / d) ^ 2

private abbrev Data (m : ℕ) := Finset Individual × (Fin m → ℕ)
private abbrev Trees (k : ℕ) := CutLabel k → List ℕ → ℕ

open scoped Classical in
private noncomputable def markedRoots (k m : ℕ) (z : Data m) : Finset (CutLabel k) :=
  (cutRoster z.1 (unpackCounts k z.2) k m).subtype (IsCutRoot k)

private abbrev subtreeAge (n : ℕ) (a : Individual) := n - birthGeneration a
private noncomputable abbrev Y (k m : ℕ) (d : ℝ) (i : CutLabel k) (w : Trees k) :=
  (treeSize (w i) (subtreeAge (k + m) i.val) : ℝ) / d

private noncomputable abbrev obs (k m : ℕ) (d t : ℝ) (z : Data m) (w : Trees k) :=
  exp (-(t * ∑ i ∈ markedRoots k m z, Y k m d i w)) * ∑ i ∈ markedRoots k m z, (Y k m d i w) ^ 2

private theorem fixed_forest (p : Measure ℕ) [IsProbabilityMeasure p] (k m : ℕ) {d t : ℝ}
    (hd : 0 < d) (ht : 0 < t) (z : Data m) :
    (∫ w, obs k m d t z w ∂infinitePi (fun _ : CutLabel k => treeLaw p)) =
      (∏ i ∈ markedRoots k m z, founderFactor p d t (subtreeAge (k + m) i.val)) *
        ∑ i ∈ markedRoots k m z, founderSquare p d t (subtreeAge (k + m) i.val) /
          founderFactor p d t (subtreeAge (k + m) i.val) := by
  classical
  let N (i : CutLabel k) (w : Trees k) := treeSize (w i) (subtreeAge (k + m) i.val)
  let μ := infinitePi (fun _ : CutLabel k => treeLaw p)
  have hl (i : CutLabel k) : HasLaw (N i) (law p (subtreeAge (k + m) i.val)) μ :=
    (hasLaw_treeSize p _).comp (show HasLaw (fun w : Trees k => w i) (treeLaw p) μ from
      ⟨(measurable_pi_apply i).aemeasurable, infinitePi_map_eval _ i⟩)
  have hi : iIndepFun N μ := iIndepFun_infinitePi (fun i => measurable_treeSize _)
  let L (y : ℕ) := exp (-(t * (y / d)))
  let U (y : ℕ) := ((y : ℝ) / d) ^ 2
  have h := marked_product (markedRoots k m z) (fun i => (hl i).aemeasurable) hi (fun _ => L)
    (fun _ => U) (fun _ => measurable_from_nat) (fun _ => measurable_from_nat)
    (fun _ y => (exp_pos _).le) (fun _ y => exp_le_one_iff.mpr (neg_nonpos.mpr
      (mul_nonneg ht.le (div_nonneg (Nat.cast_nonneg y) hd.le))))
    (fun i _ => (hl i).integrable_comp (Integrable.of_bound (f := fun y => L y * U y)
      measurable_from_nat.aestronglyMeasurable (2 / t ^ 2) (ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (sq_nonneg _))]
        exact exp_sq_bound ht (div_nonneg (Nat.cast_nonneg y) hd.le))))
    (fun i => founderFactor p d t (subtreeAge (k + m) i.val)) (fun i =>
      founderSquare p d t (subtreeAge (k + m) i.val) /
      founderFactor p d t (subtreeAge (k + m) i.val))
    (fun i _ => (hl i).integral_comp (f := L) measurable_from_nat.aestronglyMeasurable)
    (fun i _ => by rw [mul_comm _ (_ / _), div_mul_cancel₀ _ (founderFactor_pos p hd ht.le _).ne'];
                   exact (hl i).integral_comp (f :=
                     fun y => L y * U y) measurable_from_nat.aestronglyMeasurable)
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun w => ?_)) h
  dsimp only [obs, L, U, N, Y]
  rw [← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum]

private abbrev futureCounts {Ω : Type*} (I : ℕ → Ω → ℕ) (k m : ℕ) (x : Ω) (i : Fin m) :=
  I (k + i + 1) x

private theorem obs_actual {Ω : Type*} (ξ : ℕ → Individual → Ω → ℕ) (I : ℕ → Ω → ℕ)
    (k m : ℕ) (d t : ℝ) (x : Ω) :
    obs k m d t (population ξ I k x, futureCounts I k m x) (fun i => treeBelow ξ i.val x) =
      exp (-(t * ((population ξ I (k + m) x).card / d))) * familySquares (population ξ I
        (k + m) x) k d := by
  classical
  let G := population ξ I k x
  let R := cutRoster G (fun j => I j x) k m
  have hall (c) (hc : c ∈ R) : IsCutRoot k c :=
    (cutRoster_valid (fun a ha => birthGeneration_of_mem_population ξ I k x ha) hc).1
  have he : markedRoots k m (G, futureCounts I k m x) = R.subtype (IsCutRoot k) := by
    exact congrArg (Finset.subtype (IsCutRoot k)) (cutRoster_unpack G (fun j => I j x) k m)
  let y (c : Individual) : ℝ := treeSize (treeBelow ξ c x) (subtreeAge (k + m) c)
  change exp (-(t * ∑ c ∈ markedRoots k m (G, _), y c.val / d)) *
    (∑ c ∈ markedRoots k m (G, _), (y c.val / d) ^ 2) = _
  rw [he, sum_subtype_of_mem (fun c => y c / d) hall,
    sum_subtype_of_mem (fun c => (y c / d) ^ 2) hall, ← Finset.sum_div]
  have hsum : (∑ c ∈ R, y c) = ((population ξ I (k + m) x).card : ℝ) :=
    (card_eq_sum_treeSize ξ I k m x).symm
  rw [hsum]
  congr 1
  exact (sum_family_fibers ξ I k m x (fun j => ((j : ℝ) / d) ^ 2) (by simp)).symm

private theorem obs_meas (k m : ℕ) (d t : ℝ) : Measurable (Function.uncurry (obs k m d t)) := by
  apply measurable_from_prod_countable_right
  intro z
  have hY (i : CutLabel k) : Measurable (Y k m d i) :=
    (measurable_from_nat (f := fun n : ℕ => (n : ℝ) / d)).comp
      ((measurable_treeSize (subtreeAge (k + m) i.val)).comp (measurable_pi_apply i))
  dsimp only [Function.uncurry, obs]
  fun_prop

private theorem obs_bd (k m : ℕ) {d t : ℝ} (hd : 0 < d) (ht : 0 < t) (z : Data m) (w : Trees k) :
    ‖obs k m d t z w‖ ≤ 2 / t ^ 2 := by
  have hY (i : CutLabel k) : 0 ≤ Y k m d i w := div_nonneg (Nat.cast_nonneg _) hd.le
  have hS := sum_nonneg (s := markedRoots k m z) fun i _ => hY i
  have hA := sum_nonneg (s := markedRoots k m z) fun i _ => sq_nonneg (Y k m d i w)
  unfold obs
  rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le hA)]
  exact (mul_le_mul_of_nonneg_left (sum_sq_le_sq_sum_of_nonneg (fun i _ =>
    hY i)) (exp_pos _).le).trans
    (exp_sq_bound ht hS)

/-- Marginalizing all descendant trees, conditionally on the cut population and immigration
counts. The remaining expectation uses only the random roster, not any subtree sizes. -/
theorem cut_tilt_conditioned {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (p b : Measure ℕ) [IsProbabilityMeasure p] [IsProbabilityMeasure b]
    (ξ : ℕ → Individual → Ω → ℕ) (I : ℕ → Ω → ℕ)
    (hξ : ∀ n a, HasLaw (ξ n a) p P) (hI : ∀ n, HasLaw (I n) b P)
    (hi : iIndepFun (β := fun _ : ℕ ⊕ (ℕ × Individual) => ℕ)
      (fun j => match j with | .inl n => I n | .inr (n, a) => ξ n a) P) (k m : ℕ)
    {d t : ℝ} (hd : 0 < d) (ht : 0 < t) :
    (∫ x, exp (-(t * ((population ξ I (k + m) x).card / d))) *
      familySquares (population ξ I (k + m) x) k d ∂P) =
    ∫ z : Finset Individual × (Fin m → ℕ),
      let R := cutRoster z.1 (unpackCounts k z.2) k m
      (∏ c ∈ R, founderFactor p d t (k + m - birthGeneration c)) *
        ∑ c ∈ R, founderSquare p d t (k + m - birthGeneration c) / founderFactor p d t
          (k + m - birthGeneration c)
        ∂(P.map (population ξ I k)).prod (Measure.pi fun _ : Fin m => b) := by
  classical
  let G := population ξ I k
  let C := Measure.pi fun _ : Fin m => b
  let M := infinitePi fun _ : CutLabel k => treeLaw p
  have hG := aemeasurable_population ξ I (fun n a => (hξ n a).aemeasurable)
    (fun n => (hI n).aemeasurable) k
  have hPG : IsProbabilityMeasure (P.map G) := (isProbabilityMeasure_map_iff hG).2 inferInstance
  have H := hasLaw_cut_inputs P p b ξ I hξ hI hi k m
  have H' := ((measurePreserving_prodAssoc (P.map G) C M).symm).hasLaw.comp H
  let f := Function.uncurry (obs k m d t)
  have hf := obs_meas k m d t
  have hfI : Integrable f (((P.map G).prod C).prod M) := Integrable.of_bound hf.aestronglyMeasurable
    (2 / t ^ 2) (ae_of_all _ fun z => obs_bd k m hd ht z.1 z.2)
  have he := H'.integral_comp (f := f) hf.aestronglyMeasurable
  change (∫ x, obs k m d t (G x, futureCounts I k m x) (fun c => treeBelow ξ c.val x) ∂P) = _ at he
  refine (integral_congr_ae (ae_of_all _ fun x => (obs_actual ξ I k m d t x).symm)).trans
    (he.trans ?_)
  rw [integral_prod f hfI]
  apply integral_congr_ae
  have hbirth : ∀ᵐ G' ∂P.map G, ∀ c ∈ G', birthGeneration c = k :=
    (ae_map_iff hG (Set.to_countable _).measurableSet).2 <| ae_of_all _ fun x c hc =>
      birthGeneration_of_mem_population ξ I k x hc
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hbirth] with z hz
  let R := cutRoster z.1 (unpackCounts k z.2) k m
  have hr (c) (hc : c ∈ R) : IsCutRoot k c := (cutRoster_valid hz hc).1
  change (∫ w, obs k m d t z w ∂M) = _
  rw [fixed_forest p k m hd ht z]
  exact congrArg₂ (· * ·) (prod_subtype_of_mem (fun c => founderFactor p d t
    (subtreeAge (k + m) c)) hr)
    (sum_subtype_of_mem (fun c => founderSquare p d t (subtreeAge (k + m) c) /
      founderFactor p d t (subtreeAge (k + m) c)) hr)

end TiltedTrees

section TiltedCohorts

/-! ## Averaging the family transform over the random immigration counts -/

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Real Set Finset
open MathlibExt.Probability MathlibExt.Probability.GaltonWatson
open scoped ProbabilityTheory

/-- Averaging the tilted family numerator over all immigrants and the original cut population.
The first term marks an individual present at the cut; the sum marks a later immigrant.
Ages run from zero up to, but not including, the distance `m` from the cut. -/
public theorem finite_cohort_tilt {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (p b : Measure ℕ) [IsProbabilityMeasure p] [IsProbabilityMeasure b]
    (ξ : ℕ → Individual → Ω → ℕ) (I : ℕ → Ω → ℕ)
    (hξ : ∀ n a, HasLaw (ξ n a) p P) (hI : ∀ n, HasLaw (I n) b P)
    (hind : iIndepFun (β := fun _ : ℕ ⊕ (ℕ × Individual) => ℕ)
      (fun j => match j with | .inl n => I n | .inr (n, a) => ξ n a) P) (k m : ℕ)
    (hc : (∫ i : ℕ, (i : ℝ) ∂p) = 1) (hv : 0 < Var[fun i : ℕ => (i : ℝ); p])
    {d t : ℝ} (hd : 0 < d) (ht : 0 < t) :
    let μ := P.map fun x => (population ξ I k x).card
    let q := founderFactor p d t
    let w (j : ℕ) := founderSquare p d t j / q j
    let g (j : ℕ) := pgf id b (q j)
    (∫ x, exp (-(t * ((population ξ I (k + m) x).card / d))) *
      familySquares (population ξ I (k + m) x) k d ∂P) =
      (∏ j ∈ range m, g j) * (markedCount μ (q m) * w m + pgf id μ (q m) *
        ∑ j ∈ range m, (markedCount b (q j) / g j) * w j) := by
  intro μ q w g
  let G := population ξ I k
  let B := P.map G
  let C := Measure.pi fun _ : Fin m => b
  let j (i : Fin m) := m - 1 - i.val
  let L (v : Fin m → ℕ) := ∏ i, q (j i) ^ v i
  let U (v : Fin m → ℕ) := ∑ i, (v i : ℝ) * w (j i)
  let H (G' : Finset Individual) := q m ^ G'.card
  let H' (G' : Finset Individual) := q m ^ G'.card * (G'.card : ℝ) * w m
  have hq (i) := founderFactor_pos p hd ht.le i
  have hq1 (i) := founderFactor_lt_one p hc hv hd ht i
  have hG := aemeasurable_population ξ I (fun n a => (hξ n a).aemeasurable)
    (fun n => (hI n).aemeasurable) k
  have hB : IsProbabilityMeasure B := (isProbabilityMeasure_map_iff hG).2 inferInstance
  have hbirth : ∀ᵐ G' ∂B, ∀ c ∈ G', birthGeneration c = k :=
    (ae_map_iff hG (Set.to_countable _).measurableSet).2 <| ae_of_all _ fun x c hx =>
      birthGeneration_of_mem_population ξ I k x hx
  have fold (G' : Finset Individual) (hgood : ∀ a ∈ G', birthGeneration a = k) (v : Fin m → ℕ) :
      let R := cutRoster G' (unpackCounts k v) k m
      (∏ c ∈ R, q (k + m - birthGeneration c)) * (∑ c ∈ R, w (k + m - birthGeneration c)) =
        H' G' * L v + H G' * (L v * U v) := by
    intro R
    have h0 := cutRoster_prod (fun h => q (k + m - h)) G' (unpackCounts k v) k m hgood
    have h1 := cutRoster_sum (fun h => w (k + m - h)) G' (unpackCounts k v) k m hgood
    rw [h0, h1, ← Fin.prod_univ_eq_prod_range, ← Fin.sum_univ_eq_sum_range]
    have hj (a : Fin m) : k + m - (k + a + 1) = j a := by dsimp [j]; omega
    simp only [Nat.add_sub_cancel_left, hj, unpackCounts_at, nsmul_eq_mul, L, U, H, H']
    ring
  have hL : Integrable L C := Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
    (ae_of_all _ fun v => by
      change ‖∏ i, q (j i) ^ v i‖ ≤ 1
      rw [Real.norm_of_nonneg (prod_nonneg fun i _ => pow_nonneg (hq _).le _)]
      exact prod_le_one₀ (fun i _ => pow_nonneg (hq _).le _) (fun i _ =>
        pow_le_one₀ (hq _).le (hq1 _).le))
  have hH : Integrable H B := Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
    (ae_of_all _ fun G' => (Real.norm_of_nonneg (pow_nonneg (hq m).le G'.card)).trans_le
      (pow_le_one₀ (hq m).le (hq1 m).le))
  have hH' : Integrable H' B := (weighted_int Finset.card (measurable_of_countable _)
    (hq m) (hq1 m)).mul_const _
  obtain ⟨hLval, hLU, hLU_int⟩ := immigration_product b (q ∘ j) (w ∘ j) (fun i => ⟨hq _, hq1 _⟩)
  rw [cut_tilt_conditioned P p b ξ I hξ hI hind k m hd ht]
  have he : (∫ z : Finset Individual × (Fin m → ℕ),
      (∏ c ∈ cutRoster z.1 (unpackCounts k z.2) k m, q (k + m - birthGeneration c)) *
      ∑ c ∈ cutRoster z.1 (unpackCounts k z.2) k m, w (k + m - birthGeneration c) ∂B.prod C) =
      ∫ z, H' z.1 * L z.2 + H z.1 * (L z.2 * U z.2) ∂B.prod C :=
    integral_congr_ae <| (Measure.quasiMeasurePreserving_fst.ae hbirth).mono fun z hz =>
      fold z.1 hz z.2
  change Integrable (fun v => L v * U v) C at hLU_int
  rw [he, integral_add (hH'.mul_prod hL) (hH.mul_prod hLU_int), integral_prod_mul H' L,
    integral_prod_mul H (fun v => L v * U v)]
  have hmap : B.map Finset.card = μ := by
    dsimp only [B]
    rw [AEMeasurable.map_map_of_aemeasurable (measurable_of_countable _).aemeasurable hG]; rfl
  have hpre : (∫ a, H a ∂B) = pgf id μ (q m) := by
    rw [← hmap, pgf, integral_map
      (measurable_of_countable _).aemeasurable measurable_from_nat.aestronglyMeasurable]; rfl
  have hpre' : (∫ a, H' a ∂B) = markedCount μ (q m) * w m := by
    rw [← hmap, markedCount,
      integral_map (measurable_of_countable _).aemeasurable
      measurable_from_nat.aestronglyMeasurable]
    exact integral_mul_const ..
  have hpR : (∏ i : Fin m, g (j i)) = ∏ l ∈ range m, g l :=
    (Fin.prod_univ_eq_prod_range (fun l => g (m - 1 - l)) m).trans (prod_range_reflect ..)
  let s (l : ℕ) := (markedCount b (q l) / g l) * w l
  have hsR : (∑ i : Fin m, s (j i)) = ∑ l ∈ range m, s l :=
    (Fin.sum_univ_eq_sum_range (fun l => s (m - 1 - l)) m).trans (sum_range_reflect ..)
  change (∫ v, L v ∂C) = ∏ i : Fin m, g (j i) at hLval
  change (∫ v, L v * U v ∂C) = (∏ i : Fin m, g (j i)) * ∑ i : Fin m, s (j i) at hLU
  rw [hLval, hLU, hpR, hsR, hpre, hpre']
  dsimp only [s]
  ring

end TiltedCohorts

@[expose] public section PopulationTransform

/-! ## Laplace limits for the labeled population -/

open MathlibExt.Probability MathlibExt.Probability.GaltonWatson
open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal ProbabilityTheory

/-- The rescaled total population has the limiting Laplace transform of the gamma law. -/
public theorem tendsto_population_laplace {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (p b : Measure ℕ) [IsProbabilityMeasure p] [IsProbabilityMeasure b]
    (ξ : ℕ → Individual → Ω → ℕ) (I : ℕ → Ω → ℕ)
    (hξ : ∀ n a, HasLaw (ξ n a) p P) (hI : ∀ n, HasLaw (I n) b P)
    (hind : iIndepFun (β := fun _ : ℕ ⊕ (ℕ × Individual) => ℕ)
      (fun j => match j with | .inl n => I n | .inr (n, a) => ξ n a) P)
    (hc : (∫ i : ℕ, (i : ℝ) ∂p) = 1) (hv : 0 < Var[fun i : ℕ => (i : ℝ); p])
    (hb : Integrable (fun i : ℕ => (i : ℝ)) b) {t : ℝ} (ht : 0 < t) :
    let r := 2 / Var[fun i : ℕ => (i : ℝ); p]
    Tendsto (fun n : ℕ => ∫ η, exp (-(t * ((population ξ I n η).card / (n : ℝ)))) ∂P) atTop
      (𝓝 (((r + t) / r) ^ (-(r * ∫ i : ℕ, (i : ℝ) ∂b)))) := by
  apply (tendsto_all_cohort_laplace_product p b hc hv hb ht).congr
  intro n
  have he (k : ℕ) : exp (-(t * ((k : ℝ) / n))) = exp (-t / n) ^ k := by
    rw [← exp_nat_mul]; congr 1; ring
  have hmem : exp (-t / (n : ℝ)) ∈ Icc (0 : ℝ) 1 := ⟨(exp_pos _).le, exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (Nat.cast_nonneg _))⟩
  simp_rw [he, population_generating_function P p b ξ I hξ hI hind n hmem]

/-- The expected reciprocal of the population size vanishes, with reciprocal zero at an
empty population. This controls the error of sampling with rather than without replacement. -/
public theorem tendsto_inv_population_card {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (p b : Measure ℕ) [IsProbabilityMeasure p] [IsProbabilityMeasure b]
    (ξ : ℕ → Individual → Ω → ℕ) (I : ℕ → Ω → ℕ)
    (hξ : ∀ n a, HasLaw (ξ n a) p P) (hI : ∀ n, HasLaw (I n) b P)
    (hind : iIndepFun (β := fun _ : ℕ ⊕ (ℕ × Individual) => ℕ)
      (fun j => match j with | .inl n => I n | .inr (n, a) => ξ n a) P)
    (hc : (∫ i : ℕ, (i : ℝ) ∂p) = 1) (hv : 0 < Var[fun i : ℕ => (i : ℝ); p])
    (hb : Integrable (fun i : ℕ => (i : ℝ)) b) (hβ : 0 < ∫ i : ℕ, (i : ℝ) ∂b) :
    Tendsto (fun n => ∫ η, 1 / ((population ξ I n η).card : ℝ) ∂P) atTop (𝓝 0) := by
  let r := 2 / Var[fun i : ℕ => (i : ℝ); p]
  have hr : 0 < r := div_pos (by norm_num) hv
  let Z (n : ℕ) (x : Ω) : ℝ := (population ξ I n x).card
  have hZ (n : ℕ) : AEMeasurable (Z n) P := (measurable_of_countable
    (fun G : Finset Individual => (G.card : ℝ))).comp_aemeasurable (aemeasurable_population ξ I
      (fun j a => (hξ j a).aemeasurable) (fun j => (hI j).aemeasurable) n)
  have htail : Tendsto (fun t : ℝ => ((r + t) / r) ^ (-(r * (∫ i : ℕ,
    (i : ℝ) ∂b)))) atTop (𝓝 0) := by
    apply (tendsto_rpow_neg_atTop (mul_pos hr hβ)).comp
    exact (tendsto_atTop_add_const_left _ _ tendsto_id).atTop_div_const hr
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨t, ht, hsmall⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (htail.eventually_lt_const hε)).exists
  have hL := tendsto_population_laplace P p b ξ I hξ hI hind hc hv hb ht
  have hsc := tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)) (a := t)
  have he := hL.add hsc
  rw [add_zero] at he
  filter_upwards [he.eventually_lt_const hsmall] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => by positivity)]
  let L (x : Ω) := exp (-(t * (Z n x / n)))
  have hi : Integrable L P := Integrable.of_bound
    (((hZ n).div_const n).const_mul t).neg.exp.aestronglyMeasurable 1 (ae_of_all _ fun x =>
      (Real.norm_of_nonneg (exp_pos _).le).trans_le (exp_le_one_iff.mpr (neg_nonpos.mpr
        (mul_nonneg ht.le (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))))))
  have bound (x : Ω) : 1 / Z n x ≤ L x + t / n := by
    rcases Nat.eq_zero_or_pos (population ξ I n x).card with hz | hz
    · simp only [Z, L, hz, Nat.cast_zero, div_zero, zero_div, mul_zero, neg_zero, exp_zero]
      positivity
    · have hz' : (1 : ℝ) ≤ Z n x := by
        dsimp [Z]
        exact_mod_cast (show 1 ≤ (population ξ I n x).card from hz)
      have hex : 1 - t * (Z n x / n) ≤ L x := by
        dsimp [L]; linarith [add_one_le_exp (-(t * (Z n x / n)))]
      apply (div_le_iff₀ (zero_lt_one.trans_le hz')).2
      nlinarith only [hex, mul_nonneg (exp_pos (-(t * (Z n x / n)))).le (sub_nonneg.mpr hz'),
        show t * (Z n x / n) = t / n * Z n x by ring]
  apply lt_of_le_of_lt _ hn
  change (∫ x, 1 / Z n x ∂P) ≤ (∫ x, L x ∂P) + t / n
  rw [← show (∫ x, L x + t / n ∂P) = (∫ x, L x ∂P) + t / n by
    rw [integral_add hi (integrable_const _), integral_const, probReal_univ, one_smul]]
  refine integral_mono_of_nonneg (ae_of_all _ fun x => by dsimp [Z]; positivity) ?_
    (ae_of_all _ bound)
  exact hi.add (integrable_const _)

end PopulationTransform

section PopulationLimits

/-! ## Oldest surviving immigration and coalescence of the whole population -/

open MathlibExt.Probability MathlibExt.Probability.GaltonWatson
open MeasureTheory ProbabilityTheory Filter Topology

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p b : Measure ℕ) [IsProbabilityMeasure p] [IsProbabilityMeasure b]
    (ξ : ℕ → Individual → Ω → ℕ) (I : ℕ → Ω → ℕ)
    (hξ : ∀ n a, HasLaw (ξ n a) p P) (hI : ∀ n, HasLaw (I n) b P)
    (hind : iIndepFun (β := fun _ : ℕ ⊕ (ℕ × Individual) => ℕ)
      (countInputs ξ I) P)

private abbrev absent (n l r : ℕ) :=
  {η | ∀ a ∈ population ξ I n η, a.arrival ∉ Finset.Icc l r}

include hξ hI hind in
private theorem absent_prob {n l r : ℕ} (hl : l ≤ n) (hr : r ≤ n) :
    P.real (absent ξ I n l r) =
      ∏ j ∈ Finset.Icc (n - r) (n - l), pgf id b ((law p j).real {0}) := by
  rw [absent, prob_no_arrivals P p b ξ I hξ hI hind]
  have hset : (Finset.range (n + 1)).filter (· ∈ Finset.Icc l r) = Finset.Ico l (r + 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hset, Finset.prod_Ico_reflect (fun j => pgf id b ((law p j).real {0})) l
    (Nat.succ_le_succ hr)]
  congr 1
  ext j
  simp only [Finset.mem_Ico, Finset.mem_Icc]
  omega

omit [MeasurableSpace Ω] in
private theorem oldest_event (n k : ℕ) :
    {η | (k : ℕ∞) < oldestImmigration (population ξ I n η)} = absent ξ I n 0 k := by
  ext η
  simp [oldestImmigration, absent, Finset.lt_inf_iff (ENat.natCast_lt_top k)]

variable (h01 : p.real {0} + p.real {1} < 1)
    (hc : (∫ j : ℕ, (j : ℝ) ∂p) = 1) (h2 : Integrable (fun j : ℕ => (j : ℝ) ^ 2) p)
    (hm : Integrable (fun j : ℕ => (j : ℝ)) b)

include hξ hI hind h01 hc h2 hm in
/-- The oldest surviving immigration date exceeds a cut at relative time `u` with limiting
probability `(1 - u) ^ immigrationRatio p b`. Empty populations count toward this event. -/
public theorem tendsto_oldest_immigration {u : ℝ} (hu : u < 1) {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ => (k n : ℝ) / n) atTop (𝓝 u)) :
    Tendsto (fun n => P.real {η | (k n : ℕ∞) < oldestImmigration (population ξ I n η)}) atTop
      (𝓝 ((1 - u) ^ immigrationRatio p b)) := by
  apply (tendsto_cohort_extinction_product p b hc h2 h01 hm hu hk).congr'
  filter_upwards [hk.eventually_lt_const hu, eventually_gt_atTop 0] with n h hn
  have hkn : k n ≤ n := by
    exact_mod_cast (show (k n : ℝ) ≤ n by linarith [(div_lt_iff₀ (Nat.cast_pos.mpr hn)).1 h])
  rw [oldest_event, absent_prob P p b ξ I hξ hI hind (Nat.zero_le n) hkn, Nat.sub_zero]

variable (hb0 : b.real {0} < 1)

include h01 hc h2 hm hb0 in
/-- Positive immigration mean and offspring variance give a positive immigration ratio. -/
public theorem ratio_pos : 0 < immigrationRatio p b := by
  have h2' := (memLp_two_iff_integrable_sq measurable_from_nat.aestronglyMeasurable).2 h2
  have hv := critical_offspring_variance_pos p hc h2 h01
  rw [variance_eq_sub h2', hc, one_pow] at hv
  have hβ : 0 < immigrationMean b := by
    unfold immigrationMean
    rw [integral_pos_iff_support_of_nonneg (fun j : ℕ => Nat.cast_nonneg j) hm]
    have he : Function.support (fun j : ℕ => (j : ℝ)) = ({0} : Set ℕ)ᶜ := by ext j; simp
    rw [he]
    apply pos_of_ne_zero
    intro hz
    have hh := probReal_compl_eq_one_sub (μ := b) (measurableSet_singleton (0 : ℕ))
    rw [measureReal_def, hz, ENNReal.toReal_zero] at hh
    linarith
  exact div_pos (mul_pos (by norm_num) hβ) hv

private abbrev singleDate (n : ℕ) := {η | ∀ a ∈ population ξ I n η, ∀ b ∈ population ξ I n η,
  a.arrival = b.arrival}

include hξ hI hind h01 hc h2 hm hb0 in
private theorem tendsto_singleDate : Tendsto (fun n => P.real (singleDate ξ I n)) atTop (𝓝 0) := by
  let γ := immigrationRatio p b
  have hγ : 0 < γ := ratio_pos p b h01 hc h2 hm hb0
  apply Metric.tendsto_nhds.2
  intro ε hε
  let c := min (1 / 2 : ℝ) ((ε / 4) ^ γ⁻¹)
  have hcpos : 0 < c := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have hc1 : c < 1 := (min_le_left ..).trans_lt (by norm_num)
  have heps : 2 * c ^ γ < ε := by
    have hpow := Real.rpow_le_rpow hcpos.le (min_le_right (1 / 2 : ℝ) ((ε / 4) ^ γ⁻¹)) hγ.le
    rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hγ.ne', Real.rpow_one] at hpow
    linarith
  let u := 1 - c
  let k (n : ℕ) := ⌊u * n⌋₊
  have hu : 0 ≤ u := sub_nonneg.mpr hc1.le
  have hu1 : u < 1 := by dsimp [u]; linarith
  have hk : Tendsto (fun n : ℕ => (k n : ℝ) / n) atTop (𝓝 u) :=
    (tendsto_nat_floor_mul_div_atTop hu).comp tendsto_natCast_atTop_atTop
  have hkn (n : ℕ) : k n ≤ n := Nat.floor_le_of_le <| by
    simpa using mul_le_mul_of_nonneg_right hu1.le (Nat.cast_nonneg (α := ℝ) n)
  let m (n : ℕ) := n - k n - 1
  have hgap : Tendsto (fun n => n - k n) atTop atTop := by
    have hratio : Tendsto (fun n : ℕ => ((n - k n : ℕ) : ℝ) / n) atTop (𝓝 c) := by
      have h' := hk.const_sub 1
      rw [show 1 - u = c by dsimp [u]; ring] at h'
      apply h'.congr'
      filter_upwards [eventually_gt_atTop 0] with n hn
      rw [Nat.cast_sub (hkn n), sub_div, div_self (Nat.cast_ne_zero.mpr hn.ne')]
    apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
    apply (hratio.pos_mul_atTop hcpos tendsto_natCast_atTop_atTop).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')
  have hmt : Tendsto m atTop atTop := (tendsto_sub_atTop_nat 1).comp hgap
  let H (n : ℕ) := ∏ j ∈ Finset.Icc (n - k n) n, pgf id b ((law p j).real {0})
  have hH : Tendsto H atTop (𝓝 (c ^ γ)) := by
    simpa only [H, u, sub_sub_cancel, γ, immigrationRatio, immigrationMean, offspringVariance] using
      tendsto_cohort_extinction_product p b hc h2 h01 hm hu1 hk
  have hsum := (hH.add (hH.comp hmt)).eventually_lt_const (by linarith : c ^ γ + c ^ γ < ε)
  filter_upwards [hsum, hgap.eventually_gt_atTop 0] with n hn hnpos
  let l := k n + 1
  let r := l + k (m n)
  have hmn : m n + l = n := by dsimp [l, m]; omega
  have hl : l ≤ n := by omega
  have hr : r ≤ n := by
    have hb := hkn (m n)
    dsimp [r]
    omega
  have hincl : singleDate ξ I n ⊆ absent ξ I n 0 (k n) ∪ absent ξ I n l r := by
    intro η hx
    by_contra hnot
    have h := not_or.mp (show ¬ (η ∈ absent ξ I n 0 (k n) ∨ η ∈ absent ξ I n l r) from hnot)
    change ¬(∀ a ∈ population ξ I n η, a.arrival ∉ Finset.Icc 0 (k n)) ∧
      ¬(∀ a ∈ population ξ I n η, a.arrival ∉ Finset.Icc l r) at h
    simp only [not_forall, not_not, exists_prop, Finset.mem_Icc] at h
    obtain ⟨⟨a, ha, _, hka⟩, b', hb', hlb, _⟩ := h
    have he := hx a ha b' hb'
    dsimp [l] at hlb
    omega
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  apply (measureReal_mono hincl).trans_lt
  apply (measureReal_union_le _ _).trans_lt
  rw [absent_prob P p b ξ I hξ hI hind (Nat.zero_le _) (hkn n), Nat.sub_zero,
    absent_prob P p b ξ I hξ hI hind hl hr, show n - r = m n - k (m n) by dsimp [r]; omega,
    show n - l = m n by omega]
  exact hn

include hξ hI hind h01 hc h2 hm hb0 in
/-- Both conditioning events used for coalescence have probability tending to one. -/
public theorem tendsto_prob_population_gt {d : ℕ} (hd : d ≤ 1) :
    Tendsto (fun n => P.real {η | d < (population ξ I n η).card}) atTop (𝓝 1) := by
  have hs := tendsto_singleDate P p b ξ I hξ hI hind h01 hc h2 hm hb0
  have he : Tendsto (fun n => P.real {η | (population ξ I n η).card ≤ d}) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => measureReal_nonneg) _ hs
    intro n
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro η h a ha b' hb'
    exact congrArg Individual.arrival (Finset.card_le_one.mp (h.trans hd) a ha b' hb')
  have hlim := he.const_sub 1
  rw [sub_zero] at hlim
  apply hlim.congr
  intro n
  have hpop := aemeasurable_population ξ I (fun j a => (hξ j a).aemeasurable)
    (fun j => (hI j).aemeasurable) n
  have hm0 : NullMeasurableSet {η | (population ξ I n η).card ≤ d} P :=
    hpop.nullMeasurableSet_preimage
      ((Set.to_countable {G : Finset Individual | G.card ≤ d}).measurableSet)
  simpa only [Set.compl_ofPred, not_le] using (probReal_compl_eq_one_sub₀ hm0).symm

private theorem common_implies_same_date {G : Finset Individual} (hcG : coalescenceGeneration G < ⊤)
    {a b : Individual} (ha : a ∈ G) (hb : b ∈ G) : a.arrival = b.arrival := by
  classical
  simp only [coalescenceGeneration] at hcG
  split at hcG
  · rename_i hc
    obtain ⟨x, hx⟩ := hc
    have hall := (Finset.mem_filter.mp hx).2
    have arrive (z : Individual) (hz : x ∈ ancestors z) : x.arrival = z.arrival := by
      obtain ⟨i, _, he⟩ := Finset.mem_image.mp hz
      rw [← he]
    exact (arrive a (hall a ha)).symm.trans (arrive b (hall b hb))
  · exact (lt_irrefl _ hcG).elim

include hξ hI hind h01 hc h2 hm hb0 in
/-- Conditional on a nonempty population, the probability of a finite common ancestor for the
whole generation tends to zero. -/
public theorem tendsto_total_coalescence : Tendsto (fun n =>
    P.real {η | 0 < (population ξ I n η).card ∧ coalescenceGeneration (population ξ I n η) < ⊤} /
      P.real {η | 0 < (population ξ I n η).card}) atTop (𝓝 0) := by
  have hs := tendsto_singleDate P p b ξ I hξ hI hind h01 hc h2 hm hb0
  have hnum : Tendsto (fun n => P.real {η | 0 < (population ξ I n η).card ∧
      coalescenceGeneration (population ξ I n η) < ⊤}) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => measureReal_nonneg) _ hs
    intro n
    exact measureReal_mono fun η h a ha b' hb' => common_implies_same_date h.2 ha hb'
  have hden := tendsto_prob_population_gt P p b ξ I hξ hI hind h01 hc h2 hm hb0 (Nat.zero_le 1)
  simpa only [zero_div, Pi.div_def] using hnum.div hden one_ne_zero

end PopulationLimits

section DistinctPairs

/-! ## From tilted family sizes to conditional probabilities for distinct pairs -/

open MeasureTheory ProbabilityTheory MathlibExt.Probability Real Filter Topology Set Finset
open scoped ProbabilityTheory

private theorem frac_aux (G : Finset Individual) (k : ℕ) {d : ℝ} (hd : 0 ≤ d) :
    0 ≤ familySquares G k d ∧ familySquares G k d ≤ (G.card / d) ^ 2 := by
  let T := G.image (cutAncestor k)
  let m (c : Individual) := (G.filter (fun a => cutAncestor k a = c)).card
  have h : G.card = ∑ c ∈ T, m c := card_eq_sum_card_fiberwise (fun a ha => mem_image_of_mem _ ha)
  refine ⟨sum_nonneg fun _ _ => sq_nonneg _, ?_⟩
  refine (sum_sq_le_sq_sum_of_nonneg (fun c (_ : c ∈ T) => div_nonneg (Nat.cast_nonneg
    (m c)) hd)).trans_eq ?_
  rw [← Finset.sum_div, h, Nat.cast_sum]

private theorem frac_scale (G : Finset Individual) (k : ℕ) {d : ℝ} (hd : d ≠ 0) :
    familySquares G k d / (G.card / d) ^ 2 = familySquares G k 1 / (G.card : ℝ) ^ 2 := by
  simp only [familySquares, div_one, div_pow, ← Finset.sum_div]
  field_simp [hd]

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p b : Measure ℕ) [IsProbabilityMeasure p] [IsProbabilityMeasure b]
    (ξ : ℕ → Individual → Ω → ℕ) (I : ℕ → Ω → ℕ)
    (hξ : ∀ n a, HasLaw (ξ n a) p P) (hI : ∀ n, HasLaw (I n) b P)
    (hind : iIndepFun (β := fun _ : ℕ ⊕ (ℕ × Individual) => ℕ)
      (countInputs ξ I) P)
    (hupp : p.real {0} + p.real {1} < 1) (hc : (∫ i : ℕ, (i : ℝ) ∂p) = 1)
    (h2 : Integrable (fun i : ℕ => (i : ℝ) ^ 2) p) (hb : Integrable (fun i : ℕ => (i : ℝ)) b)
    (hb0 : b.real {0} < 1) (hβ : 0 < ∫ i : ℕ, (i : ℝ) ∂b)

include hξ hI hind hupp hc h2 hb hb0 hβ in
/-- A transfer lemma for either pairwise limit. It suffices to identify the pointwise tilted
numerator and the total-mass Laplace limit on a scale positive eventually. -/
public theorem pairProbability_of_tilted {k : ℕ → ℕ} (hk : ∀ᶠ n in atTop, k n ≤ n)
    {d : ℕ → ℝ} (hd : ∀ n, 0 ≤ d n) (hd' : ∀ᶠ n in atTop, d n ≠ 0) {L F : ℝ → ℝ}
    (hF : IntegrableOn F (Ioi 0)) (h0 : Tendsto L (𝓝[>] 0) (𝓝 1)) (hTop : Tendsto L atTop (𝓝 0))
    (hL : ∀ t, 0 < t → Tendsto (fun n => ∫ x,
      exp (-(t * ((population ξ I n x).card / d n))) ∂P) atTop (𝓝 (L t)))
    (hT : ∀ t, 0 < t → Tendsto (fun n => t * ∫ x, exp (-(t * ((population ξ I n x).card / d n))) *
      familySquares (population ξ I n x) (k n) (d n) ∂P) atTop (𝓝 (F t))) :
    Tendsto (fun n => pairProbability P ξ I n (fun z => (k n : ℕ∞) ≤ z ∧ z < (n : ℕ∞))) atTop
      (𝓝 (∫ t in Ioi 0, F t)) := by
  let G := population ξ I
  let A n x := familySquares (G n x) (k n) (d n)
  let S n x := (G n x).card / d n
  have hm (n) : AEMeasurable (G n) P := aemeasurable_population ξ I
    (fun j a => (hξ j a).aemeasurable) (fun j => (hI j).aemeasurable) n
  have hmA (n) : AEMeasurable (A n) P := (measurable_of_countable
    (fun g : Finset Individual => familySquares g (k n) (d n))).comp_aemeasurable (hm n)
  have hmS (n) : AEMeasurable (S n) P := (measurable_of_countable
    (fun g : Finset Individual => (g.card : ℝ) / d n)).comp_aemeasurable (hm n)
  have hAS (n x) : 0 ≤ A n x ∧ A n x ≤ (S n x) ^ 2 := frac_aux _ _ (hd n)
  have hS (n x) : 0 ≤ S n x := div_nonneg (Nat.cast_nonneg _) (hd n)
  have H := tendsto_ratio_of_tilted P hmA hmS (fun n x => (hAS n x).1) hS (fun n x => (hAS n x).2)
    hF hL h0 hTop (fun t ht => by simpa only [mul_comm] using hT t ht)
  let e n (z : ℕ∞) := (k n : ℕ∞) ≤ z ∧ z < (n : ℕ∞)
  let V n x := pairFraction (G n x) (e n)
  have hV (n) : Integrable (V n) P := Integrable.of_bound ((measurable_of_countable
    (fun g : Finset Individual => pairFraction g (e n))).comp_aemeasurable
      (hm n)).aestronglyMeasurable
    1 (ae_of_all _ fun x => (Real.norm_of_nonneg (pairFraction_bounds (G n x) _).1).trans_le
      (pairFraction_bounds (G n x) _).2)
  have hq (n) : Integrable (fun x => A n x / (S n x) ^ 2) P :=
    Integrable.of_bound ((hmA n).div ((hmS n).pow_const 2)).aestronglyMeasurable 1
      (ae_of_all _ fun x => (Real.norm_of_nonneg (div_nonneg (hAS n x).1 (sq_nonneg _))).trans_le
        (div_le_one_of_le₀ (hAS n x).2 (sq_nonneg _)))
  have hInv (n) : Integrable (fun x => 1 / ((G n x).card : ℝ)) P := Integrable.of_bound
    ((measurable_of_countable (fun g : Finset Individual => 1 / (g.card : ℝ))).comp_aemeasurable
      (hm n)).aestronglyMeasurable 1 (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (by positivity)]
        rcases Nat.eq_zero_or_pos (G n x).card with hh | hh
        · simp [hh]
        · exact (div_le_one (Nat.cast_pos.mpr hh)).2 (by exact_mod_cast hh))
  have hv := critical_offspring_variance_pos p hc h2 hupp
  have hcmp := tendsto_inv_population_card P p b ξ I hξ hI hind hc hv hb hβ
  have herr : Tendsto (fun n => (∫ x, V n x ∂P) - ∫ x, A n x / (S n x) ^ 2 ∂P) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hcmp
    filter_upwards [hk, hd'] with n hn hdn
    rw [← integral_sub (hV n) (hq n)]
    apply norm_integral_le_of_norm_le (hInv n)
    refine ae_of_all _ fun x => ?_
    change |pairFraction (G n x) (e n) - familySquares (G n x) (k n) (d n) /
      ((G n x).card / d n) ^ 2| ≤ _
    rw [frac_scale _ _ hdn]
    simpa only [familySquares, div_one] using abs_pairFraction_sub_shares_le (G n x) hn
      (fun a ha => birthGeneration_of_mem_population ξ I n x ha)
  have hnum := herr.add H
  simp only [zero_add, sub_add_cancel] at hnum
  have hden := tendsto_prob_population_gt P p b ξ I hξ hI hind hupp hc h2 hb hb0 (le_refl 1)
  simpa only [div_one, Pi.div_def, pairProbability] using hnum.div hden one_ne_zero

include hξ hI hind hupp hc h2 hb hb0 hβ in
/-- Conditional probability of a finite pairwise common ancestor, in terms of the explicit
squared-share value of the limiting family measure. -/
public theorem tendsto_finite_pair_explicit :
    Tendsto (fun n => pairProbability P ξ I n (· < ⊤)) atTop (𝓝 (1 /
      (immigrationRatio p b + 1))) := by
  let r := 2 / Var[fun i : ℕ => (i : ℝ); p]
  let β := ∫ i : ℕ, (i : ℝ) ∂b
  let γ := r * β
  have hv := critical_offspring_variance_pos p hc h2 hupp
  have hr : 0 < r := div_pos (by norm_num) hv
  have hγ : 0 < γ := mul_pos hr hβ
  have hγeq : immigrationRatio p b = γ := by
    have hLp := (memLp_two_iff_integrable_sq measurable_from_nat.aestronglyMeasurable).2 h2
    dsimp [γ, r, β, immigrationRatio, offspringVariance, immigrationMean]
    rw [variance_eq_sub hLp, hc, one_pow]; simp only [Pi.pow_apply]; ring
  let L (t : ℝ) := ((r + t) / r) ^ (-γ)
  let F (t : ℝ) := t * (L t * (γ / (r + t) ^ 2))
  have he : (∫ t in Ioi 0, F t) = 1 / (γ + 1) := by
    have hh (t : ℝ) : F t = γ * (t * (((r + t) / r) ^ (-γ) / (r + t) ^ 2)) := by dsimp [F, L]; ring
    simp_rw [hh, integral_const_mul, ratio_kernel hr hγ]; field_simp [hγ.ne']
  have hF : IntegrableOn F (Ioi 0) := by
    by_contra hn; exact (one_div_pos.mpr (by linarith : 0 < γ + 1)).ne' (he.symm.trans
      (integral_undef hn))
  have h0 : Tendsto L (𝓝[>] 0) (𝓝 1) := by
    have hbase : Tendsto (fun t : ℝ => (r + t) / r) (𝓝[>] 0) (𝓝 1) := by
      have hId : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa only [add_zero, div_self hr.ne'] using (hId.const_add r).div_const r
    simpa only [L, Function.comp_def, one_rpow] using
      (continuousAt_rpow_const (1 : ℝ) (-γ) (.inl one_ne_zero)).tendsto.comp hbase
  have htop : Tendsto L atTop (𝓝 0) := (tendsto_rpow_neg_atTop hγ).comp
    ((tendsto_atTop_add_const_left _ r tendsto_id).atTop_div_const hr)
  have hT (t : ℝ) (ht : 0 < t) : Tendsto (fun n : ℕ => t * ∫ x,
      exp (-(t * ((population ξ I n x).card / (n : ℝ)))) *
        familySquares (population ξ I n x) 0 n ∂P) atTop (𝓝 (F t)) := by
    let q (n : ℕ) := founderFactor p n t n
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) / n) atTop (𝓝 1) := tendsto_const_nhds.congr'
      ((eventually_gt_atTop 0).mono fun n hn => (div_self (Nat.cast_ne_zero.mpr hn.ne')).symm)
    obtain ⟨hD, hSq⟩ := tendsto_founder_laplace_factors p hc hv zero_lt_one ht (m := id) h1
    simp only [id_eq] at hD hSq
    have hq0 (n : ℕ) : 1 - q n = ∫ i : ℕ,
      (1 - exp (-(t * (i / (n : ℝ))))) ∂MathlibExt.Probability.GaltonWatson.law p n := by
      let μ := MathlibExt.Probability.GaltonWatson.law p n
      have hh : Integrable (fun i : ℕ => exp (-(t * (i / (n : ℝ))))) μ :=
        Integrable.of_bound measurable_from_nat.aestronglyMeasurable 1 (ae_of_all _ fun i =>
          (Real.norm_of_nonneg (exp_pos _).le).trans_le (exp_le_one_iff.mpr
            (neg_nonpos.mpr (mul_nonneg ht.le (div_nonneg (Nat.cast_nonneg i)
            (Nat.cast_nonneg n))))))
      rw [integral_sub (integrable_const _) hh, integral_const, probReal_univ, one_smul]; rfl
    have hq : Tendsto q atTop (𝓝 1) := by
      have hh := (hD.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))).const_sub 1
      rw [sub_zero] at hh
      apply hh.congr'
      filter_upwards [eventually_gt_atTop 0] with n hn
      rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne'), ← hq0, sub_sub_cancel]
    have hqmem (n : ℕ) : q n ∈ Icc (0 : ℝ) 1 := by
      cases n with
      | zero => simp [q, founderFactor]
      | succ n => exact ⟨(founderFactor_pos p (by positivity) ht.le _).le,
          (founderFactor_lt_one p hc hv (by positivity) ht _).le⟩
    obtain ⟨hP, hC⟩ := count_limits b hb hqmem hq
    have hsQ : Tendsto (fun n : ℕ => founderSquare p n t n) atTop (𝓝 0) := by
      apply (hSq.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))).congr'
      filter_upwards [eventually_gt_atTop 0] with n hn
      exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne')
    have hSum := tendsto_immigrant_squared_sum p b hc hv hb ht
    have hProd := tendsto_cohort_laplace_product p b hc hv hb ht
    have hlim := (hProd.mul ((hC.mul (hsQ.div hq one_ne_zero)).add (hP.mul hSum))).const_mul t
    simp only [zero_div, mul_zero, one_mul, zero_add] at hlim
    have hz : P.map (fun x => (population ξ I 0 x).card) = b := by
      have heq (x : Ω) : (population ξ I 0 x).card = I 0 x := by
        rw [population, immigrants, Finset.card_image_of_injective _ (fun i j h =>
          congrArg Individual.immigrant h), card_range]
      simp_rw [heq]; exact (hI 0).map_eq
    rw [show F t = t * (L t * (β * (r / (r + t) ^ 2))) by dsimp [F, γ]; ring]
    apply hlim.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    apply congrArg (t * ·)
    have hform := finite_cohort_tilt P p b ξ I hξ hI hind 0 n hc hv (Nat.cast_pos.mpr hn) ht
    simpa only [Nat.zero_add, hz, q, Pi.div_apply] using hform.symm
  have hlim := pairProbability_of_tilted P p b ξ I hξ hI hind hupp hc h2 hb hb0 hβ
    (k := fun _ => 0) (.of_forall Nat.zero_le) (d := fun n => (n : ℝ)) (fun n => Nat.cast_nonneg n)
    ((eventually_gt_atTop 0).mono fun n hn => Nat.cast_ne_zero.mpr hn.ne') hF h0 htop
    (fun _ ht => tendsto_population_laplace P p b ξ I hξ hI hind hc hv hb ht) hT
  rw [he, ← hγeq] at hlim
  apply hlim.congr
  intro n
  unfold pairProbability
  simp_rw [pairFraction_finite_eq_cut_zero (population ξ I n _) n
    (fun _ ha => birthGeneration_of_mem_population ξ I n _ ha)]

end DistinctPairs

section CutTransforms

/-! ## Transforms of the population present at a macroscopic cut -/

open MeasureTheory ProbabilityTheory MathlibExt.Probability MathlibExt.Probability.GaltonWatson
open Filter Topology Real Set Finset
open scoped ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (p b : Measure ℕ) [IsProbabilityMeasure p] [IsProbabilityMeasure b]
    (ξ : ℕ → Individual → Ω → ℕ) (I : ℕ → Ω → ℕ)
    (hξ : ∀ n a, HasLaw (ξ n a) p P) (hI : ∀ n, HasLaw (I n) b P)
    (hind : iIndepFun (β := fun _ : ℕ ⊕ (ℕ × Individual) => ℕ) (countInputs ξ I) P)
    (hc : (∫ i : ℕ, (i : ℝ) ∂p) = 1) (hv : 0 < Var[fun i : ℕ => (i : ℝ); p])
    (hb : Integrable (fun i : ℕ => (i : ℝ)) b)

include hξ hI hind hc hv hb in
/-- The unmarked and size-weighted transforms of the original cut-generation count,
including its dependence on the changing age of the descendant subtrees. -/
public theorem cut_count_transforms {k m : ℕ → ℕ} {v t : ℝ} (hv' : 0 < v) (ht : 0 < t)
    (hk : Tendsto k atTop atTop) (hm : Tendsto m atTop atTop)
    (hvlim : Tendsto (fun n : ℕ => (k n : ℝ) / m n) atTop (𝓝 v)) :
    let r := 2 / Var[fun i : ℕ => (i : ℝ); p]
    let γ := r * ∫ i : ℕ, (i : ℝ) ∂b
    let V := 1 + v * t / (r + t)
    let μ n := P.map fun x => (population ξ I (k n) x).card
    let q n := founderFactor p (m n) t (m n)
    Tendsto (fun n => pgf id (μ n) (q n)) atTop (𝓝 (V ^ (-γ))) ∧
      Tendsto (fun n => markedCount (μ n) (q n) / k n) atTop (𝓝 ((γ / r) * V ^ (-γ - 1))) := by
  intro r γ V μ q
  have hr : 0 < r := div_pos (by norm_num) hv
  let S n x := ((population ξ I (k n) x).card : ℝ) / k n
  let Z n x := (population ξ I (k n) x).card
  have hZ (n) : AEMeasurable (Z n) P := (measurable_of_countable Finset.card).comp_aemeasurable
    (aemeasurable_population ξ I (fun a i => (hξ a i).aemeasurable) (fun i =>
      (hI i).aemeasurable) _)
  have hS (n) : AEMeasurable (S n) P := (measurable_from_nat (f :=
    fun i : ℕ => (i : ℝ) / k n)).comp_aemeasurable (hZ n)
  let s n := -((k n : ℝ) * log (q n))
  let θ := v * (r * t / (r + t))
  have hθ : 0 < θ := by dsimp [θ]; positivity
  obtain ⟨_, hlog, _⟩ := diagonal_factors p hc hv ht
  have harg : Tendsto s atTop (𝓝 θ) := by
    apply (hvlim.mul (hlog.comp hm)).congr'
    filter_upwards [hm.eventually_gt_atTop 0] with n hn
    change (k n : ℝ) / m n * -((m n : ℝ) * log (q n)) = _
    dsimp [s]; field_simp [Nat.cast_ne_zero.mpr hn.ne']
  let L (y : ℝ) := ((r + y) / r) ^ (-γ)
  have hL (y : ℝ) (hy : 0 < y) : Tendsto (fun n => ∫ x, exp (-(y * S n x)) ∂P) atTop (𝓝 (L y)) :=
    (tendsto_population_laplace P p b ξ I hξ hI hind hc hv hb hy).comp hk
  have hV : (r + θ) / r = V := by dsimp [V, θ]; field_simp
  have H := laplace_moving_and_first P S hθ harg (gammaTransform_deriv (γ := γ) hr hθ) hS
    (fun n x => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hL
    (fun y hy => (gammaTransform_deriv (γ := γ) hr hy).continuousAt)
  have hLap : ∀ᶠ n in atTop, ∀ x, exp (-(s n * S n x)) = q n ^ Z n x := by
    filter_upwards [hk.eventually_gt_atTop 0, hm.eventually_gt_atTop 0] with n hn hmn x
    have hqn : 0 < q n := founderFactor_pos p (Nat.cast_pos.mpr hmn) ht.le (m n)
    conv_rhs => rw [← exp_log hqn, ← exp_nat_mul]
    congr 1
    dsimp only [s, S, Z, q]; field_simp [Nat.cast_ne_zero.mpr hn.ne']
  constructor
  · apply (H.1.congr' ?_).trans (by rw [hV])
    filter_upwards [hLap] with n hn
    rw [pgf, integral_map (hZ n) measurable_from_nat.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun x => hn x)
  · rw [neg_mul, neg_neg, hV] at H
    apply H.2.congr'
    filter_upwards [hLap] with n hn
    change _ = (∫ i : ℕ, q n ^ i * i ∂P.map (Z n)) / k n
    rw [integral_map (hZ n) measurable_from_nat.aestronglyMeasurable, ← integral_div]
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    change S n x * exp (-(s n * S n x)) = q n ^ Z n x * Z n x / k n
    rw [hn x]; dsimp only [S, Z]; ring

end CutTransforms

section CutLimit

/-! ## The conditional pairwise limit at an interior generation cut -/

open MeasureTheory ProbabilityTheory MathlibExt.Probability Real Set Filter Topology Finset
open scoped ProbabilityTheory

/-- Pairwise coalescence at or after an interior cut, with the limit written as the explicit
negative-binomial mixture of relative family shares. -/
public theorem tendsto_cut_pair_explicit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (p b : Measure ℕ) [IsProbabilityMeasure p] [IsProbabilityMeasure b]
    (ξ : ℕ → Individual → Ω → ℕ) (I : ℕ → Ω → ℕ)
    (hξ : ∀ n a, HasLaw (ξ n a) p P) (hI : ∀ n, HasLaw (I n) b P)
    (hind : iIndepFun (β := fun _ : ℕ ⊕ (ℕ × Individual) => ℕ) (countInputs ξ I) P)
    (hupp : p.real {0} + p.real {1} < 1) (hc : (∫ i : ℕ, (i : ℝ) ∂p) = 1)
    (h2 : Integrable (fun i : ℕ => (i : ℝ) ^ 2) p) (hb : Integrable (fun i : ℕ => (i : ℝ)) b)
    (hb0 : b.real {0} < 1) (hβ : 0 < ∫ i : ℕ, (i : ℝ) ∂b)
    {k : ℕ → ℕ} {u : ℝ} (hu : 0 < u) (hu1 : u < 1) (hk : Tendsto (fun n : ℕ =>
      (k n : ℝ) / n) atTop (𝓝 u)) :
    let γ := immigrationRatio p b
    Tendsto (fun n => pairProbability P ξ I n (fun z => (k n : ℕ∞) ≤ z ∧ z < (n : ℕ∞))) atTop
      (𝓝 (∑' j : ℕ, negBinomialPMF γ (1 - u) j * ((γ + 2 * j) / ((γ + j) * (γ + j + 1))))) := by
  let r := 2 / Var[fun i : ℕ => (i : ℝ); p]
  let β := ∫ i : ℕ, (i : ℝ) ∂b
  let γ := r * β
  have hv := critical_offspring_variance_pos p hc h2 hupp
  have hr : 0 < r := div_pos (by norm_num) hv
  have hγ : 0 < γ := mul_pos hr hβ
  have hγeq : immigrationRatio p b = γ := by
    have hLp := (memLp_two_iff_integrable_sq measurable_from_nat.aestronglyMeasurable).2 h2
    dsimp [γ, r, β, immigrationRatio, offspringVariance, immigrationMean]
    rw [variance_eq_sub hLp, hc, one_pow]; simp only [Pi.pow_apply]; ring
  let m (n : ℕ) := n - k n
  let v := u / (1 - u)
  have hv' : 0 < v := div_pos hu (sub_pos.mpr hu1)
  obtain ⟨hle, hkt, hmt, hmn, hvr⟩ := cut_scales hu hu1 hk
  let L (t : ℝ) := ((r + t / (1 - u)) / r) ^ (-γ)
  obtain ⟨hF, hval⟩ := cutKernel_integral hr hγ hu hu1
  have h0 : Tendsto L (𝓝[>] 0) (𝓝 1) := by
    have hId : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hbase := (((hId.div_const (1 - u)).const_add r).div_const r)
    simp only [zero_div, add_zero, div_self hr.ne'] at hbase
    simpa only [L, Function.comp_def, one_rpow] using
      (continuousAt_rpow_const 1 (-γ) (.inl one_ne_zero)).tendsto.comp hbase
  have htop : Tendsto L atTop (𝓝 0) := (tendsto_rpow_neg_atTop hγ).comp
    ((tendsto_atTop_add_const_left _ r (tendsto_id.atTop_div_const
      (sub_pos.mpr hu1))).atTop_div_const hr)
  let Z (n : ℕ) (x : Ω) := (population ξ I n x).card
  let S (n : ℕ) (x : Ω) := (Z n x : ℝ) / n
  have hS (n : ℕ) : AEMeasurable (S n) P := (measurable_of_countable
    (fun g : Finset Individual => (g.card : ℝ) / n)).comp_aemeasurable
    (aemeasurable_population ξ I (fun j a => (hξ j a).aemeasurable) (fun j =>
      (hI j).aemeasurable) n)
  have hbase (t : ℝ) (ht : 0 < t) := tendsto_population_laplace P p b ξ I hξ hI hind hc hv hb ht
  have hL (t : ℝ) (ht : 0 < t) : Tendsto (fun n => ∫ x,
    exp (-(t * (Z n x / (m n : ℝ)))) ∂P) atTop (𝓝 (L t)) := by
    have hscale : Tendsto (fun n : ℕ => t * (n / (m n : ℝ))) atTop (𝓝 (t / (1 - u))) := by
      rw [div_eq_mul_inv t (1 - u)]
      simpa only [m, inv_div] using (hmn.inv₀ (sub_pos.mpr hu1).ne').const_mul t
    have hmov := laplace_moving P S hS (fun n x => div_nonneg (Nat.cast_nonneg _)
      (Nat.cast_nonneg _)) hbase
      (fun y hy => (gammaTransform_deriv (γ := γ) hr hy).continuousAt) (div_pos ht
        (sub_pos.mpr hu1)) hscale
    apply hmov.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    change exp (-(t * (n / (m n : ℝ)) * ((Z n x : ℝ) / n))) = exp (-(t * ((Z n x : ℝ) / m n)))
    congr 2; field_simp [Nat.cast_ne_zero.mpr hn.ne']
  have htlt (t : ℝ) (ht : 0 < t) : Tendsto (fun n => t * ∫ x, exp (-(t * (Z n x / (m n : ℝ)))) *
      familySquares (population ξ I n x) (k n) (m n) ∂P) atTop (𝓝 (cutKernel r γ v t)) := by
    let μ (n : ℕ) := P.map (fun x => Z (k n) x)
    let q n := founderFactor p (m n) t (m n)
    let V := 1 + v * t / (r + t)
    obtain ⟨hd0, hd1⟩ := cut_count_transforms P p b ξ I hξ hI hind hc hv hb hv' ht hkt hmt hvr
    have hD := (diagonal_factors p hc hv ht).2.2.comp hmt
    have hpost := (tendsto_immigrant_squared_sum p b hc hv hb ht).comp hmt
    have hprod := (tendsto_cohort_laplace_product p b hc hv hb ht).comp hmt
    have H := (hprod.mul (((hvr.mul hd1).mul hD).add (hd0.mul hpost))).const_mul t
    have hpart : β * (r / (r + t) ^ 2) = γ / (r + t) ^ 2 := by dsimp [γ]; ring
    change Tendsto _ atTop (𝓝 (t * (((r + t) / r) ^ (-γ) *
      (v * ((γ / r) * V ^ (-γ - 1)) * (2 * r ^ 2 / (r + t) ^ 3) + V ^ (-γ) * (β *
        (r / (r + t) ^ 2)))))) at H
    rw [hpart] at H
    apply H.congr'
    filter_upwards [hle, hkt.eventually_gt_atTop 0,
      hmt.eventually_gt_atTop 0] with n hkn hkpos hmpos
    apply congrArg (t * ·)
    have hform := finite_cohort_tilt P p b ξ I hξ hI hind (k n) (m n) hc hv
      (Nat.cast_pos.mpr hmpos) ht
    have he : k n + m n = n := Nat.add_sub_of_le hkn
    rw [he] at hform
    refine Eq.trans ?_ hform.symm
    simp only [Function.comp_apply]
    congr 2
    change (k n / (m n : ℝ)) * (markedCount (μ n) (q n) / k n) *
      ((m n : ℝ) * founderSquare p (m n) t (m n) / q n) =
      markedCount (μ n) (q n) * (founderSquare p (m n) t (m n) / q n)
    have hmpos' : m n ≠ 0 := hmpos.ne'
    have hqpos : q n ≠ 0 := (founderFactor_pos p (Nat.cast_pos.mpr hmpos) ht.le _).ne'
    field_simp [Nat.cast_ne_zero.mpr hkpos.ne', Nat.cast_ne_zero.mpr hmpos', hqpos]
  have HH := pairProbability_of_tilted P p b ξ I hξ hI hind hupp hc h2 hb hb0 hβ hle
    (d := fun n => (m n : ℝ)) (fun _ => Nat.cast_nonneg _) (hmt.eventually_gt_atTop 0 |>.mono
      fun n hn => Nat.cast_ne_zero.mpr hn.ne') hF h0 htop hL htlt
  simpa only [hval, hγeq] using HH

end CutLimit

@[expose] public section Coalescence

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

private theorem jumpIntensity_eq (s γ : ℝ) : familyIntensity s γ = gammaJumpIntensity
    (2 / s) γ := by
  unfold familyIntensity gammaJumpIntensity
  congr 1
  funext x
  rw [show 2 * x / s = 2 / s * x by ring]

private theorem poisson_on {Θ : Type*} [MeasurableSpace Θ] {Q : Measure Θ} {W : Θ → Measure ℝ}
    {s γ : ℝ} (h : IsFamilyPoissonMeasure Q W (familyIntensity s γ)) :
    PoissonCountsOn Q W (gammaJumpIntensity (2 / s) γ) (Set.Ioi 0) := by
  rw [← jumpIntensity_eq]
  exact h

/-- Expected unaugmented squared share in the coalescence model. -/
public theorem integral_poissonFamilyRatio {Θ : Type*} [MeasurableSpace Θ] {Q : Measure Θ}
    [IsProbabilityMeasure Q] {W : Θ → Measure ℝ} {s γ : ℝ} (hs : 0 < s) (hγ : 0 < γ)
    (h : IsFamilyPoissonMeasure Q W (familyIntensity s γ)) :
    (∫ x, poissonFamilyRatio (W x) ∂Q) = 1 / (γ + 1) := gamma_ratio_integral hs hγ (poisson_on h)

/-- Expected squared share with a fixed number of additional surviving cut ancestors. -/
public theorem integral_phi_count {Θ : Type*} [MeasurableSpace Θ] {Q : Measure Θ}
    [IsProbabilityMeasure Q] {W : Θ → Measure ℝ} {ω : ℕ → Θ → ℝ} {s γ : ℝ} (hs : 0 < s) (hγ : 0 < γ)
    (h : IsFamilyPoissonMeasure Q W (familyIntensity s γ))
    (hw : ∀ i, HasLaw (ω i) (expMeasure (2 / s)) Q) (hi : iIndepFun ω Q) (j : ℕ) :
    (∫ x, phi Q ω j (W x) ∂Q) = (γ + 2 * j) / ((γ + j) * (γ + j + 1)) :=
  augmentedShare_integral hs hγ (poisson_on h) hw hi j

/-- The expected cut share under the supplied negative-binomial count law. -/
public theorem integral_phi_negBinomial {Θ : Type*} [MeasurableSpace Θ] {Q : Measure Θ}
    [IsProbabilityMeasure Q] {ω : ℕ → Θ → ℝ} {W : Θ → Measure ℝ} {N : Θ → ℕ}
    {s γ u : ℝ} (hs : 0 < s) (hγ : 0 < γ) (h : IsFamilyPoissonMeasure Q W (familyIntensity s γ))
    (hw : ∀ i, HasLaw (ω i) (expMeasure (2 / s)) Q) (hi : iIndepFun ω Q)
    (hN : AEMeasurable N Q) (hpm : ∀ j, Q.real {x | N x = j} = negBinomialPMF γ (1 - u) j)
    (hNW : IndepFun N W Q) : (∫ x, phi Q ω (N x) (W x) ∂Q) =
      ∑' j : ℕ, negBinomialPMF γ (1 - u) j * ((γ + 2 * j) / ((γ + j) * (γ + j + 1))) :=
  augmentedShare_negBinomial hs hγ (poisson_on h) hw hi hN hpm hNW

/-- **Coalescence limits for a critical Galton–Watson process with immigration.**
All offspring and immigration counts are jointly independent, with respective common
probability laws `p` and `b`. Assumption 1 is `0 < p₀ + p₁ < 1`, offspring mean one and finite
second moment, `b₀ < 1`, and finite immigration mean. It gives `σ² > 0`, `β > 0` and `γ = 2β/σ²`.
The probability of a pair's MRCA lying in `[k,n)`, conditional on `Zₙ > 1`,
tends to `E φ(Nᵤᴵ,W)` whenever `k/n → u ∈ (0,1)`. The conditional probability of a finite
pairwise MRCA tends to the expected Poisson squared-mass ratio; the conditional probability
of a finite common ancestor of the whole nonempty population tends to zero. The unconditional
probability that the oldest surviving immigrant family arrived after `k` tends to `(1-u)^γ`.
MRCA times are absolute generations, and distinct immigrant founders never coalesce.

The first limit quantifies its auxiliary data only at the selected `u`: the inner expectation
in `φ` uses i.i.d. exponential sizes of rate `2/σ²`; the outer expectation uses independent
`Nᵤᴵ` and `W`, where `W` is a Poisson random measure with intensity `γ exp(-2r/σ²)/r dr` and
`Nᵤᴵ` has negative binomial mass `negBinomialPMF γ (1-u) k` for every `k : ℕ`, including zero.
Since `φ` integrates with its count and measure fixed, no additional independence from its
inner integration variables is needed. The second limit needs only the Poisson random measure;
the whole-population and oldest-family limits need no auxiliary probability space or laws.

For `γ > 0` and `0 < u < 1`, the general Greenwood–Yule APIs
`ProbabilityTheory.poissonMixtureReal_gammaMeasure` and
`ProbabilityTheory.negBinomialReal_eq_negBinomialPMF`, at Gamma shape `γ` and rate `(1-u)/u`,
identify the negative binomial mass at every natural count, including zero. This identity does
not prescribe the law of an arbitrary supplied count; that law is a separate hypothesis.

Source: R.-L. Liu, Y.-X. Ren and Y. Wang, "Coalescence times for critical Galton–Watson processes
with immigration", Statistics and Probability Letters 210 (2024), 110121,
https://doi.org/10.1016/j.spl.2024.110121. Numbering from https://arxiv.org/abs/2307.07384v1:
Section 1, Assumption 1 and Theorems 1.1–1.2; Section 2, Corollary 2.6. -/
theorem tendsto_coalescence_immigration
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (p b : Measure ℕ) [IsProbabilityMeasure p] [IsProbabilityMeasure b]
    (ξ : ℕ → Individual → Ω → ℕ) (I : ℕ → Ω → ℕ)
    (hξ : ∀ n a, HasLaw (ξ n a) p P) (hI : ∀ n, HasLaw (I n) b P)
    (hind : iIndepFun (β := fun _ : ℕ ⊕ (ℕ × Individual) => ℕ)
      (fun j => match j with
      | .inl n => I n
      | .inr (n, a) => ξ n a) P)
    (hp₀₁ : 0 < p.real {0} + p.real {1} ∧ p.real {0} + p.real {1} < 1)
    (hcritical : (∫ j : ℕ, (j : ℝ) ∂p) = 1)
    (hsecond : Integrable (fun j : ℕ => (j : ℝ) ^ 2) p)
    (hb₀ : b.real {0} < 1)
    (hmean : Integrable (fun j : ℕ => (j : ℝ)) b) :
    (∀ u : ℝ, 0 < u → u < 1 →
      ∀ {Θ : Type*} [MeasurableSpace Θ] (Q : Measure Θ) [IsProbabilityMeasure Q]
        (ω : ℕ → Θ → ℝ) (W : Θ → Measure ℝ) (N : Θ → ℕ),
      (∀ i, HasLaw (ω i) (expMeasure (2 / offspringVariance p)) Q) →
      iIndepFun ω Q →
      IsFamilyPoissonMeasure Q W
        (familyIntensity (offspringVariance p) (immigrationRatio p b)) →
      AEMeasurable N Q →
      (∀ j : ℕ, Q.real {θ | N θ = j} = negBinomialPMF (immigrationRatio p b) (1 - u) j) →
      IndepFun N W Q → ∀ k : ℕ → ℕ,
      Tendsto (fun n => (k n : ℝ) / (n : ℝ)) atTop (𝓝 u) →
      Tendsto (fun n => pairProbability P ξ I n (fun x => (k n : ℕ∞) ≤ x ∧ x < (n : ℕ∞)))
        atTop (𝓝 (∫ θ, phi Q ω (N θ) (W θ) ∂Q))) ∧
    (∀ {Θ : Type*} [MeasurableSpace Θ] (Q : Measure Θ) [IsProbabilityMeasure Q]
      (W : Θ → Measure ℝ),
      IsFamilyPoissonMeasure Q W
        (familyIntensity (offspringVariance p) (immigrationRatio p b)) →
      Tendsto (fun n => pairProbability P ξ I n (fun x => x < ⊤))
        atTop (𝓝 (∫ θ, poissonFamilyRatio (W θ) ∂Q))) ∧
    Tendsto (fun n =>
      P.real {η | 0 < (population ξ I n η).card ∧
        coalescenceGeneration (population ξ I n η) < ⊤} /
      P.real {η | 0 < (population ξ I n η).card}) atTop (𝓝 0) ∧
    (∀ u : ℝ, 0 < u → u < 1 → ∀ k : ℕ → ℕ,
      Tendsto (fun n => (k n : ℝ) / (n : ℝ)) atTop (𝓝 u) →
      Tendsto (fun n => P.real {η | (k n : ℕ∞) < oldestImmigration (population ξ I n η)})
        atTop (𝓝 ((1 - u) ^ immigrationRatio p b))) := by
  have hγ := ratio_pos p b hp₀₁.2 hcritical hsecond hmean hb₀
  have hLp := (memLp_two_iff_integrable_sq measurable_from_nat.aestronglyMeasurable).2 hsecond
  have hv := critical_offspring_variance_pos p hcritical hsecond hp₀₁.2
  rw [variance_eq_sub hLp, hcritical, one_pow] at hv
  have hs : 0 < offspringVariance p := hv
  have hβ : 0 < immigrationMean b := by
    have hh := (div_pos_iff_of_pos_right hs).1 hγ
    exact pos_of_mul_pos_right hh (by norm_num)
  refine ⟨?_, ?_, tendsto_total_coalescence P p b ξ I hξ hI hind hp₀₁.2 hcritical hsecond hmean hb₀,
    fun _ _ hu _ hk => tendsto_oldest_immigration P p b ξ I hξ hI hind hp₀₁.2
      hcritical hsecond hmean hu hk⟩
  · intro u hu hu1 Θ mΘ Q hQ ω W N hw hi hW hN hm hNW k hk
    rw [integral_phi_negBinomial hs hγ hW hw hi hN hm hNW]
    exact tendsto_cut_pair_explicit P p b ξ I hξ hI hind hp₀₁.2 hcritical hsecond
      hmean hb₀ hβ hu hu1 hk
  · intro Θ mΘ Q hQ W hW
    rw [integral_poissonFamilyRatio hs hγ hW]
    exact tendsto_finite_pair_explicit P p b ξ I hξ hI hind hp₀₁.2 hcritical hsecond hmean hb₀ hβ

end Coalescence

end WantedExt.Biology.GaltonWatsonImmigrationCoalescenceWanted
