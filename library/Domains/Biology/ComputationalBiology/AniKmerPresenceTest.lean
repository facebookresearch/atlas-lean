/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import MathlibExt.Probability.Distributions.SetBernoulliCount
public import MathlibExt.Probability.Statistics.ExactTests.BinomialQuantileCut
import Mathlib.MeasureTheory.MeasurableSpace.NCard

/-!
# A binomial `k`-mer test for microbial presence above an ANI threshold

In the simple mutation model a genome with average nucleotide identity (ANI) `a ∈ [0, 1]` to a
reference mutates each site independently with probability `1 - a`. For a FracMinHash sketch `G`
of the reference's `k`-mers, assuming that each sketched `k`-mer occurs once in the genome, that
sketched `k`-mers do not overlap and that mutation never creates a sketched `k`-mer, each sketched
`k`-mer survives independently with probability `a ^ k`. The sketch of the mutated genome is then
the random set `G^a = {g ∈ G | χ_g = 1}` with independent `χ_g ~ Bernoulli(a ^ k)`, whose law is
`mutatedSketch G k a = setBer(G, a ^ k)`. A metagenomic sample is the union
`S = ⋃ i, G_i^{a_i}` over `N` references, with `a_i = 0` for absent organisms; `sampleSketch`
is its law when the mutated sketches are independent.

The hypothesis boundary `q(n, k, A, α)` is the largest `q ≤ n` with `α ≤ P(X ≥ q)` for
`X ~ Bin(n, A ^ k)`. The test declares the organism present when the sample shares at least `q`
sketched `k`-mers with it. Because the binomial upper tail is nondecreasing in the success
probability, for a level `α ≤ 1` and ANIs `0 ≤ A ≤ a` the test has false-negative probability at
most `1 - α`; with a minimum coverage `C`, the boundary `q(⌊C n⌋, k, A, α)` gives the same bound
for every set of at least `C n` covered `k`-mers. For `N ≥ 1` references the test is applied to
the exclusive `k`-mers `G̃_i = G_i \ ⋃_{j ≠ i} G_j` and to `S_i = G̃_i ∩ S`. The count `|S_i|` is
then `Bin(|G̃_i|, a_i ^ k)` for every joint law of the mutated sketches with the model's marginals.

For a `k`-mer length `k ≥ 1`, a threshold `A ∈ [0, 1]`, a level `1 / 2 ≤ α < 1` and a boundary
`q ≥ 1`, the alternative significance ANI `a_i^α` is the unique ANI in `[0, 1]` at which the test
accepts with probability `1 - α`; it lies in `(0, 1)`, it is at most `A`, and an organism with a
true ANI less than `a_i^α` is accepted with probability less than `1 - α`.

## Main definitions

* `mutatedSketch G k a`: the law `setBer(G, a ^ k)` of the randomly mutated sketch `G^a`.
* `sampleSketch G k a`: the law of `S = ⋃ i, G_i^{a_i}` for independent mutated sketches.
* `exclusiveKmers G i`: the exclusive `k`-mers `G̃_i = G_i \ ⋃_{j ≠ i} G_j`.
* `hypothesisBoundary n k A α`: the hypothesis boundary `q(n, k, A, α)`.
* `altSignificanceANI n k A α`: the alternative significance ANI `a^α`.

## Main results

* `map_ncard_mutatedSketch`: `|G^a| ~ Bin(|G|, a ^ k)`.
* `mutatedSketch_real_ncard_lt_hypothesisBoundary_le`: for `α ≤ 1` and `0 ≤ A ≤ a`, the
  single-reference test has false-negative probability at most `1 - α`.
* `mutatedSketch_real_ncard_lt_hypothesisBoundary_coverage_le`: the same for a covered set `H`
  with `C |G| ≤ |H|` and the boundary `q(⌊C |G|⌋, k, A, α)`.
* `disjoint_exclusiveKmers`: exclusive `k`-mers of distinct references are disjoint.
* `measureReal_le_ncard_inter_exclusiveKmers` and
  `sampleSketch_real_le_ncard_inter_exclusiveKmers`: `|S_i| ~ Bin(|G̃_i|, a_i ^ k)`.
* `measureReal_ncard_inter_exclusiveKmers_lt_le`: for `α ≤ 1` and `0 ≤ A ≤ a_i`, the test on
  exclusive `k`-mers has false-negative probability at most `1 - α`.
* `altSignificanceANI_spec` and `measureReal_falsePositive_altSignificanceANI`: the power proxy,
  for `k ≥ 1`, `A ∈ [0, 1]`, `1 / 2 ≤ α < 1` and `q ≥ 1`.

## Conventions

The type `κ` of `k`-mers is any countable type (for instance strings of length `k` over the DNA
alphabet), and the `k`-mer length enters only through the survival probability `a ^ k`. A
sketch is a finite set of `k`-mers, and probabilities of events on random sets use Mathlib's
measurable structure on `Set κ`.

## References

* D. Koslicki, S. White, C. Ma, A. Novikov, *YACHT: an ANI-based statistical test to detect
  microbial presence/absence in a metagenomic sample*, Bioinformatics 40 (2024) btae047,
  Section 2 (Definitions 1-5, Algorithms 1-3 and Eq. (1)),
  https://doi.org/10.1093/bioinformatics/btae047.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set unitInterval
open MathlibExt.Probability.Statistics.ExactTests

namespace Domains.Biology.ComputationalBiology.AniKmerPresenceTest

variable {κ : Type*}

/-! ### The mutation model -/

/-- **Randomly mutated sketch.** For a finite sketch `G` of `k`-mers, the `k`-mer length `k` and
an ANI `a ∈ [0, 1]`, `mutatedSketch G k a = setBer(G, a ^ k)` is the law of the random set
`G^a = {g ∈ G | χ_g = 1}`, where the `χ_g` are independent with `P(χ_g = 1) = a ^ k`.

Source: D. Koslicki, S. White, C. Ma, A. Novikov, Bioinformatics 40 (2024) btae047, Section 2.2,
Definition 1, https://doi.org/10.1093/bioinformatics/btae047. -/
noncomputable abbrev mutatedSketch (G : Finset κ) (k : ℕ) (a : I) : Measure (Set κ) :=
  setBer((G : Set κ), a ^ k)

/-- **Randomly mutated sample sketch.** For `N` finite reference sketches `G i`, the `k`-mer
length `k` and ANIs `a i ∈ [0, 1]`, `sampleSketch G k a` is the law of the union
`S = ⋃ i, G_i^{a_i}` of independent randomly mutated sketches: the pushforward of the product
measure `Measure.pi fun i => mutatedSketch (G i) k (a i)` on `Fin N → Set κ` by
`T ↦ ⋃ i, T i`.

Source: D. Koslicki, S. White, C. Ma, A. Novikov, Bioinformatics 40 (2024) btae047, Section 2.2,
Definition 2, https://doi.org/10.1093/bioinformatics/btae047. -/
noncomputable def sampleSketch {N : ℕ} (G : Fin N → Finset κ) (k : ℕ) (a : Fin N → I) :
    Measure (Set κ) :=
  (Measure.pi fun i => mutatedSketch (G i) k (a i)).map fun T => ⋃ i, T i

/-- **Exclusive `k`-mers.** For a family of sketches `G i`, `exclusiveKmers G i` is the set
`G̃_i = G i \ ⋃_{j ≠ i} G j` of `k`-mers of `G i` that lie in no other sketch.

Source: D. Koslicki, S. White, C. Ma, A. Novikov, Bioinformatics 40 (2024) btae047, Section 2.5,
Definition 4, https://doi.org/10.1093/bioinformatics/btae047. -/
def exclusiveKmers {ι : Type*} (G : ι → Finset κ) (i : ι) : Set κ :=
  (G i : Set κ) \ ⋃ (j) (_ : j ≠ i), (G j : Set κ)

/-- **Hypothesis boundary.** For `n` `k`-mers, the `k`-mer length `k`, an ANI threshold `A` and a
level `α`, `hypothesisBoundary n k A α = binomQuantileCut n (A ^ k) α`: the largest `q ≤ n` with
`α ≤ binomTail n q (A ^ k) = ∑_{q ≤ j ≤ n} C(n, j) (A ^ k) ^ j (1 - A ^ k) ^ (n - j)`, and `0` if
no `q ≤ n` satisfies this inequality.

Source: D. Koslicki, S. White, C. Ma, A. Novikov, Bioinformatics 40 (2024) btae047, Section 2.3,
Definition 3, https://doi.org/10.1093/bioinformatics/btae047. -/
noncomputable def hypothesisBoundary (n k : ℕ) (A α : ℝ) : ℕ :=
  binomQuantileCut n (A ^ k) α

/-- **Alternative significance ANI.** For `n` exclusive `k`-mers, the `k`-mer length `k`, an ANI
threshold `A` and a level `α`, `altSignificanceANI n k A α = L ^ (k : ℝ)⁻¹` (a real power), where
`L = binomAltLevel n (A ^ k) α = inf {p ∈ [0, 1] | 1 - α ≤ binomTail n q p}` with
`q = hypothesisBoundary n k A α` and `inf ∅ = 0`; at `k = 0` the exponent `(0 : ℝ)⁻¹` is `0`
and the value is `1`.

Source: D. Koslicki, S. White, C. Ma, A. Novikov, Bioinformatics 40 (2024) btae047, Section 2.6,
Definition 5 and Eq. (1), https://doi.org/10.1093/bioinformatics/btae047. -/
noncomputable def altSignificanceANI (n k : ℕ) (A α : ℝ) : ℝ :=
  binomAltLevel n (A ^ k) α ^ ((k : ℝ)⁻¹)

/-! ### A single reference -/

/-- **The number of surviving sketched `k`-mers is binomial.** For a finite sketch `G` of a
countable type of `k`-mers, the `k`-mer length `k` and an ANI `a ∈ [0, 1]`, the size `|G^a|` of
the randomly mutated sketch has the binomial law `Bin(|G|, a ^ k)`.

Source: D. Koslicki, S. White, C. Ma, A. Novikov, Bioinformatics 40 (2024) btae047, Section 2.3,
https://doi.org/10.1093/bioinformatics/btae047. -/
theorem map_ncard_mutatedSketch [Countable κ] (G : Finset κ) (k : ℕ) (a : I) :
    (mutatedSketch G k a).map Set.ncard = binomial G.card (a ^ k) := by
  rw [mutatedSketch, map_ncard_setBernoulli G.finite_toSet, Set.ncard_coe_finset]

/-- **False-negative control of the single-reference test.** Let `G` be a finite sketch of a
countable type of `k`-mers, let `k` be the `k`-mer length, let `A ≥ 0` be the ANI threshold and
`α ≤ 1` the level, and let the true ANI `a ∈ [0, 1]` satisfy `A ≤ a`. Then the randomly mutated
sketch `G^a` contains fewer than `q(|G|, k, A, α)` `k`-mers with probability at most `1 - α`:

$$P\bigl(|G^a| < q(|G|, k, A, \alpha)\bigr) \le 1 - \alpha.$$

Source: D. Koslicki, S. White, C. Ma, A. Novikov, Bioinformatics 40 (2024) btae047, Section 2.3,
Definition 3 and Algorithm 1, https://doi.org/10.1093/bioinformatics/btae047. -/
theorem mutatedSketch_real_ncard_lt_hypothesisBoundary_le [Countable κ] {G : Finset κ} {k : ℕ}
    {A α : ℝ} {a : I} (hα : α ≤ 1) (hA : 0 ≤ A) (hAa : A ≤ a) :
    (mutatedSketch G k a).real {T | T.ncard < hypothesisBoundary G.card k A α} ≤ 1 - α := by
  have h := setBernoulli_real_ncard_inter_lt G.finite_toSet (a ^ k) Set.univ
    (hypothesisBoundary G.card k A α)
  simp only [Set.inter_univ, Set.ncard_coe_finset, Set.Icc.coe_pow] at h
  rw [mutatedSketch, h]
  have := le_binomTail_binomQuantileCut_of_le (n := G.card) hα (pow_nonneg hA k)
    (pow_le_pow_left₀ hA hAa k) (pow_le_one₀ a.2.1 a.2.2) le_rfl
  rw [hypothesisBoundary]
  linarith

/-- **False-negative control with a minimum coverage.** Let `G` be a finite sketch of a countable
type of `k`-mers, let `C` be the minimum coverage, and let `H` be any finite set of `k`-mers with
`C |G| ≤ |H|` (for instance the `k`-mers of the reference that the sample covers). Let `A ≥ 0` be
the ANI threshold, `α ≤ 1` the level, and let the true ANI `a ∈ [0, 1]` satisfy `A ≤ a`. Then the
randomly mutated sketch `H^a` contains fewer than `q(⌊C |G|⌋, k, A, α)` `k`-mers with probability
at most `1 - α`.

Source: D. Koslicki, S. White, C. Ma, A. Novikov, Bioinformatics 40 (2024) btae047, Section 2.4,
Algorithm 2, https://doi.org/10.1093/bioinformatics/btae047. -/
theorem mutatedSketch_real_ncard_lt_hypothesisBoundary_coverage_le [Countable κ]
    {G H : Finset κ} {k : ℕ} {A α C : ℝ} {a : I} (hα : α ≤ 1) (hA : 0 ≤ A) (hAa : A ≤ a)
    (hC : C * G.card ≤ H.card) :
    (mutatedSketch H k a).real {T | T.ncard < hypothesisBoundary ⌊C * G.card⌋₊ k A α} ≤
      1 - α := by
  have hfl : ⌊C * G.card⌋₊ ≤ H.card := (Nat.floor_mono hC).trans (Nat.floor_natCast _).le
  have h := setBernoulli_real_ncard_inter_lt H.finite_toSet (a ^ k) Set.univ
    (hypothesisBoundary ⌊C * G.card⌋₊ k A α)
  simp only [Set.inter_univ, Set.ncard_coe_finset, Set.Icc.coe_pow] at h
  rw [mutatedSketch, h]
  have := le_binomTail_binomQuantileCut_of_le hα (pow_nonneg hA k)
    (pow_le_pow_left₀ hA hAa k) (pow_le_one₀ a.2.1 a.2.2) hfl
  rw [hypothesisBoundary]
  linarith

/-! ### Several references -/

/-- **Exclusive `k`-mers of distinct references are disjoint.** For a family of sketches `G` and
indices `i ≠ j`, `exclusiveKmers G i` and `exclusiveKmers G j` are disjoint, so no `k`-mer of the
sample supports two organisms.

Source: D. Koslicki, S. White, C. Ma, A. Novikov, Bioinformatics 40 (2024) btae047, Section 2.5,
Definition 4, https://doi.org/10.1093/bioinformatics/btae047. -/
theorem disjoint_exclusiveKmers {ι : Type*} (G : ι → Finset κ) {i j : ι} (hij : i ≠ j) :
    Disjoint (exclusiveKmers G i) (exclusiveKmers G j) := by
  rw [Set.disjoint_left]
  rintro x ⟨hxi, -⟩ ⟨-, hxj⟩
  exact hxj (Set.mem_iUnion₂.mpr ⟨i, hij, hxi⟩)

/-- Probabilities of events about the exclusive count of the sample are those of the `i`-th
mutated sketch. -/
private theorem measureReal_union_inter_exclusiveKmers [Countable κ] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ} {G : Fin N → Finset κ} {k : ℕ} {a : Fin N → I}
    {X : Fin N → Ω → Set κ} (hX : ∀ j, IsSetBernoulli (X j) (G j) (a j ^ k) P) (i : Fin N)
    (R : ℕ → Prop) :
    P.real {ω | R ((⋃ j, X j ω) ∩ exclusiveKmers G i).ncard} =
      (mutatedSketch (G i) k (a i)).real {T | R (T ∩ exclusiveKmers G i).ncard} := by
  have hae : ∀ᵐ ω ∂P, ∀ j, X j ω ⊆ G j :=
    ae_all_iff.mpr fun j => (hX j).ae_subset_of_setBernoulli
  have key (ω : Ω) (hω : ∀ j, X j ω ⊆ G j) :
      (⋃ j, X j ω) ∩ exclusiveKmers G i = X i ω ∩ exclusiveKmers G i := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iUnion]
    constructor
    · rintro ⟨⟨j, hj⟩, hx⟩
      by_cases hji : j = i
      · subst hji
        exact ⟨hj, hx⟩
      · exact absurd (Set.mem_iUnion₂.mpr ⟨j, hji, hω j hj⟩) hx.2
    · rintro ⟨hj, hx⟩
      exact ⟨⟨i, hj⟩, hx⟩
  have hcongr : {ω | R ((⋃ j, X j ω) ∩ exclusiveKmers G i).ncard} =ᵐ[P]
      X i ⁻¹' {T | R (T ∩ exclusiveKmers G i).ncard} :=
    hae.mono fun ω hω => by
      change R _ ↔ R _
      rw [key ω hω]
  have hR : MeasurableSet {n : ℕ | R n} := MeasurableSet.of_discrete
  have hS : MeasurableSet {T : Set κ | R (T ∩ exclusiveKmers G i).ncard} :=
    (measurable_ncard.comp (measurable_id.inter measurable_const)) hR
  change _ = (setBer((G i : Set κ), a i ^ k)).real _
  rw [measureReal_congr hcongr, ← (hX i).map_eq, measureReal_def, measureReal_def,
    Measure.map_apply₀ (hX i).aemeasurable hS.nullMeasurableSet]

/-- **The exclusive count of the sample is binomial.** Let `G i`, `i < N`, be finite sketches of a
countable type of `k`-mers, let `k` be the `k`-mer length and `a i ∈ [0, 1]` the ANIs, and let
`X i` be random sets on a measurable space with measure `P` such that each `X i` has the law
`setBer(G i, a i ^ k)` of the randomly mutated sketch `G_i^{a_i}` (the joint law is arbitrary). For
the sample `S = ⋃ j, X j`, every `i` and every `q ∈ ℕ`,

$$P\bigl(|S \cap \tilde G_i| \ge q\bigr) =
  \sum_{j = q}^{m} \binom{m}{j} a_i^{kj} (1 - a_i^k)^{m - j}, \qquad m = |\tilde G_i|,$$

that is, `|S_i| ~ Bin(|G̃_i|, a_i ^ k)`.

Source: D. Koslicki, S. White, C. Ma, A. Novikov, Bioinformatics 40 (2024) btae047, Sections 2.2,
2.3 and 2.5 (Definitions 1, 2 and 4), https://doi.org/10.1093/bioinformatics/btae047. -/
theorem measureReal_le_ncard_inter_exclusiveKmers [Countable κ] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℕ} {G : Fin N → Finset κ} {k : ℕ} {a : Fin N → I}
    {X : Fin N → Ω → Set κ} (hX : ∀ j, IsSetBernoulli (X j) (G j) (a j ^ k) P) (i : Fin N)
    (q : ℕ) :
    P.real {ω | q ≤ ((⋃ j, X j ω) ∩ exclusiveKmers G i).ncard} =
      binomTail (exclusiveKmers G i).ncard q ((a i : ℝ) ^ k) := by
  have hsub : (G i : Set κ) ∩ exclusiveKmers G i = exclusiveKmers G i :=
    Set.inter_eq_right.mpr Set.sdiff_subset
  rw [measureReal_union_inter_exclusiveKmers hX i (q ≤ ·), mutatedSketch,
    setBernoulli_real_le_ncard_inter (G i).finite_toSet, hsub, Set.Icc.coe_pow]

/-- **The exclusive count under the independent sample law.** For finite sketches `G i`, `i < N`,
of a countable type of `k`-mers, the `k`-mer length `k`, ANIs `a i ∈ [0, 1]`, an index `i` and
`q ∈ ℕ`, the sample `S` with law `sampleSketch G k a` satisfies
`P(|S ∩ G̃_i| ≥ q) = binomTail |G̃_i| q (a_i ^ k)`.

Source: D. Koslicki, S. White, C. Ma, A. Novikov, Bioinformatics 40 (2024) btae047, Sections 2.2,
2.3 and 2.5 (Definitions 1, 2 and 4), https://doi.org/10.1093/bioinformatics/btae047. -/
theorem sampleSketch_real_le_ncard_inter_exclusiveKmers [Countable κ] {N : ℕ}
    (G : Fin N → Finset κ) (k : ℕ) (a : Fin N → I) (i : Fin N) (q : ℕ) :
    (sampleSketch G k a).real {S | q ≤ (S ∩ exclusiveKmers G i).ncard} =
      binomTail (exclusiveKmers G i).ncard q ((a i : ℝ) ^ k) := by
  have hU : Measurable fun T : Fin N → Set κ => ⋃ j, T j :=
    Measurable.of_mem fun x => by
      simp only [Set.mem_iUnion]
      exact Measurable.exists fun j => (measurable_pi_apply j).mem
  have hq : MeasurableSet {n : ℕ | q ≤ n} := MeasurableSet.of_discrete
  have hS : MeasurableSet {S : Set κ | q ≤ (S ∩ exclusiveKmers G i).ncard} :=
    (measurable_ncard.comp (measurable_id.inter measurable_const)) hq
  have hX (j : Fin N) : IsSetBernoulli (fun T : Fin N → Set κ => T j) (G j) (a j ^ k)
      (Measure.pi fun i => mutatedSketch (G i) k (a i)) :=
    ⟨(measurable_pi_apply j).aemeasurable, (measurePreserving_eval _ j).map_eq⟩
  rw [sampleSketch, map_measureReal_apply hU hS]
  exact measureReal_le_ncard_inter_exclusiveKmers hX i q

/-- **False-negative control of the test on exclusive `k`-mers.** Let `G i`, `i < N`, be finite
sketches of a countable type of `k`-mers, let `k` be the `k`-mer length and `a i ∈ [0, 1]` the
ANIs, and let `X i` be random sets under `P`, each with the law `setBer(G i, a i ^ k)` of the
randomly mutated sketch `G_i^{a_i}`. Let `A ≥ 0` be the ANI threshold and `α ≤ 1` the level. If
`A ≤ a i`, then for the sample `S = ⋃ j, X j` the test on the exclusive `k`-mers of reference `i`
misses the organism with probability at most `1 - α`:

$$P\bigl(|S \cap \tilde G_i| < q(|\tilde G_i|, k, A, \alpha)\bigr) \le 1 - \alpha.$$

Source: D. Koslicki, S. White, C. Ma, A. Novikov, Bioinformatics 40 (2024) btae047, Sections 2.3
and 2.5 (Definition 3, Algorithms 1 and 3), https://doi.org/10.1093/bioinformatics/btae047. -/
theorem measureReal_ncard_inter_exclusiveKmers_lt_le [Countable κ] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ} {G : Fin N → Finset κ} {k : ℕ} {a : Fin N → I}
    {X : Fin N → Ω → Set κ} (hX : ∀ j, IsSetBernoulli (X j) (G j) (a j ^ k) P) (i : Fin N)
    {A α : ℝ} (hα : α ≤ 1) (hA : 0 ≤ A) (hAa : A ≤ a i) :
    P.real {ω | ((⋃ j, X j ω) ∩ exclusiveKmers G i).ncard <
      hypothesisBoundary (exclusiveKmers G i).ncard k A α} ≤ 1 - α := by
  have hsub : (G i : Set κ) ∩ exclusiveKmers G i = exclusiveKmers G i :=
    Set.inter_eq_right.mpr Set.sdiff_subset
  rw [measureReal_union_inter_exclusiveKmers hX i (· < hypothesisBoundary _ k A α), mutatedSketch,
    setBernoulli_real_ncard_inter_lt (G i).finite_toSet, hsub, Set.Icc.coe_pow]
  have := le_binomTail_binomQuantileCut_of_le (n := (exclusiveKmers G i).ncard) hα
    (pow_nonneg hA k) (pow_le_pow_left₀ hA hAa k) (pow_le_one₀ (a i).2.1 (a i).2.2) le_rfl
  rw [hypothesisBoundary]
  linarith

/-! ### The power proxy -/

/-- **Characterization of the alternative significance ANI.** Let `n` be the number of exclusive
`k`-mers, `k ≠ 0` the `k`-mer length, `A ∈ [0, 1]` the ANI threshold and `1 / 2 ≤ α < 1` the
level, and assume that `q = q(n, k, A, α) ≥ 1`. Then `a^α = altSignificanceANI n k A α` lies in
`(0, 1)`, it solves `P(Bin(n, (a^α) ^ k) ≥ q) = 1 - α`, it is the only ANI in `[0, 1]` that does,
it satisfies `a^α ≤ A`, and every ANI `a ∈ [0, 1]` with `a < a^α` gives
`P(Bin(n, a ^ k) ≥ q) < 1 - α`.

Source: D. Koslicki, S. White, C. Ma, A. Novikov, Bioinformatics 40 (2024) btae047, Section 2.6,
Definition 5 and Eq. (1), https://doi.org/10.1093/bioinformatics/btae047. -/
theorem altSignificanceANI_spec {n k : ℕ} {A α : ℝ} (hk : k ≠ 0) (hA : A ∈ Icc (0 : ℝ) 1)
    (hα : 1 / 2 ≤ α) (hα1 : α < 1) (hq : 1 ≤ hypothesisBoundary n k A α) :
    altSignificanceANI n k A α ∈ Ioo (0 : ℝ) 1 ∧
      binomTail n (hypothesisBoundary n k A α) (altSignificanceANI n k A α ^ k) = 1 - α ∧
      (∀ a ∈ Icc (0 : ℝ) 1, binomTail n (hypothesisBoundary n k A α) (a ^ k) = 1 - α →
        a = altSignificanceANI n k A α) ∧
      altSignificanceANI n k A α ≤ A ∧
      ∀ a ∈ Icc (0 : ℝ) 1, a < altSignificanceANI n k A α →
        binomTail n (hypothesisBoundary n k A α) (a ^ k) < 1 - α := by
  have hα0 : 0 < α := by linarith
  have hL := binomAltLevel_mem_Ioo hα0 hα1 hq
  have hk' : (0 : ℝ) < (k : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk))
  have hpow : altSignificanceANI n k A α ^ k = binomAltLevel n (A ^ k) α :=
    Real.rpow_inv_natCast_pow hL.1.le hk
  have hpos : 0 < altSignificanceANI n k A α := Real.rpow_pos_of_pos hL.1 _
  have hAk : A ^ k ∈ Icc (0 : ℝ) 1 := ⟨pow_nonneg hA.1 k, pow_le_one₀ hA.1 hA.2⟩
  refine ⟨⟨hpos, Real.rpow_lt_one hL.1.le hL.2 hk'⟩, ?_, ?_, ?_, ?_⟩
  · rw [hpow]
    exact binomTail_binomAltLevel hα0 hα1 hq
  · intro a ha h
    have hak : a ^ k = binomAltLevel n (A ^ k) α :=
      eq_binomAltLevel_of_binomTail_eq hq ⟨pow_nonneg ha.1 k, pow_le_one₀ ha.1 ha.2⟩ h
    rw [← Real.pow_rpow_inv_natCast ha.1 hk, hak]
    rfl
  · have hle : altSignificanceANI n k A α ^ k ≤ A ^ k := by
      rw [hpow]
      exact binomAltLevel_le hα hα1.le hAk
    exact (pow_le_pow_iff_left₀ hpos.le hA.1 hk).mp hle
  · intro a ha h
    have hlt : a ^ k < binomAltLevel n (A ^ k) α := by
      rw [← hpow]
      exact pow_lt_pow_left₀ h ha.1 hk
    exact binomTail_lt_of_lt_binomAltLevel hα0 hα1 ⟨pow_nonneg ha.1 k, pow_le_one₀ ha.1 ha.2⟩ hlt

/-- **Acceptance probability of the test at and under the alternative significance ANI.** Let
`G i`, `i < N`, be finite sketches of a countable type of `k`-mers, let `k ≠ 0` be the `k`-mer
length and `a i ∈ [0, 1]` the ANIs, and let `X i` be random sets under `P`, each with the law
`setBer(G i, a i ^ k)` of the randomly mutated sketch `G_i^{a_i}`; let `S = ⋃ j, X j`. Let
`A ∈ [0, 1]` be the ANI threshold and `1 / 2 ≤ α < 1` the level, let `n = |G̃_i|`, and assume that
`q = q(n, k, A, α) ≥ 1`. If `a i = a^α = altSignificanceANI n k A α`, the test on the exclusive
`k`-mers of reference `i` accepts with probability exactly `1 - α`; if `a i < a^α`, it accepts, a
false positive at the threshold `A`, with probability less than `1 - α`.

Source: D. Koslicki, S. White, C. Ma, A. Novikov, Bioinformatics 40 (2024) btae047, Section 2.6,
Definition 5 and Eq. (1), https://doi.org/10.1093/bioinformatics/btae047. -/
theorem measureReal_falsePositive_altSignificanceANI [Countable κ] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ} {G : Fin N → Finset κ} {k : ℕ} {a : Fin N → I}
    {X : Fin N → Ω → Set κ} (hX : ∀ j, IsSetBernoulli (X j) (G j) (a j ^ k) P) (i : Fin N)
    {A α : ℝ} (hk : k ≠ 0) (hA : A ∈ Icc (0 : ℝ) 1) (hα : 1 / 2 ≤ α) (hα1 : α < 1)
    (hq : 1 ≤ hypothesisBoundary (exclusiveKmers G i).ncard k A α) :
    ((a i : ℝ) = altSignificanceANI (exclusiveKmers G i).ncard k A α →
        P.real {ω | hypothesisBoundary (exclusiveKmers G i).ncard k A α ≤
          ((⋃ j, X j ω) ∩ exclusiveKmers G i).ncard} = 1 - α) ∧
      ((a i : ℝ) < altSignificanceANI (exclusiveKmers G i).ncard k A α →
        P.real {ω | hypothesisBoundary (exclusiveKmers G i).ncard k A α ≤
          ((⋃ j, X j ω) ∩ exclusiveKmers G i).ncard} < 1 - α) := by
  obtain ⟨-, heq, -, -, hlt⟩ := altSignificanceANI_spec hk hA hα hα1 hq
  rw [measureReal_le_ncard_inter_exclusiveKmers hX i]
  refine ⟨fun h => ?_, fun h => hlt _ ⟨(a i).2.1, (a i).2.2⟩ h⟩
  rw [h]
  exact heq

end Domains.Biology.ComputationalBiology.AniKmerPresenceTest
