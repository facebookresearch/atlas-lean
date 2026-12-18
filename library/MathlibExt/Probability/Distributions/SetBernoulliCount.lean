/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Binomial
public import MathlibExt.Probability.Distributions.BinomialTail
import Mathlib.MeasureTheory.MeasurableSpace.NCard
import MathlibExt.Probability.Statistics.ExactTests.BinomialTest

/-!
# Counting the points of a Bernoulli random subset inside a fixed set

Mathlib's `setBer(u, p)` is the law of the random subset of `u` that keeps each point of `u`
independently with probability `p ∈ [0, 1]`. Intersecting such a random subset with a fixed set
`v` gives the Bernoulli random subset of `u ∩ v` with the same `p`, and for a finite `u` over a
countable type the number of kept points has the binomial law `Bin(#u, p)`. Hence the probability
that at least `q` points of `v` are kept is the binomial upper tail
`binomTail #(u ∩ v) q p = ∑_{q ≤ j ≤ #(u ∩ v)} C(#(u ∩ v), j) p^j (1 - p)^(#(u ∩ v) - j)`.

## Main results

* `ProbabilityTheory.map_inter_setBernoulli`: for any sets `u`, `v`, `setBer(u, p)` pushed
  forward by `T ↦ T ∩ v` is `setBer(u ∩ v, p)`.
* `ProbabilityTheory.map_ncard_setBernoulli`: for a finite `u` of a countable type, the number of
  kept points has the law `Bin(#u, p)`.
* `ProbabilityTheory.setBernoulli_real_le_ncard_inter` and
  `ProbabilityTheory.IsSetBernoulli.measureReal_le_ncard_inter`: for a finite `u` of a countable
  type, at least `q` points of `v` are kept with probability `binomTail #(u ∩ v) q p`, for the law
  and for a random set with that law; `ProbabilityTheory.setBernoulli_real_ncard_inter_lt` gives
  the complementary probability.

## References

* D. Koslicki, S. White, C. Ma, A. Novikov, *YACHT: an ANI-based statistical test to detect
  microbial presence/absence in a metagenomic sample*, Bioinformatics 40 (2024) btae047,
  Sections 2.3 and 2.5, where the random subsets are mutated `k`-mer sketches.
-/

@[expose] public section

open MeasureTheory Measure unitInterval
open scoped ProbabilityTheory

namespace ProbabilityTheory

variable {ι : Type*}

/-- **Intersecting a Bernoulli random subset with a fixed set.** For sets `u` and `v` of any type
and `p ∈ [0, 1]`, if each point of `u` is kept independently with probability `p`, then the kept
points that lie in `v` form the random subset of `u ∩ v` that keeps each point independently with
probability `p`: the pushforward of `setBer(u, p)` by `T ↦ T ∩ v` is `setBer(u ∩ v, p)`.

Source: D. Koslicki, S. White, C. Ma, A. Novikov, Bioinformatics 40 (2024) btae047, Section 2.5
(Definition 4 and Algorithm 3, the restricted sample `S_i = G̃_i ∩ S`),
https://doi.org/10.1093/bioinformatics/btae047. -/
theorem map_inter_setBernoulli (u v : Set ι) (p : I) :
    setBer(u, p).map (· ∩ v) = setBer(u ∩ v, p) := by
  have hf (i : ι) : Measurable fun b : Prop => b ∧ i ∈ v := Measurable.of_discrete
  have hF : Measurable fun (f : ι → Prop) (i : ι) => f i ∧ i ∈ v :=
    measurable_pi_iff.mpr fun i => (hf i).comp (measurable_pi_apply i)
  have hS : Measurable fun f : ι → Prop => {i | f i} := measurable_setOfPred
  have hI : Measurable fun T : Set ι => T ∩ v := measurable_id.inter measurable_const
  rw [setBernoulli_eq_map, setBernoulli_eq_map, Measure.map_map hI hS]
  have hcomp : ((· ∩ v) ∘ fun f : ι → Prop => {i | f i}) =
      (fun f : ι → Prop => {i | f i}) ∘ (fun (f : ι → Prop) (i : ι) => f i ∧ i ∈ v) := by
    ext f i
    simp
  have hpi := infinitePi_map_pi (μ := fun i : ι => Ber(i ∈ u, False, p))
    (f := fun (i : ι) (b : Prop) => b ∧ i ∈ v) hf
  rw [hcomp, ← Measure.map_map hS hF, hpi]
  congr 2
  funext i
  rw [map_bernoulliMeasure' _ _ (hf i)]
  simp [Set.mem_inter_iff]

/-- **The number of kept points of a Bernoulli random subset is binomial.** For a finite set `u`
of a countable type and `p ∈ [0, 1]`, the number of points kept by the random subset of `u` that
keeps each point independently with probability `p` has the binomial law `Bin(#u, p)`: the
pushforward of `setBer(u, p)` by `Set.ncard` is `binomial u.ncard p`.

Source: D. Koslicki, S. White, C. Ma, A. Novikov, Bioinformatics 40 (2024) btae047, Section 2.3
(`|G^a| = ∑_{g ∈ G} χ_g` is binomial), https://doi.org/10.1093/bioinformatics/btae047. -/
theorem map_ncard_setBernoulli [Countable ι] {u : Set ι} (hu : u.Finite) (p : I) :
    setBer(u, p).map Set.ncard = binomial u.ncard p := by
  refine Measure.ext_of_singleton fun k => ?_
  rw [map_ncard_setBernoulli_singleton hu, binomial_singleton]

/-- **Probability that a Bernoulli random subset keeps at least `q` points of a fixed set.** Let
`u` be a finite set of a countable type, let `v` be any set, let `p ∈ [0, 1]` and let `q ∈ ℕ`. If
each point of `u` is kept independently with probability `p`, then at least `q` of the kept points
lie in `v` with probability the binomial upper tail

$$\operatorname{setBer}(u, p)\{T : \#(T \cap v) \ge q\} =
  \sum_{j = q}^{m} \binom{m}{j} p^j (1 - p)^{m - j}, \qquad m = \#(u \cap v),$$

an empty sum, equal to `0`, when `q > m`.

Source: D. Koslicki, S. White, C. Ma, A. Novikov, Bioinformatics 40 (2024) btae047, Sections 2.3
and 2.5 (the counts `|G^a|` and `|S_i|`), https://doi.org/10.1093/bioinformatics/btae047. -/
theorem setBernoulli_real_le_ncard_inter [Countable ι] {u : Set ι} (hu : u.Finite) (p : I)
    (v : Set ι) (q : ℕ) :
    setBer(u, p).real {T | q ≤ (T ∩ v).ncard} = binomTail (u ∩ v).ncard q p := by
  have hI : Measurable fun T : Set ι => T ∩ v := measurable_id.inter measurable_const
  have hm : Measurable fun T : Set ι => (T ∩ v).ncard := measurable_ncard.comp hI
  have hlaw : setBer(u, p).map (fun T : Set ι => (T ∩ v).ncard) =
      binomial (u ∩ v).ncard p := by
    rw [← map_ncard_setBernoulli (hu.inter_of_left v) p, ← map_inter_setBernoulli,
      Measure.map_map measurable_ncard hI]
    rfl
  have hpre : {T : Set ι | q ≤ (T ∩ v).ncard} =
      (fun T : Set ι => (T ∩ v).ncard) ⁻¹' {j | q ≤ j} := rfl
  rw [hpre, ← map_measureReal_apply hm (MeasurableSet.of_discrete), hlaw]
  exact MathlibExt.Probability.Statistics.ExactTests.upperTail_binomial _ _ _

/-- **Probability that a Bernoulli random subset keeps fewer than `q` points of a fixed set.** Let
`u` be a finite set of a countable type, let `v` be any set, let `p ∈ [0, 1]` and let `q ∈ ℕ`. If
each point of `u` is kept independently with probability `p`, then fewer than `q` of the kept
points lie in `v` with probability `1 - binomTail m q p`, where `m = #(u ∩ v)`:

$$\operatorname{setBer}(u, p)\{T : \#(T \cap v) < q\} =
  1 - \sum_{j = q}^{m} \binom{m}{j} p^j (1 - p)^{m - j}.$$

Source: D. Koslicki, S. White, C. Ma, A. Novikov, Bioinformatics 40 (2024) btae047, Sections 2.3
and 2.5 (the counts `|G^a|` and `|S_i|`), https://doi.org/10.1093/bioinformatics/btae047. -/
theorem setBernoulli_real_ncard_inter_lt [Countable ι] {u : Set ι} (hu : u.Finite) (p : I)
    (v : Set ι) (q : ℕ) :
    setBer(u, p).real {T | (T ∩ v).ncard < q} = 1 - binomTail (u ∩ v).ncard q p := by
  have hm : Measurable fun T : Set ι => (T ∩ v).ncard :=
    measurable_ncard.comp (measurable_id.inter measurable_const)
  have hq : MeasurableSet {j : ℕ | q ≤ j} := MeasurableSet.of_discrete
  have hc : {T : Set ι | (T ∩ v).ncard < q} = {T : Set ι | q ≤ (T ∩ v).ncard}ᶜ := by
    ext T
    simp
  have hs : MeasurableSet {T : Set ι | q ≤ (T ∩ v).ncard} := hm hq
  rw [hc, measureReal_compl hs, probReal_univ, setBernoulli_real_le_ncard_inter hu p v q]

/-- **A random set with a Bernoulli law keeps at least `q` points of a fixed set with binomial-tail
probability.** Let `X` be a random subset of a countable type with law `setBer(u, p)` under `P`,
where `u` is finite and `p ∈ [0, 1]`, let `v` be any set and let `q ∈ ℕ`. Then

$$P\{\omega : \#(X(\omega) \cap v) \ge q\} = \sum_{j = q}^{m} \binom{m}{j} p^j (1 - p)^{m - j},
  \qquad m = \#(u \cap v).$$

Source: D. Koslicki, S. White, C. Ma, A. Novikov, Bioinformatics 40 (2024) btae047, Sections 2.3
and 2.5 (the counts `|G^a|` and `|S_i|`), https://doi.org/10.1093/bioinformatics/btae047. -/
theorem IsSetBernoulli.measureReal_le_ncard_inter [Countable ι] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → Set ι} {u : Set ι} {p : I} (hX : IsSetBernoulli X u p P)
    (hu : u.Finite) (v : Set ι) (q : ℕ) :
    P.real {ω | q ≤ (X ω ∩ v).ncard} = binomTail (u ∩ v).ncard q p := by
  have hI : Measurable fun T : Set ι => T ∩ v := measurable_id.inter measurable_const
  have hm : Measurable fun T : Set ι => (T ∩ v).ncard := measurable_ncard.comp hI
  have hq : MeasurableSet {j : ℕ | q ≤ j} := MeasurableSet.of_discrete
  have hs : MeasurableSet {T : Set ι | q ≤ (T ∩ v).ncard} := hm hq
  rw [← setBernoulli_real_le_ncard_inter hu p v q, ← hX.map_eq, measureReal_def, measureReal_def,
    Measure.map_apply₀ hX.aemeasurable hs.nullMeasurableSet]
  rfl

end ProbabilityTheory
