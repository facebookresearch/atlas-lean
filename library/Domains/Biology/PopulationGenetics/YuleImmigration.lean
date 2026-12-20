/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.PoissonProcess

/-!
# The Yule process with immigration

In the Yule (pure-birth) process with immigration, also called the birth process with
immigration, immigrants arrive at the points of a homogeneous Poisson process of rate `θ` on
`(0, ∞)`, and each immigrant founds a family that grows as a Yule process: every member gives
birth at rate `1`, independently of the others, so a family of `m` members gains its next member
after an exponential time of rate `m`. The families evolve independently of each other and of
the arrival times, and the population is empty at time `0`.

Time is measured in units of the mean time a member takes to give birth (per-capita birth rate
`1`); for a birth rate `λ`, replace `t` by `λ t` and `θ` by `θ / λ` (da Silva, Jamshidpey and
Tavaré 2024). The immigration rate `θ` is then the parameter of the Ewens sampling formula that
the process embeds: by da Silva, Jamshidpey and Tavaré (2024, Theorem 3 and the paragraphs before
it, after Tavaré 1987), the family sizes among the first `n` individuals to appear, immigrants and
newborns alike, are those of the Chinese restaurant process with parameter `θ` after `n` arrivals,
independently of the population-size process, so they follow the Ewens sampling formula
`MathlibExt.Biology.PopulationGenetics.Ewens.ewensProb θ`.

We realize the process by its driving random variables (`IsYuleImmigration`): the interarrival
times `T i` of the immigrants, i.i.d. exponential of rate `θ`, and the holding times `E k j`, the
time family `k` (the family of the `(k + 1)`-th immigrant) spends with `j + 1` members,
exponential of rate `j + 1`, all independent. The `k`-th immigrant, counted from `0`, arrives at
`PoissonProcess.arrivalTime T (k + 1)`, so the arrivals are the points of the Poisson process
`PoissonProcess.count T` of rate `θ` (`IsYuleImmigration.isPoissonProcess_count`).

A family is *observable* in a time window `(a, b)` if it has a birth in `(a, b)`, the arrival of
its founding immigrant counting as a birth. Fisher's sampling problem, as da Silva, Jamshidpey and
Tavaré (2024, Section 4.2) set it in this process, takes successive samples of sizes
`n 0, n 1, …` in the windows between the times `t_i` (`fisherTime`) at which the expected
population size, `θ (e^t - 1)` by the same paper (Section 4.2), equals the total size
`n 0 + ⋯ + n (i - 1)` of the first `i` samples.

## Main definitions

* `IsYuleImmigration θ T E P`: under `P`, `T` and `E` drive a Yule process with immigration of
  rate `θ` and unit per-capita birth rate.
* `birthTime T E k j`: the time of the `j`-th birth in family `k`, its founding for `j = 0`.
* `familySize T E k t`: the number of members of family `k` at time `t`.
* `sizeCount T E i t`: the number `C_i(t)` of families with `i` members at time `t`.
* `IsObservable T E k a b`: family `k` has a birth in the window `(a, b)`.
* `observableCount T E a b`: the number `S(a, b)` of families observable in `(a, b)`.
* `fisherTime θ n i`: the time `log (θ + n 0 + ⋯ + n (i - 1)) - log θ`, at which
  `θ (e^t - 1)` equals the total size `n 0 + ⋯ + n (i - 1)` of the first `i` samples.

## Implementation notes

The counts are `Set.ncard`s, which take the junk value `0` on an infinite set. Under
`IsYuleImmigration` the sets counted are almost surely finite: a Poisson process has finitely many
points in a bounded interval, and a pure birth process with rates `λ_m = m` does not explode, as
`∑ 1 / λ_m = ∞` (Karlin and Taylor 1975, ch. 4); so the junk value concerns only null events, as
for `PoissonProcess.count`. `sizeCount` is meant for `i ≥ 1`.

## References

* P. H. da Silva, A. Jamshidpey, S. Tavaré, *Another view of sequential sampling in the birth
  process with immigration*, J. Math. Biol. 88 (2024), article 27,
  doi:10.1007/s00285-023-02041-0.
* S. Tavaré, *The birth process with immigration, and the genealogical structure of large
  populations*, J. Math. Biol. 25 (1987), 161–168, doi:10.1007/BF00276387.
* S. Karlin, H. M. Taylor, *A First Course in Stochastic Processes*, 2nd ed., Academic Press
  (1975), ch. 4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace Domains.Biology.PopulationGenetics.YuleImmigration

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **The Yule process with immigration** of immigration rate `θ` and unit per-capita birth rate
(the birth process with immigration of da Silva, Jamshidpey and Tavaré 2024), given by
its driving random variables under `P`: the interarrival times `T i` of the immigrants have the
exponential law of rate `θ`; the holding time `E k j`, the time family `k` (founded by the
immigrant arriving at `T 0 + ⋯ + T k`) spends with `j + 1` members before its next birth, has the
exponential law of rate `j + 1`; and all of them, `T i` and `E k j` for all `i`, `k`, `j`, are
independent (one independent family indexed by `ℕ ⊕ ℕ × ℕ`). So the immigrants arrive at the
points of a Poisson process of rate `θ` (`IsYuleImmigration.isPoissonProcess_count`), and each
founds a family that grows, independently of the other families and of the arrivals, as a Yule
process with unit per-capita birth rate, given by its holding times (the construction of a pure
birth process from exponential holding times, Karlin and Taylor 1975, ch. 4). Meaningful for
`0 < θ`: the exponential law `expMeasure 0` is the zero measure, no probability law. -/
structure IsYuleImmigration (θ : ℝ≥0) (T : ℕ → Ω → ℝ) (E : ℕ → ℕ → Ω → ℝ) (P : Measure Ω) :
    Prop where
  /-- The interarrival times of the immigrants are exponential of rate `θ`. -/
  hasLaw_interarrival : ∀ i, HasLaw (T i) (expMeasure θ) P
  /-- The time family `k` spends with `j + 1` members is exponential of rate `j + 1`. -/
  hasLaw_holding : ∀ k j, HasLaw (E k j) (expMeasure (j + 1)) P
  /-- The interarrival times and the holding times are all independent. -/
  indep : iIndepFun (Sum.elim T (Function.uncurry E)) P

/-- The time of the `j`-th birth in family `k`: the arrival `T 0 + ⋯ + T k` of the
`(k + 1)`-th immigrant, who founds the family (`j = 0`), plus the holding times
`E k 0 + ⋯ + E k (j - 1)` of its first `j` sizes. For nonnegative holding times, the family has
`j + 1` members from this time until its next birth. -/
noncomputable def birthTime (T : ℕ → Ω → ℝ) (E : ℕ → ℕ → Ω → ℝ) (k j : ℕ) (ω : Ω) : ℝ :=
  PoissonProcess.arrivalTime T (k + 1) ω + ∑ i ∈ Finset.range j, E k i ω

/-- The number of members of family `k` at time `t`: the number of its births, the founding
included, at times `≤ t`. For nonnegative holding times it is `0` before the family is founded.
If infinitely many of the births precede `t`, `Set.ncard` returns `0`. -/
noncomputable def familySize (T : ℕ → Ω → ℝ) (E : ℕ → ℕ → Ω → ℝ) (k : ℕ) (t : ℝ) (ω : Ω) : ℕ :=
  {j | birthTime T E k j ω ≤ t}.ncard

/-- The number `C_i(t)` of families with exactly `i` members at time `t`, meant for `i ≥ 1`
(`i = 0` would count, among others, the families not founded by time `t`). If the set is
infinite, `Set.ncard` returns `0`. -/
noncomputable def sizeCount (T : ℕ → Ω → ℝ) (E : ℕ → ℕ → Ω → ℝ) (i : ℕ) (t : ℝ) (ω : Ω) : ℕ :=
  {k | familySize T E k t ω = i}.ncard

/-- Family `k` is **observable** in the time window `(a, b)`: it has a birth in the open interval
`(a, b)`, the arrival of its founding immigrant counting as a birth (`j = 0` in `birthTime`). -/
def IsObservable (T : ℕ → Ω → ℝ) (E : ℕ → ℕ → Ω → ℝ) (k : ℕ) (a b : ℝ) (ω : Ω) : Prop :=
  ∃ j, birthTime T E k j ω ∈ Ioo a b

/-- The number `S(a, b)` of families observable in the time window `(a, b)`. If infinitely many
families are observable there, `Set.ncard` returns `0`. -/
noncomputable def observableCount (T : ℕ → Ω → ℝ) (E : ℕ → ℕ → Ω → ℝ) (a b : ℝ) (ω : Ω) : ℕ :=
  {k | IsObservable T E k a b ω}.ncard

/-- **Fisher's sampling times** (da Silva, Jamshidpey and Tavaré 2024, Section 4.2): for sample
sizes `n 0, n 1, …` with cumulative totals `l_i = n 0 + ⋯ + n (i - 1)` (`l_0 = 0`), the time
`t_i = log (θ + l_i) - log θ`, at which `θ (e^{t_i} - 1) = l_i` (`mul_exp_fisherTime_sub_one`).
The `i`-th sample, counted from `0`, is taken in the window `(t_i, t_{i + 1})`. Meant for
`0 < θ`. -/
noncomputable def fisherTime (θ : ℝ) (n : ℕ → ℕ) (i : ℕ) : ℝ :=
  Real.log (θ + ∑ m ∈ Finset.range i, (n m : ℝ)) - Real.log θ

namespace IsYuleImmigration

variable {θ : ℝ≥0} {T : ℕ → Ω → ℝ} {E : ℕ → ℕ → Ω → ℝ} {P : Measure Ω}

-- The driving variables of a Yule process with immigration of positive rate live on a
-- probability space.
lemma isProbabilityMeasure (h : IsYuleImmigration θ T E P) (hθ : 0 < θ) :
    IsProbabilityMeasure P := by
  have := isProbabilityMeasure_expMeasure (NNReal.coe_pos.mpr hθ)
  exact (h.hasLaw_interarrival 0).isProbabilityMeasure

-- The interarrival times are independent.
lemma iIndepFun_interarrival (h : IsYuleImmigration θ T E P) : iIndepFun T P :=
  h.indep.precomp (g := Sum.inl) Sum.inl_injective

-- The holding times are independent.
lemma iIndepFun_holding (h : IsYuleImmigration θ T E P) :
    iIndepFun (Function.uncurry E) P :=
  h.indep.precomp (g := Sum.inr) Sum.inr_injective

-- The immigrants arrive at the points of a Poisson process of rate `θ`: the counting process
-- `PoissonProcess.count T` of the interarrival times is a Poisson process of rate `θ`.
lemma isPoissonProcess_count (h : IsYuleImmigration θ T E P) (hθ : 0 < θ) :
    IsPoissonProcess (PoissonProcess.count T) θ P :=
  PoissonProcess.isPoissonProcess_count hθ h.hasLaw_interarrival h.iIndepFun_interarrival

end IsYuleImmigration

-- The founding of family `k` is the arrival of the `(k + 1)`-th immigrant.
lemma birthTime_zero (T : ℕ → Ω → ℝ) (E : ℕ → ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    birthTime T E k 0 ω = PoissonProcess.arrivalTime T (k + 1) ω := by
  simp [birthTime]

-- A family is observable in a window containing its founding.
lemma isObservable_of_mem {T : ℕ → Ω → ℝ} {E : ℕ → ℕ → Ω → ℝ} {k : ℕ} {a b : ℝ} {ω : Ω}
    (h : PoissonProcess.arrivalTime T (k + 1) ω ∈ Ioo a b) : IsObservable T E k a b ω :=
  ⟨0, by rwa [birthTime_zero]⟩

-- The first sampling time is `0`.
@[simp]
lemma fisherTime_zero (θ : ℝ) (n : ℕ → ℕ) : fisherTime θ n 0 = 0 := by
  simp [fisherTime]

-- At the `i`-th sampling time, `θ (e^t - 1)` is the total size of the first `i` samples.
lemma mul_exp_fisherTime_sub_one {θ : ℝ} (hθ : 0 < θ) (n : ℕ → ℕ) (i : ℕ) :
    θ * (Real.exp (fisherTime θ n i) - 1) = ∑ m ∈ Finset.range i, (n m : ℝ) := by
  have hl : 0 ≤ ∑ m ∈ Finset.range i, (n m : ℝ) := by positivity
  rw [fisherTime, Real.exp_sub, Real.exp_log (by positivity), Real.exp_log hθ]
  field_simp
  ring

-- Between consecutive sampling times, `e^t` grows by the sample size divided by `θ`.
lemma exp_fisherTime_succ_sub {θ : ℝ} (hθ : 0 < θ) (n : ℕ → ℕ) (i : ℕ) :
    Real.exp (fisherTime θ n (i + 1)) - Real.exp (fisherTime θ n i) = n i / θ := by
  have h1 := mul_exp_fisherTime_sub_one hθ n (i + 1)
  have h0 := mul_exp_fisherTime_sub_one hθ n i
  rw [Finset.sum_range_succ] at h1
  field_simp
  linarith

-- The sampling times increase with positive sample sizes.
lemma fisherTime_lt_succ {θ : ℝ} (hθ : 0 < θ) {n : ℕ → ℕ} {i : ℕ} (hn : 0 < n i) :
    fisherTime θ n i < fisherTime θ n (i + 1) := by
  have h := exp_fisherTime_succ_sub hθ n i
  have hpos : (0 : ℝ) < n i / θ := by positivity
  exact Real.exp_lt_exp.mp (by linarith)

end Domains.Biology.PopulationGenetics.YuleImmigration
