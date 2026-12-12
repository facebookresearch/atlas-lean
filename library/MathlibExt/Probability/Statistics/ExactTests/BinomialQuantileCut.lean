/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.ExactTests.ClopperPearson

/-!
# The quantile cut of a one-sided exact binomial test

For `n` independent trials with success probability `p` and a level `α`, the quantile cut
`q = binomQuantileCut n p α` is the largest `q ≤ n` with `α ≤ P_p(X ≥ q)`, where
`P_p(X ≥ q) = binomTail n q p` is the binomial upper tail. The test that accepts `p` (or any
larger success probability) when at least `q` successes are observed accepts with probability at
least `α` whenever the true success probability is at least `p`, and this persists when the
number of trials is increased, because the binomial upper tail is nondecreasing in the success
probability and in the number of trials. This holds for a level `α ≤ 1`, for `0 ≤ p ≤ p' ≤ 1`
with `p'` the true success probability, and for any number of trials at least `n`.

The alternative level `binomAltLevel n p α` is the Clopper–Pearson lower endpoint
`clopperPearsonLower n q (2 * (1 - α))`. For `0 < α < 1` and `q ≥ 1` it is the unique success
probability `p' ∈ [0, 1]` at which the test accepts with probability exactly `1 - α`, that is the
root of `P_{p'}(X ≥ q) = 1 - α`, and it lies in `(0, 1)`. For `p ∈ [0, 1]` and `1 / 2 ≤ α ≤ 1` it
is at most `p`, and for `0 < α < 1` every `p' ∈ [0, 1]` less than it gives an acceptance
probability less than `1 - α`.

## Main definitions

* `binomQuantileCut n p α`: the largest `q ≤ n` with `α ≤ binomTail n q p`.
* `binomAltLevel n p α`: the alternative level `clopperPearsonLower n q (2 * (1 - α))`.

## Main results

* `isGreatest_binomQuantileCut`: for `0 < α ≤ 1`, the cut is the largest natural number `q` with
  `α ≤ P_p(X ≥ q)`.
* `binomQuantileCut_eq_of_le_of_lt`: for `α > 0` and `p ∈ [0, 1]`, a cut is identified by
  `α ≤ P_p(X ≥ q)` and `P_p(X ≥ q + 1) < α`.
* `binomTail_mono_trials`: for `p ∈ [0, 1]` the binomial upper tail is nondecreasing in the number
  of trials.
* `le_binomTail_binomQuantileCut_of_le` and `measureReal_lt_binomQuantileCut_le`: **validity**:
  for `α ≤ 1`, `0 ≤ p ≤ p' ≤ 1` and `n ≤ m`, `X ~ Bin(m, p')` under a probability measure is less
  than the cut with probability at most `1 - α`.
* `binomAltLevel_mem_Ioo`, `binomTail_binomAltLevel` and `eq_binomAltLevel_of_binomTail_eq`: for
  `0 < α < 1` and `q ≥ 1`, the alternative level lies in `(0, 1)` and is the unique root in
  `[0, 1]` of `P_{p'}(X ≥ q) = 1 - α`.
* `binomAltLevel_le` and `binomTail_lt_of_lt_binomAltLevel`: for `p ∈ [0, 1]` and
  `1 / 2 ≤ α ≤ 1` the alternative level is at most `p`, and for `0 < α < 1` and `p' ∈ [0, 1]` less
  than it the acceptance probability is less than `1 - α`.

## References

* D. Koslicki, S. White, C. Ma, A. Novikov, *YACHT: an ANI-based statistical test to detect
  microbial presence/absence in a metagenomic sample*, Bioinformatics 40 (2024) btae047,
  Sections 2.3, 2.4 and 2.6 (Definitions 3 and 5, Eq. (1)), where `p = A ^ k`.
* C. J. Clopper and E. S. Pearson, *The use of confidence or fiducial limits illustrated in the
  case of the binomial*, Biometrika 26 (1934), 404–413.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace MathlibExt.Probability.Statistics.ExactTests

/-! ### The quantile cut -/

/-- **Quantile cut of the one-sided binomial test.** For `n` trials, success probability `p` and
level `α`, `binomQuantileCut n p α` is the largest `q ∈ {0, …, n}` with
`α ≤ binomTail n q p = ∑_{q ≤ j ≤ n} C(n, j) p ^ j (1 - p) ^ (n - j)` (`Nat.findGreatest`), and
`0` if no `q ≤ n` satisfies this inequality.

Source: D. Koslicki, S. White, C. Ma, A. Novikov, Bioinformatics 40 (2024) btae047, Section 2.3,
Definition 3 (with `p = A ^ k`), https://doi.org/10.1093/bioinformatics/btae047. -/
noncomputable def binomQuantileCut (n : ℕ) (p α : ℝ) : ℕ := by
  classical exact Nat.findGreatest (fun q => α ≤ binomTail n q p) n

/-- **The quantile cut is at most the number of trials.** For every `n`, `p` and `α`,
`binomQuantileCut n p α ≤ n`.

Source: D. Koslicki, S. White, C. Ma, A. Novikov, Bioinformatics 40 (2024) btae047, Section 2.3,
Definition 3, https://doi.org/10.1093/bioinformatics/btae047. -/
theorem binomQuantileCut_le (n : ℕ) (p α : ℝ) : binomQuantileCut n p α ≤ n := by
  classical exact Nat.findGreatest_le n

/-- **The tail at the quantile cut reaches the level.** For `n` trials, every real `p` and a level
`α ≤ 1`, `α ≤ P_p(X ≥ q) = binomTail n q p` at `q = binomQuantileCut n p α`.

Source: D. Koslicki, S. White, C. Ma, A. Novikov, Bioinformatics 40 (2024) btae047, Section 2.3,
Definition 3, https://doi.org/10.1093/bioinformatics/btae047. -/
theorem le_binomTail_binomQuantileCut {n : ℕ} {p α : ℝ} (hα : α ≤ 1) :
    α ≤ binomTail n (binomQuantileCut n p α) p := by
  classical
  exact Nat.findGreatest_spec (P := fun q => α ≤ binomTail n q p) (Nat.zero_le n)
    (by simpa only [binomTail_zero] using hα)

/-- **Past the quantile cut the tail is less than the level.** For `n` trials, every real `p`, a
level `α > 0` and a natural number `q > binomQuantileCut n p α`, `binomTail n q p < α`.

Source: D. Koslicki, S. White, C. Ma, A. Novikov, Bioinformatics 40 (2024) btae047, Section 2.3,
Definition 3, https://doi.org/10.1093/bioinformatics/btae047. -/
theorem binomTail_lt_of_binomQuantileCut_lt {n q : ℕ} {p α : ℝ} (hα : 0 < α)
    (h : binomQuantileCut n p α < q) : binomTail n q p < α := by
  classical
  by_cases hq : q ≤ n
  · exact lt_of_not_ge (Nat.findGreatest_is_greatest (P := fun q => α ≤ binomTail n q p) h hq)
  · rw [binomTail_of_lt (not_le.mp hq)]
    exact hα

/-- **The quantile cut is the largest admissible cut.** For `n` trials, every real `p` and a level
`0 < α ≤ 1`, `binomQuantileCut n p α` is the greatest natural number `q` with
`α ≤ P_p(X ≥ q) = binomTail n q p`.

Source: D. Koslicki, S. White, C. Ma, A. Novikov, Bioinformatics 40 (2024) btae047, Section 2.3,
Definition 3, https://doi.org/10.1093/bioinformatics/btae047. -/
theorem isGreatest_binomQuantileCut {n : ℕ} {p α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    IsGreatest {q : ℕ | α ≤ binomTail n q p} (binomQuantileCut n p α) :=
  ⟨le_binomTail_binomQuantileCut hα1, fun _ hq =>
    le_of_not_gt fun h => (binomTail_lt_of_binomQuantileCut_lt hα0 h).not_ge hq⟩

/-- For `p ∈ [0, 1]` the binomial upper tail is nonincreasing in the cutoff. -/
private theorem binomTail_anti_cutoff {n x y : ℕ} (hxy : x ≤ y) {p : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) : binomTail n y p ≤ binomTail n x p :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left hxy) fun _ _ _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp.1 _))
      (pow_nonneg (sub_nonneg.2 hp.2) _)

/-- **Identifying the quantile cut.** For `n` trials, `p ∈ [0, 1]`, a level `α > 0` and a natural
number `q`, if `α ≤ P_p(X ≥ q)` and `P_p(X ≥ q + 1) < α`, then `binomQuantileCut n p α = q`.

Source: D. Koslicki, S. White, C. Ma, A. Novikov, Bioinformatics 40 (2024) btae047, Section 2.3,
Definition 3, https://doi.org/10.1093/bioinformatics/btae047. -/
theorem binomQuantileCut_eq_of_le_of_lt {n q : ℕ} {p α : ℝ} (hα : 0 < α)
    (hp : p ∈ Icc (0 : ℝ) 1) (hq : α ≤ binomTail n q p) (hq1 : binomTail n (q + 1) p < α) :
    binomQuantileCut n p α = q := by
  classical
  have hqn : q ≤ n := by
    by_contra h
    rw [binomTail_of_lt (not_le.mp h)] at hq
    linarith
  refine le_antisymm (le_of_not_gt fun h => ?_) ?_
  · have hle := le_binomTail_binomQuantileCut (n := n) (p := p) (hq.trans (by
      rw [← binomTail_zero n p]; exact binomTail_anti_cutoff (Nat.zero_le q) hp))
    have := binomTail_anti_cutoff (n := n) (Nat.succ_le_of_lt h) hp
    linarith
  · exact Nat.le_findGreatest (P := fun q => α ≤ binomTail n q p) hqn hq

/-! ### Validity of the test -/

/-- **The binomial upper tail is nondecreasing in the number of trials.** For `p ∈ [0, 1]`, a
cutoff `q` and numbers of trials `n ≤ m`, `P(Bin(n, p) ≥ q) ≤ P(Bin(m, p) ≥ q)`, that is,
`binomTail n q p ≤ binomTail m q p`.

Source: D. Koslicki, S. White, C. Ma, A. Novikov, Bioinformatics 40 (2024) btae047, Section 2.4
(Algorithm 2), https://doi.org/10.1093/bioinformatics/btae047. -/
theorem binomTail_mono_trials {n m q : ℕ} {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hnm : n ≤ m) :
    binomTail n q p ≤ binomTail m q p := by
  induction m, hnm using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih =>
    refine ih.trans ?_
    rcases q with _ | j
    · simp only [binomTail_zero, le_refl]
    · rw [binomTail_succ_trials]
      have h0 := hp.1
      have h1 := sub_nonneg.2 hp.2
      have : 0 ≤ p * ((m.choose j : ℝ) * p ^ j * (1 - p) ^ (m - j)) := by positivity
      linarith

/-- **Acceptance probability of the binomial quantile test.** Let `α ≤ 1`, let
`0 ≤ p ≤ p' ≤ 1` and let `n ≤ m`. With the cut `q = binomQuantileCut n p α` computed for `n`
trials at success probability `p`, `m` trials at success probability `p'` produce at least `q`
successes with probability at least `α`: `α ≤ binomTail m q p'`.

Source: D. Koslicki, S. White, C. Ma, A. Novikov, Bioinformatics 40 (2024) btae047, Sections 2.3
and 2.4 (Algorithms 1 and 2), https://doi.org/10.1093/bioinformatics/btae047. -/
theorem le_binomTail_binomQuantileCut_of_le {n m : ℕ} {p p' α : ℝ} (hα : α ≤ 1) (hp : 0 ≤ p)
    (hpp' : p ≤ p') (hp' : p' ≤ 1) (hnm : n ≤ m) :
    α ≤ binomTail m (binomQuantileCut n p α) p' :=
  (le_binomTail_binomQuantileCut hα).trans
    ((monotoneOn_binomTail n _ ⟨hp, hpp'.trans hp'⟩ ⟨hp.trans hpp', hp'⟩ hpp').trans
      (binomTail_mono_trials ⟨hp.trans hpp', hp'⟩ hnm))

/-- **Validity of the binomial quantile test.** Let `μ` be a probability measure, let `α ≤ 1`,
let `0 ≤ p ≤ p' ≤ 1` and let `n ≤ m`. If `X` has the binomial law `Bin(m, p')` under `μ`, then
`X` is less than the cut `q = binomQuantileCut n p α` with probability at most `1 - α`:

$$\mu\{\omega : X(\omega) < q\} \le 1 - \alpha.$$

Source: D. Koslicki, S. White, C. Ma, A. Novikov, Bioinformatics 40 (2024) btae047, Sections 2.3
and 2.4 (Algorithms 1 and 2), https://doi.org/10.1093/bioinformatics/btae047. -/
theorem measureReal_lt_binomQuantileCut_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℕ} {n m : ℕ} {p α : ℝ} {p' : unitInterval} (hα : α ≤ 1)
    (hp : 0 ≤ p) (hpp' : p ≤ p') (hnm : n ≤ m) (hX : HasLaw X (binomial m p') μ) :
    μ.real {ω | X ω < binomQuantileCut n p α} ≤ 1 - α := by
  set q := binomQuantileCut n p α
  have hs : MeasurableSet {j : ℕ | q ≤ j} := MeasurableSet.of_discrete
  have hpre : {ω | X ω < q} = X ⁻¹' {j : ℕ | q ≤ j}ᶜ := by
    ext ω
    simp
  have hmap : μ.real (X ⁻¹' {j : ℕ | q ≤ j}ᶜ) = (binomial m p').real {j : ℕ | q ≤ j}ᶜ := by
    rw [← hX.map_eq, measureReal_def, measureReal_def,
      Measure.map_apply₀ hX.aemeasurable hs.compl.nullMeasurableSet]
  rw [hpre, hmap, measureReal_compl hs, probReal_univ]
  have htail : (binomial m p').real {j : ℕ | q ≤ j} = binomTail m q p' :=
    upperTail_binomial m q p'
  have := le_binomTail_binomQuantileCut_of_le hα hp hpp' p'.2.2 hnm
  linarith

/-! ### The alternative level -/

/-- **Alternative level of the binomial quantile test.** For `n` trials, success probability `p`
and level `α`, with `q = binomQuantileCut n p α`, `binomAltLevel n p α` is the Clopper–Pearson
lower endpoint `clopperPearsonLower n q (2 * (1 - α))`, that is
`inf {p' ∈ [0, 1] | 1 - α ≤ binomTail n q p'}` (with `inf ∅ = 0`).

Source: D. Koslicki, S. White, C. Ma, A. Novikov, Bioinformatics 40 (2024) btae047, Section 2.6,
Definition 5 and Eq. (1) (with `p = A ^ k`), https://doi.org/10.1093/bioinformatics/btae047. -/
noncomputable def binomAltLevel (n : ℕ) (p α : ℝ) : ℝ :=
  clopperPearsonLower n (binomQuantileCut n p α) (2 * (1 - α))

/-- **The alternative level is interior.** For `n` trials, every real `p` and a level
`0 < α < 1` whose cut `q = binomQuantileCut n p α` is at least `1`,
`0 < binomAltLevel n p α < 1`.

Source: D. Koslicki, S. White, C. Ma, A. Novikov, Bioinformatics 40 (2024) btae047, Section 2.6,
Definition 5, https://doi.org/10.1093/bioinformatics/btae047. -/
theorem binomAltLevel_mem_Ioo {n : ℕ} {p α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hq : 1 ≤ binomQuantileCut n p α) : binomAltLevel n p α ∈ Ioo (0 : ℝ) 1 :=
  clopperPearsonLower_mem_Ioo hq (binomQuantileCut_le n p α) (by linarith) (by linarith)

/-- **Acceptance probability at the alternative level.** For `n` trials, every real `p` and a
level `0 < α < 1` whose cut `q = binomQuantileCut n p α` is at least `1`, the test accepts with
probability exactly `1 - α` at the alternative level: `binomTail n q (binomAltLevel n p α) = 1 - α`.

Source: D. Koslicki, S. White, C. Ma, A. Novikov, Bioinformatics 40 (2024) btae047, Section 2.6,
Definition 5 and Eq. (1), https://doi.org/10.1093/bioinformatics/btae047. -/
theorem binomTail_binomAltLevel {n : ℕ} {p α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hq : 1 ≤ binomQuantileCut n p α) :
    binomTail n (binomQuantileCut n p α) (binomAltLevel n p α) = 1 - α := by
  rw [binomAltLevel, binomTail_clopperPearsonLower hq (binomQuantileCut_le n p α)
    (by linarith) (by linarith)]
  ring

/-- **Uniqueness of the alternative level.** For `n` trials, every real `p`, a level `α` whose cut
`q = binomQuantileCut n p α` is at least `1`, and `p' ∈ [0, 1]` with
`binomTail n q p' = 1 - α`, `p' = binomAltLevel n p α`.

Source: D. Koslicki, S. White, C. Ma, A. Novikov, Bioinformatics 40 (2024) btae047, Section 2.6,
Definition 5 and Eq. (1), https://doi.org/10.1093/bioinformatics/btae047. -/
theorem eq_binomAltLevel_of_binomTail_eq {n : ℕ} {p p' α : ℝ} (hq : 1 ≤ binomQuantileCut n p α)
    (hp' : p' ∈ Icc (0 : ℝ) 1) (h : binomTail n (binomQuantileCut n p α) p' = 1 - α) :
    p' = binomAltLevel n p α :=
  (clopperPearsonLower_eq_of_binomTail_eq hq (binomQuantileCut_le n p α) hp'
    (by rw [h]; ring)).symm

/-- **The alternative level is at most the null success probability.** For `n` trials,
`p ∈ [0, 1]` and a level `1 / 2 ≤ α ≤ 1`, `binomAltLevel n p α ≤ p`.

Source: D. Koslicki, S. White, C. Ma, A. Novikov, Bioinformatics 40 (2024) btae047, Section 2.6,
https://doi.org/10.1093/bioinformatics/btae047. -/
theorem binomAltLevel_le {n : ℕ} {p α : ℝ} (hα : 1 / 2 ≤ α) (hα1 : α ≤ 1)
    (hp : p ∈ Icc (0 : ℝ) 1) : binomAltLevel n p α ≤ p := by
  refine clopperPearsonLower_le_of_le_binomTail hp ?_
  have := le_binomTail_binomQuantileCut (n := n) (p := p) hα1
  linarith

/-- **Under the alternative level the test accepts with probability less than `1 - α`.** For `n`
trials, every real `p`, a level `0 < α < 1` and `p' ∈ [0, 1]` with `p' < binomAltLevel n p α`,
`binomTail n q p' < 1 - α`, where `q = binomQuantileCut n p α`.

Source: D. Koslicki, S. White, C. Ma, A. Novikov, Bioinformatics 40 (2024) btae047, Section 2.6,
https://doi.org/10.1093/bioinformatics/btae047. -/
theorem binomTail_lt_of_lt_binomAltLevel {n : ℕ} {p p' α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hp' : p' ∈ Icc (0 : ℝ) 1) (h : p' < binomAltLevel n p α) :
    binomTail n (binomQuantileCut n p α) p' < 1 - α := by
  by_contra hc
  have hle := (clopperPearsonLower_le_iff (binomQuantileCut_le n p α) (α := 2 * (1 - α))
    (by linarith) (by linarith) hp').mpr (by linarith)
  exact absurd hle (not_le.mpr h)

end MathlibExt.Probability.Statistics.ExactTests
