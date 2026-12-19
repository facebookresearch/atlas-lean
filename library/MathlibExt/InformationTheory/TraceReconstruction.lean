/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`lean/ComparatorChallenges/TraceReconstruction.lean` (`openai/math`, lines 10–53 at
`3344da59991ed94f9ba711217b29c1d760badfa6`).
No copyright holder or per-file authors are stated in the source or Lean license file.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: OpenAI (project attribution in `lean/formalization.yaml` at the same commit).
Adapted portions: `traceOfMask`, `reconstructionSuccess`, `SufficientBudget`,
and `sampleComplexity`.
-/

module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import MathlibExt.Probability.IIDRepeatProbability

/-!
# Binary deletion traces and sample budgets

A binary word has length `n`. Each position survives independently with probability `1 - q`,
where `q` is the deletion probability. A trace exposes only the retained symbols in increasing
position order. A randomized estimator receives a tuple of traces of the same word and returns
an arbitrary probability distribution on words of length `n`.

The sample budget is the infimum, in `ℝ≥0∞`, of the natural sample counts at which a single
estimator attains the prescribed success probability on every hidden word. In particular,
the empty set of sufficient budgets has infimum `∞`.

## Reference

* OpenAI, *Quantitative lower bounds for trace reconstruction*, September 24, 2026, §1
  (the one-trace law and fixed sample budget). See `paper.pdf` under the manuscript's preprint
  directory in `openai/math` at revision `3344da59991ed94f9ba711217b29c1d760badfa6`.
-/

public section

open scoped BigOperators ENNReal NNReal

namespace MathlibExt.InformationTheory.TraceReconstruction

/-- The list of symbols retained by `keep`, in the order of their positions in `word`.
No positions are returned. -/
@[expose] def traceOfMask {n : ℕ} (word keep : Fin n → Bool) : List Bool :=
  (List.finRange n).filterMap fun i => if keep i then some (word i) else none

/-- A trace has at most as many symbols as the input word. -/
theorem length_traceOfMask_le {n : ℕ} (word keep : Fin n → Bool) :
    (traceOfMask word keep).length ≤ n := by
  simpa only [traceOfMask, List.length_finRange] using
    List.length_filterMap_le (l := List.finRange n)
      (f := fun i => if keep i then some (word i) else none)

private noncomputable def retentionBit (q : ℝ≥0) (hq : q ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b => ((cond b (1 - q) q : ℝ≥0) : ℝ≥0∞)) (by
    have h : (q : ℝ≥0∞) ≤ 1 := by exact_mod_cast hq
    simp [tsub_add_cancel_of_le h])

/-- Independent retention masks of length `n`; the value `true` means retain, with probability
`1 - q`, whereas `false` means delete, with probability `q`. -/
noncomputable def maskLaw (n : ℕ) (q : ℝ≥0) (hq : q ≤ 1) : PMF (Fin n → Bool) :=
  (retentionBit q hq).iidTuple n

/-- The probability of a mask is the product of its individual retention or deletion weights. -/
theorem maskLaw_apply (n : ℕ) (q : ℝ≥0) (hq : q ≤ 1) (keep : Fin n → Bool) :
    maskLaw n q hq keep = ∏ i, ((cond (keep i) (1 - q) q : ℝ≥0) : ℝ≥0∞) := by
  simp only [maskLaw, PMF.iidTuple_apply, retentionBit, PMF.ofFintype_apply]

/-- The law of one deletion trace of a fixed word, as a distribution on lists of symbols. -/
noncomputable def traceLaw {n : ℕ} (q : ℝ≥0) (hq : q ≤ 1) (word : Fin n → Bool) :
    PMF (List Bool) :=
  (maskLaw n q hq).map (traceOfMask word)

/-- A trace atom has the total mass of the masks that yield that observation. -/
theorem traceLaw_apply {n : ℕ} (q : ℝ≥0) (hq : q ≤ 1)
    (word : Fin n → Bool) (w : List Bool) :
    traceLaw q hq word w =
      ∑ keep : Fin n → Bool, if w = traceOfMask word keep then maskLaw n q hq keep else 0 := by
  classical
  simp only [traceLaw, PMF.map_apply, tsum_fintype]
  apply Finset.sum_congr rfl
  intro keep _
  by_cases h : w = traceOfMask word keep <;> simp only [h, ite_true, ite_false]

/-- The law of `m` independent traces of the same hidden word. Witness masks are pushed forward
and are not part of the observed sample. -/
noncomputable def traceExperiment {n : ℕ} (m : ℕ) (q : ℝ≥0) (hq : q ≤ 1)
    (word : Fin n → Bool) : PMF (Fin m → List Bool) :=
  ((maskLaw n q hq).iidTuple m).map fun masks j => traceOfMask word (masks j)

/-- The probability of an observed tuple sums the probabilities of all independent tuples of
masks that could produce it. Distinct mask tuples with the same output are counted together. -/
theorem traceExperiment_apply {n : ℕ} (m : ℕ) (q : ℝ≥0) (hq : q ≤ 1)
    (word : Fin n → Bool) (z : Fin m → List Bool) :
    traceExperiment m q hq word z = ∑ masks : Fin m → Fin n → Bool,
      if z = (fun j => traceOfMask word (masks j)) then
        ∏ j, maskLaw n q hq (masks j) else 0 := by
  classical
  simp only [traceExperiment, PMF.map_apply, PMF.iidTuple_apply, tsum_fintype]

/-- Each observed sample tuple has the product of its one-trace probabilities. -/
theorem traceExperiment_apply_eq_prod {n : ℕ} (m : ℕ) (q : ℝ≥0) (hq : q ≤ 1)
    (word : Fin n → Bool) (z : Fin m → List Bool) :
    traceExperiment m q hq word z = ∏ j, traceLaw q hq word (z j) := by
  classical
  rw [traceExperiment_apply]
  simp_rw [traceLaw_apply]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro masks _
  by_cases h : z = fun j => traceOfMask word (masks j)
  · subst z
    simp
  · have hex : ∃ j, z j ≠ traceOfMask word (masks j) := by
      simpa only [funext_iff, not_forall] using h
    obtain ⟨j, hj⟩ := hex
    simp only [h, ite_false]
    have hz : (if z j = traceOfMask word (masks j) then maskLaw n q hq (masks j) else 0) = 0 := by
      simp [hj]
    exact (Finset.prod_eq_zero (Finset.mem_univ j) hz).symm

/-- A randomized estimator sees only the traces and returns a probability law on length-`n`
binary words. -/
abbrev Estimator (n m : ℕ) := (Fin m → List Bool) → PMF (Fin n → Bool)

/-- Probability that the estimator reports the hidden word on an independent sample of `m`
traces. The `bind` averages the estimator's conditional law over the trace experiment. -/
@[expose] noncomputable def reconstructionSuccess {n m : ℕ} (q : ℝ≥0) (hq : q ≤ 1)
    (estimate : Estimator n m) (word : Fin n → Bool) : ℝ≥0∞ :=
  ((traceExperiment m q hq word).bind estimate) word

/-- A budget is sufficient when one fixed randomized estimator has success at least `s` on
every hidden word of length `n`. -/
@[expose] def SufficientBudget (n : ℕ) (q : ℝ≥0) (hq : q ≤ 1) (s : ℝ≥0∞) (m : ℕ) : Prop :=
  ∃ estimate : Estimator n m, ∀ word, s ≤ reconstructionSuccess q hq estimate word

/-- The infimum of sufficient natural budgets, with value `∞` if none is sufficient. -/
@[expose] noncomputable def sampleComplexity (n : ℕ) (q : ℝ≥0) (hq : q ≤ 1)
    (s : ℝ≥0∞) : ℝ≥0∞ :=
  sInf {k | ∃ m : ℕ, SufficientBudget n q hq s m ∧ k = (m : ℝ≥0∞)}

/-- Raising the required success probability cannot decrease the sample complexity. -/
theorem sampleComplexity_mono (n : ℕ) (q : ℝ≥0) (hq : q ≤ 1) :
    Monotone (sampleComplexity n q hq) := by
  intro s t hst
  apply sInf_le_sInf
  rintro k ⟨m, ⟨A, hA⟩, rfl⟩
  exact ⟨m, ⟨A, fun word => hst.trans (hA word)⟩, rfl⟩

/-- A zero success threshold already admits the zero-sample estimator. -/
theorem sampleComplexity_zero (n : ℕ) (q : ℝ≥0) (hq : q ≤ 1) :
    sampleComplexity n q hq 0 = 0 := by
  refine le_antisymm (sInf_le ?_) bot_le
  exact ⟨0, ⟨fun _ => PMF.pure (fun _ => false), fun _ => zero_le⟩, by simp⟩

/-- **The polynomial-sample question for trace reconstruction.** Let $q \in [0, 1]$ be a deletion
probability and $\delta \in [0, \infty]$. A trace of a binary word $x \in \{0,1\}^n$ deletes each
bit of $x$ independently with probability $q$ and lists the remaining bits in their order, without
their positions. The proposition that there is a real constant $C$ such that, for every
sufficiently large $n$, some natural number $T \le n^C$ admits a function $f$ from $T$-tuples of
finite binary lists to $\{0,1\}^n$ with
$\mathbb{P}[f(\tilde U^1, \dots, \tilde U^T) = x] \ge 1 - \delta$ for every
$x \in \{0,1\}^n$, where $\tilde U^1, \dots, \tilde U^T$ are independent traces of $x$.
Equivalently, the least such $T$, written $T(n)$, satisfies $T(n) \le n^C$ for all
large $n$, where $T(n) = \infty$ when no $T$ admits such an $f$.

The function $f$ is deterministic. A trace has at most $n$ bits, so the values of $f$ on longer
lists do not matter. The difference $1 - \delta$ is truncated at $0$, so for $\delta \ge 1$ every
$f$ meets the requirement. The question concerns $0 < q < 1$ and $0 < \delta < 1$; the
definition also takes the other values of $q$ and $\delta$.

Source claims: Batu, Kannan, Khanna and McGregor introduce the problem of reconstructing a string
from independent traces of it, each obtained by deleting every symbol with probability $q$, and ask
how many traces are needed to reconstruct it with high probability (T. Batu, S. Kannan, S. Khanna,
A. McGregor, *Reconstructing strings from random traces*, SODA 2004, authors' copy, Abstract and
Section 1, p. 1); Chase (Section 1, p. 1) and McGregor, Price and Vorotnikova (Section 1, p. 2 of
the authors' copy) credit them with introducing it. Chase fixes $q, \delta \in (0, 1)$, takes $n$
large and asks for the least number $T = T(n)$ of traces for which some function
$f : (\{0,1\}^{\le n})^T \to \{0,1\}^n$ recovers every $x \in \{0,1\}^n$ from $T$ independent traces
with probability at least $1 - \delta$ (Z. Chase, *New lower bounds for trace reconstruction*,
arXiv:1905.03031v2, Section 1, p. 1). McGregor, Price and Vorotnikova note that for deletion
probability $1/3$ it is not clear whether the least sufficient number of traces depends
polylogarithmically, polynomially or exponentially on $n$ (A. McGregor, E. Price, S. Vorotnikova,
*Trace reconstruction revisited*, ESA 2014, Section 1, p. 2 of the authors' copy).

Source claims: For fixed $q, \delta \in (0, 1)$ there is $c = c(q, \delta) > 0$ such that, for
$n = 4k + 3$ with $k \ge 1$, distinguishing $x_n = (01)^k 1 (01)^{k+1}$ from
$y_n = (01)^{k+1} 1 (01)^k$ with probability at least $1 - \delta$ needs at least
$c n^{3/2} / \log^7 n$ traces (Z. Chase, *New lower bounds for trace reconstruction*,
arXiv:1905.03031v2, Theorem 1). In the other direction, every $n$-bit string can be recovered with
high probability from $\exp(\widetilde O(n^{1/5}))$ traces (Z. Chase, *New upper bounds for trace
reconstruction*, arXiv:2009.03296v3, Abstract; the preprint is unrefereed). The same author's
*Separating words and trace reconstruction*, STOC 2021, pp. 21–31, Abstract (not read;
unverified), is cited for this upper bound.

Source claims: An unrefereed preprint claims a negative answer: for every fixed $q \in (0, 1)$ and
every fixed success probability $s \in (0, 1]$, even randomized estimators need
$n^{\Omega(\log \log n)}$ traces (OpenAI, *Quantitative lower bounds for trace reconstruction*,
preprint of 24 September 2026, Abstract, Section 1 and Theorem 1.1). Another unrefereed
preprint claims that a quasipolynomial number of traces suffices to reconstruct $n$-bit strings
whenever the retention probability is at least inverse polylogarithmic in $n$ (A. Burudgunte,
P. Valiant, H. Wang, *Quasipolynomial trace reconstruction*, arXiv:2607.04073v1, Abstract).

Sources:
- [T. Batu, S. Kannan, S. Khanna, A. McGregor, *Reconstructing strings from random traces*
  (Abstract and Section 1, p. 1 of the authors' copy)][batu2004reconstructing]: the trace
  reconstruction problem, which this work introduces.
- [Z. Chase, *New lower bounds for trace reconstruction* (Section 1 and
  Theorem 1)][chase2020lower]: the least number $T(n)$ of traces for which a deterministic $f$
  recovers every $x \in \{0,1\}^n$ with probability at least $1 - \delta$, for fixed
  $q, \delta \in (0, 1)$; asking whether $T(n) \le n^C$ for each such $q$ and $\delta$ is this
  definition's formulation. Published in
  *Annales de l'Institut Henri Poincaré, Probabilités et Statistiques* 57(2) (2021), 627–643
  (not read; unverified); the locators are those of arXiv:1905.03031v2.
- [A. McGregor, E. Price, S. Vorotnikova, *Trace reconstruction revisited* (Section 1, p. 2 of the
  authors' copy)][mcgregor2014trace]: whether the least sufficient number of traces is
  polylogarithmic, polynomial or exponential in $n$, raised for deletion probability $1/3$.
- [Z. Chase, *New upper bounds for trace reconstruction* (Abstract)][chase2022upper]: the
  $\exp(\widetilde O(n^{1/5}))$ upper bound.
- [Z. Chase, *Separating words and trace reconstruction* (Abstract)][chase2021separating]
  (not read; unverified): cited for the same upper bound.
- [OpenAI, *Quantitative lower bounds for trace reconstruction* (Abstract, Section 1 and
  Theorem 1.1)][openai2026trace]: the claimed negative answer; unrefereed preprint.
- [A. Burudgunte, P. Valiant, H. Wang, *Quasipolynomial trace reconstruction*
  (Abstract)][burudgunte2026quasipolynomial]: the claimed quasipolynomial upper bound; unrefereed
  preprint. -/
@[expose] def PolynomialSampleQuestion (q : ℝ≥0) (hq : q ≤ 1) (δ : ℝ≥0∞) : Prop :=
  ∃ C : ℝ, ∀ᶠ n : ℕ in Filter.atTop, ∃ T : ℕ, (T : ℝ) ≤ (n : ℝ) ^ C ∧
    ∃ f : (Fin T → List Bool) → (Fin n → Bool), ∀ x : Fin n → Bool,
      1 - δ ≤ reconstructionSuccess q hq (fun traces => PMF.pure (f traces)) x

private theorem iidTuple_pure {α : Type*} [Fintype α] (k : ℕ) (a : α) :
    (PMF.pure a).iidTuple k = PMF.pure (fun _ => a) := by
  classical
  refine PMF.ext fun y => ?_
  by_cases hy : y = fun _ => a
  · subst y
    simp [PMF.pure_apply]
  · have hex : ∃ i, y i ≠ a := by simpa only [funext_iff, not_forall] using hy
    obtain ⟨i, hi⟩ := hex
    rw [PMF.iidTuple_apply]
    have hz : (PMF.pure a) (y i) = 0 := PMF.pure_apply_of_ne _ _ hi
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hz]
    simp [PMF.pure_apply, hy]

private theorem retentionBit_zero (h : (0 : ℝ≥0) ≤ 1) :
    retentionBit 0 h = PMF.pure true := by
  refine PMF.ext fun b => ?_
  cases b <;> simp [retentionBit, PMF.pure_apply]

private theorem retentionBit_one (h : (1 : ℝ≥0) ≤ 1) :
    retentionBit 1 h = PMF.pure false := by
  refine PMF.ext fun b => ?_
  cases b <;> simp [retentionBit, PMF.pure_apply]

/-- With no deletion, the unique possible trace is the complete input word in order. -/
theorem traceLaw_zero {n : ℕ} (word : Fin n → Bool) (h : (0 : ℝ≥0) ≤ 1) :
    traceLaw 0 h word = PMF.pure ((List.finRange n).map word) := by
  rw [traceLaw, maskLaw, retentionBit_zero, iidTuple_pure, PMF.pure_map]
  simp [traceOfMask]

/-- With certain deletion, the unique possible trace is the empty list. -/
theorem traceLaw_one {n : ℕ} (word : Fin n → Bool) :
    traceLaw 1 le_rfl word = PMF.pure [] := by
  rw [traceLaw, maskLaw, retentionBit_one, iidTuple_pure, PMF.pure_map]
  simp [traceOfMask]

/-- With certain deletion, the entire observation consists of `m` empty traces. -/
theorem traceExperiment_one {n : ℕ} (m : ℕ) (word : Fin n → Bool) :
    traceExperiment m 1 le_rfl word = PMF.pure (fun _ => []) := by
  rw [traceExperiment, maskLaw, retentionBit_one, iidTuple_pure, iidTuple_pure,
    PMF.pure_map]
  simp [traceOfMask]

end MathlibExt.InformationTheory.TraceReconstruction
