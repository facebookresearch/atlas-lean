/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.InformationRetrieval.TfIdf

import Lean.Elab.Tactic.NormCast
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The binary independence model and the Robertson-Spärck Jones weight

For a fixed finite feature universe, a binary independence model assigns each
term real parameters for relevant (`p t`) and nonrelevant (`u t`) occurrence,
together with a real prior parameter. Read as probabilities when the parameters
lie in `[0, 1]`, a binary document `x` whose total mass
`prior * relLik x + (1 - prior) * nonrelLik x` is positive is scored by its
posterior probability of relevance from Bayes' rule. Under interior parameters
and nonquery neutrality (`p t = u t` for `t ∉ Q`), the log posterior odds split
into the logarithm `log C` of a positive document-independent odds factor `C`
(the logarithm itself can be negative) and the retrieval status value: the sum
of the log-odds coefficients `log (p * (1 - u) / (u * (1 - p)))` over the query
terms present in the document. Ranking by posterior therefore agrees with
ranking by retrieval status value, ties included. These theorems concern a
fixed model with matching coefficients, not an empirical relevance guarantee;
the classic IDF weights are only an approximation to the binary independence
model.

The half-smoothed Robertson-Spärck Jones weight
`log ((N - n + 1 / 2) / (n + 1 / 2))` of a term occurring in `n` of `N`
documents is negative exactly above half the corpus and zero exactly at half.
It equals the log-odds coefficient of the no-feedback model `p = 1 / 2`,
`u = (n + 1 / 2) / (N + 1)`.

This file fixes the half-smoothed RSJ convention, the natural-logarithm base
(the book below writes `log` without fixing a base; changing to another base
greater than one multiplies the scores by a positive constant and preserves
rankings, but the numeric identities here use one base on both sides) and the
`p = 1 / 2`, `u = (n + 1 / 2) / (N + 1)` model.

## Main declarations

* `bimWeight`: the log-odds coefficient of a term.
* `BinaryIndependenceModel`: occurrence and prior parameters, probabilities when in `[0, 1]`.
* `BinaryIndependenceModel.rankedAtLeast_posterior_eq`: ranking by posterior
  is ranking by retrieval status value.
* `rsj`: the half-smoothed Robertson-Spärck Jones weight.
* `rsj_neg_iff`, `rsj_eq_zero_iff`: sign and zero boundaries.
* `rsj_eq_bimWeight`: the RSJ weight as a BIM coefficient.

## References

* Christopher D. Manning, Prabhakar Raghavan and Hinrich Schütze,
  *Introduction to Information Retrieval*, Cambridge University Press (2008):
  §11.3 for the binary independence model derivation and the retrieval status
  value, Eq. (11.22) for the classic IDF-weighted binary model and
  Eq. (11.31) in §11.4.3 for the no-relevance-information estimate.
* Stephen E. Robertson and Karen Spärck Jones, "Relevance weighting of search
  terms", *Journal of the American Society for Information Science* 27(3):
  129–146 (1976), for the relevance weight the file is named after.
* Stephen Robertson and Hugo Zaragoza, "The Probabilistic Relevance
  Framework: BM25 and Beyond" (2009), for the probabilistic relevance
  framework at topic level.

The Lean definitions and proofs are original; the book is cited for the model
they formalize, and no code is adapted from another project.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.InformationRetrieval

/-! ### The binary independence model -/

/-- The log-odds coefficient `log (p * (1 - u) / (u * (1 - p)))` of a term whose occurrence
probability is `p` in relevant and `u` in nonrelevant documents, with the natural logarithm.
It is intended for interior probabilities `0 < p < 1` and `0 < u < 1`; at other values it is
Lean's total extension of `Real.log` and division, not a log-odds ratio. -/
noncomputable def bimWeight (p u : ℝ) : ℝ :=
  Real.log (p * (1 - u) / (u * (1 - p)))

/-- A binary independence model over a feature universe `α`: real parameters `p t` and `u t`
for each term `t` and a real prior parameter `prior`. The model is fixed before any document
is scored. Read as probabilities when the parameters lie in `[0, 1]`; no hypothesis is
bundled, and theorems state the interior conditions they need. -/
structure BinaryIndependenceModel (α : Type*) where
  /-- Relevant-occurrence parameter of each term; a probability when in `[0, 1]`. -/
  p : α → ℝ
  /-- Nonrelevant-occurrence parameter of each term; a probability when in `[0, 1]`. -/
  u : α → ℝ
  /-- Prior relevance parameter; a prior probability when in `[0, 1]`. -/
  prior : ℝ

namespace BinaryIndependenceModel

/-- The coefficient formula `c t = bimWeight (M.p t) (M.u t)` of term `t` in the model `M`,
that is `log (p t * (1 - u t) / (u t * (1 - p t)))`: a log-odds coefficient when the
parameters are interior probabilities. -/
noncomputable def coeff {α : Type*} (M : BinaryIndependenceModel α) (t : α) : ℝ :=
  bimWeight (M.p t) (M.u t)

/-- Relevance product formula for the binary document `x : α → Bool` over the finite feature
universe `α` (`[Fintype α]`): the product of `M.p t` over present terms and `1 - M.p t` over
absent terms. A Bernoulli likelihood (conditional independence given relevance) when the
parameters lie in `[0, 1]`. -/
noncomputable def relLik {α : Type*} [Fintype α] (M : BinaryIndependenceModel α)
    (x : α → Bool) : ℝ :=
  ∏ t, if x t then M.p t else 1 - M.p t

/-- Nonrelevance product formula for the binary document `x : α → Bool` over the finite
feature universe `α` (`[Fintype α]`): the product of `M.u t` over present terms and
`1 - M.u t` over absent terms. A Bernoulli likelihood (conditional independence given
nonrelevance) when the parameters lie in `[0, 1]`. -/
noncomputable def nonrelLik {α : Type*} [Fintype α] (M : BinaryIndependenceModel α)
    (x : α → Bool) : ℝ :=
  ∏ t, if x t then M.u t else 1 - M.u t

/-- Odds formula for the binary document `x` over the finite feature universe `α`
(`[Fintype α]`): `prior * relLik x / ((1 - prior) * nonrelLik x)`. The posterior odds of
relevance by Bayes' rule when the parameters lie in `[0, 1]` and the nonrelevant mass
`(1 - prior) * nonrelLik x` is positive. If that mass is zero, the posterior odds are infinite
or undefined, whereas Lean's total division returns `0`. -/
noncomputable def odds {α : Type*} [Fintype α] (M : BinaryIndependenceModel α)
    (x : α → Bool) : ℝ :=
  M.prior * M.relLik x / ((1 - M.prior) * M.nonrelLik x)

/-- Posterior formula for the binary document `x` over the finite feature universe `α`
(`[Fintype α]`): `prior * relLik x / (prior * relLik x + (1 - prior) * nonrelLik x)`.
The posterior probability of relevance by Bayes' rule when the parameters lie in `[0, 1]`
and the total mass `prior * relLik x + (1 - prior) * nonrelLik x` is positive. -/
noncomputable def posterior {α : Type*} [Fintype α] (M : BinaryIndependenceModel α)
    (x : α → Bool) : ℝ :=
  M.prior * M.relLik x / (M.prior * M.relLik x + (1 - M.prior) * M.nonrelLik x)

/-- Query-constant factor formula for the finite query `Q`:
`prior / (1 - prior) * ∏ t ∈ Q, (1 - p t) / (1 - u t)`. Under the hypotheses of `log_odds_eq`
(interior parameters and nonquery neutrality), this is the document-independent factor of
the posterior odds. -/
noncomputable def oddsConst {α : Type*} (M : BinaryIndependenceModel α) (Q : Finset α) : ℝ :=
  M.prior / (1 - M.prior) * ∏ t ∈ Q, (1 - M.p t) / (1 - M.u t)

/-- Retrieval status value of the binary document `x` for the finite query `Q`: the sum of the
coefficients `M.coeff t` over the query terms present in `x`. -/
noncomputable def rsv {α : Type*} (M : BinaryIndependenceModel α) (Q : Finset α)
    (x : α → Bool) : ℝ :=
  ∑ t ∈ Q.filter (fun t => x t = true), M.coeff t

/-- The document-independent odds factor is positive. Hypotheses: interior probabilities
`0 < M.p t < 1` and `0 < M.u t < 1` for every term `t`, and an interior prior
`0 < M.prior < 1`. -/
theorem oddsConst_pos {α : Type*} (M : BinaryIndependenceModel α) (Q : Finset α)
    (hp : ∀ t, 0 < M.p t ∧ M.p t < 1) (hu : ∀ t, 0 < M.u t ∧ M.u t < 1)
    (hprior : 0 < M.prior ∧ M.prior < 1) :
    0 < M.oddsConst Q := by
  unfold BinaryIndependenceModel.oddsConst
  apply mul_pos
  · exact div_pos hprior.1 (sub_pos.mpr hprior.2)
  · apply Finset.prod_pos
    intro t _
    exact div_pos (sub_pos.mpr (hp t).2) (sub_pos.mpr (hu t).2)

/-- Over a finite type `α`, the product `∏ t, if x t then f t else 1 - f t` is positive for
every `x : α → Bool` when every value is interior, `0 < f t < 1`. -/
private theorem prod_ite_pos {α : Type*} [Fintype α] (f : α → ℝ)
    (hf : ∀ t, 0 < f t ∧ f t < 1) (x : α → Bool) :
    0 < ∏ t, if x t then f t else 1 - f t := by
  apply Finset.prod_pos
  intro t _
  exact Mathlib.Meta.Positivity.ite_pos (x t = true) (hf t).1 (sub_pos.mpr (hf t).2)

/-- Over a finite feature universe α ([Fintype α]), the relevance product of every binary
document is positive when every relevant-occurrence parameter is interior, `0 < M.p t < 1`. -/
theorem relLik_pos {α : Type*} [Fintype α] (M : BinaryIndependenceModel α)
    (hp : ∀ t, 0 < M.p t ∧ M.p t < 1) (x : α → Bool) : 0 < M.relLik x := by
  unfold BinaryIndependenceModel.relLik
  exact prod_ite_pos M.p hp x

/-- Over a finite feature universe α ([Fintype α]), the nonrelevance product of every binary
document is positive when every nonrelevant-occurrence parameter is interior, `0 < M.u t < 1`. -/
theorem nonrelLik_pos {α : Type*} [Fintype α] (M : BinaryIndependenceModel α)
    (hu : ∀ t, 0 < M.u t ∧ M.u t < 1) (x : α → Bool) : 0 < M.nonrelLik x := by
  unfold BinaryIndependenceModel.nonrelLik
  exact prod_ite_pos M.u hu x

/-- **BIM log-odds identity.** Over a finite feature universe `α` (`[Fintype α]`), with
interior probabilities `0 < M.p t < 1` and `0 < M.u t < 1` for every term `t`, an interior
prior `0 < M.prior < 1`, and nonquery neutrality `M.p t = M.u t` for every `t ∉ Q`, the log
posterior odds of every binary document `x` is `log (M.oddsConst Q) + M.rsv Q x` (natural
logarithm). -/
theorem log_odds_eq {α : Type*} [Fintype α] (M : BinaryIndependenceModel α) (Q : Finset α)
    (hp : ∀ t, 0 < M.p t ∧ M.p t < 1) (hu : ∀ t, 0 < M.u t ∧ M.u t < 1)
    (hprior : 0 < M.prior ∧ M.prior < 1) (hQ : ∀ t ∉ Q, M.p t = M.u t) (x : α → Bool) :
    Real.log (M.odds x) = Real.log (M.oddsConst Q) + M.rsv Q x := by
  have hnonrel : 0 < M.nonrelLik x := nonrelLik_pos M hu x
  have hnonrel0 : M.nonrelLik x ≠ 0 := ne_of_gt hnonrel
  have hprior1 : (1 : ℝ) - M.prior ≠ 0 := ne_of_gt (sub_pos.mpr hprior.2)
  have hdiv : M.relLik x / M.nonrelLik x
      = ∏ t ∈ Q, ((if x t then M.p t else 1 - M.p t)
        / (if x t then M.u t else 1 - M.u t)) := by
    have e1 : M.relLik x / M.nonrelLik x
        = ∏ t, ((if x t then M.p t else 1 - M.p t)
          / (if x t then M.u t else 1 - M.u t)) := by
      unfold BinaryIndependenceModel.relLik BinaryIndependenceModel.nonrelLik
      exact (Finset.prod_div_distrib _ _).symm
    rw [e1]
    apply (Finset.prod_subset (Finset.subset_univ Q) _).symm
    intro t _ htQ
    have hpt : M.p t = M.u t := hQ t htQ
    by_cases h : x t = true
    · rw [ite_eq_left h, ite_eq_left h, hpt]
      exact div_self (ne_of_gt (hu t).1)
    · rw [ite_eq_right h, ite_eq_right h, hpt]
      exact div_self (ne_of_gt (sub_pos.mpr (hu t).2))
  have hsplit : ∀ t ∈ Q, ((if x t then M.p t else 1 - M.p t)
        / (if x t then M.u t else 1 - M.u t))
      = ((1 - M.p t) / (1 - M.u t))
        * (if x t then M.p t * (1 - M.u t) / (M.u t * (1 - M.p t)) else 1) := by
    intro t _
    have hupt : M.u t ≠ 0 := ne_of_gt (hu t).1
    have hp1 : (1 : ℝ) - M.p t ≠ 0 := ne_of_gt (sub_pos.mpr (hp t).2)
    have hu1 : (1 : ℝ) - M.u t ≠ 0 := ne_of_gt (sub_pos.mpr (hu t).2)
    by_cases h : x t = true
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
      field_simp
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h]
      ring
  have hprod : (∏ t ∈ Q, ((if x t then M.p t else 1 - M.p t)
          / (if x t then M.u t else 1 - M.u t)))
      = (∏ t ∈ Q, ((1 - M.p t) / (1 - M.u t)))
        * ∏ t ∈ Q.filter (fun t => x t = true),
          (M.p t * (1 - M.u t) / (M.u t * (1 - M.p t))) := by
    have e := Finset.prod_congr rfl hsplit
    rw [e, Finset.prod_mul_distrib, ← Finset.prod_filter]
  have hmain : M.odds x = M.oddsConst Q
      * ∏ t ∈ Q.filter (fun t => x t = true),
        (M.p t * (1 - M.u t) / (M.u t * (1 - M.p t))) := by
    have hrel' : M.relLik x
        = ((∏ t ∈ Q, ((1 - M.p t) / (1 - M.u t)))
          * ∏ t ∈ Q.filter (fun t => x t = true),
            (M.p t * (1 - M.u t) / (M.u t * (1 - M.p t)))) * M.nonrelLik x := by
      have h := hdiv.trans hprod
      rw [div_eq_iff hnonrel0] at h
      exact h
    unfold BinaryIndependenceModel.odds BinaryIndependenceModel.oddsConst
    rw [hrel']
    field_simp
  have hCpos : 0 < M.oddsConst Q := oddsConst_pos M Q hp hu hprior
  have hBpos : 0 < ∏ t ∈ Q.filter (fun t => x t = true),
      (M.p t * (1 - M.u t) / (M.u t * (1 - M.p t))) := by
    apply Finset.prod_pos
    intro t _
    apply div_pos
    · exact mul_pos (hp t).1 (sub_pos.mpr (hu t).2)
    · exact mul_pos (hu t).1 (sub_pos.mpr (hp t).2)
  have hq : ∀ t ∈ Q.filter (fun t => x t = true),
      M.p t * (1 - M.u t) / (M.u t * (1 - M.p t)) ≠ 0 := by
    intro t _
    apply div_ne_zero
    · exact mul_ne_zero (ne_of_gt (hp t).1)
        (ne_of_gt (sub_pos.mpr (hu t).2))
    · exact mul_ne_zero (ne_of_gt (hu t).1)
        (ne_of_gt (sub_pos.mpr (hp t).2))
  rw [hmain, Real.log_mul (ne_of_gt hCpos) (ne_of_gt hBpos), Real.log_prod hq]
  have hsum : (∑ t ∈ Q.filter (fun t => x t = true),
        Real.log (M.p t * (1 - M.u t) / (M.u t * (1 - M.p t)))) = M.rsv Q x :=
    Finset.sum_congr rfl (fun t _ => rfl)
  rw [hsum]

/-- **BIM rank equivalence, ties included.** Over a finite feature universe `α`
(`[Fintype α]`), with interior probabilities `0 < M.p t < 1` and `0 < M.u t < 1` for every
term `t`, an interior prior `0 < M.prior < 1`, and nonquery neutrality `M.p t = M.u t` for
every `t ∉ Q`, ranking binary documents by posterior probability of relevance is the same
relation as ranking them by the retrieval status value `M.rsv Q`: for all `x` and `y`,
`M.posterior y ≤ M.posterior x ↔ M.rsv Q y ≤ M.rsv Q x`. This theorem does not assert
equality of scores. -/
theorem rankedAtLeast_posterior_eq {α : Type*} [Fintype α] (M : BinaryIndependenceModel α)
    (Q : Finset α) (hp : ∀ t, 0 < M.p t ∧ M.p t < 1) (hu : ∀ t, 0 < M.u t ∧ M.u t < 1)
    (hprior : 0 < M.prior ∧ M.prior < 1) (hQ : ∀ t ∉ Q, M.p t = M.u t) :
    RankedAtLeast M.posterior = RankedAtLeast (M.rsv Q) := by
  have hrel : ∀ z, 0 < M.relLik z := relLik_pos M hp
  have hnonrel : ∀ z, 0 < M.nonrelLik z := nonrelLik_pos M hu
  have hA : ∀ z, 0 < M.prior * M.relLik z := fun z => mul_pos hprior.1 (hrel z)
  have hB : ∀ z, 0 < (1 - M.prior) * M.nonrelLik z :=
    fun z => mul_pos (sub_pos.mpr hprior.2) (hnonrel z)
  have hodd : ∀ z, 0 < M.odds z := by
    intro z
    unfold BinaryIndependenceModel.odds
    exact div_pos (hA z) (hB z)
  funext x y
  apply propext
  change M.posterior y ≤ M.posterior x ↔ M.rsv Q y ≤ M.rsv Q x
  have step1 : M.posterior y ≤ M.posterior x ↔ M.odds y ≤ M.odds x := by
    unfold BinaryIndependenceModel.posterior BinaryIndependenceModel.odds
    rw [div_le_div_iff₀ (add_pos (hA y) (hB y)) (add_pos (hA x) (hB x)),
      div_le_div_iff₀ (hB y) (hB x)]
    constructor
    · intro h
      linear_combination h
    · intro h
      linear_combination h
  have step2 : M.odds y ≤ M.odds x ↔ M.rsv Q y ≤ M.rsv Q x := by
    rw [← Real.log_le_log_iff (hodd y) (hodd x),
      log_odds_eq M Q hp hu hprior hQ y, log_odds_eq M Q hp hu hprior hQ x,
      add_le_add_iff_left]
  exact step1.trans step2

end BinaryIndependenceModel

/-! ### The half-smoothed Robertson-Spärck Jones weight -/

/-- The half-smoothed Robertson-Spärck Jones weight formula
`log ((N - n + 1/2) / (n + 1/2))` for natural counts `N` and `n`, with the natural logarithm
and no clipping. For `n ≤ N` the argument is positive, the probability reading of a term
occurring in `n` of `N` documents; sign and zero facts are proved separately by `rsj_neg_iff`
and `rsj_eq_zero_iff`, not here. -/
noncomputable def rsj (N n : ℕ) : ℝ :=
  Real.log (((N : ℝ) - (n : ℝ) + 1 / 2) / ((n : ℝ) + 1 / 2))

/-- For natural counts `n ≤ N`, the argument `(N - n + 1/2) / (n + 1/2)` of the
half-smoothed Robertson-Spärck Jones weight is positive. -/
private theorem rsj_arg_pos {N n : ℕ} (h : n ≤ N) :
    (0 : ℝ) < ((N : ℝ) - (n : ℝ) + 1 / 2) / ((n : ℝ) + 1 / 2) := by
  have hle : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast h
  exact div_pos (by linarith) (by positivity)

/-- **Negative RSJ boundary.** For natural counts `n ≤ N`, the half-smoothed
Robertson-Spärck Jones weight is negative iff the term occurs in more than half of the
documents: `rsj N n < 0 ↔ N < 2 * n`. -/
theorem rsj_neg_iff {N n : ℕ} (h : n ≤ N) : rsj N n < 0 ↔ N < 2 * n := by
  have hnpos : (0 : ℝ) < (n : ℝ) + 1 / 2 := by positivity
  have hA := rsj_arg_pos h
  unfold rsj
  rw [Real.log_neg_iff hA, div_lt_one hnpos]
  constructor
  · intro hlt
    have h2 : (N : ℝ) < 2 * (n : ℝ) := by linarith
    exact_mod_cast h2
  · intro hlt
    have h2 : (N : ℝ) < 2 * (n : ℝ) := by exact_mod_cast hlt
    linarith

/-- **Zero RSJ boundary.** For natural counts `n ≤ N`, the half-smoothed Robertson-Spärck
Jones weight is zero iff the term occurs in exactly half of the documents:
`rsj N n = 0 ↔ 2 * n = N`. -/
theorem rsj_eq_zero_iff {N n : ℕ} (h : n ≤ N) : rsj N n = 0 ↔ 2 * n = N := by
  have hnpos : (0 : ℝ) < (n : ℝ) + 1 / 2 := by positivity
  have hA := rsj_arg_pos h
  unfold rsj
  rw [Real.log_eq_zero]
  constructor
  · rintro (h0 | h1 | hneg)
    · exact absurd h0 (ne_of_gt hA)
    · rw [div_eq_one_iff_eq (ne_of_gt hnpos)] at h1
      have h2 : (N : ℝ) = 2 * (n : ℝ) := by linarith
      have h3 : ((2 * n : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast h2.symm
      exact_mod_cast h3
    · linarith
  · intro heq
    right
    left
    rw [div_eq_one_iff_eq (ne_of_gt hnpos)]
    have h2 : (N : ℝ) = 2 * (n : ℝ) := by exact_mod_cast heq.symm
    linarith

/-- **RSJ weight as a BIM coefficient.** For all natural counts `N` and `n`, the
half-smoothed Robertson-Spärck Jones weight formula equals the `bimWeight p u` formula of the
no-feedback model `p = 1/2`, `u = (n + 1/2) / (N + 1)`, with the same natural logarithm on
both sides. This total identity holds for all natural inputs; the reading of `p` and `u` as
interior probabilities applies when `n ≤ N` and is not proved here. It is an algebraic
identity under that assumed model, not an estimation guarantee. -/
theorem rsj_eq_bimWeight (N n : ℕ) :
    rsj N n = bimWeight (1 / 2) (((n : ℝ) + 1 / 2) / ((N : ℝ) + 1)) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 / 2 := by positivity
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hu : ((n : ℝ) + 1 / 2) / ((N : ℝ) + 1) ≠ 0 :=
    div_ne_zero (ne_of_gt hn) (ne_of_gt hN)
  have h12 : (1 : ℝ) - 1 / 2 ≠ 0 := by norm_num
  unfold rsj bimWeight
  congr 1
  field_simp
  ring

end Cslib.InformationRetrieval
