/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Generative.NaiveBayes
public import MathlibExt.Analysis.Convex.StdSimplexWeights
public import MathlibExt.Probability.BhattacharyyaCoeff

/-!
# Weighing judges of different quality

`K` judges say whether an answer is right. The truth is `true` or `false` with probability `1/2`
each and, given the truth, the votes are independent, judge `k` voting the truth with probability
`p k`, with `0 < p k < 1`. This is a naive Bayes model with two classes and binary features. The
weighted vote says `true` when `∑_k w_k (±1) > 0` and `false` when it is `< 0`, with
`w_k = log (p k / (1 - p k))`, `+1` for a vote `true` and `-1` for a vote `false`; at ties it may
say either. Then, whatever it says at ties:

* no rule of the votes has a smaller probability of error; its error is
  `½ ∑_v min(P(v | true), P(v | false))`, at most `½ ∏_k 2 √(p k (1 - p k))`, half the
  Bhattacharyya coefficient of the two laws of the votes, and at most `min(p k, 1 - p k)` for every
  judge `k`;
* if `w_0 > ∑_{k ≥ 1} |w_k|` (judges numbered from `0`), it follows judge `0` alone and errs with
  probability `1 - p 0`.

A judge with `p k = 1/2` has weight `0`, and a judge with `p k < 1/2` has a negative weight. For
`p = (9/10, 6/10, 6/10)` the majority errs with probability `26/125` and the weighted vote, which
follows judge `0`, with probability `1/10`.

## Statements

* `weighted_vote_optimal_error`: optimality, the exact error, the product bound and the
  comparison with each judge.
* `weighted_vote_follows_one_judge`: when the weighted vote follows one judge alone.

## References

* S. Nitzan and J. Paroush, *Optimal Decision Rules in Uncertain Dichotomous Choice Situations*,
  International Economic Review 23, 1982 (not read; unverified).
-/

@[expose] public section

open Finset Convexity MathlibExt.Quantum.ClassicalFuchsVanDeGraaf

namespace Cslib.MachineLearning.VerifiableRewards

-- The judges as a naive Bayes model: the truth is `true` or `false` with probability `1/2` each,
-- and given the truth the votes are independent, judge `k` voting the truth with probability
-- `p k`.
@[nolint docBlame]
noncomputable def judgesModel {K : ℕ} (p : Fin K → ℝ) (hp : ∀ k, p k ∈ Set.Icc (0 : ℝ) 1) :
    NaiveBayes.Params Bool (Fin K) fun _ ↦ Bool where
  prior := StdSimplex.ofWeights (fun _ ↦ 1 / 2) (fun _ ↦ by norm_num) (by norm_num)
  cond s k := StdSimplex.ofWeights (fun b ↦ if b = s then p k else 1 - p k)
    (fun b ↦ by split_ifs <;> linarith [(hp k).1, (hp k).2])
    (by cases s <;> simp)

variable {K : ℕ}

/-! ### The model -/

-- The joint probability of a truth and a vote vector: half the probability of the votes given
-- the truth.
private theorem joint_eq (p : Fin K → ℝ) (hp : ∀ k, p k ∈ Set.Icc (0 : ℝ) 1) (s : Bool)
    (v : Fin K → Bool) :
    (judgesModel p hp).joint s v = 1 / 2 * ∏ k, if v k = s then p k else 1 - p k := by
  simp [judgesModel, NaiveBayes.Params.joint]

-- The error of a rule: half the probability of the votes given the truth the rule does not say.
private theorem risk_eq_sum (p : Fin K → ℝ) (hp : ∀ k, p k ∈ Set.Icc (0 : ℝ) 1)
    (h : (Fin K → Bool) → Bool) :
    (judgesModel p hp).risk h =
      ∑ v, 1 / 2 * ∏ k, if v k = !h v then p k else 1 - p k := by
  rw [NaiveBayes.Params.risk, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Fintype.sum_bool, joint_eq, joint_eq]
  cases h v <;> simp

-- The probability of the votes given the truth is positive.
private theorem lik_pos (p : Fin K → ℝ) (hp : ∀ k, p k ∈ Set.Ioo (0 : ℝ) 1) (s : Bool)
    (v : Fin K → Bool) : 0 < ∏ k, if v k = s then p k else 1 - p k :=
  Finset.prod_pos fun k _ ↦ by split_ifs <;> linarith [(hp k).1, (hp k).2]

-- The weighted score is the log-likelihood ratio of the two truths.
private theorem score_eq (p : Fin K → ℝ) (hp : ∀ k, p k ∈ Set.Ioo (0 : ℝ) 1)
    (v : Fin K → Bool) :
    ∑ k, Real.log (p k / (1 - p k)) * (if v k then 1 else -1) =
      Real.log (∏ k, if v k = true then p k else 1 - p k) -
        Real.log (∏ k, if v k = false then p k else 1 - p k) := by
  have hne : ∀ s k, (if v k = s then p k else 1 - p k) ≠ 0 := fun s k ↦ by
    split_ifs <;> linarith [(hp k).1, (hp k).2]
  rw [Real.log_prod fun k _ ↦ hne true k, Real.log_prod fun k _ ↦ hne false k,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : p k ≠ 0 := (hp k).1.ne'
  have h2 : 1 - p k ≠ 0 := by linarith [(hp k).2]
  rw [Real.log_div h1 h2]
  cases v k <;> simp

-- A rule that says a most likely truth for every vote vector has error
-- `½ ∑_v min(P(v | true), P(v | false))`.
private theorem risk_of_argmax (p : Fin K → ℝ) (hp : ∀ k, p k ∈ Set.Icc (0 : ℝ) 1)
    (h : (Fin K → Bool) → Bool)
    (hh : ∀ (v : Fin K → Bool) (s : Bool), (∏ k, if v k = s then p k else 1 - p k) ≤
      ∏ k, if v k = h v then p k else 1 - p k) :
    (judgesModel p hp).risk h =
      1 / 2 * ∑ v : Fin K → Bool, min (∏ k, if v k = true then p k else 1 - p k)
      (∏ k, if v k = false then p k else 1 - p k) := by
  rw [risk_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  congr 1
  have h1 := hh v true
  have h2 := hh v false
  cases hv : h v <;> rw [hv] at h1 h2 <;> simp only [Bool.not_true, Bool.not_false]
  · exact (min_eq_left h1).symm
  · exact (min_eq_right h2).symm

-- Summing the probability of the votes given the truth over the votes with `v k = b`.
private theorem sum_lik_vote (p : Fin K → ℝ) (s b : Bool) (k : Fin K) :
    ∑ v : Fin K → Bool, (if v k = b then ∏ j, if v j = s then p j else 1 - p j else 0) =
      if b = s then p k else 1 - p k := by
  set g : Fin K → Bool → ℝ := fun j c ↦
    (if j = k then (if c = b then 1 else 0) else 1) * (if c = s then p j else 1 - p j) with hg
  have e : ∀ v : Fin K → Bool, (if v k = b then ∏ j, if v j = s then p j else 1 - p j else 0) =
      ∏ j, g j (v j) := fun v ↦ by
    simp only [hg, Finset.prod_mul_distrib, Finset.prod_ite_eq', mem_univ, ↓reduceIte]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun v _ ↦ e v, ← Fintype.prod_sum]
  have e2 : ∀ j, ∑ c, g j c = if j = k then (if b = s then p k else 1 - p k) else 1 := fun j ↦ by
    simp only [hg, Fintype.sum_bool]
    by_cases hj : j = k
    · subst hj; cases b <;> cases s <;> simp
    · cases s <;> simp [hj]
  rw [Finset.prod_congr rfl fun j _ ↦ e2 j, Finset.prod_ite_eq']
  simp

-- Following judge `k` errs with probability `1 - p k`; voting against judge `k` errs with
-- probability `p k`.
private theorem risk_follow (p : Fin K → ℝ) (hp : ∀ k, p k ∈ Set.Icc (0 : ℝ) 1) (k : Fin K) :
    (judgesModel p hp).risk (fun v ↦ v k) = 1 - p k ∧
      (judgesModel p hp).risk (fun v ↦ !v k) = p k := by
  have hsplit : ∀ (f : Bool → Bool), (judgesModel p hp).risk (fun v ↦ f (v k)) =
      1 / 2 * ((if true = !f true then p k else 1 - p k) +
        (if false = !f false then p k else 1 - p k)) := fun f ↦ by
    rw [risk_eq_sum, ← Finset.mul_sum]
    congr 1
    have e : ∀ v : Fin K → Bool, (∏ j, if v j = !f (v k) then p j else 1 - p j) =
        (if v k = true then ∏ j, if v j = !f true then p j else 1 - p j else 0) +
          (if v k = false then ∏ j, if v j = !f false then p j else 1 - p j else 0) := fun v ↦ by
      cases hv : v k <;> simp
    rw [Finset.sum_congr rfl fun v _ ↦ e v, Finset.sum_add_distrib, sum_lik_vote, sum_lik_vote]
  constructor
  · change (judgesModel p hp).risk (fun v ↦ id (v k)) = _
    rw [hsplit id]; simp; ring
  · change (judgesModel p hp).risk (fun v ↦ (fun b ↦ !b) (v k)) = _
    rw [hsplit (fun b ↦ !b)]; simp; ring

-- A rule that says `true` when the weighted score is positive and `false` when it is negative
-- says a most likely truth for every vote vector.
private theorem argmax_of_score (p : Fin K → ℝ) (hp : ∀ k, p k ∈ Set.Ioo (0 : ℝ) 1)
    (h : (Fin K → Bool) → Bool)
    (hpos : ∀ v, 0 < ∑ k, Real.log (p k / (1 - p k)) * (if v k then 1 else -1) → h v = true)
    (hneg : ∀ v, ∑ k, Real.log (p k / (1 - p k)) * (if v k then 1 else -1) < 0 → h v = false)
    (v : Fin K → Bool) (s : Bool) :
    (∏ k, if v k = s then p k else 1 - p k) ≤ ∏ k, if v k = h v then p k else 1 - p k := by
  have hsc := score_eq p hp v
  have ht := lik_pos p hp true v
  have hf := lik_pos p hp false v
  rcases lt_trichotomy (∑ k, Real.log (p k / (1 - p k)) * (if v k then 1 else -1)) 0 with
    hlt | heq | hgt
  · have hlt' : (∏ k, if v k = true then p k else 1 - p k) <
        ∏ k, if v k = false then p k else 1 - p k :=
      (Real.log_lt_log_iff ht hf).1 (by linarith)
    rw [hneg v hlt]
    cases s
    · exact le_rfl
    · exact hlt'.le
  · have heq' : (∏ k, if v k = true then p k else 1 - p k) =
        ∏ k, if v k = false then p k else 1 - p k :=
      Real.log_injOn_pos (Set.mem_Ioi.2 ht) (Set.mem_Ioi.2 hf) (by linarith)
    cases s <;> cases h v
    · exact le_rfl
    · exact heq'.symm.le
    · exact heq'.le
    · exact le_rfl
  · have hgt' : (∏ k, if v k = false then p k else 1 - p k) <
        ∏ k, if v k = true then p k else 1 - p k :=
      (Real.log_lt_log_iff hf ht).1 (by linarith)
    rw [hpos v hgt]
    cases s
    · exact hgt'.le
    · exact le_rfl

/-- **The weighted vote with log-odds weights is the best way to combine independent judges, and
its error is at most half the product of the factors $2\sqrt{p_k(1 - p_k)}$.** Let $K$ judges vote
on a truth $s$ that is true or false with probability $1/2$ each; given $s$, the votes are
independent and judge $k$ votes $s$ with probability $p_k$, where $0 < p_k < 1$. Write
$P_s(v) = \prod_k (p_k \text{ if } v_k = s, \text{ else } 1 - p_k)$ for the probability of the vote
vector $v$ given $s$, and $w_k = \log(p_k / (1 - p_k))$. Let $h$ be a rule, a function from vote
vectors to true or false, that says true whenever $\sum_k w_k \epsilon_k > 0$ and false whenever
$\sum_k w_k \epsilon_k < 0$, where $\epsilon_k = 1$ if judge $k$ votes true and $-1$ otherwise; at
ties $h$ is arbitrary. Write $\mathrm{err}(g)$ for the probability that a rule $g$ differs from the
truth. Then:

1. $\mathrm{err}(h) \le \mathrm{err}(g)$ for every rule $g$;
2. $\mathrm{err}(h) = \tfrac12 \sum_v \min(P_{\mathrm{true}}(v), P_{\mathrm{false}}(v))$;
3. $\mathrm{err}(h) \le \tfrac12 \sum_v \sqrt{P_{\mathrm{true}}(v)\, P_{\mathrm{false}}(v)}$, half
   the Bhattacharyya coefficient of the two laws of the votes;
4. this coefficient equals $\prod_k 2\sqrt{p_k(1 - p_k)}$;
5. $\mathrm{err}(h) \le \min(p_k, 1 - p_k)$ for every judge $k$.

Source: derived here. Background: S. Nitzan and J. Paroush, *Optimal Decision Rules in Uncertain
Dichotomous Choice Situations*, International Economic Review 23, 1982 (not read; unverified). -/
theorem weighted_vote_optimal_error {K : ℕ} (p : Fin K → ℝ) (hp : ∀ k, p k ∈ Set.Ioo (0 : ℝ) 1)
    (h : (Fin K → Bool) → Bool)
    (hpos : ∀ v, 0 < ∑ k, Real.log (p k / (1 - p k)) * (if v k then 1 else -1) → h v = true)
    (hneg : ∀ v, ∑ k, Real.log (p k / (1 - p k)) * (if v k then 1 else -1) < 0 → h v = false) :
    let M := judgesModel p fun k ↦ Set.Ioo_subset_Icc_self (hp k)
    let P : Bool → (Fin K → Bool) → ℝ := fun s v ↦ ∏ k, if v k = s then p k else 1 - p k
    (∀ h' : (Fin K → Bool) → Bool, M.risk h ≤ M.risk h') ∧
    M.risk h = (1 / 2) * ∑ v, min (P true v) (P false v) ∧
    M.risk h ≤ (1 / 2) * bhattacharyyaCoeff (P true) (P false) ∧
    bhattacharyyaCoeff (P true) (P false) = ∏ k, 2 * Real.sqrt (p k * (1 - p k)) ∧
    ∀ k, M.risk h ≤ min (p k) (1 - p k) := by
  intro M P
  have hp' : ∀ k, p k ∈ Set.Icc (0 : ℝ) 1 := fun k ↦ Set.Ioo_subset_Icc_self (hp k)
  have hrisk : M.risk h = 1 / 2 * ∑ v, min (P true v) (P false v) :=
    risk_of_argmax p hp' h (argmax_of_score p hp h hpos hneg)
  -- The naive Bayes classifier also says a most likely truth, so it has the same error.
  have hcl : M.risk M.classify = 1 / 2 * ∑ v, min (P true v) (P false v) :=
    risk_of_argmax p hp' M.classify fun v s ↦ by
      have h1 := NaiveBayes.Params.joint_le_classify M v s
      simp only [M, joint_eq] at h1
      linarith
  have hopt : ∀ h' : (Fin K → Bool) → Bool, M.risk h ≤ M.risk h' := fun h' ↦ by
    rw [hrisk, ← hcl]
    exact NaiveBayes.Params.risk_classify_le M h'
  have hPnn : ∀ s v, 0 ≤ P s v := fun s v ↦ (lik_pos p hp s v).le
  -- The product of the two likelihoods does not depend on the votes.
  have hPP : ∀ v, P true v * P false v = ∏ k, (p k * (1 - p k)) := fun v ↦ by
    simp only [P, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ ↦ by cases v k <;> simp; ring
  have hBC : bhattacharyyaCoeff (P true) (P false) =
      ∏ k, 2 * Real.sqrt (p k * (1 - p k)) := by
    have hnn : ∀ k ∈ (univ : Finset (Fin K)), 0 ≤ p k * (1 - p k) := fun k _ ↦
      mul_nonneg (hp k).1.le (by linarith [(hp k).2])
    have hR : ∏ k, 2 * Real.sqrt (p k * (1 - p k)) =
        2 ^ K * ∏ k, Real.sqrt (p k * (1 - p k)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hR, bhattacharyyaCoeff, Finset.sum_congr rfl fun v _ ↦ by rw [hPP v], Finset.sum_const,
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      ← Real.sqrt_prod _ hnn, nsmul_eq_mul]
    push_cast
    ring
  have hmin : ∀ v, min (P true v) (P false v) ≤ Real.sqrt (P true v * P false v) := fun v ↦ by
    have h0 : 0 ≤ min (P true v) (P false v) := le_min (hPnn true v) (hPnn false v)
    refine Real.le_sqrt_of_sq_le ?_
    rw [sq]
    exact mul_le_mul (min_le_left _ _) (min_le_right _ _) h0 (hPnn true v)
  refine ⟨hopt, hrisk, ?_, hBC, fun k ↦ ?_⟩
  · rw [hrisk, bhattacharyyaCoeff]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ ↦ hmin v) (by norm_num)
  · obtain ⟨h1, h2⟩ := risk_follow p hp' k
    exact le_min (h2 ▸ hopt _) (h1 ▸ hopt _)

/-- **A judge whose weight exceeds the total weight of the others decides alone.** Let $K + 1$
judges, numbered from $0$ to $K$, vote on a truth that is true or false with probability $1/2$
each; given the truth, the votes are independent and judge $k$ votes the truth with probability
$p_k$, where $0 < p_k < 1$. Let $w_k = \log(p_k / (1 - p_k))$ and suppose that the weight of judge
$0$ exceeds the sum of the absolute weights of the others: $w_0 > \sum_{k \ge 1} |w_k|$. Let $h$
be a rule that says true whenever $\sum_k w_k \epsilon_k > 0$ and false whenever
$\sum_k w_k \epsilon_k < 0$, where $\epsilon_k = 1$ if judge $k$ votes true and $-1$ otherwise;
at ties $h$ is arbitrary. Then:

1. $h$ says the vote of judge $0$, for every vote vector;
2. the probability that $h$ differs from the truth is $1 - p_0$.

Source: derived here. Background: S. Nitzan and J. Paroush, *Optimal Decision Rules in Uncertain
Dichotomous Choice Situations*, International Economic Review 23, 1982 (not read; unverified). -/
theorem weighted_vote_follows_one_judge {K : ℕ} (p : Fin (K + 1) → ℝ)
    (hp : ∀ k, p k ∈ Set.Ioo (0 : ℝ) 1)
    (h0 : ∑ k : Fin K, |Real.log (p k.succ / (1 - p k.succ))| < Real.log (p 0 / (1 - p 0)))
    (h : (Fin (K + 1) → Bool) → Bool)
    (hpos : ∀ v, 0 < ∑ k, Real.log (p k / (1 - p k)) * (if v k then 1 else -1) → h v = true)
    (hneg : ∀ v, ∑ k, Real.log (p k / (1 - p k)) * (if v k then 1 else -1) < 0 → h v = false) :
    (∀ v, h v = v 0) ∧
    (judgesModel p fun k ↦ Set.Ioo_subset_Icc_self (hp k)).risk h = 1 - p 0 := by
  set w : Fin (K + 1) → ℝ := fun k ↦ Real.log (p k / (1 - p k)) with hw
  -- The votes of the other judges move the score by at most `∑ |w_k|`.
  have hrest : ∀ v : Fin (K + 1) → Bool,
      |∑ k : Fin K, w k.succ * (if v k.succ then 1 else -1)| ≤ ∑ k : Fin K, |w k.succ| :=
    fun v ↦ (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ by
      cases v k.succ <;> simp)
  have hv : ∀ v, h v = v 0 := fun v ↦ by
    have e := Fin.sum_univ_succ (fun k ↦ w k * (if v k then (1 : ℝ) else -1))
    have hr := abs_le.1 (hrest v)
    cases hv0 : v 0
    · refine hneg v ?_
      simp only [hw] at e hr ⊢
      rw [e, hv0]
      simp only [Bool.false_eq_true, ↓reduceIte, mul_neg, mul_one]
      linarith
    · refine hpos v ?_
      simp only [hw] at e hr ⊢
      rw [e, hv0]
      simp only [↓reduceIte, mul_one]
      linarith
  refine ⟨hv, ?_⟩
  rw [show h = fun v ↦ v 0 from funext hv]
  exact (risk_follow p _ 0).1

end Cslib.MachineLearning.VerifiableRewards
