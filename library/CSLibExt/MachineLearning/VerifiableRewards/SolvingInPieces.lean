/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.NegativeBinomialTrials
public import Mathlib.Probability.Distributions.Geometric

/-!
# A long solution found in pieces

A solution needs $H$ right steps in a row, step $i$ is right with probability $p_i$, and only a
complete attempt can be checked. Without a cut, the mean number of attempts is
$1/\prod_i p_i = \exp(\sum_i \log(1/p_i))$. It can grow exponentially with $H$, for example when
every step has the same fixed success probability $p \in (0, 1)$. If the solution is cut into
consecutive pieces, each tried from the right state just before it until it succeeds, how many
attempts and how many steps does it take, and how long should the pieces be?

**Setting.** In the retry model $0 < p_i \le 1$, and step $i$ succeeds with probability $p_i$,
independently of the other steps and attempts. A cut splits the list $p_1, \dots, p_H$ into
consecutive pieces, and a piece $B$ succeeds in one attempt with probability
$q_B = \prod_{i \in B} p_i$. The pieces are tried one after another, each until its first success,
all attempts independent, and the success of a piece is recognized when it happens: every piece can
be checked alone. A piece without steps has $q_B = 1$ and counts as one attempt. The mean number of
attempts of a cut is $\sum_B 1/q_B$. When an attempt at a piece of $m$ steps costs $m$ steps, also
when it fails early, the mean number of steps is $\sum_B |B|/q_B$. For other real entries $p_i$ the
two sums below are numerical expressions, with division by zero giving $0$, not in general mean
counts.

* `meanAttempts`: the sum $\sum_B 1/q_B$ over the pieces of a cut.
* `meanSteps`: the sum $\sum_B |B|/q_B$ over the pieces of a cut.
* `meanAttempts_pieces`: for pieces with $0 < q_B \le 1$, tried one after another until their first
  successes with independent attempts, the mean total number of attempts is $\sum_B 1/q_B$; one
  attempt at independent steps succeeds with probability $\prod_i p_i$; without a cut $\sum_B 1/q_B$
  is $1/\prod_i p_i$, and with single steps $\sum_i 1/p_i$.
* `meanAttempts_split`: if a piece is replaced by two pieces with products $q, q' \ne 0$, the value
  of $\sum_B 1/q_B$ before minus the value after is $(1 - q - q')/(q q')$; for $q, q' > 0$ the cut
  lowers it exactly when $q + q' < 1$, leaves it unchanged exactly when $q + q' = 1$ and raises it
  exactly when $q + q' > 1$.
* `meanAttempts_single_le`: if $0 < p_i \le 1/2$ for every step, no cut has a smaller mean
  number of attempts than the cut into single steps.
* `exp_one_mul_sum_log_le_meanAttempts`: if $p_i > 0$ for every step, every cut has
  $\sum_B 1/q_B \ge e \sum_i \log(1/p_i)$, with equality exactly when every piece has
  $q_B = 1/e$.
* `meanSteps_single_le`: if $0 < p_i \le 1$ for every step, no cut has a smaller mean number
  of steps than the cut into single steps.

**Reading.** When every piece can be checked alone, a cut turns the product $\prod_i 1/p_i$ into the
sum $\sum_B 1/q_B$, so the mean number of attempts can be linear in the total difficulty
$\sum_i \log(1/p_i)$, and it is never less than $e$ times it. This lower bound holds for every cut
and is reached exactly when every piece has success probability $1/e$, which a given list of steps
need not allow. For a nonempty cut, if every $\log(1/q_B)$ is close to $1$, then $\sum_B 1/q_B$ is
close in relative terms to $e \sum_i \log(1/p_i)$ (not formalized). Single steps are best in
attempts when every $0 < p_i \le 1/2$, but need not be best if some $p_i > 1/2$: for $20$ steps with
$p_i = 9/10$, two pieces of $10$ steps need $2/(9/10)^{10} \approx 5.74$ attempts on average and
single steps $200/9 \approx 22.2$. When every attempt is charged the full length of its piece, even
if it fails early, single steps minimize the mean number of steps for $0 < p_i \le 1$. Not claimed:
that a model that has learned a piece keeps it, that the states before the pieces are available,
steps that depend on each other, and checks that make errors.

## References

* S. M. Reynolds, L. Käll, M. E. Riffle, J. A. Bilmes and W. S. Noble, *Transmembrane topology
  and signal peptide prediction using dynamic Bayesian networks*, PLoS Comput. Biol. 4(11)
  (2008), e1000213, Background, "Duration modeling" (not read; unverified).
* N. L. Johnson, A. W. Kemp and S. Kotz, *Univariate Discrete Distributions*, 3rd ed., Wiley (2005),
  Chapter 5, "Negative Binomial Distribution", pp. 208–250 (not read; unverified).
-/

@[expose] public section

namespace Cslib.MachineLearning.VerifiableRewards.SolvingInPieces

open Finset MeasureTheory ProbabilityTheory

/-- **The sum $\sum_B 1/q_B$ of a cut.** For a list of pieces $B_1, \dots, B_m$, each a list of real
numbers, this is $\sum_{k = 1}^m 1/q_{B_k}$, where $q_B = \prod_{p \in B} p$ is the product of the
entries of $B$. In the retry model, where the entries are the success probabilities $0 < p_i \le 1$
of independent steps and each piece is tried until all its steps are right in one attempt, $q_B$ is
the success probability of one attempt at $B$ and the sum is the mean total number of attempts; a
piece without steps has $q_B = 1$ and counts as one attempt.

Source: introduced here. -/
noncomputable def meanAttempts (L : List (List ℝ)) : ℝ :=
  (L.map fun B => 1 / B.prod).sum

/-- **The sum $\sum_B |B|/q_B$ of a cut.** For a list of pieces $B_1, \dots, B_m$, each a list of
real numbers, this is $\sum_{k = 1}^m |B_k|/q_{B_k}$, where $|B|$ is the number of entries of $B$
and $q_B = \prod_{p \in B} p$. In the retry model, where the entries are the success probabilities
$0 < p_i \le 1$ of independent steps, if every attempt at a piece $B$ costs $|B|$ steps, also when
it fails early, the sum is the mean total number of steps; a piece without steps costs nothing.

Source: introduced here. -/
noncomputable def meanSteps (L : List (List ℝ)) : ℝ :=
  (L.map fun B => (B.length : ℝ) / B.prod).sum

-- A sum over the steps of a cut is the sum over its pieces of the sums over their steps.
private theorem sum_map_flatten (f : ℝ → ℝ) (L : List (List ℝ)) :
    (L.flatten.map f).sum = (L.map fun B => (B.map f).sum).sum := by
  induction L with
  | nil => simp
  | cons B L ih => simp [List.flatten_cons, Function.comp_def]

-- A sum over the pieces of termwise smaller terms is smaller.
private theorem sum_map_le (L : List (List ℝ)) (f g : List ℝ → ℝ) (h : ∀ B ∈ L, f B ≤ g B) :
    (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons B L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h B (by simp)) (ih fun B' hB' => h B' (by simp [hB']))

-- The mean number of attempts at one piece: one success after `n` failures has weight
-- `(1 - q) ^ n * q`.
private theorem hasSum_attempts {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) :
    HasSum (fun n : ℕ => (1 - q) ^ n * q * ((n : ℝ) + 1)) (1 / q) := by
  have h := (hasSum_nat_add_iff' 1).2 (hasSum_mul_geometricTrialsPMF hq hq1)
  simp only [range_one, sum_singleton, CharP.cast_eq_zero, zero_mul, sub_zero] at h
  convert h using 1
  funext n
  simp only [geometricTrialsPMF, Nat.cast_add, Nat.cast_one]
  ring

/-- **For pieces tried one after another until their first successes, with independent attempts, the
mean total number of attempts is $\sum_B 1/q_B$ when $0 < q_B \le 1$ for every piece.** Let
$p_1, \dots, p_H$ be real numbers. A cut of $p_1, \dots, p_H$ is a list of pieces $B_1, \dots, B_m$,
each a list of consecutive entries, whose concatenation is $p_1, \dots, p_H$. Let
$q_B = \prod_{i \in B} p_i$ be the product of the entries of $B$ (a piece without entries has
$q_B = 1$). When the entries are success probabilities of independent steps, it is the success
probability of one attempt at that piece. Then

1. if $0 < q_B \le 1$ for every piece, and the number of failed attempts at piece $k$ has the
   geometric law $\Pr[N_k = n] = (1 - q_{B_k})^n q_{B_k}$, $n \ge 0$, independently for the
   pieces, then the mean of the total number of attempts $\sum_k (N_k + 1)$ is
   $\sum_k 1/q_{B_k}$;
2. the weight of the outcomes of one attempt in which every step is right, each step being
   right with weight $p_i$ and wrong with weight $1 - p_i$, is $\prod_i p_i$; for
   $0 \le p_i \le 1$ it is the probability that one attempt at independent steps succeeds;
3. without a cut, $\sum_B 1/q_B$ is $1/\prod_i p_i$;
4. with single steps, it is $\sum_i 1/p_i$.

Source: derived here, except that item 1 is, for one piece, the mean of the geometric law: S. M.
Reynolds, L. Käll, M. E. Riffle, J. A. Bilmes and W. S. Noble, *Transmembrane topology and signal
peptide prediction using dynamic Bayesian networks*, PLoS Comput. Biol. 4(11) (2008), e1000213,
Background, "Duration modeling" (not read; unverified); and, for a nonempty list of pieces with the
same success probability $0 < q \le 1$, the mean of the negative binomial law: N. L. Johnson, A. W.
Kemp and S. Kotz, *Univariate Discrete Distributions*, 3rd ed., Wiley (2005), Chapter 5, "Negative
Binomial Distribution", pp. 208–250 (not read; unverified). -/
theorem meanAttempts_pieces (ps : List ℝ) (L : List (List ℝ)) :
    ((∀ B ∈ L, 0 < B.prod ∧ B.prod ≤ 1) →
      ∫ ω, ∑ k, ((ω k : ℝ) + 1) ∂(Measure.pi fun k : Fin L.length =>
        geometricMeasure (Set.projIcc 0 1 zero_le_one (L.get k).prod)) = meanAttempts L) ∧
    ∑ s : Fin ps.length → Bool with ∀ i, s i = true,
      ∏ i, (if s i then ps.get i else 1 - ps.get i) = ps.prod ∧
    meanAttempts [ps] = 1 / ps.prod ∧
    meanAttempts (ps.map fun p => [p]) = (ps.map fun p => 1 / p).sum := by
  have hgeom : ∀ q : unitInterval, q ≠ 0 →
      ∫ n, ((n : ℝ) + 1) ∂geometricMeasure q = 1 / (q : ℝ) := by
    intro q hq
    have hq0 : 0 < (q : ℝ) := lt_of_le_of_ne q.2.1 (fun h => hq (Subtype.ext h.symm))
    rw [integral_geometricMeasure hq]
    simp only [smul_eq_mul]
    exact (hasSum_attempts hq0 q.2.2).tsum_eq
  have hint : ∀ q : unitInterval, q ≠ 0 →
      Integrable (fun n : ℕ => (n : ℝ) + 1) (geometricMeasure q) := by
    intro q hq
    have hq0 : 0 < (q : ℝ) := lt_of_le_of_ne q.2.1 (fun h => hq (Subtype.ext h.symm))
    rw [integrable_geometricMeasure_iff hq]
    refine (hasSum_attempts hq0 q.2.2).summable.congr fun n => ?_
    rw [Real.norm_of_nonneg (by positivity)]
  refine ⟨fun hL => ?_, ?_, ?_, ?_⟩
  · set μ : Fin L.length → Measure ℕ := fun k =>
      geometricMeasure (Set.projIcc 0 1 zero_le_one (L.get k).prod) with hμ
    have hmem : ∀ k : Fin L.length, (L.get k).prod ∈ Set.Icc (0 : ℝ) 1 := fun k =>
      ⟨(hL _ (List.get_mem L k)).1.le, (hL _ (List.get_mem L k)).2⟩
    have hval : ∀ k : Fin L.length,
        ((Set.projIcc 0 1 zero_le_one (L.get k).prod : unitInterval) : ℝ) = (L.get k).prod :=
      fun k => by rw [Set.projIcc_of_mem _ (hmem k)]
    have hne : ∀ k : Fin L.length, Set.projIcc 0 1 zero_le_one (L.get k).prod ≠ 0 := by
      intro k h
      have := hval k
      rw [h] at this
      exact (hL _ (List.get_mem L k)).1.ne (by simpa using this)
    have hk : ∀ k : Fin L.length, ∫ ω, ((ω k : ℝ) + 1) ∂(Measure.pi μ) = 1 / (L.get k).prod := by
      intro k
      calc ∫ ω, ((ω k : ℝ) + 1) ∂(Measure.pi μ) = ∫ n, ((n : ℝ) + 1) ∂(μ k) := by
            rw [← (measurePreserving_eval μ k).map_eq,
              integral_map (measurable_pi_apply k).aemeasurable
                (measurable_of_countable _).aestronglyMeasurable]
        _ = 1 / (L.get k).prod := by rw [hμ]; simp only; rw [hgeom _ (hne k), hval k]
    have hint' : ∀ k ∈ (univ : Finset (Fin L.length)),
        Integrable (fun ω : Fin L.length → ℕ => (ω k : ℝ) + 1) (Measure.pi μ) := fun k _ =>
      (measurePreserving_eval μ k).integrable_comp_of_integrable (hint _ (hne k))
    rw [integral_finsetSum _ hint']
    simp only [hk, meanAttempts]
    rw [← Fin.sum_univ_fun_getElem L (fun B => 1 / B.prod)]
    rfl
  · have hf : (univ.filter fun s : Fin ps.length → Bool => ∀ i, s i = true) = {fun _ => true} := by
      ext s
      simp [funext_iff]
    rw [hf, sum_singleton]
    simp
  · simp [meanAttempts]
  · simp [meanAttempts, Function.comp_def]

/-- **Cutting a piece into two pieces with products $q, q' > 0$ lowers $\sum_B 1/q_B$ exactly when
$q + q' < 1$, by $(1 - q - q')/(q q')$.** Let a cut contain a piece $B$ that is the concatenation of
$B_1$ and $B_2$, with $q = \prod_{p \in B_1} p$ and $q' = \prod_{p \in B_2} p$, and let the other
cut have the two pieces $B_1, B_2$ in its place and the same other pieces. For a cut into pieces $B$
with $q_B = \prod_{p \in B} p$ let $A = \sum_B 1/q_B$.

1. If $q \ne 0$ and $q' \ne 0$, then $A$ of the cut with the piece $B$ minus $A$ of the cut with the
   two pieces is $(1 - q - q')/(q q')$.
2. If $q > 0$ and $q' > 0$, then $A$ is lower for the cut with the two pieces exactly when
   $q + q' < 1$, equal exactly when $q + q' = 1$, and higher exactly when $q + q' > 1$.

When the numbers are success probabilities of independent steps, $q$ and $q'$ are the success
probabilities of the two pieces and $A$ is the mean number of attempts of the cut.

Source: derived here. -/
theorem meanAttempts_split (L₁ L₂ : List (List ℝ)) (B₁ B₂ : List ℝ) :
    (B₁.prod ≠ 0 → B₂.prod ≠ 0 →
      meanAttempts (L₁ ++ [B₁ ++ B₂] ++ L₂) - meanAttempts (L₁ ++ [B₁, B₂] ++ L₂) =
        (1 - B₁.prod - B₂.prod) / (B₁.prod * B₂.prod)) ∧
    (0 < B₁.prod → 0 < B₂.prod →
      ((meanAttempts (L₁ ++ [B₁, B₂] ++ L₂) < meanAttempts (L₁ ++ [B₁ ++ B₂] ++ L₂) ↔
          B₁.prod + B₂.prod < 1) ∧
        (meanAttempts (L₁ ++ [B₁, B₂] ++ L₂) = meanAttempts (L₁ ++ [B₁ ++ B₂] ++ L₂) ↔
          B₁.prod + B₂.prod = 1) ∧
        (meanAttempts (L₁ ++ [B₁ ++ B₂] ++ L₂) < meanAttempts (L₁ ++ [B₁, B₂] ++ L₂) ↔
          1 < B₁.prod + B₂.prod))) := by
  have key : B₁.prod ≠ 0 → B₂.prod ≠ 0 →
      meanAttempts (L₁ ++ [B₁ ++ B₂] ++ L₂) - meanAttempts (L₁ ++ [B₁, B₂] ++ L₂) =
        (1 - B₁.prod - B₂.prod) / (B₁.prod * B₂.prod) := by
    intro h1 h2
    simp only [meanAttempts, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, List.prod_append]
    field_simp
    ring
  refine ⟨key, fun h1 h2 => ?_⟩
  have hk := key h1.ne' h2.ne'
  have hpos : 0 < B₁.prod * B₂.prod := mul_pos h1 h2
  have hsign : ∀ d : ℝ, (0 < d / (B₁.prod * B₂.prod) ↔ 0 < d) ∧
      (d / (B₁.prod * B₂.prod) = 0 ↔ d = 0) ∧ (d / (B₁.prod * B₂.prod) < 0 ↔ d < 0) :=
    fun d => ⟨div_pos_iff_of_pos_right hpos, div_eq_zero_iff.trans (or_iff_left hpos.ne'),
      ⟨fun h => by
        by_contra hd
        exact absurd h (not_lt.2 (div_nonneg (not_lt.1 hd) hpos.le)),
        fun h => div_neg_of_neg_of_pos h hpos⟩⟩
  obtain ⟨s1, s2, s3⟩ := hsign (1 - B₁.prod - B₂.prod)
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · have := s1.1 (by linarith)
    linarith
  · have := s1.2 (by linarith)
    linarith
  · have := s2.1 (by linarith)
    linarith
  · have := s2.2 (by linarith)
    linarith
  · have := s3.1 (by linarith)
    linarith
  · have := s3.2 (by linarith)
    linarith

/-- **If every step succeeds with probability $0 < p_i \le 1/2$, no cut needs fewer attempts on
average than single steps.** Let $p_1, \dots, p_H$ be real numbers with $0 < p_i \le 1/2$.
A cut of $p_1, \dots, p_H$ is a list of pieces $B_1, \dots, B_m$, each a list of
consecutive steps, whose concatenation is $p_1, \dots, p_H$, and
$q_B = \prod_{i \in B} p_i$ is the success probability of one attempt at a piece $B$ (a piece
without steps has $q_B = 1$). Then
$$\sum_{i = 1}^H \frac{1}{p_i} \le \sum_{k = 1}^m \frac{1}{q_{B_k}}.$$

Source: derived here. -/
theorem meanAttempts_single_le (ps : List ℝ) (hp : ∀ p ∈ ps, 0 < p ∧ p ≤ 1 / 2)
    (L : List (List ℝ)) (hL : L.flatten = ps) :
    meanAttempts (ps.map fun p => [p]) ≤ meanAttempts L := by
  subst hL
  have hpiece : ∀ B : List ℝ, (∀ p ∈ B, 0 < p ∧ p ≤ 1 / 2) →
      (B.map fun p => 1 / p).sum ≤ 1 / B.prod ∧ (B ≠ [] → 2 ≤ 1 / B.prod) ∧ 1 ≤ 1 / B.prod := by
    intro B
    induction B with
    | nil => simp
    | cons p B ih =>
      intro hB
      obtain ⟨h1, h2, h3⟩ := ih fun x hx => hB x (by simp [hx])
      obtain ⟨hp0, hp1⟩ := hB p (by simp)
      have hx : 2 ≤ 1 / p := by rw [le_div_iff₀ hp0]; linarith
      have he : 1 / (p * B.prod) = 1 / p * (1 / B.prod) := by rw [one_div_mul_one_div]
      simp only [List.map_cons, List.sum_cons, List.prod_cons, he]
      refine ⟨?_, fun _ => by nlinarith, by nlinarith⟩
      by_cases hne : B = []
      · subst hne
        simp
      · have := h2 hne
        nlinarith
  have hsingle : meanAttempts (L.flatten.map fun p => [p]) =
      (L.map fun B => (B.map fun p => 1 / p).sum).sum := by
    rw [← sum_map_flatten]
    simp [meanAttempts, Function.comp_def]
  rw [hsingle, meanAttempts]
  exact sum_map_le L _ _ fun B hB =>
    (hpiece B (fun x hx => hp x (List.mem_flatten.2 ⟨B, hB, hx⟩))).1

-- The logarithm of the inverse of a product of positive numbers.
private theorem log_one_div_prod (B : List ℝ) (hB : ∀ p ∈ B, 0 < p) :
    Real.log (1 / B.prod) = (B.map fun p => Real.log (1 / p)).sum := by
  induction B with
  | nil => simp
  | cons p B ih =>
    have hp : 0 < p := hB p (by simp)
    have hP : 0 < B.prod := List.prod_pos fun x hx => hB x (by simp [hx])
    simp only [List.prod_cons, List.map_cons, List.sum_cons]
    rw [← ih fun x hx => hB x (by simp [hx]), ← one_div_mul_one_div,
      Real.log_mul (by positivity) (by positivity)]

-- For `x > 0`, `e log x ≤ x`, with equality only at `x = e`.
private theorem exp_one_mul_log_le {x : ℝ} (hx : 0 < x) :
    Real.exp 1 * Real.log x ≤ x ∧ (Real.exp 1 * Real.log x = x → x = Real.exp 1) := by
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hy : 0 < x / Real.exp 1 := div_pos hx he
  have hlog : Real.log (x / Real.exp 1) = Real.log x - 1 := by
    rw [Real.log_div hx.ne' he.ne', Real.log_exp]
  refine ⟨?_, fun h => ?_⟩
  · have := Real.log_le_sub_one_of_pos hy
    rw [hlog, div_sub_one he.ne'] at this
    rw [le_div_iff₀ he] at this
    nlinarith
  · by_contra hne
    have h1 : x / Real.exp 1 ≠ 1 := fun h' => hne (by field_simp at h'; linarith)
    have := Real.log_lt_sub_one_of_pos hy h1
    rw [hlog] at this
    have h2 : Real.exp 1 * (Real.log x - 1) < Real.exp 1 * (x / Real.exp 1 - 1) :=
      mul_lt_mul_of_pos_left this he
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ he.ne'] at h2
    linarith

-- A sum over the pieces of a difference.
private theorem sum_map_diff_mul (L : List (List ℝ)) (f g : List ℝ → ℝ) (c : ℝ) :
    (L.map fun B => f B - c * g B).sum = (L.map f).sum - c * (L.map g).sum := by
  induction L with
  | nil => simp
  | cons B L ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

-- A sum of nonnegative terms vanishes only when every term vanishes.
private theorem sum_map_eq_zero (L : List (List ℝ)) (f : List ℝ → ℝ) (h : ∀ B ∈ L, 0 ≤ f B)
    (h0 : (L.map f).sum = 0) : ∀ B ∈ L, f B = 0 := by
  induction L with
  | nil => simp
  | cons B L ih =>
    simp only [List.map_cons, List.sum_cons] at h0
    have hB := h B (by simp)
    have hL : 0 ≤ (L.map f).sum :=
      List.sum_nonneg fun y hy => by
        obtain ⟨B', hB', rfl⟩ := List.mem_map.1 hy
        exact h B' (by simp [hB'])
    intro B' hB'
    rcases List.mem_cons.1 hB' with rfl | hB'
    · linarith
    · exact ih (fun B'' hB'' => h B'' (by simp [hB''])) (by linarith) B' hB'

/-- **For numbers $p_i > 0$, every cut has $\sum_B 1/q_B \ge e \sum_i \log(1/p_i)$, with equality
exactly when every piece has $q_B = 1/e$.** Let $p_1, \dots, p_H$ be real numbers with $p_i > 0$. A
cut of $p_1, \dots, p_H$ is a list of pieces $B_1, \dots, B_m$, each a list of consecutive entries,
whose concatenation is $p_1, \dots, p_H$, and $q_B = \prod_{i \in B} p_i$ (a piece without entries
has $q_B = 1$). Then

1. $e \sum_{i = 1}^H \log(1/p_i) \le \sum_{k = 1}^m 1/q_{B_k}$;
2. equality holds exactly when $q_{B_k} = 1/e$ for every $k$.

When the $p_i \le 1$ are the success probabilities of independent steps, the right side is the mean
number of attempts of the cut.

Source: derived here. -/
theorem exp_one_mul_sum_log_le_meanAttempts (ps : List ℝ) (hp : ∀ p ∈ ps, 0 < p)
    (L : List (List ℝ)) (hL : L.flatten = ps) :
    Real.exp 1 * (ps.map fun p => Real.log (1 / p)).sum ≤ meanAttempts L ∧
    (Real.exp 1 * (ps.map fun p => Real.log (1 / p)).sum = meanAttempts L ↔
      ∀ B ∈ L, B.prod = Real.exp (-1)) := by
  subst hL
  have hpos : ∀ B ∈ L, ∀ p ∈ B, 0 < p := fun B hB x hx => hp x (List.mem_flatten.2 ⟨B, hB, hx⟩)
  have hq : ∀ B ∈ L, 0 < 1 / B.prod := fun B hB => one_div_pos.2 (List.prod_pos (hpos B hB))
  have hsum : (L.flatten.map fun p => Real.log (1 / p)).sum =
      (L.map fun B => Real.log (1 / B.prod)).sum := by
    rw [sum_map_flatten]
    congr 1
    exact List.map_congr_left fun B hB => (log_one_div_prod B (hpos B hB)).symm
  have hdiff : meanAttempts L - Real.exp 1 * (L.flatten.map fun p => Real.log (1 / p)).sum =
      (L.map fun B => 1 / B.prod - Real.exp 1 * Real.log (1 / B.prod)).sum := by
    rw [hsum, sum_map_diff_mul, meanAttempts]
  have hterm : ∀ B ∈ L, 0 ≤ 1 / B.prod - Real.exp 1 * Real.log (1 / B.prod) := fun B hB =>
    sub_nonneg.2 (exp_one_mul_log_le (hq B hB)).1
  have hnonneg : 0 ≤ (L.map fun B => 1 / B.prod - Real.exp 1 * Real.log (1 / B.prod)).sum :=
    List.sum_nonneg fun y hy => by
      obtain ⟨B, hB, rfl⟩ := List.mem_map.1 hy
      exact hterm B hB
  refine ⟨by linarith, ⟨fun h => fun B hB => ?_, fun h => ?_⟩⟩
  · have h0 := sum_map_eq_zero L _ hterm (by linarith) B hB
    have he := (exp_one_mul_log_le (hq B hB)).2 (by linarith)
    have hP : B.prod ≠ 0 := (List.prod_pos (hpos B hB)).ne'
    rw [Real.exp_neg, ← he, one_div, inv_inv]
  · have hz : (L.map fun B => 1 / B.prod - Real.exp 1 * Real.log (1 / B.prod)).sum = 0 := by
      rw [List.map_congr_left (g := fun _ => (0 : ℝ)) fun B hB => by
        rw [h B hB, Real.exp_neg, one_div, inv_inv, Real.log_exp]
        ring]
      simp
    linarith

/-- **If every step succeeds with probability $0 < p_i \le 1$, no cut needs fewer steps on average
than single steps.** Let $p_1, \dots, p_H$ be real numbers with $0 < p_i \le 1$. A cut of
$p_1, \dots, p_H$ is a list of pieces $B_1, \dots, B_m$, each a list of consecutive steps, whose
concatenation is $p_1, \dots, p_H$, and $q_B = \prod_{i \in B} p_i$ is the success probability of
one attempt at a piece $B$ (a piece without steps has $q_B = 1$). If an attempt at a piece of $|B|$
steps costs $|B|$ steps, also when it fails early, then
$$\sum_{i = 1}^H \frac{1}{p_i} \le \sum_{k = 1}^m \frac{|B_k|}{q_{B_k}}.$$

Source: derived here. -/
theorem meanSteps_single_le (ps : List ℝ) (hp : ∀ p ∈ ps, 0 < p ∧ p ≤ 1)
    (L : List (List ℝ)) (hL : L.flatten = ps) :
    meanSteps (ps.map fun p => [p]) ≤ meanSteps L := by
  subst hL
  have hpiece : ∀ B : List ℝ, (∀ p ∈ B, 0 < p ∧ p ≤ 1) →
      (B.map fun p => 1 / p).sum ≤ (B.length : ℝ) / B.prod ∧ 1 ≤ 1 / B.prod := by
    intro B
    induction B with
    | nil => simp
    | cons p B ih =>
      intro hB
      obtain ⟨h1, h2⟩ := ih fun x hx => hB x (by simp [hx])
      obtain ⟨hp0, hp1⟩ := hB p (by simp)
      have hx : 1 ≤ 1 / p := by rw [le_div_iff₀ hp0]; linarith
      have hPpos : 0 < 1 / B.prod := by linarith
      have he : ((B.length + 1 : ℕ) : ℝ) / (p * B.prod) =
          ((B.length : ℝ) + 1) * (1 / p) * (1 / B.prod) := by
        push_cast
        field_simp
      have he' : ((B.length : ℝ) / B.prod) = (B.length : ℝ) * (1 / B.prod) := by ring
      simp only [List.map_cons, List.sum_cons, List.prod_cons, List.length_cons]
      rw [he]
      rw [he'] at h1
      refine ⟨?_, ?_⟩
      · have hlen : (0 : ℝ) ≤ B.length := Nat.cast_nonneg _
        nlinarith [mul_le_mul_of_nonneg_left hx (mul_nonneg hlen hPpos.le)]
      · rw [← one_div_mul_one_div]
        nlinarith
  have hsingle : meanSteps (L.flatten.map fun p => [p]) =
      (L.map fun B => (B.map fun p => 1 / p).sum).sum := by
    rw [← sum_map_flatten]
    simp [meanSteps, Function.comp_def]
  rw [hsingle, meanSteps]
  exact sum_map_le L _ _ fun B hB =>
    (hpiece B (fun x hx => hp x (List.mem_flatten.2 ⟨B, hB, hx⟩))).1

end Cslib.MachineLearning.VerifiableRewards.SolvingInPieces
