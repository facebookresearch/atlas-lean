/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.BradleyTerryPlackettLuce
public import MathlibExt.Analysis.SpecialFunctions.LogSumExp
public import MathlibExt.Probability.Statistics.FisherInformation
public import Mathlib.NumberTheory.Harmonic.Defs

/-!
# What a ranking teaches about scores

A person who sees $K$ answers can point at the best one, or rank them all. A ranking of $K$ answers
contains $K(K - 1)/2$ comparisons. How much does each label really teach about the scores of the
answers?

For this overview take $K \ge 2$ distinct answers $y_0, \dots, y_{K-1}$ with scores $r(y_i)$, and
put $u_i = e^{r(y_i)}$. A best-of-$K$ label chooses $i$ with probability $q_i = u_i / \sum_j u_j$. A
ranking follows the Plackett–Luce law, which chooses the best answer, then the best of the rest, and
so on. A comparison of two answers is the ranking of the two, in which $i$ comes first with
probability $s_{ij} = u_i / (u_i + u_j)$. What a label teaches is measured by its Fisher information
in a direction $d$ of the scores, with $d_i = d(y_i)$.

* `information`: the mean square of the derivative at $t = 0$ of the log-probability of the
  observation at the scores $r + t d$.
* `pairWeight`: the weight $w_{ij}$ of a pair of answers in a ranking, the mean over the rankings of
  the sum, over the stages at which both are left, of the square of the chance that one of them is
  chosen.
* `information_eq_fisherInformation`: for positive laws that are differentiable along $d$, this is
  the Fisher information with respect to the counting measure.
* `information_pair`: a comparison of $i$ and $j$ has the information
  $s_{ij}(1 - s_{ij})(d_i - d_j)^2$.
* `information_best`: a best-of-$K$ label has the information $\sum_{i<j} q_i q_j (d_i - d_j)^2$,
  which is the sum over the pairs of $(q_i + q_j)^2$ times the information of a comparison; for
  $K \ge 2$ these weights add up to $1 + (K - 2) \sum_i q_i^2$, between $2(K - 1)/K$ and $K - 1$.
* `information_ranking`: for distinct answers a ranking has the information $\sum_{i<j} w_{ij}$
  times that of a comparison of $i$ and $j$, with $w_{ij} \le 1$ and equality exactly when $K = 2$.
* `information_equal_scores`: at equal scores of distinct answers every weight is
  $4(K - H_K)/(K(K - 1))$, with $H_K = 1 + 1/2 + \dots + 1/K$, and the information of a ranking is
  $(K - H_K)/(K - 1) \sum_i (d_i - \bar d)^2$.

**Reading.** For a best-of-$K$ label the comparison weights $(q_i + q_j)^2$ sum to between $2(K -
1)/K$ and $K - 1$. For a ranking with $K \ge 3$ every pair has weight strictly less than $1$. At
equal scores and $K = 3$ the sum of the comparison informations is $9/7$ times the ranking
information. Nothing is claimed on people who do not follow the model, on the time that each label
takes or on the best number $K$.

## References

* R. L. Plackett, *The Analysis of Permutations*, Journal of the Royal Statistical Society, Series C
  24, 1975 (not read; unverified)
-/

@[expose] public section

namespace Cslib.MachineLearning.InformationInRankings

open Real Finset

variable {Y : Type*}

/-- **Information of an observation in a direction.** Let $Y$ be a set, $O$ a finite set and $P_r :
O \to \mathbb{R}$ a function for each score function $r : Y \to \mathbb{R}$. For a direction $d : Y
\to \mathbb{R}$ the expression is $\sum_{o \in O} P_r(o)\, (\partial_t \log P_{r + t
d}(o)|_{t=0})^2$. Here $\log 0 = 0$, $\log x = \log |x|$ for $x \ne 0$, and a derivative that does
not exist is read as $0$. For positive probability laws this is the mean square under $P_r$ of the
derivative of the log-probability at $t = 0$.

Source: introduced here as notation. -/
noncomputable def information {O : Type*} [Fintype O] (P : (Y → ℝ) → O → ℝ) (r d : Y → ℝ) : ℝ :=
  ∑ o, P r o * deriv (fun t : ℝ => log (P (r + t • d) o)) 0 ^ 2

/-- **Law of a best-of-$K$ label.** Let $Y$ be a set, $r : Y \to \mathbb{R}$ scores and $y_0, \dots,
y_{K-1}$ answers in $Y$. For $K \ge 1$ the label chooses index $i$ with probability $e^{r(y_i)} /
\sum_j e^{r(y_j)}$. For $K = 0$ the function has empty domain and is not a probability law.

Source: for $K \ge 1$, the first choice in the model of R. L. Plackett, *The Analysis of
Permutations*, Journal of the Royal Statistical Society, Series C 24, 1975 (not read;
unverified). -/
noncomputable def bestLaw {K : ℕ} (r : Y → ℝ) (y : Fin K → Y) : Fin K → ℝ :=
  softmax fun j => r (y j)

/-- **Plackett–Luce law of the rankings of answers.** Let $Y$ be a set, $r : Y \to \mathbb{R}$
scores and $y_0, \dots, y_{K-1}$ answers in $Y$, with $u_i = e^{r(y_i)}$. A ranking $\tau$, with
$\tau(k)$ ranked at the position $k$, has the probability $\prod_k u_{\tau(k)} / \sum_{j \ge k}
u_{\tau(j)}$: the answer ranked first is chosen with probability proportional to $u$, the next one
in the same way among the answers left, and so on.

Source: the model of R. L. Plackett, *The Analysis of Permutations*, Journal of the Royal
Statistical Society, Series C 24, 1975 (not read; unverified). -/
noncomputable def rankLaw {K : ℕ} (r : Y → ℝ) (y : Fin K → Y) : Equiv.Perm (Fin K) → ℝ :=
  Cslib.MachineLearning.plackettLuce (fun p : Unit × Y => r p.2) () y

/-- **Weight of a pair of answers in a ranking.** Let $Y$ be a set, $r : Y \to \mathbb{R}$ scores
and $y_0, \dots, y_{K-1}$ answers in $Y$, ranked by the Plackett–Luce law with the weights $e^{r}$:
the answer ranked first is chosen with probability proportional to $e^{r}$, the next one in the same
way among the answers left, and so on. At the stage $k$ the answers left are those ranked at the
positions $k, \dots, K - 1$. For $a, b \in Y$, the weight of the pair is the mean over the rankings
of the sum, over the stages at which $a$ and $b$ are both among the answers left, of
$\bigl((e^{r(a)} + e^{r(b)}) / \sum e^{r(c)}\bigr)^2$, the sum running over the answers $c$ left.

Source: introduced here. -/
noncomputable def pairWeight [DecidableEq Y] {K : ℕ} (r : Y → ℝ) (y : Fin K → Y) (a b : Y) : ℝ :=
  ∑ τ, rankLaw r y τ * ∑ k : Fin K,
    if (∃ j, k ≤ j ∧ y (τ j) = a) ∧ ∃ j, k ≤ j ∧ y (τ j) = b then
      ((exp (r a) + exp (r b)) / ∑ j ∈ Ici k, exp (r (y (τ j)))) ^ 2 else 0

/-! ### The derivative of the log-probability of a choice -/

-- The derivative of the log-probability of choosing `i` in `S` when the scores move along `w`.
private theorem hasDerivAt_log_choice {ι : Type*} (S : Finset ι) (z w : ι → ℝ) {i : ι}
    (hi : i ∈ S) :
    HasDerivAt (fun t : ℝ => log (exp (z i + t * w i) / ∑ j ∈ S, exp (z j + t * w j)))
      (w i - ∑ j ∈ S, exp (z j) / (∑ l ∈ S, exp (z l)) * w j) 0 := by
  have hpos : ∀ t : ℝ, 0 < ∑ j ∈ S, exp (z j + t * w j) := fun t =>
    sum_pos (fun j _ => exp_pos _) ⟨i, hi⟩
  have h1 : HasDerivAt (fun t : ℝ => z i + t * w i) (w i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (w i)).const_add (z i)
  have h2 : HasDerivAt (fun t : ℝ => ∑ j ∈ S, exp (z j + t * w j))
      (∑ j ∈ S, exp (z j) * w j) 0 := by
    have := HasDerivAt.fun_sum (u := S) (fun j _ => ((((hasDerivAt_id (0 : ℝ)).mul_const
      (w j)).const_add (z j)).exp))
    simpa using this
  have h3 := h2.log (by simpa using (hpos 0).ne')
  have e : (fun t : ℝ => log (exp (z i + t * w i) / ∑ j ∈ S, exp (z j + t * w j))) =
      fun t => (z i + t * w i) - log (∑ j ∈ S, exp (z j + t * w j)) := by
    funext t
    rw [log_div (exp_pos _).ne' (hpos t).ne', log_exp]
  rw [e]
  convert h1.sub h3 using 1
  simp only [zero_mul, add_zero, Finset.sum_div, div_mul_eq_mul_div]

-- The derivative of the log-probability of a ranking: the sum over the stages of the score of
-- the choice made among the answers still there.
private theorem hasDerivAt_log_rankLaw {K : ℕ} (r d : Y → ℝ) (y : Fin K → Y)
    (τ : Equiv.Perm (Fin K)) :
    HasDerivAt (fun t : ℝ => log (rankLaw (r + t • d) y τ))
      (∑ k, (d (y (τ k)) - ∑ j ∈ Ici k, exp (r (y (τ j))) / (∑ l ∈ Ici k, exp (r (y (τ l)))) *
        d (y (τ j)))) 0 := by
  have e : (fun t : ℝ => log (rankLaw (r + t • d) y τ)) = fun t => ∑ k : Fin K,
      log (exp (r (y (τ k)) + t * d (y (τ k))) /
        ∑ j ∈ Ici k, exp (r (y (τ j)) + t * d (y (τ j)))) := by
    funext t
    rw [rankLaw, Cslib.MachineLearning.plackettLuce, log_prod]
    · rfl
    · intro k _
      exact (div_pos (exp_pos _) (sum_pos (fun _ _ => exp_pos _) ⟨k, mem_Ici.2 le_rfl⟩)).ne'
  rw [e]
  exact HasDerivAt.fun_sum fun k _ => hasDerivAt_log_choice (Ici k) (fun j => r (y (τ j)))
    (fun j => d (y (τ j))) (mem_Ici.2 le_rfl)

/-! ### Splitting a ranking into its first choice and a ranking of the rest -/

-- The answers left after the first choice `p`, in the order of the decomposition of rankings.
private def rest {K : ℕ} (y : Fin (K + 1) → Y) (p : Fin (K + 1)) : Fin K → Y :=
  fun m => y (Equiv.swap 0 p m.succ)

private theorem y_decompose_succ {K : ℕ} (y : Fin (K + 1) → Y) (p : Fin (K + 1))
    (e : Equiv.Perm (Fin K)) (j : Fin K) :
    y (Equiv.Perm.decomposeFin.symm (p, e) j.succ) = rest y p (e j) := by
  rw [Equiv.Perm.decomposeFin_symm_apply_succ]
  rfl

-- A sum over the rankings of `K + 1` answers is a sum over the first choice and the rankings of
-- the rest.
private theorem sum_perm_succ {K : ℕ} (G : Equiv.Perm (Fin (K + 1)) → ℝ) :
    ∑ τ, G τ = ∑ p, ∑ e, G (Equiv.Perm.decomposeFin.symm (p, e)) := by
  rw [← Equiv.Perm.decomposeFin.symm.sum_comp, Fintype.sum_prod_type]

-- A sum over all the stages of a ranking from the first, as a sum over the answers.
private theorem sum_Ici_zero {K : ℕ} (τ : Equiv.Perm (Fin (K + 1))) (F : Fin (K + 1) → ℝ) :
    ∑ j ∈ Ici (0 : Fin (K + 1)), F (τ j) = ∑ j, F j := by
  have h0 : Ici (0 : Fin (K + 1)) = univ := by
    ext j
    simp
  rw [h0, Equiv.sum_comp τ F]

-- The probability of a ranking is the probability of its first choice times that of the ranking
-- of the rest.
private theorem rankLaw_decompose {K : ℕ} (r : Y → ℝ) (y : Fin (K + 1) → Y) (p : Fin (K + 1))
    (e : Equiv.Perm (Fin K)) :
    rankLaw r y (Equiv.Perm.decomposeFin.symm (p, e)) = bestLaw r y p * rankLaw r (rest y p) e := by
  rw [rankLaw, Cslib.MachineLearning.plackettLuce, Fin.prod_univ_succ, rankLaw,
    Cslib.MachineLearning.plackettLuce, Equiv.Perm.decomposeFin_symm_apply_zero,
    sum_Ici_zero (Equiv.Perm.decomposeFin.symm (p, e)) fun j => exp (r (y j)), bestLaw, softmax]
  congr 1
  refine prod_congr rfl fun k _ => ?_
  rw [← Fin.map_succEmb_Ici, sum_map]
  simp only [Fin.coe_succEmb, y_decompose_succ]

-- The derivative of the log-probability of a ranking.
private noncomputable def score (r d : Y → ℝ) {K : ℕ} (y : Fin K → Y)
    (τ : Equiv.Perm (Fin K)) : ℝ :=
  ∑ k, (d (y (τ k)) - ∑ j ∈ Ici k, exp (r (y (τ j))) / (∑ l ∈ Ici k, exp (r (y (τ l)))) *
    d (y (τ j)))

-- The sum over the stages of a ranking of the information of a best-of label among the answers
-- still there.
private noncomputable def stages (r d : Y → ℝ) {K : ℕ} (y : Fin K → Y)
    (τ : Equiv.Perm (Fin K)) : ℝ :=
  ∑ k, ∑ j ∈ Ici k, exp (r (y (τ j))) / (∑ l ∈ Ici k, exp (r (y (τ l)))) *
    (d (y (τ j)) - ∑ l ∈ Ici k, exp (r (y (τ l))) / (∑ m ∈ Ici k, exp (r (y (τ m)))) *
      d (y (τ l))) ^ 2

private theorem score_decompose (r d : Y → ℝ) {K : ℕ} (y : Fin (K + 1) → Y) (p : Fin (K + 1))
    (e : Equiv.Perm (Fin K)) :
    score r d y (Equiv.Perm.decomposeFin.symm (p, e)) =
      (d (y p) - ∑ j, bestLaw r y j * d (y j)) + score r d (rest y p) e := by
  rw [score, Fin.sum_univ_succ, Equiv.Perm.decomposeFin_symm_apply_zero,
    sum_Ici_zero (Equiv.Perm.decomposeFin.symm (p, e)) fun j => exp (r (y j)),
    sum_Ici_zero (Equiv.Perm.decomposeFin.symm (p, e))
      fun j => exp (r (y j)) / (∑ l, exp (r (y l))) * d (y j)]
  congr 1
  rw [score]
  refine sum_congr rfl fun k _ => ?_
  rw [← Fin.map_succEmb_Ici]
  simp only [sum_map, Fin.coe_succEmb, y_decompose_succ]

private theorem stages_decompose (r d : Y → ℝ) {K : ℕ} (y : Fin (K + 1) → Y) (p : Fin (K + 1))
    (e : Equiv.Perm (Fin K)) :
    stages r d y (Equiv.Perm.decomposeFin.symm (p, e)) =
      ∑ j, bestLaw r y j * (d (y j) - ∑ l, bestLaw r y l * d (y l)) ^ 2 +
        stages r d (rest y p) e := by
  rw [stages, Fin.sum_univ_succ,
    sum_Ici_zero (Equiv.Perm.decomposeFin.symm (p, e)) fun j => exp (r (y j)),
    sum_Ici_zero (Equiv.Perm.decomposeFin.symm (p, e))
      fun j => exp (r (y j)) / (∑ l, exp (r (y l))) * d (y j),
    sum_Ici_zero (Equiv.Perm.decomposeFin.symm (p, e)) fun j => exp (r (y j)) /
      (∑ l, exp (r (y l))) * (d (y j) - ∑ l, exp (r (y l)) / (∑ m, exp (r (y m))) * d (y l)) ^ 2]
  congr 1
  rw [stages]
  refine sum_congr rfl fun k _ => ?_
  rw [← Fin.map_succEmb_Ici]
  simp only [sum_map, Fin.coe_succEmb, y_decompose_succ]

-- The probabilities of the first choice sum to one.
private theorem sum_bestLaw {K : ℕ} (r : Y → ℝ) (y : Fin (K + 1) → Y) : ∑ p, bestLaw r y p = 1 :=
  sum_softmax _

-- The score of a ranking has mean zero.
private theorem sum_rankLaw_score (r d : Y → ℝ) :
    ∀ {K : ℕ} (y : Fin K → Y), ∑ τ, rankLaw r y τ * score r d y τ = 0
  | 0, y => by simp [score]
  | K + 1, y => by
    rw [sum_perm_succ]
    simp only [rankLaw_decompose, score_decompose]
    have h1 : ∀ p, ∑ e, rankLaw r (rest y p) e = 1 := fun p =>
      Cslib.MachineLearning.sum_plackettLuce _ _ _
    have h2 := fun p => sum_rankLaw_score r d (rest y p)
    calc ∑ p, ∑ e, bestLaw r y p * rankLaw r (rest y p) e *
          ((d (y p) - ∑ j, bestLaw r y j * d (y j)) + score r d (rest y p) e)
        = ∑ p, bestLaw r y p * (d (y p) - ∑ j, bestLaw r y j * d (y j)) := by
          refine sum_congr rfl fun p _ => ?_
          simp only [mul_add, sum_add_distrib, mul_assoc, ← mul_sum, ← sum_mul]
          rw [h1, h2]
          ring
      _ = 0 := by
          simp only [mul_sub, sum_sub_distrib, ← sum_mul, sum_bestLaw, one_mul, sub_self]

-- The mean square of the score of a ranking is the mean of the sum over its stages of the
-- information of a best-of label among the answers still there.
private theorem sum_rankLaw_score_sq (r d : Y → ℝ) :
    ∀ {K : ℕ} (y : Fin K → Y),
      ∑ τ, rankLaw r y τ * score r d y τ ^ 2 = ∑ τ, rankLaw r y τ * stages r d y τ
  | 0, y => by simp [score, stages]
  | K + 1, y => by
    rw [sum_perm_succ, sum_perm_succ]
    simp only [rankLaw_decompose, score_decompose, stages_decompose]
    have h1 : ∀ p, ∑ e, rankLaw r (rest y p) e = 1 := fun p =>
      Cslib.MachineLearning.sum_plackettLuce _ _ _
    have h2 := fun p => sum_rankLaw_score r d (rest y p)
    have h3 := fun p => sum_rankLaw_score_sq r d (rest y p)
    set V := ∑ j, bestLaw r y j * (d (y j) - ∑ l, bestLaw r y l * d (y l)) ^ 2 with hV
    set m := ∑ j, bestLaw r y j * d (y j) with hm
    calc ∑ p, ∑ e, bestLaw r y p * rankLaw r (rest y p) e *
          ((d (y p) - m) + score r d (rest y p) e) ^ 2
        = ∑ p, bestLaw r y p * ((d (y p) - m) ^ 2 +
            ∑ e, rankLaw r (rest y p) e * stages r d (rest y p) e) := by
          refine sum_congr rfl fun p _ => ?_
          have e1 : ∀ e, bestLaw r y p * rankLaw r (rest y p) e *
              ((d (y p) - m) + score r d (rest y p) e) ^ 2 =
              bestLaw r y p * ((d (y p) - m) ^ 2 * rankLaw r (rest y p) e +
                2 * (d (y p) - m) * (rankLaw r (rest y p) e * score r d (rest y p) e) +
                rankLaw r (rest y p) e * score r d (rest y p) e ^ 2) := fun e => by ring
          simp only [e1, ← mul_sum, sum_add_distrib]
          rw [h1, h2, h3]
          ring
      _ = ∑ p, ∑ e, bestLaw r y p * rankLaw r (rest y p) e * (V + stages r d (rest y p) e) := by
          have e2 : ∀ p, ∑ e, bestLaw r y p * rankLaw r (rest y p) e *
              (V + stages r d (rest y p) e) = bestLaw r y p * V +
                bestLaw r y p * ∑ e, rankLaw r (rest y p) e * stages r d (rest y p) e := by
            intro p
            calc _ = ∑ e, (bestLaw r y p * V * rankLaw r (rest y p) e +
                  bestLaw r y p * (rankLaw r (rest y p) e * stages r d (rest y p) e)) :=
                  sum_congr rfl fun e _ => by ring
              _ = _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, h1, mul_one]
          rw [sum_congr rfl fun p _ => e2 p, sum_add_distrib, ← sum_mul, sum_bestLaw, one_mul]
          simp only [mul_add, sum_add_distrib, hV]

/-! ### Two identities on finite sums -/

-- The variance of a law on a finite set as half the mean squared difference of two draws.
private theorem sum_mul_sub_sq {ι : Type*} (S : Finset ι) (q x : ι → ℝ) (hq : ∑ j ∈ S, q j = 1) :
    ∑ j ∈ S, q j * (x j - ∑ l ∈ S, q l * x l) ^ 2 =
      (∑ j ∈ S, ∑ l ∈ S, q j * q l * (x j - x l) ^ 2) / 2 := by
  set m := ∑ l ∈ S, q l * x l with hm
  have e1 : ∀ j, q j * (x j - m) ^ 2 = q j * x j ^ 2 - 2 * m * (q j * x j) + m ^ 2 * q j :=
    fun j => by ring
  have e2 : ∀ j l, q j * q l * (x j - x l) ^ 2 =
      q j * x j ^ 2 * q l + q j * (q l * x l ^ 2) - 2 * (q j * x j) * (q l * x l) :=
    fun j l => by ring
  simp only [e1, e2, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, hq, ← hm]
  ring

-- A symmetric double sum is twice the sum over the pairs `i < j` plus the diagonal.
private theorem sum_Ioi_eq_half {K : ℕ} (f : Fin K → Fin K → ℝ) (hsymm : ∀ i j, f i j = f j i) :
    ∑ i, ∑ j ∈ Ioi i, f i j = (∑ i, ∑ j, f i j - ∑ i, f i i) / 2 := by
  have hsplit : ∀ i j, f i j = (if i < j then f i j else 0) + (if j < i then f i j else 0) +
      (if i = j then f i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.not_gt, h.ne]
    · simp
    · simp [h, h.not_gt, h.ne']
  have hIoi : ∀ i, ∑ j ∈ Ioi i, f i j = ∑ j, if i < j then f i j else 0 := fun i => by
    rw [← sum_filter]
    congr 1
    ext j
    simp
  have hswap : ∑ i, ∑ j, (if j < i then f i j else 0) = ∑ i, ∑ j, if i < j then f i j else 0 := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hsymm]
  have hdiag : ∑ i, ∑ j, (if i = j then f i j else 0) = ∑ i, f i i :=
    sum_congr rfl fun i _ => by rw [sum_ite_eq]; simp
  simp only [hIoi]
  conv_rhs => rw [show ∑ i, ∑ j, f i j = ∑ i, ∑ j, ((if i < j then f i j else 0) +
    (if j < i then f i j else 0) + (if i = j then f i j else 0)) from
      sum_congr rfl fun i _ => sum_congr rfl fun j _ => hsplit i j]
  simp only [sum_add_distrib, hswap, hdiag]
  ring

/-! ### The information of a ranking as a sum over its stages -/

-- The information of a ranking is the mean over the rankings of the sum over the stages of the
-- information of a best-of label among the answers still there.
private theorem information_rankLaw {K : ℕ} (r d : Y → ℝ) (y : Fin K → Y) :
    information (fun r => rankLaw r y) r d = ∑ τ, rankLaw r y τ * stages r d y τ := by
  rw [information, ← sum_rankLaw_score_sq]
  refine sum_congr rfl fun τ _ => ?_
  rw [(hasDerivAt_log_rankLaw r d y τ).deriv]
  rfl

-- The information of a best-of label.
private theorem information_bestLaw {K : ℕ} (r d : Y → ℝ) (y : Fin K → Y) :
    information (fun r => bestLaw r y) r d =
      ∑ i, bestLaw r y i * (d (y i) - ∑ j, bestLaw r y j * d (y j)) ^ 2 := by
  rw [information]
  refine sum_congr rfl fun i _ => ?_
  have h := hasDerivAt_log_choice univ (fun j => r (y j)) (fun j => d (y j)) (mem_univ i)
  rw [show (fun t : ℝ => log (bestLaw (r + t • d) y i)) = fun t : ℝ => log (exp (r (y i) +
    t * d (y i)) / ∑ j, exp (r (y j) + t * d (y j))) from rfl, h.deriv]
  rfl

/-- **When the probabilities are positive and differentiable along the direction, the information in
that direction is the Fisher information at $t = 0$ of the family $t \mapsto P_{r + t d}$ with
respect to the counting measure.** Let $Y$ be a set, $O$ a finite set of outcomes with a σ-algebra
in which every point is measurable, and for every function $r : Y \to \mathbb{R}$ let $P_r(o)$ be
the probability of the outcome $o$. Let $r, d : Y \to \mathbb{R}$ be such that $P_r(o) > 0$ and
$t \mapsto P_{r + t d}(o)$ is differentiable at $0$ for every $o$. Then the information of the
observation in the direction $d$ is $\sum_o (\partial_t P_{r + t d}(o)|_{t = 0})^2 / P_r(o)$, the
integral of $(\partial_t p_t)^2 / p_0$ for the counting measure with $p_t = P_{r + t d}$.

Source: derived here. -/
theorem information_eq_fisherInformation {O : Type*} [Fintype O] [MeasurableSpace O]
    [MeasurableSingletonClass O] (P : (Y → ℝ) → O → ℝ) (r d : Y → ℝ) (hP : ∀ o, 0 < P r o)
    (hd : ∀ o, DifferentiableAt ℝ (fun t : ℝ => P (r + t • d) o) 0) :
    information P r d = MathlibExt.Probability.Statistics.FisherInformation.fisherInformation
      MeasureTheory.Measure.count (fun t o => P (r + t • d) o) 0 := by
  rw [MathlibExt.Probability.Statistics.FisherInformation.fisherInformation,
    MeasureTheory.integral_count, information]
  refine sum_congr rfl fun o _ => ?_
  have hP0 : P (r + (0 : ℝ) • d) o = P r o := by simp
  have hlog := (hd o).hasDerivAt.log (by rw [hP0]; exact (hP o).ne')
  rw [hlog.deriv, hP0]
  have := (hP o).ne'
  field_simp

/-- **The information of a comparison of two answers $a$ and $b$ in a direction $d$ is
$s(1 - s)(d(a) - d(b))^2$, where $s = e^{r(a)} / (e^{r(a)} + e^{r(b)})$ is the probability that $a$
comes first.** Let $Y$ be a set, $r : Y \to \mathbb{R}$ scores and $y_0, \dots, y_{K-1}$ answers in
$Y$; write $u_i = e^{r(y_i)}$. A best-of-$K$ label chooses the answer $i$ with probability
$q_i = u_i / \sum_j u_j$. A ranking follows the Plackett–Luce law: the answer ranked first is chosen
with probability proportional to $u$, the next one in the same way among the answers left, and so
on. A comparison of two answers $a$ and $b$ is the ranking of $a$ and $b$, in which $a$ comes first
with probability $s = e^{r(a)} / (e^{r(a)} + e^{r(b)})$. The information of an observation in a
direction $d : Y \to \mathbb{R}$ is the mean square of the derivative at $t = 0$ of the
log-probability of the observation at the scores $r + t d$; write $d_i = d(y_i)$. Then for any
answers $a$ and $b$ the information of a comparison of $a$ and $b$ in the direction $d$ is
$s(1 - s)(d(a) - d(b))^2$.

Source: derived here. The law of the rankings by successive choices is the model of R. L. Plackett,
*The Analysis of Permutations*, Journal of the Royal Statistical Society, Series C 24, 1975 (not
read; unverified). -/
theorem information_pair (r d : Y → ℝ) (a b : Y) :
    information (fun r => rankLaw r ![a, b]) r d =
      exp (r a) / (exp (r a) + exp (r b)) * (1 - exp (r a) / (exp (r a) + exp (r b))) *
        (d a - d b) ^ 2 := by
  rw [information_rankLaw]
  have hst : ∀ τ : Equiv.Perm (Fin 2), stages r d ![a, b] τ =
      exp (r a) / (exp (r a) + exp (r b)) * (1 - exp (r a) / (exp (r a) + exp (r b))) *
        (d a - d b) ^ 2 := by
    intro τ
    have h1 : Ici (1 : Fin 2) = {1} := by decide
    rw [stages, Fin.sum_univ_two, h1, sum_Ici_zero τ fun j => exp (r (![a, b] j)),
      sum_Ici_zero τ fun j => exp (r (![a, b] j)) / (∑ l, exp (r (![a, b] l))) * d (![a, b] j),
      sum_Ici_zero τ fun j => exp (r (![a, b] j)) / (∑ l, exp (r (![a, b] l))) *
        (d (![a, b] j) - ∑ l, exp (r (![a, b] l)) / (∑ m, exp (r (![a, b] m))) *
          d (![a, b] l)) ^ 2]
    simp only [sum_singleton, div_self (exp_pos _).ne', one_mul, sub_self, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, Fin.sum_univ_succ,
      Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
    have ha := exp_pos (r a)
    have hb := exp_pos (r b)
    field_simp
    ring
  simp only [hst, ← sum_mul]
  rw [show ∑ τ, rankLaw r ![a, b] τ = 1 from Cslib.MachineLearning.sum_plackettLuce _ _ _, one_mul]

/-- **The information of a best-of-$K$ label in a direction $d$ is
$\sum_{i<j} q_i q_j (d_i - d_j)^2$, which is $\sum_{i<j} (q_i + q_j)^2$ times the information of a
comparison of $y_i$ and $y_j$, and for $K \ge 1$ these weights add up to $1 + (K - 2)\sum_i q_i^2$,
which for $K \ge 2$ lies between $2(K - 1)/K$ and $K - 1$, the lower bound being attained for
$K \ge 3$ exactly when all the probabilities are equal.** Let $Y$ be a set, $r : Y \to \mathbb{R}$
scores and $y_0, \dots, y_{K-1}$ answers in $Y$; write $u_i = e^{r(y_i)}$. A best-of-$K$ label
chooses the answer $i$ with probability $q_i = u_i / \sum_j u_j$. A ranking follows the
Plackett–Luce law: the answer ranked first is chosen with probability proportional to $u$, the next
one in the same way among the answers left, and so on. A comparison of two answers $a$ and $b$ is
the ranking of $a$ and $b$, in which $a$ comes first with probability
$s = e^{r(a)} / (e^{r(a)} + e^{r(b)})$. The information of an observation in a direction
$d : Y \to \mathbb{R}$ is the mean square of the derivative at $t = 0$ of the log-probability of the
observation at the scores $r + t d$; write $d_i = d(y_i)$. Then:

1. the information of a best-of-$K$ label is $\sum_i q_i (d_i - \sum_j q_j d_j)^2$;
2. it is $\sum_{i<j} q_i q_j (d_i - d_j)^2$;
3. it is $\sum_{i<j} (q_i + q_j)^2 I_{ij}$, where $I_{ij}$ is the information of a comparison of
   $y_i$ and $y_j$;
4. if $K \ge 1$, then $\sum_{i<j} (q_i + q_j)^2 = 1 + (K - 2) \sum_i q_i^2$;
5. if $K \ge 2$, then $2(K - 1)/K \le 1 + (K - 2) \sum_i q_i^2 \le K - 1$;
6. if $K \ge 3$, then $1 + (K - 2) \sum_i q_i^2 = 2(K - 1)/K$ exactly when all the $q_i$ are equal.

Source: derived here. The law of the rankings by successive choices is the model of R. L. Plackett,
*The Analysis of Permutations*, Journal of the Royal Statistical Society, Series C 24, 1975 (not
read; unverified). -/
theorem information_best {K : ℕ} (r d : Y → ℝ) (y : Fin K → Y) :
    information (fun r => bestLaw r y) r d =
      ∑ i, bestLaw r y i * (d (y i) - ∑ j, bestLaw r y j * d (y j)) ^ 2 ∧
    information (fun r => bestLaw r y) r d =
      ∑ i, ∑ j ∈ Ioi i, bestLaw r y i * bestLaw r y j * (d (y i) - d (y j)) ^ 2 ∧
    information (fun r => bestLaw r y) r d =
      ∑ i, ∑ j ∈ Ioi i, (bestLaw r y i + bestLaw r y j) ^ 2 *
        information (fun r => rankLaw r ![y i, y j]) r d ∧
    (1 ≤ K → ∑ i, ∑ j ∈ Ioi i, (bestLaw r y i + bestLaw r y j) ^ 2 =
      1 + (K - 2) * ∑ i, bestLaw r y i ^ 2) ∧
    (2 ≤ K → 2 * (K - 1) / K ≤ 1 + (K - 2) * ∑ i, bestLaw r y i ^ 2 ∧
      1 + (K - 2) * ∑ i, bestLaw r y i ^ 2 ≤ K - 1) ∧
    (3 ≤ K → (1 + (K - 2) * ∑ i, bestLaw r y i ^ 2 = 2 * (K - 1) / K ↔
      ∀ i j, bestLaw r y i = bestLaw r y j)) := by
  have h1 := information_bestLaw r d y
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · refine ⟨h1, by simp [h1], by simp [h1], fun h => absurd h (by norm_num),
      fun h => absurd h (by norm_num), fun h => absurd h (by norm_num)⟩
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  set q := bestLaw r y with hq_def
  have hq : ∑ i, q i = 1 := sum_softmax _
  have hq0 : ∀ i, 0 ≤ q i := fun i => (softmax_pos _ i).le
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  -- the information as a sum over the pairs
  have h2 : information (fun r => bestLaw r y) r d =
      ∑ i, ∑ j ∈ Ioi i, q i * q j * (d (y i) - d (y j)) ^ 2 := by
    rw [h1, sum_mul_sub_sq univ _ _ hq,
      sum_Ioi_eq_half (fun i j => q i * q j * (d (y i) - d (y j)) ^ 2) fun i j => by ring]
    simp
  -- the information of a pair weighted by the square of the probability of the pair
  have hpair : ∀ i j, (q i + q j) ^ 2 * information (fun r => rankLaw r ![y i, y j]) r d =
      q i * q j * (d (y i) - d (y j)) ^ 2 := by
    intro i j
    rw [information_pair]
    have hU : 0 < ∑ l, exp (r (y l)) := sum_pos (fun _ _ => exp_pos _) univ_nonempty
    have ha := exp_pos (r (y i))
    have hb := exp_pos (r (y j))
    simp only [hq_def, bestLaw, softmax]
    field_simp
    ring
  -- the mean of the squares of the probabilities and its deviation from `1 / K`
  set Q := ∑ i, q i ^ 2 with hQ
  have hdev : ∑ i, (q i - 1 / K) ^ 2 = Q - 1 / K := by
    have e : ∀ i, (q i - 1 / K) ^ 2 = q i ^ 2 - 2 / K * q i + 1 / K ^ 2 := fun i => by ring
    simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, hq, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  have hQ1 : 1 / (K : ℝ) ≤ Q := by
    have := sum_nonneg fun i (_ : i ∈ univ) => sq_nonneg (q i - 1 / K)
    linarith
  have hQ2 : Q ≤ 1 := by
    rw [← hq]
    exact sum_le_sum fun i _ => by
      have hi : q i ≤ 1 := hq ▸ single_le_sum (fun j _ => hq0 j) (mem_univ i)
      nlinarith [hq0 i]
  have h4 : ∑ i, ∑ j ∈ Ioi i, (q i + q j) ^ 2 = 1 + (K - 2) * Q := by
    rw [sum_Ioi_eq_half (fun i j => (q i + q j) ^ 2) fun i j => by ring]
    have e : ∀ i j, (q i + q j) ^ 2 = q i ^ 2 + 2 * (q i * q j) + q j ^ 2 := fun i j => by ring
    simp only [e, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, hq, ← hQ]
    simp only [mul_one, hq, ← sq, ← hQ]
    ring
  refine ⟨h1, h2, ?_, fun _ => h4, fun hK2 => ⟨?_, ?_⟩, fun hK3 => ?_⟩
  · rw [h2]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => (hpair i j).symm
  · have hK2' : (2 : ℝ) ≤ K := by exact_mod_cast hK2
    rw [div_le_iff₀ hK0]
    have : 1 ≤ K * Q := by rwa [div_le_iff₀ hK0, mul_comm] at hQ1
    nlinarith
  · have hK2' : (2 : ℝ) ≤ K := by exact_mod_cast hK2
    nlinarith
  · have hK3' : (3 : ℝ) ≤ K := by exact_mod_cast hK3
    constructor
    · intro h
      have hQK : Q = 1 / K := by
        have e : (K - 2) * (Q - 1 / K) = 0 := by
          field_simp at h ⊢
          linarith
        rcases mul_eq_zero.1 e with h' | h'
        · linarith
        · linarith
      have hz : ∀ i, q i = 1 / K := fun i => by
        have hs : ∑ i, (q i - 1 / K) ^ 2 = 0 := by rw [hdev, hQK, sub_self]
        have := (sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (q j - 1 / K)).1 hs i
          (mem_univ i)
        nlinarith [sq_nonneg (q i - 1 / K)]
      intro i j
      rw [hz i, hz j]
    · intro h
      have hz : ∀ i, q i = 1 / K := fun i => by
        have : ∑ j, q j = K * q i := by
          rw [sum_congr rfl fun j _ => h j i, sum_const, card_univ, Fintype.card_fin,
            nsmul_eq_mul]
        rw [hq] at this
        field_simp
        linarith
      have hQK : Q = 1 / K := by
        rw [hQ, sum_congr rfl fun i _ => by rw [hz i], sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        field_simp
      rw [hQK]
      field_simp
      ring

/-! ### The weights of the pairs -/

-- An answer is still there at the first stage exactly when it is one of the answers.
private theorem exists_ge_zero_iff {K : ℕ} (y : Fin (K + 1) → Y) (τ : Equiv.Perm (Fin (K + 1)))
    (a : Y) : (∃ j, (0 : Fin (K + 1)) ≤ j ∧ y (τ j) = a) ↔ ∃ j, y j = a :=
  ⟨fun ⟨j, _, h⟩ => ⟨τ j, h⟩, fun ⟨j, h⟩ => ⟨τ.symm j, Fin.zero_le _, by simpa using h⟩⟩

-- An answer is still there at a later stage of a ranking exactly when it is still there at the
-- stage before in the ranking of the rest.
private theorem exists_ge_succ_iff {K : ℕ} (y : Fin (K + 1) → Y) (p : Fin (K + 1))
    (e : Equiv.Perm (Fin K)) (k : Fin K) (a : Y) :
    (∃ j, k.succ ≤ j ∧ y (Equiv.Perm.decomposeFin.symm (p, e) j) = a) ↔
      ∃ j, k ≤ j ∧ rest y p (e j) = a := by
  constructor
  · rintro ⟨j, hj, h⟩
    obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.2 (ne_of_gt (lt_of_lt_of_le (Fin.succ_pos k) hj))
    exact ⟨j', Fin.succ_le_succ_iff.1 hj, by rwa [y_decompose_succ y p e j'] at h⟩
  · rintro ⟨j, hj, h⟩
    exact ⟨j.succ, Fin.succ_le_succ_iff.2 hj, by rwa [y_decompose_succ y p e j]⟩

-- The weight of a pair: the square of its chance at the first choice, if both answers are there,
-- plus the mean weight of the pair among the rest.
private theorem pairWeight_succ [DecidableEq Y] {K : ℕ} (r : Y → ℝ) (y : Fin (K + 1) → Y)
    (a b : Y) :
    pairWeight r y a b = (if (∃ j, y j = a) ∧ ∃ j, y j = b then
      ((exp (r a) + exp (r b)) / ∑ j, exp (r (y j))) ^ 2 else 0) +
      ∑ p, bestLaw r y p * pairWeight r (rest y p) a b := by
  have h1 : ∀ p, ∑ e, rankLaw r (rest y p) e = 1 := fun p =>
    Cslib.MachineLearning.sum_plackettLuce _ _ _
  rw [pairWeight, sum_perm_succ]
  have hτ : ∀ p e, (∑ k : Fin (K + 1),
      if (∃ j, k ≤ j ∧ y (Equiv.Perm.decomposeFin.symm (p, e) j) = a) ∧
        ∃ j, k ≤ j ∧ y (Equiv.Perm.decomposeFin.symm (p, e) j) = b then
      ((exp (r a) + exp (r b)) / ∑ j ∈ Ici k,
        exp (r (y (Equiv.Perm.decomposeFin.symm (p, e) j)))) ^ 2 else 0) =
      (if (∃ j, y j = a) ∧ ∃ j, y j = b then
        ((exp (r a) + exp (r b)) / ∑ j, exp (r (y j))) ^ 2 else 0) +
      ∑ k : Fin K, if (∃ j, k ≤ j ∧ rest y p (e j) = a) ∧ ∃ j, k ≤ j ∧ rest y p (e j) = b then
        ((exp (r a) + exp (r b)) / ∑ j ∈ Ici k, exp (r (rest y p (e j)))) ^ 2 else 0 := by
    intro p e
    rw [Fin.sum_univ_succ,
      sum_Ici_zero (Equiv.Perm.decomposeFin.symm (p, e)) fun j => exp (r (y j))]
    simp only [exists_ge_zero_iff, exists_ge_succ_iff]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [← Fin.map_succEmb_Ici]
    simp only [sum_map, Fin.coe_succEmb, y_decompose_succ]
  simp only [rankLaw_decompose, hτ, mul_add, sum_add_distrib]
  congr 1
  · simp only [← sum_mul, ← mul_sum, h1, mul_one, sum_bestLaw, one_mul]
  · refine sum_congr rfl fun p _ => ?_
    rw [pairWeight, mul_sum]
    exact sum_congr rfl fun e _ => by rw [mul_assoc]

-- A pair with an answer that is not there has the weight `0`.
private theorem pairWeight_of_not_left [DecidableEq Y] {K : ℕ} (r : Y → ℝ) (y : Fin K → Y)
    {a : Y} (ha : ¬∃ j, y j = a) (b : Y) : pairWeight r y a b = 0 := by
  refine sum_eq_zero fun τ _ => ?_
  rw [sum_eq_zero fun k _ => ?_, mul_zero]
  rw [ite_eq_right_iff]
  rintro ⟨⟨j, _, h⟩, _⟩
  exact absurd ⟨τ j, h⟩ ha

private theorem pairWeight_comm [DecidableEq Y] {K : ℕ} (r : Y → ℝ) (y : Fin K → Y) (a b : Y) :
    pairWeight r y a b = pairWeight r y b a := by
  simp only [pairWeight, and_comm, add_comm]

-- The rest of injective answers is injective, does not contain the first choice, and contains
-- every other answer.
private theorem rest_injective {K : ℕ} {y : Fin (K + 1) → Y} (hy : Function.Injective y)
    (p : Fin (K + 1)) : Function.Injective (rest y p) :=
  hy.comp ((Equiv.swap 0 p).injective.comp (Fin.succ_injective K))

private theorem not_exists_rest {K : ℕ} {y : Fin (K + 1) → Y} (hy : Function.Injective y)
    (p : Fin (K + 1)) : ¬∃ m, rest y p m = y p := by
  rintro ⟨m, h⟩
  have h1 : Equiv.swap 0 p m.succ = p := hy h
  have h2 : m.succ = 0 := by
    have := congrArg (Equiv.swap 0 p) h1
    rwa [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
  exact Fin.succ_ne_zero m h2

private theorem exists_rest {K : ℕ} (y : Fin (K + 1) → Y) {p i : Fin (K + 1)} (hi : i ≠ p) :
    ∃ m, rest y p m = y i := by
  have h0 : Equiv.swap 0 p i ≠ 0 := by
    intro h
    apply hi
    rw [← Equiv.swap_apply_self 0 p i, h, Equiv.swap_apply_left]
  obtain ⟨m, hm⟩ := Fin.exists_succ_eq.2 h0
  exact ⟨m, by rw [rest, hm, Equiv.swap_apply_self]⟩

-- If the weights of the pair among the rest are at most one, their mean is at most the chance
-- that the first choice is neither answer of the pair.
private theorem sum_rest_le [DecidableEq Y] {K : ℕ} (r : Y → ℝ) {y : Fin (K + 1) → Y}
    (hy : Function.Injective y) {i j : Fin (K + 1)} (hij : i ≠ j)
    (IH : ∀ p, pairWeight r (rest y p) (y i) (y j) ≤ 1) :
    ∑ p, bestLaw r y p * pairWeight r (rest y p) (y i) (y j) ≤
      1 - (bestLaw r y i + bestLaw r y j) := by
  have hq0 : ∀ p, 0 ≤ bestLaw r y p := fun p => (softmax_pos _ p).le
  have hle : ∀ p, bestLaw r y p * pairWeight r (rest y p) (y i) (y j) ≤
      bestLaw r y p - (if p = i then bestLaw r y p else 0) -
        (if p = j then bestLaw r y p else 0) := by
    intro p
    by_cases hpi : p = i
    · subst hpi
      rw [pairWeight_of_not_left r _ (not_exists_rest hy p), ite_eq_left rfl,
        ite_eq_right hij]
      simp
    by_cases hpj : p = j
    · subst hpj
      rw [pairWeight_comm, pairWeight_of_not_left r _ (not_exists_rest hy p),
        ite_eq_right hpi, ite_eq_left rfl]
      simp
    rw [ite_eq_right hpi, ite_eq_right hpj, sub_zero, sub_zero]
    exact mul_le_of_le_one_right (hq0 p) (IH p)
  refine (sum_le_sum fun p _ => hle p).trans_eq ?_
  rw [sum_sub_distrib, sum_sub_distrib, sum_ite_eq', sum_ite_eq', sum_bestLaw]
  simp only [mem_univ, ↓reduceIte]
  ring

-- The chance that the first choice is one of the answers `y i` and `y j`.
private theorem chance_pair {K : ℕ} (r : Y → ℝ) (y : Fin (K + 1) → Y) (i j : Fin (K + 1)) :
    (exp (r (y i)) + exp (r (y j))) / ∑ l, exp (r (y l)) = bestLaw r y i + bestLaw r y j := by
  rw [add_div]
  rfl

-- The weight of a pair of distinct answers is at most one.
private theorem pairWeight_le_one [DecidableEq Y] (r : Y → ℝ) :
    ∀ {K : ℕ} (y : Fin K → Y), Function.Injective y → ∀ a b, a ≠ b → pairWeight r y a b ≤ 1
  | 0, y, _, a, b, _ => by simp [pairWeight]
  | K + 1, y, hy, a, b, hab => by
    have hq0 : ∀ p, 0 ≤ bestLaw r y p := fun p => (softmax_pos _ p).le
    have IH : ∀ p, pairWeight r (rest y p) a b ≤ 1 := fun p =>
      pairWeight_le_one r (rest y p) (rest_injective hy p) a b hab
    rw [pairWeight_succ]
    split_ifs with h
    · obtain ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩ := h
      have hij : i ≠ j := fun h => hab (by rw [h])
      -- the chance of the pair at the first choice
      set c := (exp (r (y i)) + exp (r (y j))) / ∑ l, exp (r (y l)) with hc
      have hc' : c = bestLaw r y i + bestLaw r y j := chance_pair r y i j
      have hrest := sum_rest_le r hy hij IH
      rw [← hc'] at hrest
      have hc0 : 0 ≤ c := by rw [hc']; exact add_nonneg (hq0 i) (hq0 j)
      have hc1 : c ≤ 1 := by
        rw [hc', ← sum_bestLaw r y, ← sum_pair hij]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun p _ _ => hq0 p
      nlinarith
    · rw [zero_add]
      calc ∑ p, bestLaw r y p * pairWeight r (rest y p) a b ≤ ∑ p, bestLaw r y p :=
            sum_le_sum fun p _ => mul_le_of_le_one_right (hq0 p) (IH p)
        _ = 1 := sum_bestLaw r y

/-! ### The information of a ranking as a sum over the pairs -/

-- The information of a comparison of `a` and `b`.
private noncomputable def pairInfo (r d : Y → ℝ) (a b : Y) : ℝ :=
  exp (r a) / (exp (r a) + exp (r b)) * (1 - exp (r a) / (exp (r a) + exp (r b))) * (d a - d b) ^ 2

private theorem pairInfo_comm (r d : Y → ℝ) (a b : Y) : pairInfo r d a b = pairInfo r d b a := by
  have ha := exp_pos (r a)
  have hb := exp_pos (r b)
  simp only [pairInfo]
  field_simp
  ring

private theorem pairInfo_nonneg (r d : Y → ℝ) (a b : Y) : 0 ≤ pairInfo r d a b := by
  have ha := exp_pos (r a)
  have hb := exp_pos (r b)
  have h1 : exp (r a) / (exp (r a) + exp (r b)) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  exact mul_nonneg (mul_nonneg (by positivity) (by linarith)) (sq_nonneg _)

-- A sum over the positions from the stage `k` of a ranking, as a sum over the answers.
private theorem sum_Ici_perm {K : ℕ} (τ : Equiv.Perm (Fin K)) (k : Fin K) (G : Fin K → ℝ) :
    ∑ j ∈ Ici k, G (τ j) = ∑ i, if k ≤ τ.symm i then G i else 0 := by
  rw [← Equiv.sum_comp τ (fun i => if k ≤ τ.symm i then G i else 0)]
  simp only [Equiv.symm_apply_apply]
  rw [← sum_filter]
  congr 1
  ext j
  simp

-- For distinct answers, an answer is still there at the stage `k` when its position is `k` or
-- later.
private theorem le_symm_iff {K : ℕ} {y : Fin K → Y} (hy : Function.Injective y)
    (τ : Equiv.Perm (Fin K)) (k i : Fin K) : k ≤ τ.symm i ↔ ∃ j, k ≤ j ∧ y (τ j) = y i :=
  ⟨fun h => ⟨τ.symm i, h, by simp⟩, fun ⟨j, hj, h⟩ => by
    rw [← hy h, Equiv.symm_apply_apply]
    exact hj⟩

-- The information of a best-of label at the stage `k` of a ranking of distinct answers, as a sum
-- over the pairs of answers still there.
private theorem stage_eq [DecidableEq Y] {K : ℕ} (r d : Y → ℝ) {y : Fin K → Y}
    (hy : Function.Injective y) (τ : Equiv.Perm (Fin K)) (k : Fin K) :
    ∑ j ∈ Ici k, exp (r (y (τ j))) / (∑ l ∈ Ici k, exp (r (y (τ l)))) *
      (d (y (τ j)) - ∑ l ∈ Ici k, exp (r (y (τ l))) / (∑ m ∈ Ici k, exp (r (y (τ m)))) *
        d (y (τ l))) ^ 2 =
    (∑ i, ∑ i', (if (∃ j, k ≤ j ∧ y (τ j) = y i) ∧ ∃ j, k ≤ j ∧ y (τ j) = y i' then
      ((exp (r (y i)) + exp (r (y i'))) / ∑ l ∈ Ici k, exp (r (y (τ l)))) ^ 2 else 0) *
        pairInfo r d (y i) (y i')) / 2 := by
  set U := ∑ l ∈ Ici k, exp (r (y (τ l))) with hU
  have hUpos : 0 < U := sum_pos (fun _ _ => exp_pos _) ⟨k, mem_Ici.2 le_rfl⟩
  have hq : ∑ j ∈ Ici k, exp (r (y (τ j))) / U = 1 := by
    rw [← sum_div, ← hU, div_self hUpos.ne']
  have h1 := sum_mul_sub_sq (Ici k) (fun j => exp (r (y (τ j))) / U) (fun j => d (y (τ j))) hq
  rw [h1]
  congr 1
  have h2 : ∀ j, ∑ l ∈ Ici k, exp (r (y (τ j))) / U * (exp (r (y (τ l))) / U) *
      (d (y (τ j)) - d (y (τ l))) ^ 2 = ∑ i', if k ≤ τ.symm i' then
        exp (r (y (τ j))) / U * (exp (r (y i')) / U) * (d (y (τ j)) - d (y i')) ^ 2 else 0 :=
    fun j => sum_Ici_perm τ k fun i' =>
      exp (r (y (τ j))) / U * (exp (r (y i')) / U) * (d (y (τ j)) - d (y i')) ^ 2
  rw [sum_congr rfl fun j _ => h2 j, sum_Ici_perm τ k fun i => ∑ i', if k ≤ τ.symm i' then
    exp (r (y i)) / U * (exp (r (y i')) / U) * (d (y i) - d (y i')) ^ 2 else 0]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : k ≤ τ.symm i
  · rw [ite_eq_left hi]
    refine sum_congr rfl fun i' _ => ?_
    by_cases hi' : k ≤ τ.symm i'
    · rw [ite_eq_left hi', ite_eq_left ⟨(le_symm_iff hy τ k i).1 hi,
        (le_symm_iff hy τ k i').1 hi'⟩]
      have ha := exp_pos (r (y i))
      have hb := exp_pos (r (y i'))
      simp only [pairInfo]
      field_simp
      ring
    · rw [ite_eq_right hi', ite_eq_right fun h => hi' ((le_symm_iff hy τ k i').2 h.2), zero_mul]
  · rw [ite_eq_right hi, eq_comm]
    exact sum_eq_zero fun i' _ => by
      rw [ite_eq_right fun h => hi ((le_symm_iff hy τ k i).2 h.1), zero_mul]

-- For distinct answers, the information of a ranking is half the sum over the ordered pairs of
-- answers of the weight of the pair times the information of its comparison.
private theorem information_rankLaw_pairs [DecidableEq Y] {K : ℕ} (r d : Y → ℝ) {y : Fin K → Y}
    (hy : Function.Injective y) :
    information (fun r => rankLaw r y) r d =
      ∑ i, ∑ j ∈ Ioi i, pairWeight r y (y i) (y j) * pairInfo r d (y i) (y j) := by
  rw [sum_Ioi_eq_half _ fun i j => by rw [pairWeight_comm, pairInfo_comm]]
  have hdiag : ∑ i, pairWeight r y (y i) (y i) * pairInfo r d (y i) (y i) = 0 :=
    sum_eq_zero fun i _ => by simp [pairInfo]
  rw [hdiag, sub_zero, information_rankLaw]
  simp only [stages, stage_eq r d hy, ← sum_div, mul_div_assoc']
  congr 1
  simp only [pairWeight, mul_sum, sum_mul]
  calc ∑ τ, ∑ k, ∑ i, ∑ i', rankLaw r y τ *
        ((if (∃ j, k ≤ j ∧ y (τ j) = y i) ∧ ∃ j, k ≤ j ∧ y (τ j) = y i' then
          ((exp (r (y i)) + exp (r (y i'))) / ∑ l ∈ Ici k, exp (r (y (τ l)))) ^ 2 else 0) *
            pairInfo r d (y i) (y i'))
      = ∑ τ, ∑ i, ∑ i', ∑ k, rankLaw r y τ *
        ((if (∃ j, k ≤ j ∧ y (τ j) = y i) ∧ ∃ j, k ≤ j ∧ y (τ j) = y i' then
          ((exp (r (y i)) + exp (r (y i'))) / ∑ l ∈ Ici k, exp (r (y (τ l)))) ^ 2 else 0) *
            pairInfo r d (y i) (y i')) := by
        refine sum_congr rfl fun τ _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_comm
    _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun i' _ => sum_congr rfl fun τ _ => sum_congr rfl fun k _ => ?_
        ring

-- The weight of a pair of distinct answers is one exactly when there are two answers.
private theorem pairWeight_eq_one_iff [DecidableEq Y] (r : Y → ℝ) {K : ℕ} {y : Fin K → Y}
    (hy : Function.Injective y) {i j : Fin K} (hij : i ≠ j) :
    pairWeight r y (y i) (y j) = 1 ↔ K = 2 := by
  obtain ⟨n, rfl⟩ : ∃ n, K = n + 1 := ⟨K - 1, by have := i.pos; omega⟩
  have hq0 : ∀ p, 0 < bestLaw r y p := fun p => softmax_pos _ p
  rw [pairWeight_succ, ite_eq_left ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩, chance_pair]
  have hrest := sum_rest_le r hy hij fun p =>
    pairWeight_le_one r (rest y p) (rest_injective hy p) _ _ (hy.ne hij)
  constructor
  · intro h
    by_contra hn
    -- a third answer has positive probability, so the chance of the pair is less than one
    obtain ⟨p₀, hp₀i, hp₀j⟩ : ∃ p₀, p₀ ≠ i ∧ p₀ ≠ j := by
      by_contra hno
      push Not at hno
      have hsub : (univ : Finset (Fin (n + 1))) ⊆ {i, j} := fun p _ => by
        by_cases hpi : p = i
        · simp [hpi]
        · simp [hno p hpi]
      have := card_le_card hsub
      rw [card_univ, Fintype.card_fin] at this
      have h2 := card_insert_le i ({j} : Finset (Fin (n + 1)))
      rw [card_singleton] at h2
      have : 2 ≤ n + 1 := by
        have := Fin.val_ne_of_ne hij
        omega
      omega
    have hc : bestLaw r y i + bestLaw r y j + bestLaw r y p₀ ≤ 1 := by
      rw [← sum_bestLaw r y]
      have hs : ∑ p ∈ ({i, j, p₀} : Finset (Fin (n + 1))), bestLaw r y p =
          bestLaw r y i + bestLaw r y j + bestLaw r y p₀ := by
        rw [sum_insert (by simp [hij, hp₀i.symm]), sum_pair hp₀j.symm, add_assoc]
      rw [← hs]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun p _ _ => (hq0 p).le
    have hc1 : bestLaw r y i + bestLaw r y j < 1 := by linarith [hq0 p₀]
    have hc0 : 0 < bestLaw r y i + bestLaw r y j := add_pos (hq0 i) (hq0 j)
    nlinarith
  · intro hn
    obtain rfl : n = 1 := by omega
    have hall : ∀ p : Fin 2, p = i ∨ p = j := fun p => by
      have := Fin.val_ne_of_ne hij
      have hp := p.isLt
      have hi := i.isLt
      have hj := j.isLt
      rw [Fin.ext_iff, Fin.ext_iff]
      omega
    have hzero : ∑ p, bestLaw r y p * pairWeight r (rest y p) (y i) (y j) = 0 := by
      refine sum_eq_zero fun p _ => ?_
      rcases hall p with rfl | rfl
      · rw [pairWeight_of_not_left r _ (not_exists_rest hy p), mul_zero]
      · rw [pairWeight_comm, pairWeight_of_not_left r _ (not_exists_rest hy p), mul_zero]
    have hone : bestLaw r y i + bestLaw r y j = 1 := by
      rw [← sum_bestLaw r y, ← sum_pair hij]
      congr 1
      ext p
      simp only [mem_univ, iff_true, mem_insert, mem_singleton]
      exact hall p
    rw [hzero, hone]
    norm_num

/-- **The information of a ranking in a direction $d$ is the mean over the rankings of the sum over
the stages of the information of a best-of label among the answers left, and for distinct answers it
is $\sum_{i<j} w_{ij}$ times the information of a comparison of $y_i$ and $y_j$, with weights
$w_{ij} \le 1$ that equal $1$ exactly when $K = 2$, so that a ranking teaches at most as much as one
comparison of each pair.** Let $Y$ be a set, $r : Y \to \mathbb{R}$ scores and $y_0, \dots, y_{K-1}$
answers in $Y$; write $u_i = e^{r(y_i)}$. A best-of-$K$ label chooses the answer $i$ with
probability $q_i = u_i / \sum_j u_j$. A ranking follows the Plackett–Luce law: the answer ranked
first is chosen with probability proportional to $u$, the next one in the same way among the answers
left, and so on. A comparison of two answers $a$ and $b$ is the ranking of $a$ and $b$, in which $a$
comes first with probability $s = e^{r(a)} / (e^{r(a)} + e^{r(b)})$. The information of an
observation in a direction $d : Y \to \mathbb{R}$ is the mean square of the derivative at $t = 0$ of
the log-probability of the observation at the scores $r + t d$; write $d_i = d(y_i)$. For a ranking
$\tau$, with $\tau(k)$ ranked at the position $k$, let $P(\tau)$ be its probability, and at the
stage $k$ let $q^{(k)}_j = u_{\tau(j)} / \sum_{l \ge k} u_{\tau(l)}$ for $j \ge k$ and
$m_k = \sum_{j \ge k} q^{(k)}_j d_{\tau(j)}$. Let $w_{ij}$ be the weight of the pair of answers
$y_i$ and $y_j$: the mean over the rankings of the sum, over the stages at which both are among the
answers left, of $\bigl((u_i + u_j)/\sum u\bigr)^2$, the sum running over the answers left. Let
$I_{ij}$ be the information of a comparison of $y_i$ and $y_j$. Then:

1. the information of a ranking is
   $\sum_\tau P(\tau) \sum_k \sum_{j \ge k} q^{(k)}_j (d_{\tau(j)} - m_k)^2$;
2. if the answers are distinct, it is $\sum_{i<j} w_{ij} I_{ij}$;
3. if the answers are distinct, then $w_{ij} \le 1$ for $i \ne j$, with equality exactly when
   $K = 2$;
4. if the answers are distinct, the information of a ranking is at most $\sum_{i<j} I_{ij}$.

Source: derived here. The law of the rankings by successive choices is the model of R. L. Plackett,
*The Analysis of Permutations*, Journal of the Royal Statistical Society, Series C 24, 1975 (not
read; unverified). -/
theorem information_ranking [DecidableEq Y] {K : ℕ} (r d : Y → ℝ) (y : Fin K → Y) :
    information (fun r => rankLaw r y) r d = ∑ τ, rankLaw r y τ * ∑ k : Fin K,
      ∑ j ∈ Ici k, exp (r (y (τ j))) / (∑ l ∈ Ici k, exp (r (y (τ l)))) *
        (d (y (τ j)) - ∑ l ∈ Ici k, exp (r (y (τ l))) / (∑ m ∈ Ici k, exp (r (y (τ m)))) *
          d (y (τ l))) ^ 2 ∧
    (Function.Injective y →
      information (fun r => rankLaw r y) r d = ∑ i, ∑ j ∈ Ioi i, pairWeight r y (y i) (y j) *
        information (fun r => rankLaw r ![y i, y j]) r d) ∧
    (Function.Injective y → ∀ i j, i ≠ j →
      pairWeight r y (y i) (y j) ≤ 1 ∧ (pairWeight r y (y i) (y j) = 1 ↔ K = 2)) ∧
    (Function.Injective y → information (fun r => rankLaw r y) r d ≤
      ∑ i, ∑ j ∈ Ioi i, information (fun r => rankLaw r ![y i, y j]) r d) := by
  have h2 : Function.Injective y → information (fun r => rankLaw r y) r d =
      ∑ i, ∑ j ∈ Ioi i, pairWeight r y (y i) (y j) *
        information (fun r => rankLaw r ![y i, y j]) r d := fun hy => by
    rw [information_rankLaw_pairs r d hy]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [information_pair]
    rfl
  refine ⟨by rw [information_rankLaw]; rfl, h2, fun hy i j hij =>
    ⟨pairWeight_le_one r y hy _ _ (hy.ne hij), pairWeight_eq_one_iff r hy hij⟩, fun hy => ?_⟩
  rw [h2 hy]
  refine sum_le_sum fun i _ => sum_le_sum fun j hj => ?_
  have hij : i ≠ j := (mem_Ioi.1 hj).ne
  have hI : 0 ≤ information (fun r => rankLaw r ![y i, y j]) r d := by
    rw [information_pair]
    exact pairInfo_nonneg r d (y i) (y j)
  exact mul_le_of_le_one_left hI (pairWeight_le_one r y hy _ _ (hy.ne hij))

-- At equal scores, the weight of every pair of distinct answers is `4 (K - H_K) / (K (K - 1))`.
private theorem pairWeight_equal [DecidableEq Y] (r : Y → ℝ) :
    ∀ {K : ℕ} (y : Fin K → Y), Function.Injective y → (∀ i j, r (y i) = r (y j)) →
      ∀ i j, i ≠ j → pairWeight r y (y i) (y j) = 4 * (K - harmonic K) / (K * (K - 1))
  | 0, _, _, _, i, _, _ => i.elim0
  | K + 1, y, hy, hr, i, j, hij => by
    rw [pairWeight_succ, ite_eq_left ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩, chance_pair]
    -- the first choice is uniform
    have hq : ∀ p, bestLaw r y p = 1 / (K + 1) := by
      intro p
      simp only [bestLaw, softmax]
      rw [sum_congr rfl fun l _ => by rw [hr l p], sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have := exp_pos (r (y p))
      push_cast
      field_simp
    set F := 4 * ((K : ℝ) - harmonic K) / (K * (K - 1)) with hF
    have hw : ∀ p, bestLaw r y p * pairWeight r (rest y p) (y i) (y j) =
        1 / (K + 1) * (F - (if p = i then F else 0) - (if p = j then F else 0)) := by
      intro p
      rw [hq]
      congr 1
      by_cases hpi : p = i
      · subst hpi
        rw [pairWeight_of_not_left r _ (not_exists_rest hy p), ite_eq_left rfl, ite_eq_right hij]
        ring
      by_cases hpj : p = j
      · subst hpj
        rw [pairWeight_comm, pairWeight_of_not_left r _ (not_exists_rest hy p), ite_eq_right hpi,
          ite_eq_left rfl]
        ring
      rw [ite_eq_right hpi, ite_eq_right hpj, sub_zero, sub_zero]
      obtain ⟨mi, hmi⟩ := exists_rest y (Ne.symm hpi)
      obtain ⟨mj, hmj⟩ := exists_rest y (Ne.symm hpj)
      rw [← hmi, ← hmj]
      have hm : mi ≠ mj := fun h => hij (hy (by rw [← hmi, ← hmj, h]))
      exact pairWeight_equal r (rest y p) (rest_injective hy p) (fun a b => hr _ _) mi mj hm
    rw [sum_congr rfl fun p _ => hw p, ← mul_sum, sum_sub_distrib, sum_sub_distrib, sum_ite_eq',
      sum_ite_eq', sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hq, hq]
    simp only [mem_univ, ↓reduceIte]
    rw [harmonic_succ]
    push_cast
    rcases Nat.lt_or_ge K 2 with hK | hK
    · obtain rfl : K = 1 := by
        have := Fin.val_ne_of_ne hij
        have := i.isLt
        have := j.isLt
        omega
      rw [hF]
      norm_num [harmonic_succ]
    · have hK0 : (K : ℝ) ≠ 0 := by
        have : (2 : ℝ) ≤ K := by exact_mod_cast hK
        linarith
      have hK1 : (K : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ K := by exact_mod_cast hK
        linarith
      have hK2 : (K : ℝ) + 1 ≠ 0 := by positivity
      rw [hF, show (K : ℝ) + 1 - 1 = K by ring]
      field_simp
      ring

/-- **At equal scores of $K$ distinct answers, every pair of answers has the weight
$4(K - H_K)/(K(K - 1))$ in a ranking, with $H_K = 1 + 1/2 + \dots + 1/K$, and the information of a
ranking in a direction $d$ is $(K - H_K)/(K - 1) \sum_i (d_i - \bar d)^2$, where $\bar d$ is the
mean of the $d_i$.** Let $Y$ be a set, $r : Y \to \mathbb{R}$ scores and $y_0, \dots, y_{K-1}$
answers in $Y$; write $u_i = e^{r(y_i)}$. A best-of-$K$ label chooses the answer $i$ with
probability $q_i = u_i / \sum_j u_j$. A ranking follows the Plackett–Luce law: the answer ranked
first is chosen with probability proportional to $u$, the next one in the same way among the answers
left, and so on. A comparison of two answers $a$ and $b$ is the ranking of $a$ and $b$, in which $a$
comes first with probability $s = e^{r(a)} / (e^{r(a)} + e^{r(b)})$. The information of an
observation in a direction $d : Y \to \mathbb{R}$ is the mean square of the derivative at $t = 0$ of
the log-probability of the observation at the scores $r + t d$; write $d_i = d(y_i)$. Let the
answers be distinct with equal scores, and let $w_{ij}$ be the weight of the pair of answers $y_i$
and $y_j$ in a ranking: the mean over the rankings of the sum, over the stages at which both are
among the answers left, of $\bigl((u_i + u_j)/\sum u\bigr)^2$, the sum running over the answers
left. Then:

1. $w_{ij} = 4(K - H_K)/(K(K - 1))$ for all $i \ne j$;
2. the information of a ranking is $(K - H_K)/(K - 1) \sum_i (d_i - \bar d)^2$, which is $0$ for
   $K \le 1$.

Source: derived here. The law of the rankings by successive choices is the model of R. L. Plackett,
*The Analysis of Permutations*, Journal of the Royal Statistical Society, Series C 24, 1975 (not
read; unverified). -/
theorem information_equal_scores [DecidableEq Y] {K : ℕ} (r d : Y → ℝ) (y : Fin K → Y)
    (hy : Function.Injective y) (hr : ∀ i j, r (y i) = r (y j)) :
    (∀ i j, i ≠ j → pairWeight r y (y i) (y j) = 4 * (K - harmonic K) / (K * (K - 1))) ∧
    information (fun r => rankLaw r y) r d =
      (K - harmonic K) / (K - 1) * ∑ i, (d (y i) - (∑ j, d (y j)) / K) ^ 2 := by
  refine ⟨fun i j hij => pairWeight_equal r y hy hr i j hij, ?_⟩
  rw [information_rankLaw_pairs r d hy]
  -- at equal scores the information of a comparison is a quarter of the squared difference
  have hpair : ∀ i j, pairWeight r y (y i) (y j) * pairInfo r d (y i) (y j) =
      (if i = j then pairWeight r y (y i) (y j) else 4 * (K - harmonic K) / (K * (K - 1))) *
        ((d (y i) - d (y j)) ^ 2 / 4) := by
    intro i j
    have hpi : pairInfo r d (y i) (y j) = (d (y i) - d (y j)) ^ 2 / 4 := by
      have ha := exp_pos (r (y i))
      rw [pairInfo, hr j i]
      field_simp
      ring
    rw [hpi]
    split_ifs with h
    · rfl
    · rw [pairWeight_equal r y hy hr i j h]
  simp only [hpair]
  rw [sum_Ioi_eq_half _ fun i j => by
    by_cases h : i = j
    · subst h; rfl
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]; ring]
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, mul_zero,
    sum_const_zero, sub_zero]
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  have hoff : ∀ i j, (if i = j then pairWeight r y (y i) (y j) else
      4 * (K - harmonic K) / (K * (K - 1))) * ((d (y i) - d (y j)) ^ 2 / 4) =
      4 * (K - harmonic K) / (K * (K - 1)) * ((d (y i) - d (y j)) ^ 2 / 4) := by
    intro i j
    split_ifs with h
    · subst h; simp
    · rfl
  simp only [hoff, ← mul_sum]
  have e1 : ∀ i j, (d (y i) - d (y j)) ^ 2 / 4 =
      d (y i) ^ 2 / 4 + d (y j) ^ 2 / 4 - 2 * (d (y i) * d (y j)) / 4 := fun i j => by ring
  have e2 : ∀ i, (d (y i) - (∑ j, d (y j)) / K) ^ 2 =
      d (y i) ^ 2 - 2 * ((∑ j, d (y j)) / K) * d (y i) + ((∑ j, d (y j)) / K) ^ 2 :=
    fun i => by ring
  simp only [e1, e2, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← sum_div, ← mul_sum, ← sum_mul]
  field_simp
  ring

end Cslib.MachineLearning.InformationInRankings
