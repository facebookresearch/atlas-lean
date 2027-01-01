/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Discriminative.LogisticRegression
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.Convex.Strict
import MathlibExt.Analysis.SpecialFunctions.Softplus
import MathlibExt.LinearAlgebra.Matrix.ColumnRowFactorization
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic

/-!
# Skip-gram with negative sampling: the best scores and the dimension of embeddings that reach them

Skip-gram with negative sampling learns a score $x(w, c)$ for each word $w$ and context $c$ from
counts $n(w, c) \ge 0$ with positive marginals $n(w)$ and $n(c)$ and total $D$, by maximizing
$L(x) = \sum_{w, c} [n(w, c) \log \sigma(x_{wc}) + k\, n(w)\, n(c)\, D^{-1} \log \sigma(-x_{wc})]$
for $k > 0$, $\sigma$ being the logistic function. Each term $a \log \sigma(y) + b \log \sigma(-y)$
with $b > 0$ has the unique maximizer $\log(a/b)$ when $a > 0$; when $a = 0$ it is negative
everywhere and tends to $0$ at $-\infty$, and so it has none. So $L$ has a maximizer over the real
score matrices exactly when every count is positive, and it is then the pointwise mutual information
$\log(n(w, c) D/(n(w) n(c)))$ minus $\log k$. Embeddings of dimension $d$, with scores
$\langle v_w, u_c \rangle$, reach this maximum exactly when that matrix has rank at most $d$.

* `objective`, `shiftedPMI`: the objective and the pointwise mutual information minus $\log k$.
* `term_spec`, `term_zero`: one term, with $a > 0$ and with $a = 0$.
* `exists_isMax_iff`: for nonnegative counts, positive marginals and $k>0$, a maximizer exists
  exactly when every count is positive.
* `isMax_iff`: for positive counts and $k>0$, the unique score maximizer is the shifted pointwise
  mutual information.
* `exists_embedding_iff`: for positive counts and $k>0$, dimension-$d$ embeddings reach the maximum
  over all score matrices exactly when that matrix has rank at most $d$.

**Reading.** With two words, two contexts, the counts $2, 1$ on the first row and $1, 2$ on the
second and $k = 1$, the maximizer has the entries $\log(4/3)$ and $\log(2/3)$ and rank $2$, so
embeddings of dimension $1$ do not reach the maximum; with a zero count and positive marginals no
maximizer exists (tests).

## References

* T. Mikolov, I. Sutskever, K. Chen, G. Corrado and J. Dean, *Distributed representations of words
  and phrases and their compositionality*, Advances in Neural Information Processing Systems 26
  (2013).
* O. Levy and Y. Goldberg, *Neural word embedding as implicit matrix factorization*, Advances in
  Neural Information Processing Systems 27 (2014).
-/

@[expose] public section

namespace Cslib.MachineLearning.SkipGram

open Real Filter Topology Matrix Finset
open Cslib.MachineLearning.LogisticRegression

variable {W C : Type*} [Fintype W] [Fintype C]

/-- **The skip-gram objective with negative sampling.** For finite sets of words and contexts with
counts $n(w, c) \ge 0$, marginals $n(w) = \sum_c n(w, c)$ and $n(c) = \sum_w n(w, c)$ and total $D$,
and $k > 0$, the skip-gram objective with negative sampling of a real score matrix $x$ is

$$L(x) = \sum_{w, c} [n(w, c) \log \sigma(x_{wc}) + k n(w) n(c) D^{-1} \log \sigma(-x_{wc})],$$

with $\sigma$ the logistic function, so that $-\log \sigma(t)$ and $-\log \sigma(-t)$ are the
log-losses of the score $t$ for the labels true and false. A marginal $0$ gives summands $0$, since
its counts are $0$; when the total $D$ is $0$, the convention $t/0 = 0$ gives $0$.

Source: in substance, the objective of T. Mikolov, I. Sutskever, K. Chen, G. Corrado and J. Dean,
*Distributed representations of words and phrases and their compositionality*, Advances in Neural
Information Processing Systems 26 (2013), in its expected form. -/
noncomputable def objective (k : ℝ) (n : W → C → ℝ) (x : Matrix W C ℝ) : ℝ :=
  -∑ w, ∑ c, (n w c * logLoss true (x w c) +
    k * (∑ c', n w c') * (∑ w', n w' c) / (∑ w', ∑ c', n w' c') * logLoss false (x w c))

/-- **The pointwise mutual information minus $\log k$.** For finite sets of words and contexts with
counts $n(w, c)$, marginals $n(w)$ and $n(c)$, total $D$ and $k > 0$, the matrix
$\log(n(w, c) D/(n(w) n(c))) - \log k$, with the conventions $\log 0 = 0$ and $t/0 = 0$.

Source: in substance, the shifted matrix of O. Levy and Y. Goldberg, *Neural word embedding as
implicit matrix factorization*, Advances in Neural Information Processing Systems 27 (2014). -/
noncomputable def shiftedPMI (k : ℝ) (n : W → C → ℝ) : Matrix W C ℝ :=
  Matrix.of fun w c =>
    log (n w c * (∑ w', ∑ c', n w' c') / ((∑ c', n w c') * (∑ w', n w' c))) - log k

-- The term with the label `true` is the softplus of the opposite score.
private lemma logLoss_true (y : ℝ) : logLoss true y = softplus (-y) := by
  rw [softplus_neg]; simp [logLoss, ind]

-- The term with the label `false` is the softplus of the score.
private lemma logLoss_false (y : ℝ) : logLoss false y = softplus y := by
  simp [logLoss, ind]

-- The softplus function is positive.
private lemma softplus_pos (y : ℝ) : 0 < softplus y := by
  unfold softplus
  exact Real.log_pos (by linarith [exp_pos y])

-- The softplus function is strictly increasing.
private lemma softplus_strictMono : StrictMono softplus := fun y z h => by
  unfold softplus
  exact Real.log_lt_log (by positivity) (by linarith [exp_lt_exp.2 h])

/-- **For $a > 0$ and $b > 0$, the function $y \mapsto a \log \sigma(y) + b \log \sigma(-y)$ is
strictly concave and has the unique maximizer $\log(a/b)$.** Here $\sigma$ is the logistic function,
so that $-\log \sigma(y)$ is the log-loss of the score $y$ for the label true and $-\log \sigma(-y)$
the log-loss for the label false. For all reals $a > 0$ and $b > 0$, the function is strictly
concave on $\mathbb{R}$, and a real $x$ maximizes it if and only if $x = \log(a/b)$.

Source: in substance, O. Levy and Y. Goldberg, *Neural word embedding as implicit matrix
factorization*, Advances in Neural Information Processing Systems 27 (2014); derived here: this
statement. -/
theorem term_spec {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    StrictConcaveOn ℝ Set.univ (fun y => -(a * logLoss true y + b * logLoss false y)) ∧
      ∀ x, (∀ y, -(a * logLoss true y + b * logLoss false y) ≤
        -(a * logLoss true x + b * logLoss false x)) ↔ x = log (a / b) := by
  simp only [logLoss_true, logLoss_false]
  refine ⟨?_, fun x => ⟨fun h => ?_, fun h y => ?_⟩⟩
  · -- the derivative `(a + b) σ(y) - a` is strictly increasing
    have hd : ∀ y, HasDerivAt (fun y => a * softplus (-y) + b * softplus y)
        (a * (sigmoid (-y) * -1) + b * sigmoid y) y := fun y =>
      (((hasDerivAt_softplus (-y)).comp y (hasDerivAt_neg y)).const_mul a).add
        ((hasDerivAt_softplus y).const_mul b)
    have hconv : StrictConvexOn ℝ Set.univ (fun y => a * softplus (-y) + b * softplus y) := by
      refine StrictMonoOn.strictConvexOn_of_deriv convex_univ ?_ ?_
      · exact (continuous_iff_continuousAt.2 fun y => (hd y).continuousAt).continuousOn
      · intro y _ z _ hyz
        rw [(hd y).deriv, (hd z).deriv, sigmoid_neg, sigmoid_neg]
        have := sigmoid_lt hyz
        nlinarith
    exact hconv.neg
  · by_contra hne
    have := mul_softplus_neg_add_mul_softplus_lt_of_ne_log_div ha hb hne
    linarith [h (log (a / b))]
  · subst h
    rcases eq_or_ne y (log (a / b)) with rfl | hne
    · exact le_rfl
    · have := mul_softplus_neg_add_mul_softplus_lt_of_ne_log_div ha hb hne
      linarith

/-- **For $b > 0$, the function $y \mapsto b \log \sigma(-y)$ is negative everywhere and tends to
$0$ at $-\infty$.** Here $\sigma$ is the logistic function and $-\log \sigma(-y)$ is the log-loss of
the score $y$ for the label false. For every real $b > 0$, $b \log \sigma(-y) < 0$ for every real
$y$, and $b \log \sigma(-y) \to 0$ as $y \to -\infty$.

Source: derived here. -/
theorem term_zero {b : ℝ} (hb : 0 < b) :
    (∀ y, -(b * logLoss false y) < 0) ∧ Tendsto (fun y => -(b * logLoss false y)) atBot (𝓝 0) := by
  simp only [logLoss_false]
  refine ⟨fun y => by nlinarith [softplus_pos y], ?_⟩
  have h : Tendsto softplus atBot (𝓝 0) := by
    have h1 : Tendsto (fun y => 1 + exp y) atBot (𝓝 (1 + 0)) :=
      tendsto_exp_atBot.const_add 1
    have h2 := ((continuousAt_log (by norm_num : (1 + 0 : ℝ) ≠ 0)).tendsto).comp h1
    simp only [Function.comp_def, add_zero, log_one] at h2
    exact h2
  simpa using (h.const_mul b).neg

-- The objective as a sum of separate terms, one for each pair.
private lemma objective_eq (k : ℝ) (n : W → C → ℝ) (x : Matrix W C ℝ) :
    objective k n x = ∑ w, ∑ c, -(n w c * logLoss true (x w c) +
      k * (∑ c', n w c') * (∑ w', n w' c) / (∑ w', ∑ c', n w' c') * logLoss false (x w c)) := by
  simp only [objective, Finset.sum_neg_distrib]

-- Raising one term of the objective raises the objective.
private lemma exists_lt_objective (k : ℝ) (n : W → C → ℝ) (x : Matrix W C ℝ) (w₀ : W) (c₀ : C)
    (v : ℝ) [DecidableEq W] [DecidableEq C]
    (hv : -(n w₀ c₀ * logLoss true (x w₀ c₀) + k * (∑ c', n w₀ c') * (∑ w', n w' c₀) /
        (∑ w', ∑ c', n w' c') * logLoss false (x w₀ c₀)) <
      -(n w₀ c₀ * logLoss true v + k * (∑ c', n w₀ c') * (∑ w', n w' c₀) /
        (∑ w', ∑ c', n w' c') * logLoss false v)) :
    objective k n x <
      objective k n (Matrix.of fun w c => if w = w₀ ∧ c = c₀ then v else x w c) := by
  set G : W → C → ℝ → ℝ := fun w c y => -(n w c * logLoss true y + k * (∑ c', n w c') *
    (∑ w', n w' c) / (∑ w', ∑ c', n w' c') * logLoss false y) with hG
  rw [objective_eq, objective_eq, ← sub_pos, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single w₀]
  · rw [← Finset.sum_sub_distrib, Finset.sum_eq_single c₀]
    · simp only [Matrix.of_apply, and_self, ite_true]
      exact sub_pos.2 hv
    · intro c _ hc
      simp [Matrix.of_apply, hc]
    · simp
  · intro w _ hw
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun c _ => ?_
    simp [Matrix.of_apply, hw]
  · simp

-- With positive counts, each pair has a positive weight on its second term.
private lemma weight_pos {k : ℝ} (hk : 0 < k) {n : W → C → ℝ}
    (hw : ∀ w, 0 < ∑ c, n w c) (hc : ∀ c, 0 < ∑ w, n w c) (w : W) (c : C) :
    0 < k * (∑ c', n w c') * (∑ w', n w' c) / (∑ w', ∑ c', n w' c') := by
  have hD : 0 < ∑ w', ∑ c', n w' c' :=
    Finset.sum_pos (fun w' _ => hw w') ⟨w, Finset.mem_univ _⟩
  have := hw w; have := hc c
  positivity

-- With positive counts, the shifted mutual information is the log-ratio of the two weights.
private lemma shiftedPMI_eq {k : ℝ} (hk : 0 < k) {n : W → C → ℝ} (hn : ∀ w c, 0 < n w c)
    (w : W) (c : C) :
    shiftedPMI k n w c =
      log (n w c / (k * (∑ c', n w c') * (∑ w', n w' c) / (∑ w', ∑ c', n w' c'))) := by
  have hw : 0 < ∑ c', n w c' := Finset.sum_pos (fun c' _ => hn w c') ⟨c, Finset.mem_univ _⟩
  have hc : 0 < ∑ w', n w' c := Finset.sum_pos (fun w' _ => hn w' c) ⟨w, Finset.mem_univ _⟩
  have hD : 0 < ∑ w', ∑ c', n w' c' := Finset.sum_pos
    (fun w' _ => Finset.sum_pos (fun c' _ => hn w' c') ⟨c, Finset.mem_univ _⟩)
    ⟨w, Finset.mem_univ _⟩
  have hnwc := hn w c
  simp only [shiftedPMI, Matrix.of_apply]
  rw [← log_div (by positivity) hk.ne']
  congr 1
  field_simp

/-- **For finite word and context sets, positive counts and $k>0$, the unique score maximizer of
skip-gram with negative sampling is the pointwise mutual information minus $\log k$.** For finite
sets of words and contexts with counts $n(w, c) \ge 0$, marginals $n(w) = \sum_c n(w, c)$ and
$n(c) = \sum_w n(w, c)$ and total $D$, and $k > 0$, the skip-gram objective with negative sampling
of a real score matrix $x$ is

$$L(x) = \sum_{w, c} [n(w, c) \log \sigma(x_{wc}) + k n(w) n(c) D^{-1} \log \sigma(-x_{wc})],$$

with $\sigma$ the logistic function. If every count $n(w, c)$ is positive, a real score matrix $x$
maximizes $L$ over the real score matrices if and only if
$x(w, c) = \log(n(w, c) D/(n(w) n(c))) - \log k$ for every word $w$ and every context $c$.

Source: in substance, O. Levy and Y. Goldberg, *Neural word embedding as implicit matrix
factorization*, Advances in Neural Information Processing Systems 27 (2014); derived here: this
statement. -/
theorem isMax_iff {k : ℝ} (hk : 0 < k) {n : W → C → ℝ} (hn : ∀ w c, 0 < n w c)
    (x : Matrix W C ℝ) :
    (∀ y, objective k n y ≤ objective k n x) ↔ x = shiftedPMI k n := by
  classical
  have hb : ∀ w c, 0 < k * (∑ c', n w c') * (∑ w', n w' c) / (∑ w', ∑ c', n w' c') :=
    fun w c => weight_pos hk
      (fun w => Finset.sum_pos (fun c' _ => hn w c') ⟨c, Finset.mem_univ _⟩)
      (fun c => Finset.sum_pos (fun w' _ => hn w' c) ⟨w, Finset.mem_univ _⟩) w c
  constructor
  · intro hmax
    ext w c
    rw [shiftedPMI_eq hk hn]
    refine ((term_spec (hn w c) (hb w c)).2 (x w c)).1 fun v => ?_
    by_contra hlt
    exact (exists_lt_objective k n x w c v (lt_of_not_ge hlt)).not_ge (hmax _)
  · rintro rfl y
    rw [objective_eq, objective_eq]
    refine Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun c _ => ?_
    exact ((term_spec (hn w c) (hb w c)).2 _).2 (shiftedPMI_eq hk hn w c) (y w c)

/-- **For finite word and context sets, $k>0$, nonnegative counts and positive marginals, a finite
score maximizer exists exactly when every count is positive.** For finite sets of words and contexts
with counts $n(w, c) \ge 0$, marginals $n(w) = \sum_c n(w, c)$ and $n(c) = \sum_w n(w, c)$ and total
$D$, and $k > 0$, the skip-gram objective with negative sampling of a real score matrix $x$ is

$$L(x) = \sum_{w, c} [n(w, c) \log \sigma(x_{wc}) + k n(w) n(c) D^{-1} \log \sigma(-x_{wc})],$$

with $\sigma$ the logistic function. If every count is nonnegative and every marginal $n(w)$ and
$n(c)$ is positive, then $L$ has a maximizer over the real score matrices if and only if
$n(w, c) > 0$ for every word $w$ and every context $c$.

Source: in substance, O. Levy and Y. Goldberg, *Neural word embedding as implicit matrix
factorization*, Advances in Neural Information Processing Systems 27 (2014); derived here: the case
of zero counts. -/
theorem exists_isMax_iff {k : ℝ} (hk : 0 < k) {n : W → C → ℝ} (hn : ∀ w c, 0 ≤ n w c)
    (hw : ∀ w, 0 < ∑ c, n w c) (hc : ∀ c, 0 < ∑ w, n w c) :
    (∃ x, ∀ y, objective k n y ≤ objective k n x) ↔ ∀ w c, 0 < n w c := by
  classical
  constructor
  · rintro ⟨x, hx⟩
    by_contra hne
    push Not at hne
    obtain ⟨w₀, c₀, h0⟩ := hne
    have h0' : n w₀ c₀ = 0 := le_antisymm h0 (hn w₀ c₀)
    have hb := weight_pos hk hw hc w₀ c₀
    refine (exists_lt_objective k n x w₀ c₀ (x w₀ c₀ - 1) ?_).not_ge (hx _)
    rw [h0', zero_mul, zero_mul, zero_add, zero_add, logLoss_false, logLoss_false]
    have := softplus_strictMono (show x w₀ c₀ - 1 < x w₀ c₀ by linarith)
    nlinarith
  · intro hpos
    exact ⟨shiftedPMI k n, (isMax_iff hk hpos _).2 rfl⟩

omit [Fintype W] [Fintype C] in
-- A product through `Fin r` is a product through `Fin d` for `r ≤ d`.
private lemma exists_mul_transpose_eq {r d : ℕ} (h : r ≤ d) (A : Matrix W (Fin r) ℝ)
    (B : Matrix (Fin r) C ℝ) :
    ∃ (V : Matrix W (Fin d) ℝ) (U : Matrix C (Fin d) ℝ), V * Uᵀ = A * B := by
  classical
  refine ⟨Matrix.of fun w i => if hi : (i : ℕ) < r then A w ⟨i, hi⟩ else 0,
    Matrix.of fun c i => if hi : (i : ℕ) < r then B ⟨i, hi⟩ c else 0, ?_⟩
  ext w c
  rw [Matrix.mul_apply, Matrix.mul_apply]
  let F : Fin d → ℝ := fun i =>
    (if hi : (i : ℕ) < r then A w ⟨i, hi⟩ else 0) * (if hi : (i : ℕ) < r then B ⟨i, hi⟩ c else 0)
  have hzero : ∀ i ∈ (univ : Finset (Fin d)), i ∉ univ.map (Fin.castLEEmb h) → F i = 0 := by
    intro i _ hi
    have : ¬ (i : ℕ) < r := fun hlt => hi (mem_map.2 ⟨⟨i, hlt⟩, mem_univ _, Fin.ext rfl⟩)
    simp [F, this]
  calc ∑ i : Fin d, (Matrix.of fun w i => if hi : (i : ℕ) < r then A w ⟨i, hi⟩ else 0) w i *
        (Matrix.of fun c i => if hi : (i : ℕ) < r then B ⟨i, hi⟩ c else 0)ᵀ i c
      = ∑ i : Fin d, F i := rfl
    _ = ∑ i ∈ univ.map (Fin.castLEEmb h), F i := (sum_subset (subset_univ _) hzero).symm
    _ = ∑ j : Fin r, A w j * B j c := by
        rw [sum_map]
        refine sum_congr rfl fun j _ => ?_
        simp [F, j.2]

/-- **For finite word and context sets, positive counts and $k > 0$, embeddings of dimension $d$
reach the maximum over all score matrices exactly when the matrix of pointwise mutual information
minus $\log k$ has rank at most $d$.** For finite sets of words and contexts with counts
$n(w, c) \ge 0$, marginals $n(w) = \sum_c n(w, c)$ and $n(c) = \sum_w n(w, c)$ and total $D$, and
$k > 0$, the skip-gram objective with negative sampling of a real score matrix $x$ is

$$L(x) = \sum_{w, c} [n(w, c) \log \sigma(x_{wc}) + k n(w) n(c) D^{-1} \log \sigma(-x_{wc})],$$

with $\sigma$ the logistic function. If every count $n(w, c)$ is positive, then for every natural
number $d$, some vectors $v_w$ and $u_c$ in $\mathbb{R}^d$ make the scores
$x(w, c) = \langle v_w, u_c \rangle$ a maximizer of $L$ over the real score matrices if and only if
the matrix $\log(n(w, c) D/(n(w) n(c))) - \log k$ has rank at most $d$ over the reals.

Source: in substance, O. Levy and Y. Goldberg, *Neural word embedding as implicit matrix
factorization*, Advances in Neural Information Processing Systems 27 (2014); derived here: this
statement. -/
theorem exists_embedding_iff {k : ℝ} (hk : 0 < k) {n : W → C → ℝ} (hn : ∀ w c, 0 < n w c)
    (d : ℕ) :
    (∃ (V : Matrix W (Fin d) ℝ) (U : Matrix C (Fin d) ℝ),
      ∀ y, objective k n y ≤ objective k n (V * Uᵀ)) ↔ (shiftedPMI k n).rank ≤ d := by
  constructor
  · rintro ⟨V, U, h⟩
    rw [← (isMax_iff hk hn _).1 h]
    exact (rank_mul_le_left _ _).trans ((rank_le_card_width V).trans (Fintype.card_fin d).le)
  · intro hrank
    obtain ⟨A, B, hAB⟩ := Matrix.exists_eq_mul_of_rank (shiftedPMI k n)
    obtain ⟨V, U, hVU⟩ := exists_mul_transpose_eq hrank A B
    exact ⟨V, U, (isMax_iff hk hn _).2 (hVU.trans hAB.symm)⟩

end Cslib.MachineLearning.SkipGram
