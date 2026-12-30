/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.LogSumExp
public import Mathlib.LinearAlgebra.Matrix.Rank
import MathlibExt.LinearAlgebra.Matrix.ColumnRowFactorization
import Mathlib.Tactic

/-!
# The softmax bottleneck: the rank of the log-odds is the width a softmax layer needs

A softmax layer without bias gives each context $c$ the law on a finite set of tokens with
$P(c, w) = e^{\langle h_c, e_w\rangle}/\sum_v e^{\langle h_c, e_v\rangle}$, for hidden vectors
$h_c \in \mathbb{R}^d$ of the contexts and embeddings $e_w \in \mathbb{R}^d$ of the tokens. A table
of laws with positive entries is the output of such a layer of width $d$ exactly when its log-odds
against one token, $\log P(c, w) - \log P(c, w_0)$, form a matrix of rank at most $d$. So the
log-probabilities of a layer of width $d$ form a matrix of rank at most $d + 1$. Over $C$ contexts
and $V \ge 1$ tokens, the width $\min(C, V - 1)$ suffices for every table with positive entries, and
every smaller width fails for some table with positive entries.

* `softmaxLayer`: the laws given by a softmax layer without bias.
* `exists_softmaxLayer_eq_iff`: a table with positive entries is the output of a layer of width $d$
  exactly when its log-odds against one token have rank at most $d$.
* `rank_log_softmaxLayer_le`: the log-probabilities of a layer of width $d$ have rank at most
  $d + 1$.
* `exists_softmaxLayer_eq_of_min_le`: over $C$ contexts and $V \ge 1$ tokens, the width
  $\min(C, V - 1)$ suffices for every table with positive entries.
* `exists_forall_softmaxLayer_ne`: every width below $\min(C, V - 1)$ fails for some table with
  positive entries.

**Reading.** With two contexts and three tokens, the table in which each context gives its own token
the probability $1/2$ and the other two $1/4$ each has log-odds of rank $2$ against the third token,
so no layer of width $1$ gives it (tests).

## References

* Z. Yang, Z. Dai, R. Salakhutdinov and W. W. Cohen, *Breaking the softmax bottleneck: a high-rank
  RNN language model*, International Conference on Learning Representations (2018).
-/

@[expose] public section

namespace Cslib.MachineLearning.SoftmaxBottleneck

open Real Matrix Finset

variable {ι κ : Type*} [Fintype κ]

/-- **The laws given by a softmax layer without bias:
$P(c, w) = e^{\langle h_c, e_w\rangle}/\sum_v e^{\langle h_c, e_v\rangle}$.** For a set of contexts,
a finite set of tokens, a matrix $H$ whose row $h_c \in \mathbb{R}^d$ is the hidden vector of the
context $c$ and a matrix $E$ whose row $e_w \in \mathbb{R}^d$ is the embedding of the token $w$, the
matrix whose row $c$ is the softmax of the logits $\langle h_c, e_w\rangle$, $w$ ranging over the
tokens, with no bias added to the logits. Each row is a law with positive entries when there is at
least one token.

Source: in substance, the softmax output layer of the language models of Z. Yang, Z. Dai, R.
Salakhutdinov and W. W. Cohen, *Breaking the softmax bottleneck: a high-rank RNN language model*,
International Conference on Learning Representations (2018), here without bias. -/
noncomputable def softmaxLayer {d : ℕ} (H : Matrix ι (Fin d) ℝ) (E : Matrix κ (Fin d) ℝ) :
    Matrix ι κ ℝ :=
  Matrix.of fun c w => softmax ((H * Eᵀ) c) w

omit [Fintype κ] in
-- A product through `Fin r` is a product through `Fin d` for `r ≤ d`.
private lemma exists_mul_transpose_eq {r d : ℕ} (h : r ≤ d) (C : Matrix ι (Fin r) ℝ)
    (R : Matrix (Fin r) κ ℝ) :
    ∃ (H : Matrix ι (Fin d) ℝ) (E : Matrix κ (Fin d) ℝ), H * Eᵀ = C * R := by
  classical
  refine ⟨Matrix.of fun c i => if hi : (i : ℕ) < r then C c ⟨i, hi⟩ else 0,
    Matrix.of fun w i => if hi : (i : ℕ) < r then R ⟨i, hi⟩ w else 0, ?_⟩
  ext c w
  rw [Matrix.mul_apply, Matrix.mul_apply]
  let F : Fin d → ℝ := fun i =>
    (if hi : (i : ℕ) < r then C c ⟨i, hi⟩ else 0) * (if hi : (i : ℕ) < r then R ⟨i, hi⟩ w else 0)
  have hsub : (univ.map (Fin.castLEEmb h) : Finset (Fin d)) ⊆ univ := subset_univ _
  have hzero : ∀ i ∈ (univ : Finset (Fin d)), i ∉ univ.map (Fin.castLEEmb h) → F i = 0 := by
    intro i _ hi
    have : ¬ (i : ℕ) < r := fun hlt => hi (mem_map.2 ⟨⟨i, hlt⟩, mem_univ _, Fin.ext rfl⟩)
    simp [F, this]
  calc ∑ i : Fin d, (Matrix.of fun c i => if hi : (i : ℕ) < r then C c ⟨i, hi⟩ else 0) c i *
        (Matrix.of fun w i => if hi : (i : ℕ) < r then R ⟨i, hi⟩ w else 0)ᵀ i w
      = ∑ i : Fin d, F i := rfl
    _ = ∑ i ∈ univ.map (Fin.castLEEmb h), F i := (sum_subset hsub hzero).symm
    _ = ∑ j : Fin r, C c j * R j w := by
        rw [sum_map]
        refine sum_congr rfl fun j _ => ?_
        simp [F, j.2]

-- A matrix of rank at most `d` is a product through `Fin d`.
private lemma exists_eq_mul_of_rank_le {d : ℕ} (L : Matrix ι κ ℝ) (h : L.rank ≤ d) :
    ∃ (H : Matrix ι (Fin d) ℝ) (E : Matrix κ (Fin d) ℝ), H * Eᵀ = L := by
  obtain ⟨C, R, hCR⟩ := Matrix.exists_eq_mul_of_rank L
  obtain ⟨H, E, hHE⟩ := exists_mul_transpose_eq h C R
  exact ⟨H, E, hHE.trans hCR.symm⟩

-- The log-odds of a softmax layer.
private lemma logOdds_softmaxLayer {d : ℕ} (H : Matrix ι (Fin d) ℝ) (E : Matrix κ (Fin d) ℝ)
    (c : ι) (w w₀ : κ) :
    log (softmaxLayer H E c w) - log (softmaxLayer H E c w₀) = (H * Eᵀ) c w - (H * Eᵀ) c w₀ := by
  have : Nonempty κ := ⟨w₀⟩
  simp only [softmaxLayer, of_apply, log_softmax]
  ring

/-- **A table of laws with positive entries over a finite set of tokens is the output of a softmax
layer without bias of width $d$ exactly when its log-odds against one token form a matrix of rank at
most $d$.** A softmax layer without bias gives each context $c$ the law on a finite set of tokens
with $P(c, w) = e^{\langle h_c, e_w\rangle}/\sum_v e^{\langle h_c, e_v\rangle}$, for a hidden vector
$h_c \in \mathbb{R}^d$ of the context and an embedding $e_w \in \mathbb{R}^d$ of each token; no bias
is added to the logits $\langle h_c, e_w\rangle$, and $d$ is the width of the layer. Let $P$ be a
matrix over contexts and a finite set of tokens with positive entries and rows summing to $1$, let
$w_0$ be a token and $d$ a natural number. Some hidden vectors and embeddings of width $d$ give the
table $P$ if and only if the matrix $L(c, w) = \log P(c, w) - \log P(c, w_0)$ has rank at most $d$,
the rank over the reals.

Source: derived here; in substance, the argument by rank of Z. Yang, Z. Dai, R. Salakhutdinov and W.
W. Cohen, *Breaking the softmax bottleneck: a high-rank RNN language model*, International
Conference on Learning Representations (2018). -/
theorem exists_softmaxLayer_eq_iff (d : ℕ) {P : Matrix ι κ ℝ} (hpos : ∀ c w, 0 < P c w)
    (hsum : ∀ c, ∑ w, P c w = 1) (w₀ : κ) :
    (∃ (H : Matrix ι (Fin d) ℝ) (E : Matrix κ (Fin d) ℝ), softmaxLayer H E = P) ↔
      (Matrix.of fun c w => log (P c w) - log (P c w₀)).rank ≤ d := by
  have : Nonempty κ := ⟨w₀⟩
  constructor
  · rintro ⟨H, E, rfl⟩
    have hL : (Matrix.of fun c w => log (softmaxLayer H E c w) - log (softmaxLayer H E c w₀)) =
        H * Matrix.of fun i w => E w i - E w₀ i := by
      ext c w
      rw [of_apply, logOdds_softmaxLayer, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply,
        ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by simp [transpose_apply]; ring
    rw [hL]
    exact (rank_mul_le_left _ _).trans ((rank_le_card_width H).trans (Fintype.card_fin d).le)
  · intro hrank
    obtain ⟨H, E, hHE⟩ := exists_eq_mul_of_rank_le _ hrank
    refine ⟨H, E, ?_⟩
    ext c w
    simp only [softmaxLayer, of_apply, hHE]
    show softmax (fun v => log (P c v) - log (P c w₀)) w = P c w
    have h1 : softmax (fun v => log (P c v) + -log (P c w₀)) w = softmax (fun v => log (P c v)) w :=
      softmax_add_const _ _ _
    rw [show (fun v => log (P c v) - log (P c w₀)) = fun v => log (P c v) + -log (P c w₀) from
      funext fun v => sub_eq_add_neg _ _, h1, softmax]
    simp only [exp_log (hpos c _), hsum c, div_one]

/-- **The log-probabilities of a softmax layer without bias of width $d$ form a matrix of rank at
most $d + 1$.** A softmax layer without bias gives each context $c$ the law on a finite set of
tokens with $P(c, w) = e^{\langle h_c, e_w\rangle}/\sum_v e^{\langle h_c, e_v\rangle}$, for a hidden
vector $h_c \in \mathbb{R}^d$ of the context and an embedding $e_w \in \mathbb{R}^d$ of each token;
no bias is added to the logits $\langle h_c, e_w\rangle$, and $d$ is the width of the layer. For all
hidden vectors and embeddings of width $d$, the matrix $(\log P(c, w))_{c, w}$ has rank at most
$d + 1$, the rank over the reals.

Source: in substance, the bound of Z. Yang, Z. Dai, R. Salakhutdinov and W. W. Cohen, *Breaking the
softmax bottleneck: a high-rank RNN language model*, International Conference on Learning
Representations (2018), for a layer without bias. -/
theorem rank_log_softmaxLayer_le {d : ℕ} (H : Matrix ι (Fin d) ℝ) (E : Matrix κ (Fin d) ℝ) :
    (Matrix.of fun c w => log (softmaxLayer H E c w)).rank ≤ d + 1 := by
  classical
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · exact (rank_le_card_width _).trans (by simp)
  set N : Matrix ι (Fin d ⊕ Unit) ℝ :=
    Matrix.of fun c => Sum.elim (H c) fun _ => -logSumExp ((H * Eᵀ) c)
  set M : Matrix (Fin d ⊕ Unit) κ ℝ := Matrix.of fun j w => Sum.elim (fun i => E w i) (fun _ => 1) j
  have hNM : (Matrix.of fun c w => log (softmaxLayer H E c w)) = N * M := by
    ext c w
    simp only [of_apply, softmaxLayer, log_softmax, Matrix.mul_apply, Fintype.sum_sum_type, N, M,
      Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, sum_singleton, mul_one, transpose_apply]
    ring
  rw [hNM]
  exact (rank_mul_le_left _ _).trans ((rank_le_card_width N).trans (by simp))

/-- **Every table of laws with positive entries over $C$ contexts and $V \ge 1$ tokens is the
output of a softmax layer without bias of width $d$ when $d \ge \min(C, V - 1)$.** A softmax layer
without bias gives each context $c$ the law on a finite set of tokens with
$P(c, w) = e^{\langle h_c, e_w\rangle}/\sum_v e^{\langle h_c, e_v\rangle}$, for a hidden vector
$h_c \in \mathbb{R}^d$ of the context and an embedding $e_w \in \mathbb{R}^d$ of each token; no bias
is added to the logits $\langle h_c, e_w\rangle$, and $d$ is the width of the layer. Let the
contexts form a finite set of $C$ elements and the tokens a nonempty finite set of $V$ elements, and
let $\min(C, V - 1) \le d$. Every matrix $P$ over them with positive entries and rows summing to $1$
is given by some hidden vectors and embeddings of width $d$.

Source: derived here. -/
theorem exists_softmaxLayer_eq_of_min_le [Fintype ι] [Nonempty κ] {d : ℕ}
    (hd : min (Fintype.card ι) (Fintype.card κ - 1) ≤ d) {P : Matrix ι κ ℝ}
    (hpos : ∀ c w, 0 < P c w) (hsum : ∀ c, ∑ w, P c w = 1) :
    ∃ (H : Matrix ι (Fin d) ℝ) (E : Matrix κ (Fin d) ℝ), softmaxLayer H E = P := by
  classical
  obtain ⟨w₀⟩ := ‹Nonempty κ›
  rw [exists_softmaxLayer_eq_iff d hpos hsum w₀]
  set L : Matrix ι κ ℝ := Matrix.of fun c w => log (P c w) - log (P c w₀)
  have h1 : L.rank ≤ Fintype.card ι := rank_le_card_height L
  have h2 : L.rank ≤ Fintype.card κ - 1 := by
    rw [← rank_transpose]
    have := rank_le_card_of_support_subset Lᵀ (univ.erase w₀) (by
      rw [Function.support_subset_iff']
      intro w hw
      have hw : w = w₀ := by simpa using hw
      subst hw
      funext c
      simp [L, Matrix.row])
    rwa [card_erase_of_mem (mem_univ _), card_univ] at this
  exact (le_min h1 h2).trans hd

/-- **For every width $d < \min(C, V - 1)$, some table of laws with positive entries over $C$
contexts and $V$ tokens is the output of no softmax layer without bias of width $d$.** A softmax
layer without bias gives each context $c$ the law on a finite set of tokens with
$P(c, w) = e^{\langle h_c, e_w\rangle}/\sum_v e^{\langle h_c, e_v\rangle}$, for a hidden vector
$h_c \in \mathbb{R}^d$ of the context and an embedding $e_w \in \mathbb{R}^d$ of each token; no bias
is added to the logits $\langle h_c, e_w\rangle$, and $d$ is the width of the layer. Let the
contexts form a finite set of $C$ elements, the tokens a finite set of $V$ elements, and
$d < \min(C, V - 1)$. Some matrix $P$ with positive entries and rows summing to $1$ is given by no
hidden vectors and embeddings of width $d$.

Source: derived here. -/
theorem exists_forall_softmaxLayer_ne [Fintype ι] {d : ℕ}
    (hd : d < min (Fintype.card ι) (Fintype.card κ - 1)) :
    ∃ P : Matrix ι κ ℝ, (∀ c w, 0 < P c w) ∧ (∀ c, ∑ w, P c w = 1) ∧
      ∀ (H : Matrix ι (Fin d) ℝ) (E : Matrix κ (Fin d) ℝ), softmaxLayer H E ≠ P := by
  classical
  set m := min (Fintype.card ι) (Fintype.card κ - 1)
  have hκ : 0 < Fintype.card κ := by omega
  obtain ⟨w₀⟩ : Nonempty κ := Fintype.card_pos_iff.1 hκ
  have : Nonempty κ := ⟨w₀⟩
  -- injections of `Fin m` into the contexts and into the tokens other than `w₀`
  have hm1 : m ≤ Fintype.card ι := min_le_left _ _
  have hm2 : m ≤ Fintype.card {w // w ≠ w₀} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; exact min_le_right _ _
  let e₁ : Fin m ↪ ι := (Fin.castLEEmb hm1).trans (Fintype.equivFin ι).symm.toEmbedding
  let e₂ : Fin m ↪ {w // w ≠ w₀} :=
    (Fin.castLEEmb hm2).trans (Fintype.equivFin {w // w ≠ w₀}).symm.toEmbedding
  let S : Matrix ι κ ℝ := Matrix.of fun c w => if ∃ j, c = e₁ j ∧ w = (e₂ j : κ) then 1 else 0
  have hS0 : ∀ c, S c w₀ = 0 := fun c => by
    simp only [S, of_apply]
    rw [ite_eq_right]
    rintro ⟨j, -, hj⟩
    exact (e₂ j).2 hj.symm
  have hrank : m ≤ S.rank := by
    have hsub : S.submatrix e₁ (fun j => (e₂ j : κ)) = 1 := by
      ext i j
      simp only [submatrix_apply, S, of_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp
      · rw [ite_eq_right hij, ite_eq_right]
        rintro ⟨k, hk1, hk2⟩
        have h1 := e₁.injective hk1
        have h2 := e₂.injective (Subtype.ext hk2)
        exact hij (h1.trans h2.symm)
    have := rank_submatrix_le S e₁ (fun j => (e₂ j : κ))
    rw [hsub, rank_one, Fintype.card_fin] at this
    exact this
  refine ⟨Matrix.of fun c w => softmax (S c) w, fun c w => softmax_pos _ _,
    fun c => sum_softmax _, fun H E hHE => ?_⟩
  have hL : (Matrix.of fun c w => log (softmax (S c) w) - log (softmax (S c) w₀)) = S := by
    ext c w
    simp only [of_apply, log_softmax, hS0]
    ring
  have := (exists_softmaxLayer_eq_iff d (fun c w => softmax_pos (S c) w) (fun c => sum_softmax _)
    w₀).1 ⟨H, E, hHE⟩
  rw [hL] at this
  omega

end Cslib.MachineLearning.SoftmaxBottleneck
