/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Attention.TransformerRecognizers
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Topology.EMetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# Sensitivity of soft-attention transformers to one input symbol

In a transformer of fixed depth with softmax attention over the full row, and under the hypotheses
below, changing one input symbol changes the activation of every other position by at most
`C / N`, where `N` is the length of the input and `C` does not depend on `N`. The model is
`HahnTransformer` with the attention mode `HahnAttention.soft`.

## Main results

* `sum_abs_softmax_sub_softmax_le`: the softmax weights of `N` logits in `[-B, B]` change in total
  by at most `2 e^{2B}` times the average change of the logits.
* `HahnTransformer.exists_norm_activations_soft_le`, `HahnTransformer.exists_abs_score_soft_le`:
  the activations and the logits of each layer are bounded independently of `N`.
* `HahnTransformer.exists_norm_activations_soft_sub_le`: the bound `C / N` in every layer and at
  every position other than the changed one, over any alphabet.
* `HahnTransformer.exists_norm_activations_soft_last_sub_le`: the bound `C / N` for the last
  activation on strings over `{0, 1}`, and for Lipschitz functions of it.

## Hypotheses

The embeddings are bounded, the map combining them is continuous, and the logits and the
activation map are locally Lipschitz. Scaled dot-product logits are locally Lipschitz
(`locallyLipschitz_scaledDotProduct`). Bounded logits do not suffice in place of locally Lipschitz
ones: the test module of this file has a two-layer counterexample with logits `0` and `1`.

## Proof

If the logits lie in `[-B, B]`, every softmax weight over a row of length `N` is at most
`e^{2B} / N`. The changed position therefore enters every head with weight `O(1 / N)`, and by
induction on the layers all other activations, hence all logits between them, move by `O(1 / N)`.

## References

* M. Hahn, "Theoretical limitations of self-attention in neural sequence models", *Trans. Assoc.
  Comput. Linguist.* 8 (2020), 156–171, Lemma 5 (not read; unverified). This file does not state
  the consequences for the cross-entropy on Parity and 2-Dyck, Theorem 6 there (not read;
  unverified).
-/

public section

open scoped NNReal
open Bornology Finset Matrix

namespace Cslib.MachineLearning

/-! ### Softmax weights with bounded logits -/

/-- On $(-\infty, B]$ the exponential is Lipschitz with constant $e^B$: if $x \le B$ and $y \le B$,
then $|e^x - e^y| \le e^B |x - y|$. -/
private theorem abs_exp_sub_exp_le {x y B : ℝ} (hx : x ≤ B) (hy : y ≤ B) :
    |Real.exp x - Real.exp y| ≤ Real.exp B * |x - y| := by
  wlog hxy : y ≤ x generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x y]
    exact this hy hx (le_of_not_ge hxy)
  rw [abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 hxy)), abs_of_nonneg (sub_nonneg.2 hxy)]
  have h : Real.exp x - Real.exp y = Real.exp x * (1 - Real.exp (y - x)) := by
    rw [mul_sub, ← Real.exp_add]
    ring_nf
  rw [h]
  exact mul_le_mul (Real.exp_le_exp.2 hx) (by linarith [Real.add_one_le_exp (y - x)])
    (sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))) (Real.exp_pos B).le

/-- If $|a_i| \le B$ for every $i$ in a finite index set of size $N$, then
$N e^{-B} \le \sum_i e^{a_i}$. -/
private theorem card_mul_exp_neg_le {ι : Type*} [Fintype ι] {a : ι → ℝ} {B : ℝ}
    (ha : ∀ i, |a i| ≤ B) : (Fintype.card ι : ℝ) * Real.exp (-B) ≤ ∑ i, Real.exp (a i) := by
  have := Finset.card_nsmul_le_sum univ (fun i => Real.exp (a i)) (Real.exp (-B))
    fun i _ => Real.exp_le_exp.2 (abs_le.1 (ha i)).1
  simpa [nsmul_eq_mul] using this

/-- **Softmax weights of bounded logits.** Let $a$ be a real vector over a finite index set of size
$N$ with $|a_i| \le B$ for every $i$. Then $\operatorname{softmax}(a)_i \le e^{2B} / N$ for every
$i$. -/
private theorem softmax_le_exp_div_card {ι : Type*} [Fintype ι] {a : ι → ℝ} {B : ℝ}
    (ha : ∀ i, |a i| ≤ B) (i : ι) : softmax a i ≤ Real.exp (2 * B) / Fintype.card ι := by
  have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩
  calc softmax a i ≤ Real.exp B / (Fintype.card ι * Real.exp (-B)) :=
        div_le_div₀ (Real.exp_pos B).le (Real.exp_le_exp.2 (abs_le.1 (ha i)).2)
          (mul_pos hcard (Real.exp_pos _)) (card_mul_exp_neg_le ha)
    _ = Real.exp (2 * B) / Fintype.card ι := by
        rw [two_mul, Real.exp_add, Real.exp_neg]
        field_simp

/-- **Stability of softmax weights with bounded logits.** Let $a$ and $a'$ be real vectors over a
finite index set of size $N$ with $|a_i| \le B$ and $|a'_i| \le B$ for every $i$. Then
$$\sum_i |\operatorname{softmax}(a)_i - \operatorname{softmax}(a')_i| \le
\frac{2 e^{2B}}{N} \sum_i |a_i - a'_i|.$$
For the empty index set both sides are $0$, with the convention $x / 0 = 0$. -/
theorem sum_abs_softmax_sub_softmax_le {ι : Type*} [Fintype ι] {a a' : ι → ℝ} {B : ℝ}
    (ha : ∀ i, |a i| ≤ B) (ha' : ∀ i, |a' i| ≤ B) :
    ∑ i, |softmax a i - softmax a' i| ≤
      2 * Real.exp (2 * B) / Fintype.card ι * ∑ i, |a i - a' i| := by
  cases isEmpty_or_nonempty ι
  · simp
  have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  set S := ∑ i, Real.exp (a i) with hS
  set S' := ∑ i, Real.exp (a' i) with hS'
  have hSpos : 0 < S := Real.sum_exp_pos a
  have hS'pos : 0 < S' := Real.sum_exp_pos a'
  have hterm (i : ι) : |softmax a i - softmax a' i| ≤
      |Real.exp (a i) - Real.exp (a' i)| / S + softmax a' i * (|S' - S| / S) := by
    have h : softmax a i - softmax a' i =
        (Real.exp (a i) - Real.exp (a' i)) / S + softmax a' i * ((S' - S) / S) := by
      change Real.exp (a i) / S - Real.exp (a' i) / S' = _ + Real.exp (a' i) / S' * _
      field_simp
      ring
    rw [h]
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    rw [abs_div, abs_mul, abs_div, abs_of_pos hSpos, abs_of_nonneg (softmax_nonneg a' i)]
  have hdiff : |S' - S| ≤ ∑ i, |Real.exp (a i) - Real.exp (a' i)| := by
    rw [abs_sub_comm, hS, hS', ← sum_sub_distrib]
    exact abs_sum_le_sum_abs _ _
  have hexp : ∑ i, |Real.exp (a i) - Real.exp (a' i)| ≤ Real.exp B * ∑ i, |a i - a' i| := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => abs_exp_sub_exp_le (abs_le.1 (ha i)).2 (abs_le.1 (ha' i)).2
  calc ∑ i, |softmax a i - softmax a' i|
      ≤ ∑ i, (|Real.exp (a i) - Real.exp (a' i)| / S + softmax a' i * (|S' - S| / S)) :=
        sum_le_sum fun i _ => hterm i
    _ = (∑ i, |Real.exp (a i) - Real.exp (a' i)|) / S + |S' - S| / S := by
        rw [sum_add_distrib, ← sum_div, ← sum_mul, sum_softmax, one_mul]
    _ ≤ 2 * (Real.exp B * ∑ i, |a i - a' i|) / S := by
        rw [← add_div]
        gcongr
        linarith
    _ ≤ 2 * (Real.exp B * ∑ i, |a i - a' i|) / (Fintype.card ι * Real.exp (-B)) := by
        have := card_mul_exp_neg_le ha
        gcongr
    _ = 2 * Real.exp (2 * B) / Fintype.card ι * ∑ i, |a i - a' i| := by
        rw [two_mul B, Real.exp_add, Real.exp_neg]
        field_simp

/-- Over a finite index set of size $N$, let $|a_i| \le B$, $|a'_i| \le B$ and $\|y_i\| \le R$ for
every $i$, with $R \ge 0$. Then the softmax-weighted sums of $y$ with logits $a$ and of $y'$ with
logits $a'$ differ in norm by at most
$\frac{e^{2B}}{N} (2 R \sum_i |a_i - a'_i| + \sum_i \|y_i - y'_i\|)$. -/
private theorem norm_sum_softmax_smul_sub_le {ι V : Type*} [Fintype ι] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {a a' : ι → ℝ} {y y' : ι → V} {B R : ℝ} (ha : ∀ i, |a i| ≤ B)
    (ha' : ∀ i, |a' i| ≤ B) (hR : 0 ≤ R) (hy : ∀ i, ‖y i‖ ≤ R) :
    ‖∑ i, softmax a i • y i - ∑ i, softmax a' i • y' i‖ ≤
      Real.exp (2 * B) / Fintype.card ι *
        (2 * R * ∑ i, |a i - a' i| + ∑ i, ‖y i - y' i‖) := by
  have h : ∑ i, softmax a i • y i - ∑ i, softmax a' i • y' i =
      ∑ i, (softmax a i - softmax a' i) • y i + ∑ i, softmax a' i • (y i - y' i) := by
    rw [← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [sub_smul, smul_sub]
    abel
  have h1 : ‖∑ i, (softmax a i - softmax a' i) • y i‖ ≤
      R * (2 * Real.exp (2 * B) / Fintype.card ι * ∑ i, |a i - a' i|) := by
    calc ‖∑ i, (softmax a i - softmax a' i) • y i‖
        ≤ ∑ i, ‖(softmax a i - softmax a' i) • y i‖ := norm_sum_le _ _
      _ ≤ ∑ i, |softmax a i - softmax a' i| * R := by
          refine sum_le_sum fun i _ => ?_
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hy i) (abs_nonneg _)
      _ ≤ _ := by
          rw [← sum_mul, mul_comm]
          exact mul_le_mul_of_nonneg_left (sum_abs_softmax_sub_softmax_le ha ha') hR
  have h2 : ‖∑ i, softmax a' i • (y i - y' i)‖ ≤
      Real.exp (2 * B) / Fintype.card ι * ∑ i, ‖y i - y' i‖ := by
    rw [mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (softmax_nonneg a' i)]
    exact mul_le_mul_of_nonneg_right (softmax_le_exp_div_card ha' i) (norm_nonneg _)
  rw [h]
  refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
  ring

/-- If $R \ge 0$ and $\|y_i\| \le R$ for every $i$ in a finite index set, then a softmax-weighted
sum of the $y_i$ has norm at most $R$. -/
private theorem norm_sum_softmax_smul_le {ι V : Type*} [Fintype ι] [NormedAddCommGroup V]
    [NormedSpace ℝ V] (a : ι → ℝ) {y : ι → V} {R : ℝ} (hR : 0 ≤ R) (hy : ∀ i, ‖y i‖ ≤ R) :
    ‖∑ i, softmax a i • y i‖ ≤ R := by
  cases isEmpty_or_nonempty ι
  · simpa using hR
  calc ‖∑ i, softmax a i • y i‖ ≤ ∑ i, softmax a i * R := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (softmax_nonneg a i)]
        exact mul_le_mul_of_nonneg_left (hy i) (softmax_nonneg a i)
    _ = R := by rw [← sum_mul, sum_softmax, one_mul]

/-! ### Continuous and locally Lipschitz maps on balls -/

/-- A continuous map between normed groups, the first of them proper, is bounded in norm on
$\{p \mid \|p\| \le R\}$. -/
private theorem exists_bound_of_continuous {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [ProperSpace E] {f : E → F} (hf : Continuous f) (R : ℝ) :
    ∃ R', 0 ≤ R' ∧ ∀ p, ‖p‖ ≤ R → ‖f p‖ ≤ R' := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn hf.continuousOn
  exact ⟨max C 0, le_max_right _ _, fun p hp =>
    (hC p (mem_closedBall_zero_iff.2 hp)).trans (le_max_left _ _)⟩

/-- A locally Lipschitz map between normed groups, the first of them proper, is Lipschitz on
$\{p \mid \|p\| \le R\}$. -/
private theorem exists_lipschitz_of_locallyLipschitz {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [ProperSpace E] {f : E → F} (hf : LocallyLipschitz f) (R : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ p q, ‖p‖ ≤ R → ‖q‖ ≤ R → ‖f p - f q‖ ≤ K * ‖p - q‖ := by
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0 : E) R) hf.locallyLipschitzOn
  exact ⟨K, K.2, fun p q hp hq =>
    hK.norm_sub_le (mem_closedBall_zero_iff.2 hp) (mem_closedBall_zero_iff.2 hq)⟩

namespace TransformerRecognizer

/-! ### Scaled dot-product logits -/

/-- **Scaled dot-product logits are locally Lipschitz.** For query and key matrices
$W_Q, W_K \in \mathbb{R}^{d \times d_k}$, the logit
$(y, y') \mapsto \langle y W_Q, y' W_K \rangle / \sqrt{d_k}$ is a locally Lipschitz function on
$\mathbb{R}^d \times \mathbb{R}^d$. For $d_k = 0$ it is the zero function. -/
theorem locallyLipschitz_scaledDotProduct {d dk : ℕ} (WQ WK : Matrix (Fin d) (Fin dk) ℝ) :
    LocallyLipschitz (Function.uncurry fun y y' : Fin d → ℝ =>
      (y ᵥ* WQ) ⬝ᵥ (y' ᵥ* WK) / √(dk : ℝ)) := by
  refine ContDiff.locallyLipschitz (𝕂 := ℝ) ?_
  simp only [Function.uncurry_def, dotProduct, vecMul]
  fun_prop

namespace HahnTransformer

variable {α : Type*} {k m L H : ℕ}

/-- **Activations of a soft-attention transformer are bounded independently of the length.** Let
the symbol embeddings and the positional embeddings of Hahn's transformer be bounded, and let the
map $f$ combining them and the activation map $f^{\mathrm{act}}$ be continuous. With soft
attention, for every layer $l$ there is an $R \ge 0$ such that $\|y^{(l)}_i\| \le R$, in the sup
norm of $\mathbb{R}^m$, for every input of any positive length and every position $i$. The
attention score functions are arbitrary. -/
theorem exists_norm_activations_soft_le (T : HahnTransformer α k m L H)
    (hembed : IsBounded (Set.range T.embed)) (hpos : IsBounded (Set.range T.pos))
    (hcombine : Continuous (Function.uncurry T.combine))
    (hact : Continuous (Function.uncurry T.act)) (l : ℕ) :
    ∃ R, 0 ≤ R ∧ ∀ (n : ℕ) (x : Fin (n + 1) → Option α) (i : Fin (n + 1)),
      ‖T.activations .soft x l i‖ ≤ R := by
  induction l with
  | zero =>
    obtain ⟨Re, hRe⟩ := isBounded_iff_forall_norm_le.1 hembed
    obtain ⟨Rp, hRp⟩ := isBounded_iff_forall_norm_le.1 hpos
    obtain ⟨R, hR0, hR⟩ := exists_bound_of_continuous hcombine (max Re Rp)
    refine ⟨R, hR0, fun n x i => ?_⟩
    simp only [activations]
    exact hR (T.embed (x i), T.pos (i.val + 1)) (norm_prod_le_iff.2
      ⟨(hRe _ ⟨_, rfl⟩).trans (le_max_left _ _), (hRp _ ⟨_, rfl⟩).trans (le_max_right _ _)⟩)
  | succ l ih =>
    obtain ⟨R, hR0, hR⟩ := ih
    obtain ⟨R', hR'0, hR'⟩ := exists_bound_of_continuous hact R
    by_cases hl : l < L
    · refine ⟨R', hR'0, fun n x i => ?_⟩
      simp only [activations, hl, ↓reduceDIte]
      refine hR' (T.activations .soft x l i, _) (norm_prod_le_iff.2 ⟨hR n x i, ?_⟩)
      exact (pi_norm_le_iff_of_nonneg hR0).2 fun h =>
        norm_sum_softmax_smul_le _ hR0 fun j => hR n x j
    · refine ⟨R, hR0, fun n x i => ?_⟩
      simp only [activations, hl, ↓reduceDIte]
      exact hR n x i

/-- **Logits of a soft-attention transformer are bounded independently of the length.** Let the
symbol embeddings and the positional embeddings of Hahn's transformer be bounded, and let the map
$f$ combining them, the activation map $f^{\mathrm{act}}$ and the score function
$f^{\mathrm{att}}_{l,h}$ of one head be continuous. With soft attention, there is a $B$ such that
the logits of that head satisfy $|f^{\mathrm{att}}_{l,h}(y^{(l)}_i, y^{(l)}_j)| \le B$ for every
input of any positive length and all positions $i$ and $j$. -/
theorem exists_abs_score_soft_le (T : HahnTransformer α k m L H)
    (hembed : IsBounded (Set.range T.embed)) (hpos : IsBounded (Set.range T.pos))
    (hcombine : Continuous (Function.uncurry T.combine))
    (hact : Continuous (Function.uncurry T.act)) (l : Fin L) (h : Fin H)
    (hscore : Continuous (Function.uncurry (T.score l h))) :
    ∃ B, ∀ (n : ℕ) (x : Fin (n + 1) → Option α) (i j : Fin (n + 1)),
      |T.score l h (T.activations .soft x l i) (T.activations .soft x l j)| ≤ B := by
  obtain ⟨R, -, hR⟩ := T.exists_norm_activations_soft_le hembed hpos hcombine hact l
  obtain ⟨B, -, hB⟩ := exists_bound_of_continuous hscore R
  exact ⟨B, fun n x i j => hB (_, _) (norm_prod_le_iff.2 ⟨hR n x i, hR n x j⟩)⟩

/-- **One input symbol moves the other activations by at most `C / N`.** Let the symbol embeddings
and the positional embeddings of Hahn's transformer over any alphabet be bounded, let the map $f$
combining them be continuous, and let all attention score functions $f^{\mathrm{att}}_{l,h}$ and the
activation map $f^{\mathrm{act}}$ be locally Lipschitz. With soft attention, for every layer $l$
there is a constant $C > 0$ such that, for every length $N \ge 1$, all inputs $x$ and $x'$ of length
$N$ that agree outside one position $j$, and every position $i \ne j$,
$$\|y^{(l)}_i(x) - y^{(l)}_i(x')\| \le \frac{C}{N}$$
in the sup norm of $\mathbb{R}^m$. The constant depends on the transformer and on $l$, but not on
$N$, the inputs or the positions.

Source: M. Hahn, "Theoretical limitations of self-attention in neural sequence models", TACL 8
(2020), Lemma 5 (not read; unverified), for the last position of the last layer. The general form
and the proof are derived here. -/
theorem exists_norm_activations_soft_sub_le (T : HahnTransformer α k m L H)
    (hembed : IsBounded (Set.range T.embed)) (hpos : IsBounded (Set.range T.pos))
    (hcombine : Continuous (Function.uncurry T.combine))
    (hscore : ∀ l h, LocallyLipschitz (Function.uncurry (T.score l h)))
    (hact : LocallyLipschitz (Function.uncurry T.act)) (l : ℕ) :
    ∃ C, 0 < C ∧ ∀ (n : ℕ) (x x' : Fin (n + 1) → Option α) (j : Fin (n + 1)),
      (∀ i, i ≠ j → x i = x' i) → ∀ i, i ≠ j →
        ‖T.activations .soft x l i - T.activations .soft x' l i‖ ≤ C / (n + 1) := by
  induction l with
  | zero =>
    refine ⟨1, one_pos, fun n x x' j hx i hi => ?_⟩
    simp only [activations, hx i hi, sub_self, norm_zero]
    positivity
  | succ l ih =>
    obtain ⟨D, hD0, hD⟩ := ih
    by_cases hl : l < L
    swap
    · refine ⟨D, hD0, fun n x x' j hx i hi => ?_⟩
      simp only [activations, hl, ↓reduceDIte]
      exact hD n x x' j hx i hi
    obtain ⟨R, hR0, hR⟩ :=
      T.exists_norm_activations_soft_le hembed hpos hcombine hact.continuous l
    choose B hB using fun h => T.exists_abs_score_soft_le hembed hpos hcombine hact.continuous
      ⟨l, hl⟩ h (hscore ⟨l, hl⟩ h).continuous
    choose Ks hKs0 hKs using fun h =>
      exists_lipschitz_of_locallyLipschitz (hscore ⟨l, hl⟩ h) R
    obtain ⟨Ka, hKa0, hKa⟩ := exists_lipschitz_of_locallyLipschitz hact R
    -- the total change of the activations of layer `l`, and the resulting change of each head
    set E := D + 2 * R with hE
    set G : Fin H → ℝ := fun h =>
      Real.exp (2 * B h) * (2 * R * (Ks h * (D + E)) + E) with hG
    have hE0 : 0 ≤ E := by positivity
    have hG0 (h : Fin H) : 0 ≤ G h := by
      have := hKs0 h
      positivity
    refine ⟨Ka * (D + ∑ h, G h) + 1, by
      have := sum_nonneg fun h (_ : h ∈ univ) => hG0 h
      positivity, fun n x x' j hx i hi => ?_⟩
    have hn : (0 : ℝ) < n + 1 := by positivity
    set y := T.activations .soft x l
    set y' := T.activations .soft x' l
    have hyy' (p : Fin (n + 1)) (hp : p ≠ j) : ‖y p - y' p‖ ≤ D / (n + 1) := hD n x x' j hx p hp
    have hsum : ∑ p, ‖y p - y' p‖ ≤ E := by
      calc ∑ p, ‖y p - y' p‖ ≤ ∑ p, (D / (n + 1) + if p = j then 2 * R else 0) := by
            refine sum_le_sum fun p _ => ?_
            by_cases hp : p = j
            · have h1 := norm_sub_le (y p) (y' p)
              have h2 := hR n x p
              have h3 := hR n x' p
              have h4 : 0 ≤ D / (n + 1) := by positivity
              simp only [hp, ↓reduceIte] at *
              linarith
            · simpa [hp] using hyy' p hp
        _ = E := by
            rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, sum_ite_eq']
            simp only [mem_univ, ↓reduceIte, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
            field_simp
            rw [hE]
    have hhead (h : Fin H) :
        ‖∑ p, softmax (fun q => T.score ⟨l, hl⟩ h (y i) (y q)) p • y p -
          ∑ p, softmax (fun q => T.score ⟨l, hl⟩ h (y' i) (y' q)) p • y' p‖ ≤ G h / (n + 1) := by
      have hscoresum : ∑ p, |T.score ⟨l, hl⟩ h (y i) (y p) - T.score ⟨l, hl⟩ h (y' i) (y' p)| ≤
          Ks h * (D + E) := by
        calc ∑ p, |T.score ⟨l, hl⟩ h (y i) (y p) - T.score ⟨l, hl⟩ h (y' i) (y' p)|
            ≤ ∑ p, Ks h * (D / (n + 1) + ‖y p - y' p‖) := by
              refine sum_le_sum fun p _ => ?_
              refine (hKs h (y i, y p) (y' i, y' p) (norm_prod_le_iff.2 ⟨hR n x i, hR n x p⟩)
                (norm_prod_le_iff.2 ⟨hR n x' i, hR n x' p⟩)).trans
                (mul_le_mul_of_nonneg_left ?_ (hKs0 h))
              refine norm_prod_le_iff.2 ⟨?_, ?_⟩
              · exact (hyy' i hi).trans (le_add_of_nonneg_right (norm_nonneg _))
              · exact le_add_of_nonneg_left (by positivity)
          _ = Ks h * (D + ∑ p, ‖y p - y' p‖) := by
              rw [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin]
              simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
              field_simp
          _ ≤ Ks h * (D + E) := by
              have := hKs0 h
              gcongr
      refine (norm_sum_softmax_smul_sub_le (B := B h) (R := R) (fun p => hB h n x i p)
        (fun p => hB h n x' i p) hR0 (hR n x)).trans ?_
      rw [Fintype.card_fin, hG, div_mul_eq_mul_div]
      push_cast
      gcongr
    simp only [activations, hl, ↓reduceDIte]
    refine (hKa (y i, _) (y' i, _) (norm_prod_le_iff.2 ⟨hR n x i, ?_⟩)
      (norm_prod_le_iff.2 ⟨hR n x' i, ?_⟩)).trans ?_
    · exact (pi_norm_le_iff_of_nonneg hR0).2 fun h =>
        norm_sum_softmax_smul_le _ hR0 fun p => hR n x p
    · exact (pi_norm_le_iff_of_nonneg hR0).2 fun h =>
        norm_sum_softmax_smul_le _ hR0 fun p => hR n x' p
    have hGsum : 0 ≤ ∑ h, G h := sum_nonneg fun h _ => hG0 h
    calc _ ≤ Ka * ((D + ∑ h, G h) / (n + 1)) := by
          refine mul_le_mul_of_nonneg_left (norm_prod_le_iff.2 ⟨?_, ?_⟩) hKa0
          · refine (hyy' i hi).trans ?_
            gcongr
            linarith
          · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun h => (hhead h).trans ?_
            gcongr
            exact (single_le_sum (fun h _ => hG0 h) (mem_univ h)).trans (by linarith)
      _ ≤ (Ka * (D + ∑ h, G h) + 1) / (n + 1) := by
          rw [← mul_div_assoc]
          gcongr
          linarith

/-- **Lipschitz sensitivity of softmax transformers to one input symbol.** Consider Hahn's
transformer with $L$ layers, $H$ heads per layer and soft attention over the full row, on strings
$w \in \{0, 1\}^N$ with $N \ge 1$ and no end-of-sequence symbol added, and let
$y^{(L)}_N(w) \in \mathbb{R}^m$ be its last-layer activation at the final position $N$. Assume that
- the positional embeddings are bounded;
- the map $f$ combining a symbol embedding and a positional embedding is continuous, as addition and
  concatenation are;
- the attention score functions $f^{\mathrm{att}}_{l,h}$ are locally Lipschitz in the pair of
  activations, as scaled dot products are (`locallyLipschitz_scaledDotProduct`);
- the activation map $f^{\mathrm{act}}$, one map for every layer that stands for the feed-forward
  network with any layer normalizations and residual connections, is locally Lipschitz, for example
  Lipschitz.

Then there is a constant $C > 0$, depending on the transformer but not on $N$, such that for all
$w, w' \in \{0, 1\}^N$ that agree outside one position $j \ne N$,
$$\|y^{(L)}_N(w) - y^{(L)}_N(w')\| \le \frac{C}{N}$$
in the sup norm of $\mathbb{R}^m$, and $|r(y^{(L)}_N(w)) - r(y^{(L)}_N(w'))| \le K C / N$ for every
$K \ge 0$ and every scalar output map $r : \mathbb{R}^m \to \mathbb{R}$ that is $K$-Lipschitz for
that norm.

The symbol embeddings are bounded because the alphabet is finite. Bounds on the logits that do not
depend on $N$ are not assumed: they follow by `exists_abs_score_soft_le`.

Source: M. Hahn, "Theoretical limitations of self-attention in neural sequence models", TACL 8
(2020), Lemma 5 (not read; unverified). The exact form of the hypotheses and the proof are derived
here. -/
theorem exists_norm_activations_soft_last_sub_le (T : HahnTransformer Bool k m L H)
    (hpos : IsBounded (Set.range T.pos)) (hcombine : Continuous (Function.uncurry T.combine))
    (hscore : ∀ l h, LocallyLipschitz (Function.uncurry (T.score l h)))
    (hact : LocallyLipschitz (Function.uncurry T.act)) :
    ∃ C, 0 < C ∧ ∀ (n : ℕ) (w w' : Fin (n + 1) → Bool) (j : Fin (n + 1)),
      j ≠ Fin.last n → (∀ i, i ≠ j → w i = w' i) →
        ‖T.activations .soft (fun i => some (w i)) L (Fin.last n) -
          T.activations .soft (fun i => some (w' i)) L (Fin.last n)‖ ≤ C / (n + 1) ∧
        ∀ (K : ℝ≥0) (r : (Fin m → ℝ) → ℝ), LipschitzWith K r →
          |r (T.activations .soft (fun i => some (w i)) L (Fin.last n)) -
            r (T.activations .soft (fun i => some (w' i)) L (Fin.last n))| ≤ K * C / (n + 1) := by
  obtain ⟨C, hC0, hC⟩ := T.exists_norm_activations_soft_sub_le (Set.finite_range _).isBounded
    hpos hcombine hscore hact L
  refine ⟨C, hC0, fun n w w' j hj hw => ?_⟩
  have h := hC n (fun i => some (w i)) (fun i => some (w' i)) j
    (fun i hi => congrArg some (hw i hi)) (Fin.last n) hj.symm
  refine ⟨h, fun K r hr => ?_⟩
  rw [mul_div_assoc]
  exact (hr.norm_sub_le _ _).trans (mul_le_mul_of_nonneg_left h K.2)

end HahnTransformer

end TransformerRecognizer

end Cslib.MachineLearning
