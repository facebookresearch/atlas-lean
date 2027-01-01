/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import MathlibExt.Probability.FiniteProbability
import Mathlib.Analysis.PSeries

/-!
# Distortion-free watermark of a language model

A distortion-free watermark chooses each token of a text from the model's next-token law $p$,
but with randomness that a detector can recompute: a key gives a seed $u_y \in [0, 1]$ for every
token $y$, and the chosen token is the one of positive probability that maximizes
$u_y^{1/p(y)}$. Does the watermark change the law of the text, and how does a detector tell a
marked text from an unmarked one by the scores $-\log(1 - u)$ of its tokens?

Let $V$ be a finite vocabulary, $p$ a probability law on $V$, and the seeds $u_y$, $y \in V$,
independent and uniform on $[0, 1]$. Let
$H(x) = \sum_{n \ge 0} \bigl(1/(n + 1) - 1/(n + 1 + x)\bigr)$ for real $x$, so that $H(m)$ is the
harmonic number $H_m$ for a natural number $m$.

* `exponential_choice_law`: almost surely one token of positive probability maximizes
  $u_y^{1/p(y)}$, and it is the token $y$ with probability $p(y)$.
* `scores_of_unmarked`: for a fixed text of $T$ tokens and independent uniform seeds for each
  position, the scores $-\log(1 - u)$ of its tokens are independent, each with
  $P(\text{score} > x) = e^{-x}$ for $x \ge 0$, and for $T \ge 1$ and $x \ge T$ their sum is at
  least $x$ with probability at most $(x/T)^T e^{T - x}$.
* `mean_score_of_marked`: with independent uniform seeds, the chosen token has mean score
  $\sum_y p(y) H(1/p(y))$, where a token of probability $0$ contributes $0$.
* `mean_score_bounds`: for a law with $k$ tokens of positive probability, the mean score lies
  between $1$ and $H_k$; it is $1$ exactly when the next token is certain, and $H_k$ exactly when
  $p$ is uniform on its $k$ tokens.

**Reading.** With independent uniform seeds, each watermarked token has exactly the law $p$ of the
model. The score of a token of a fixed unmarked text exceeds $x \ge 0$ with probability $e^{-x}$,
whatever the token, while a watermarked token has a mean score between $1$ and $H_k$, more than $1$
unless the model is certain of its next token: a fair choice between two tokens gives $3/2$ and a
uniform law on $4$ tokens gives $25/12$. The total score of a fixed unmarked text of $T \ge 1$
tokens is at least $x \ge T$ with probability at most $(x/T)^T e^{T - x}$. The statements concern
one next-token law, or a fixed text with independent seeds; seeds that depend on the earlier tokens
are outside them.

## References

* D. McFadden, *Conditional logit analysis of qualitative choice behavior*, in P. Zarembka (ed.),
  Frontiers in Econometrics, Academic Press (1973).
* H. Chernoff, *A measure of asymptotic efficiency for tests of a hypothesis based on the sum of
  observations*, Annals of Mathematical Statistics 23 (1952).
* S. Aaronson, talk (2022).
* R. Kuditipudi, J. Thickstun, T. Hashimoto and P. Liang, *Robust Distortion-free Watermarks for
  Language Models*, Transactions on Machine Learning Research (2024).
* P. Fernandez, A. Chaffin, K. Tit, V. Chappelier and T. Furon, *Three Bricks to Consolidate
  Watermarks for Large Language Models*, IEEE International Workshop on Information Forensics and
  Security (2023).
-/

@[expose] public section

namespace Cslib.MachineLearning.Sampling.DistortionFreeWatermark

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

variable {V : Type*} [Fintype V]

/-! ### The seed of the chosen token -/

-- The uniform law on `[0, 1]` is a probability law.
private theorem isProbabilityMeasure_unif :
    IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  ⟨by simp⟩

-- A uniform seed `s` has `s ^ (1 / a) < c` with probability `c ^ a`, for `a > 0`, `c ∈ [0, 1]`.
private theorem unif_rpow_inv_lt {a c : ℝ} (ha : 0 < a) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    volume.restrict (Set.Icc (0 : ℝ) 1) {s | s ^ a⁻¹ < c} = ENNReal.ofReal (c ^ a) := by
  have hca : c ^ a ≤ 1 := Real.rpow_le_one hc0 hc1 ha.le
  have hset : {s : ℝ | s ^ a⁻¹ < c} ∩ Set.Icc 0 1 = Set.Ico 0 (c ^ a) := by
    ext s
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Ico]
    constructor
    · rintro ⟨h, hs0, -⟩
      exact ⟨hs0, (Real.rpow_inv_lt_iff_of_pos hs0 hc0 ha).1 h⟩
    · rintro ⟨hs0, hs⟩
      exact ⟨(Real.rpow_inv_lt_iff_of_pos hs0 hc0 ha).2 hs, hs0, by linarith⟩
  rw [Measure.restrict_apply' measurableSet_Icc, hset, Real.volume_Ico]
  simp

-- The joint law of the winner and its seed: token `i` wins with seed density `t ^ (1 / w i - 1)`.
private theorem lintegral_win (w : V → ℝ) (hw : ∀ j, 0 ≤ w j) (hsum : ∑ j, w j = 1) {i : V}
    (hi : w i ≠ 0) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ u, Set.indicator {u : V → ℝ | ∀ j, j ≠ i → w j ≠ 0 → u j ^ (w j)⁻¹ < u i ^ (w i)⁻¹}
        (fun u => g (u i)) u ∂(Measure.pi fun _ : V => volume.restrict (Set.Icc (0 : ℝ) 1)) =
      ∫⁻ t in Set.Icc (0 : ℝ) 1, g t * ENNReal.ofReal (t ^ ((w i)⁻¹ - 1)) := by
  classical
  have hwi : 0 < w i := lt_of_le_of_ne (hw i) (Ne.symm hi)
  set ν : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1) with hν
  have : IsProbabilityMeasure ν := isProbabilityMeasure_unif
  set E : Set (V → ℝ) := {u | ∀ j, j ≠ i → w j ≠ 0 → u j ^ (w j)⁻¹ < u i ^ (w i)⁻¹} with hE
  have hEm : MeasurableSet E := by
    have hEq : E = ⋂ j, ⋂ (_ : j ≠ i), ⋂ (_ : w j ≠ 0),
        {u : V → ℝ | u j ^ (w j)⁻¹ < u i ^ (w i)⁻¹} := by
      ext u
      simp [E]
    rw [hEq]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      measurableSet_lt (by fun_prop) (by fun_prop)
  -- Split off the coordinate `i`.
  let p : V → Prop := fun j => j = i
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : V => ℝ) p
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : V => ν) p
  have hsymm_i : ∀ (x : (j : {j // p j}) → ℝ) (y : (j : {j // ¬ p j}) → ℝ),
      e.symm (x, y) i = x ⟨i, rfl⟩ := fun x y => by
    change (if h : i = i then x ⟨i, h⟩ else y ⟨i, h⟩) = x ⟨i, rfl⟩
    simp
  have hsymm_l : ∀ (x : (j : {j // p j}) → ℝ) (y : (j : {j // ¬ p j}) → ℝ) (l : V)
      (hl : ¬ l = i), e.symm (x, y) l = y ⟨l, hl⟩ := fun x y l hl => by
    change (if h : l = i then x ⟨l, h⟩ else y ⟨l, h⟩) = y ⟨l, hl⟩
    simp [hl]
  have hF : Measurable (E.indicator fun u : V → ℝ => g (u i)) :=
    (hg.comp (measurable_pi_apply i)).indicator hEm
  rw [← hmp.symm.lintegral_comp_emb e.symm.measurableEmbedding,
    lintegral_prod (fun z => E.indicator (fun u : V → ℝ => g (u i)) (e.symm z))
      (hF.comp e.symm.measurable).aemeasurable]
  -- The inner integral over the other seeds.
  have hinner : ∀ x : (j : {j // p j}) → ℝ,
      ∫⁻ y, E.indicator (fun u : V → ℝ => g (u i)) (e.symm (x, y))
          ∂(Measure.pi fun _ : {j // ¬ p j} => ν) =
        g (x ⟨i, rfl⟩) * ∏ l : {j // ¬ p j},
          ν {s | w l ≠ 0 → s ^ (w l)⁻¹ < x ⟨i, rfl⟩ ^ (w i)⁻¹} := by
    intro x
    have hset : (fun y => E.indicator (fun u : V → ℝ => g (u i)) (e.symm (x, y))) =
        (Set.pi Set.univ fun l : {j // ¬ p j} =>
          {s | w l ≠ 0 → s ^ (w l)⁻¹ < x ⟨i, rfl⟩ ^ (w i)⁻¹}).indicator
            (fun _ => g (x ⟨i, rfl⟩)) := by
      funext y
      simp only [Set.indicator_apply, E, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ,
        true_implies, hsymm_i]
      congr 1
      apply propext
      constructor
      · intro hy l hl
        have h := hy l.1 l.2 hl
        rwa [hsymm_l x y l.1 l.2] at h
      · intro hy l hl hwl
        rw [hsymm_l x y l hl]
        exact hy ⟨l, hl⟩ hwl
    rw [hset, lintegral_indicator_const (MeasurableSet.univ_pi fun l => ?_), Measure.pi_pi]
    by_cases hl : w l ≠ 0
    · have : {s : ℝ | w l ≠ 0 → s ^ (w l)⁻¹ < x ⟨i, rfl⟩ ^ (w i)⁻¹} =
          {s | s ^ (w l)⁻¹ < x ⟨i, rfl⟩ ^ (w i)⁻¹} := by
        ext s
        simp [hl]
      rw [this]
      exact measurableSet_lt (by fun_prop) measurable_const
    · simp [hl]
  simp_rw [hinner]
  -- Integrate over the coordinate `i`.
  let _ : Unique {j // p j} := ⟨⟨⟨i, rfl⟩⟩, fun j => Subtype.ext j.2⟩
  have hone : ∫⁻ x, g (x ⟨i, rfl⟩) * ∏ l : {j // ¬ p j},
        ν {s | w l ≠ 0 → s ^ (w l)⁻¹ < x ⟨i, rfl⟩ ^ (w i)⁻¹} ∂(Measure.pi fun _ : {j // p j} => ν) =
      ∫⁻ t, g t * ∏ l : {j // ¬ p j}, ν {s | w l ≠ 0 → s ^ (w l)⁻¹ < t ^ (w i)⁻¹} ∂ν :=
    (measurePreserving_piUnique (fun _ : {j // p j} => ν)).lintegral_comp_emb
      (MeasurableEquiv.piUnique _).measurableEmbedding
      (fun t => g t * ∏ l : {j // ¬ p j}, ν {s | w l ≠ 0 → s ^ (w l)⁻¹ < t ^ (w i)⁻¹})
  calc _ = ∫⁻ t, g t * ∏ l : {j // ¬ p j}, ν {s | w l ≠ 0 → s ^ (w l)⁻¹ < t ^ (w i)⁻¹} ∂ν := by
        convert hone using 3
    _ = _ := ?_
  rw [hν, setLIntegral_congr (Ioc_ae_eq_Icc (a := (0 : ℝ)) (b := 1)).symm,
    setLIntegral_congr (Ioc_ae_eq_Icc (a := (0 : ℝ)) (b := 1)).symm]
  refine setLIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  -- For a seed `t ∈ (0, 1]` the other seeds all lose with probability `t ^ (1 / w i - 1)`.
  have ht0 : 0 < t := ht.1
  have hc0 : 0 ≤ t ^ (w i)⁻¹ := Real.rpow_nonneg ht0.le _
  have hc1 : t ^ (w i)⁻¹ ≤ 1 := Real.rpow_le_one ht0.le ht.2 (inv_nonneg.2 hwi.le)
  have hfac : ∀ l : {j // ¬ p j}, volume.restrict (Set.Icc (0 : ℝ) 1)
      {s | w l ≠ 0 → s ^ (w l)⁻¹ < t ^ (w i)⁻¹} = ENNReal.ofReal (t ^ ((w i)⁻¹ * w l)) := by
    intro l
    by_cases hl : w l = 0
    · simp [hl]
    · have : {s : ℝ | w l ≠ 0 → s ^ (w l)⁻¹ < t ^ (w i)⁻¹} =
          {s | s ^ (w l)⁻¹ < t ^ (w i)⁻¹} := by
        ext s
        simp [hl]
      rw [this, unif_rpow_inv_lt (lt_of_le_of_ne (hw l) (Ne.symm hl)) hc0 hc1,
        ← Real.rpow_mul ht0.le]
  rw [prod_congr rfl fun l _ => hfac l,
    ← ENNReal.ofReal_prod_of_nonneg fun l _ => Real.rpow_nonneg ht0.le _,
    ← Real.rpow_sum_of_pos ht0, ← mul_sum]
  have hrest : ∑ l : {j // ¬ p j}, w l = 1 - w i := by
    rw [← Finset.sum_subtype (univ.erase i) (fun j => by simp [p]) w,
      Finset.sum_erase_eq_sub (mem_univ i), hsum]
  rw [hrest, mul_sub, mul_one, inv_mul_cancel₀ hi]

omit [Fintype V] in
-- The event that token `i` wins is measurable.
private theorem measurableSet_win [Finite V] (w : V → ℝ) (i : V) :
    MeasurableSet {u : V → ℝ | ∀ j, j ≠ i → w j ≠ 0 → u j ^ (w j)⁻¹ < u i ^ (w i)⁻¹} := by
  have hEq : {u : V → ℝ | ∀ j, j ≠ i → w j ≠ 0 → u j ^ (w j)⁻¹ < u i ^ (w i)⁻¹} =
      ⋂ j, ⋂ (_ : j ≠ i), ⋂ (_ : w j ≠ 0), {u : V → ℝ | u j ^ (w j)⁻¹ < u i ^ (w i)⁻¹} := by
    ext u
    simp
  rw [hEq]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    measurableSet_lt (by fun_prop) (by fun_prop)

-- The integral of `t ^ r` over `[0, 1]` is `1 / (r + 1)` for `r ≥ 0`.
private theorem lintegral_rpow_Icc {r : ℝ} (hr : 0 ≤ r) :
    ∫⁻ t in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (t ^ r) = ENNReal.ofReal (1 / (r + 1)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), Real.one_rpow]
    ring
  · exact (Real.continuous_rpow_const hr).integrableOn_Icc
  · exact ae_restrict_of_forall_mem measurableSet_Icc fun t ht => Real.rpow_nonneg ht.1 r

-- Token `i` of positive weight wins with probability `w i`.
private theorem measure_win (w : V → ℝ) (hw : ∀ j, 0 ≤ w j) (hsum : ∑ j, w j = 1) {i : V}
    (hi : w i ≠ 0) :
    (Measure.pi fun _ : V => volume.restrict (Set.Icc (0 : ℝ) 1))
      {u | ∀ j, j ≠ i → w j ≠ 0 → u j ^ (w j)⁻¹ < u i ^ (w i)⁻¹} = ENNReal.ofReal (w i) := by
  have hwi : 0 < w i := lt_of_le_of_ne (hw i) (Ne.symm hi)
  have h := lintegral_win w hw hsum hi (g := fun _ => 1) measurable_const
  rw [lintegral_indicator_const (measurableSet_win w i), one_mul] at h
  have hle : w i ≤ 1 := by
    have := Finset.single_le_sum (fun j _ => hw j) (mem_univ i)
    linarith
  have hr : 0 ≤ (w i)⁻¹ - 1 := by
    have := one_le_inv_iff₀.2 ⟨hwi, hle⟩
    linarith
  rw [h]
  simp_rw [one_mul]
  rw [lintegral_rpow_Icc hr, show (w i)⁻¹ - 1 + 1 = (w i)⁻¹ by ring, one_div, inv_inv]

-- The terms `1 / ((n + 1) (n + 1 + a))` are summable for `a ≥ 0`.
private theorem summable_terms {a : ℝ} (ha : 0 ≤ a) :
    Summable fun n : ℕ => 1 / (((n : ℝ) + 1) * (n + 1 + a)) := by
  have hs : Summable fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2 := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
    simpa using this
  refine hs.of_nonneg_of_le (fun n => by positivity) fun n => ?_
  rw [sq]
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

-- The score `-log(1 - t)` of the winner, against the seed density `t ^ (a - 1)`, `a ≥ 1`.
private theorem lintegral_score {a : ℝ} (ha : 1 ≤ a) :
    ∫⁻ t in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (-Real.log (1 - t)) * ENNReal.ofReal (t ^ (a - 1)) =
      ENNReal.ofReal (∑' n : ℕ, 1 / (((n : ℝ) + 1) * (n + 1 + a))) := by
  rw [setLIntegral_congr (Ico_ae_eq_Icc (a := (0 : ℝ)) (b := 1)).symm]
  -- The integrand is a series of powers on `[0, 1)`.
  have hser : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      ENNReal.ofReal (-Real.log (1 - t)) * ENNReal.ofReal (t ^ (a - 1)) =
        ∑' n : ℕ, ENNReal.ofReal (1 / ((n : ℝ) + 1) * t ^ ((n : ℝ) + a)) := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t < 1 := ht.2
    have hpow : ∀ n : ℕ, t ^ (n + 1) / (n + 1) * t ^ (a - 1) =
        1 / ((n : ℝ) + 1) * t ^ ((n : ℝ) + a) := by
      intro n
      have hn : (0 : ℝ) ≤ n := n.cast_nonneg
      have hexp : ((n + 1 : ℕ) : ℝ) + (a - 1) = (n : ℝ) + a := by
        push_cast
        ring
      rw [div_mul_eq_mul_div, ← Real.rpow_natCast,
        ← Real.rpow_add' ht0 (ne_of_gt (by push_cast; linarith)), hexp]
      ring
    have hs := (Real.hasSum_pow_div_log_of_abs_lt_one
      (abs_lt.2 ⟨by linarith, ht1⟩)).mul_right (t ^ (a - 1))
    rw [funext hpow] at hs
    have hlog : 0 ≤ -Real.log (1 - t) := by
      have := Real.log_nonpos (by linarith) (by linarith : 1 - t ≤ 1)
      linarith
    rw [← ENNReal.ofReal_mul hlog, ← hs.tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (fun n => by
        have := Real.rpow_nonneg ht0 ((n : ℝ) + a)
        positivity) hs.summable]
  rw [setLIntegral_congr_fun measurableSet_Ico hser,
    lintegral_tsum fun n => by fun_prop]
  have hterm : ∀ n : ℕ, ∫⁻ t in Set.Ico (0 : ℝ) 1,
      ENNReal.ofReal (1 / ((n : ℝ) + 1) * t ^ ((n : ℝ) + a)) =
        ENNReal.ofReal (1 / (((n : ℝ) + 1) * (n + 1 + a))) := by
    intro n
    rw [setLIntegral_congr (Ico_ae_eq_Icc (a := (0 : ℝ)) (b := 1))]
    simp_rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1))]
    rw [lintegral_const_mul _ (by fun_prop), lintegral_rpow_Icc (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
    ring
  simp_rw [hterm]
  rw [ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (summable_terms (by linarith))]

/-! ### The series of the mean score -/

-- The terms `1 / (n + 1) - 1 / (n + 1 + x)` are nonnegative for `x ≥ 0`.
private theorem term_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    0 ≤ 1 / ((n : ℝ) + 1) - 1 / (n + 1 + x) := by
  have := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (n : ℝ) + 1)
    (by linarith : (n : ℝ) + 1 ≤ n + 1 + x)
  linarith

-- The terms increase with `x`, strictly at `n = 0`.
private theorem term_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (n : ℕ) :
    1 / ((n : ℝ) + 1) - 1 / (n + 1 + x) ≤ 1 / ((n : ℝ) + 1) - 1 / (n + 1 + y) := by
  have := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (n : ℝ) + 1 + x)
    (by linarith : (n : ℝ) + 1 + x ≤ n + 1 + y)
  linarith

-- The series of the terms is summable for `x ≥ 0`.
private theorem summable_term {x : ℝ} (hx : 0 ≤ x) :
    Summable fun n : ℕ => 1 / ((n : ℝ) + 1) - 1 / (n + 1 + x) := by
  refine ((summable_terms hx).mul_left x).congr fun n => ?_
  have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have : (0 : ℝ) < (n : ℝ) + 1 + x := by positivity
  field_simp
  ring

-- At a natural number `m` the series is the harmonic number `H_m`.
private theorem tsum_term_natCast (m : ℕ) :
    ∑' n : ℕ, (1 / ((n : ℝ) + 1) - 1 / (n + 1 + m)) = harmonic m := by
  have hnn := term_nonneg (Nat.cast_nonneg (α := ℝ) m)
  refine ((hasSum_iff_tendsto_nat_of_nonneg hnn _).2 ?_).tsum_eq
  have hpart : ∀ N : ℕ, ∑ n ∈ range N, (1 / ((n : ℝ) + 1) - 1 / (n + 1 + m)) =
      harmonic m - ∑ j ∈ range m, 1 / ((N : ℝ) + 1 + j) := by
    intro N
    induction N with
    | zero =>
      simp only [range_zero, sum_empty, Nat.cast_zero, zero_add]
      push_cast [harmonic]
      simp [add_comm]
    | succ N ih =>
      rw [sum_range_succ, ih]
      have hshift := sum_range_succ' (fun j : ℕ => 1 / ((N : ℝ) + 1 + j)) m
      rw [sum_range_succ] at hshift
      have hcongr : ∑ j ∈ range m, 1 / (((N + 1 : ℕ) : ℝ) + 1 + j) =
          ∑ j ∈ range m, 1 / ((N : ℝ) + 1 + ((j + 1 : ℕ) : ℝ)) :=
        sum_congr rfl fun j _ => by push_cast; ring_nf
      rw [hcongr]
      simp only [Nat.cast_zero, add_zero] at hshift
      linarith
  simp_rw [hpart]
  have hlim : Filter.Tendsto (fun N : ℕ => ∑ j ∈ range m, 1 / ((N : ℝ) + 1 + j))
      Filter.atTop (nhds 0) := by
    rw [show (0 : ℝ) = ∑ j ∈ range m, (0 : ℝ) by simp]
    refine tendsto_finsetSum _ fun j _ => ?_
    refine squeeze_zero (fun N => by positivity) (fun N => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact one_div_le_one_div_of_le (by positivity) (by linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)])
  simpa using (tendsto_const_nhds (x := (harmonic m : ℝ))).sub hlim

-- Tangent line of `x ↦ 1 / (c + x)` at `m`: its gap is `(x - m)² / ((c + m)² (c + x))`.
private theorem inv_tangent_gap {c x m : ℝ} (hc : 0 < c) (hx : 0 ≤ x) (hm : 0 ≤ m) :
    1 / (c + x) - (1 / (c + m) - (x - m) / (c + m) ^ 2) =
      (x - m) ^ 2 / ((c + m) ^ 2 * (c + x)) := by
  have h1 : c + x ≠ 0 := by positivity
  have h2 : c + m ≠ 0 := by positivity
  field_simp
  ring

-- With weights of sum one and weighted mean `k` of the points `a`, the weighted mean of
-- `1 / (c + a)` exceeds `1 / (c + k)` by the weighted gaps of the tangent line at `k`.
private theorem sum_weight_inv (w a : V → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hsum : ∑ i, w i = 1) {k c : ℝ} (hk : 0 ≤ k) (hc : 0 < c) (hmean : ∑ i, w i * a i = k) :
    ∑ i, w i * (1 / (c + a i)) =
      1 / (c + k) + ∑ i, w i * ((a i - k) ^ 2 / ((c + k) ^ 2 * (c + a i))) := by
  have hterm : ∀ i, w i * (1 / (c + a i)) =
      w i * (1 / (c + k)) - (w i * a i - w i * k) / (c + k) ^ 2 +
        w i * ((a i - k) ^ 2 / ((c + k) ^ 2 * (c + a i))) := fun i => by
    rw [← inv_tangent_gap hc (ha i) hk]
    ring
  rw [sum_congr rfl fun i _ => hterm i, sum_add_distrib, sum_sub_distrib, ← sum_mul, hsum,
    ← sum_div, sum_sub_distrib, hmean, ← sum_mul, hsum]
  ring

/-! ### Scores of an unmarked text -/

-- A uniform seed `v` has score `-log(1 - v)` above `x ≥ 0` with probability `e^{-x}`.
private theorem unif_score_gt {x : ℝ} (hx : 0 ≤ x) :
    (volume.restrict (Set.Icc (0 : ℝ) 1)).real {v | x < -Real.log (1 - v)} = Real.exp (-x) := by
  have he : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hset : {v : ℝ | x < -Real.log (1 - v)} ∩ Set.Icc 0 1 = Set.Ioo (1 - Real.exp (-x)) 1 := by
    ext v
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Ioo]
    constructor
    · rintro ⟨h, -, h1⟩
      rcases eq_or_lt_of_le h1 with rfl | h1
      · simp only [sub_self, Real.log_zero, neg_zero] at h
        linarith
      · have hlt : Real.log (1 - v) < -x := by linarith
        have := (Real.log_lt_iff_lt_exp (by linarith)).1 hlt
        exact ⟨by linarith, h1⟩
    · rintro ⟨h0, h1⟩
      have hlt : 1 - v < Real.exp (-x) := by linarith
      have := (Real.log_lt_iff_lt_exp (by linarith)).2 hlt
      exact ⟨by linarith, by linarith [Real.exp_pos (-x)], h1.le⟩
  rw [measureReal_def, Measure.restrict_apply' measurableSet_Icc, hset, Real.volume_Ioo,
    ENNReal.toReal_ofReal (by linarith [Real.exp_pos (-x)])]
  ring

-- The moment generating function of the score of a uniform seed, at `0 ≤ l < 1`.
private theorem integral_exp_score {l : ℝ} (hl1 : l < 1) :
    Integrable (fun v => Real.exp (l * -Real.log (1 - v))) (volume.restrict (Set.Icc (0 : ℝ) 1)) ∧
      ∫ v, Real.exp (l * -Real.log (1 - v)) ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) =
        1 / (1 - l) := by
  have heq : Set.EqOn (fun v => Real.exp (l * -Real.log (1 - v))) (fun v => (1 - v) ^ (-l))
      (Set.Ico 0 1) := fun v hv => by
    simp only
    rw [Real.rpow_def_of_pos (by linarith [hv.2])]
    ring_nf
  have hae : (fun v => Real.exp (l * -Real.log (1 - v))) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
      fun v => (1 - v) ^ (-l) := by
    rw [← Measure.restrict_congr_set (Ico_ae_eq_Icc (a := (0 : ℝ)) (b := 1))]
    exact (ae_restrict_iff' measurableSet_Ico).2 (ae_of_all _ heq)
  have hII : IntervalIntegrable (fun v : ℝ => (1 - v) ^ (-l)) volume 0 1 := by
    have := (intervalIntegral.intervalIntegrable_rpow' (r := -l) (a := 0) (b := 1)
      (by linarith)).comp_sub_left 1
    simpa using this.symm
  have hint : Integrable (fun v : ℝ => (1 - v) ^ (-l)) (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).1 hII
  refine ⟨hint.congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_left (fun v : ℝ => v ^ (-l)) 1]
  simp only [sub_self, sub_zero]
  rw [integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), Real.one_rpow]
  ring

/-- **With independent seeds uniform on $[0, 1]$, almost surely one token of positive probability
maximizes $u_y^{1/p(y)}$, and this token is $y$ with probability $p(y)$.** Let $V$ be a finite set
of tokens, $p$ a probability law on $V$, and $u_y$, $y \in V$, independent random variables, each
uniform on $[0, 1]$. Then

1. almost surely there is exactly one token $y$ with $p(y) > 0$ such that
   $u_z^{1/p(z)} \le u_y^{1/p(y)}$ for every token $z$ with $p(z) > 0$;
2. for every token $y$ with $p(y) > 0$, the probability that $u_z^{1/p(z)} < u_y^{1/p(y)}$ for
   every other token $z$ with $p(z) > 0$ is $p(y)$.

Source: item 2 is the logit choice probability of D. McFadden, *Conditional logit analysis of
qualitative choice behavior*, in P. Zarembka (ed.), Frontiers in Econometrics, Academic Press
(1973), after the change of variables $\varepsilon_y = -\log(-\log u_y)$, which makes the shocks
Gumbel and $\log p(y) + \varepsilon_y$ increasing in $u_y^{1/p(y)}$; the choice by the largest
$u_y^{1/p(y)}$ and, in substance, its law $p$ are in the watermark of S. Aaronson, talk (2022), and
in the exponential minimum sampling of R. Kuditipudi, J. Thickstun, T. Hashimoto and P. Liang,
*Robust Distortion-free Watermarks for Language Models*, Transactions on Machine Learning Research
(2024). Derived here: the statement in this form, with its proof. -/
theorem exponential_choice_law (p : PMF V) :
    let w : V → ℝ := fun z => (p z).toReal
    let μ := Measure.pi fun _ : V => volume.restrict (Set.Icc (0 : ℝ) 1)
    (∀ᵐ u ∂μ, ∃! y, w y ≠ 0 ∧ ∀ z, w z ≠ 0 → u z ^ (w z)⁻¹ ≤ u y ^ (w y)⁻¹) ∧
      ∀ y, w y ≠ 0 →
        μ.real {u | ∀ z, z ≠ y → w z ≠ 0 → u z ^ (w z)⁻¹ < u y ^ (w y)⁻¹} = w y := by
  intro w μ
  classical
  have hw : ∀ j, 0 ≤ w j := fun j => ENNReal.toReal_nonneg
  have hsum : ∑ j, w j = 1 := MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one p
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := isProbabilityMeasure_unif
  set E : V → Set (V → ℝ) := fun i => {u | ∀ j, j ≠ i → w j ≠ 0 → u j ^ (w j)⁻¹ < u i ^ (w i)⁻¹}
    with hE
  refine ⟨?_, fun i hi => by rw [measureReal_def, measure_win w hw hsum hi,
    ENNReal.toReal_ofReal (hw i)]⟩
  -- Almost surely some token of positive weight wins.
  have hdisj : Set.PairwiseDisjoint (↑(univ.filter fun i => w i ≠ 0) : Set V) E := by
    intro i hi i' hi' hii'
    refine Set.disjoint_left.2 fun u hu hu' => ?_
    have h1 := hu i' (Ne.symm hii') (mem_filter.1 (Finset.mem_coe.1 hi')).2
    have h2 := hu' i hii' (mem_filter.1 (Finset.mem_coe.1 hi)).2
    linarith
  have hU : μ (⋃ i ∈ univ.filter fun i => w i ≠ 0, E i) = 1 := by
    rw [measure_biUnion_finset hdisj fun i _ => measurableSet_win w i,
      sum_congr rfl fun i hi => measure_win w hw hsum (mem_filter.1 hi).2,
      ← ENNReal.ofReal_sum_of_nonneg fun i _ => hw i, sum_filter_ne_zero, hsum, ENNReal.ofReal_one]
  have hm : MeasurableSet (⋃ i ∈ univ.filter fun i => w i ≠ 0, E i) :=
    MeasurableSet.biUnion (Finset.countable_toSet _) fun i _ => measurableSet_win w i
  have hcompl := (prob_compl_eq_zero_iff hm).2 hU
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hcompl] with u hu
  simp only [Set.mem_compl_iff, not_not, Set.mem_iUnion, mem_filter, mem_univ, true_and,
    exists_prop] at hu
  obtain ⟨i, hi, hiE⟩ := hu
  refine ⟨i, ⟨hi, fun j hj => ?_⟩, fun i' ⟨hi', hle⟩ => ?_⟩
  · by_cases hji : j = i
    · rw [hji]
    · exact (hiE j hji hj).le
  · by_contra hne
    have h1 := hiE i' hne hi'
    have h2 := hle i hi
    linarith

/-- **For a fixed text of $T$ tokens and seeds that are independent and uniform on $[0, 1]$, the
scores $-\log(1 - u)$ of its tokens are independent with $P(\text{score} > x) = e^{-x}$ for
$x \ge 0$, and for $T \ge 1$ and $x \ge T$ their sum is at least $x$ with probability at most
$(x/T)^T e^{T - x}$.** Let $V$ be a finite set of tokens, $T$ a natural number,
$y_0, \dots, y_{T-1}$ tokens, and $u_{t, z}$, for $t < T$ and $z \in V$, independent random
variables, each uniform on $[0, 1]$. Let $s_t = -\log(1 - u_{t, y_t})$ be the score of the token at
position $t$, with $\log 0 = 0$. Then

1. the scores $s_0, \dots, s_{T-1}$ are independent;
2. $P(s_t > x) = e^{-x}$ for every position $t$ and every real $x \ge 0$;
3. if $T \ge 1$, then $P(s_0 + \dots + s_{T-1} \ge x) \le (x/T)^T e^{T - x}$ for every real
   $x \ge T$.

Source: the sum of the scores of an unmarked text is the test statistic of the watermark of
S. Aaronson, talk (2022), and its law, a sum of independent exponential variables, is used for
the detection test in P. Fernandez, A. Chaffin, K. Tit, V. Chappelier and T. Furon, *Three
Bricks to Consolidate Watermarks for Large Language Models*, IEEE International Workshop on
Information Forensics and Security (2023); item 3 is the bound of the method of H. Chernoff,
*A measure of asymptotic efficiency for tests of a hypothesis based on the sum of observations*,
Annals of Mathematical Statistics 23 (1952), here for exponential variables. Derived here: the
statements in this form, with their proofs. -/
theorem scores_of_unmarked {T : ℕ} (y : Fin T → V) :
    let μ := Measure.pi fun _ : Fin T =>
      Measure.pi fun _ : V => volume.restrict (Set.Icc (0 : ℝ) 1)
    let s : Fin T → (Fin T → V → ℝ) → ℝ := fun t ω => -Real.log (1 - ω t (y t))
    iIndepFun s μ ∧ (∀ t, ∀ x : ℝ, 0 ≤ x → μ.real {ω | x < s t ω} = Real.exp (-x)) ∧
      ∀ x : ℝ, 0 < T → (T : ℝ) ≤ x →
        μ.real {ω | x ≤ ∑ t, s t ω} ≤ (x / T) ^ T * Real.exp (T - x) := by
  intro μ s
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := isProbabilityMeasure_unif
  set ν := volume.restrict (Set.Icc (0 : ℝ) 1) with hν
  have hg : Measurable fun v : ℝ => -Real.log (1 - v) := by fun_prop
  have hs_meas : ∀ t, Measurable (s t) := fun t =>
    hg.comp ((measurable_pi_apply (y t)).comp (measurable_pi_apply t))
  have hind : iIndepFun s μ :=
    iIndepFun_pi (X := fun t (u : V → ℝ) => -Real.log (1 - u (y t)))
      fun t => (hg.comp (measurable_pi_apply _)).aemeasurable
  -- The seed read by the score of token `t` has the uniform law.
  have hmarg : ∀ t, μ.map (fun ω => ω t (y t)) = ν := fun t => by
    have h1 := (measurePreserving_eval (fun _ : Fin T => Measure.pi fun _ : V => ν) t).map_eq
    have h2 := (measurePreserving_eval (fun _ : V => ν) (y t)).map_eq
    rw [show (fun ω : Fin T → V → ℝ => ω t (y t)) =
        (fun u : V → ℝ => u (y t)) ∘ (fun ω => ω t) from rfl,
      ← Measure.map_map (measurable_pi_apply _) (measurable_pi_apply _), h1, h2]
  have hπ : ∀ t, Measurable fun ω : Fin T → V → ℝ => ω t (y t) := fun t =>
    (measurable_pi_apply (y t)).comp (measurable_pi_apply t)
  have hexp : ∀ l : ℝ, Measurable fun v : ℝ => Real.exp (l * -Real.log (1 - v)) := fun l =>
    Real.measurable_exp.comp (hg.const_mul l)
  refine ⟨hind, fun t x hx => ?_, fun x hT hx => ?_⟩
  · have h := map_measureReal_apply (μ := μ) (hπ t)
      (measurableSet_lt measurable_const hg : MeasurableSet {v : ℝ | x < -Real.log (1 - v)})
    rw [hmarg t] at h
    rw [← unif_score_gt hx, h]
    rfl
  · have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
    have hxpos : 0 < x := lt_of_lt_of_le hTpos hx
    set l := 1 - T / x with hl
    have hl0 : 0 ≤ l := by
      have : (T : ℝ) / x ≤ 1 := (div_le_one hxpos).2 hx
      linarith
    have hl1 : l < 1 := by
      have : 0 < (T : ℝ) / x := div_pos hTpos hxpos
      linarith
    have hint : ∀ t, Integrable (fun ω => Real.exp (l * s t ω)) μ := fun t => by
      have h := (integral_exp_score hl1).1
      rw [← hν, ← hmarg t] at h
      exact (integrable_map_measure (hexp l).aestronglyMeasurable (hπ t).aemeasurable).1 h
    have hmgf : ∀ t, mgf (s t) μ l = 1 / (1 - l) := fun t => by
      rw [mgf, ← (integral_exp_score hl1).2, ← hν, ← hmarg t,
        integral_map (hπ t).aemeasurable (hexp l).aestronglyMeasurable]
    have key := measure_ge_le_exp_mul_mgf (X := ∑ t ∈ univ, s t) (μ := μ) x hl0
      (hind.integrable_exp_mul_sum hs_meas fun t _ => hint t)
    rw [hind.mgf_sum hs_meas, prod_congr rfl fun t _ => hmgf t, prod_const, card_univ,
      Fintype.card_fin] at key
    have hset : {ω | x ≤ ∑ t, s t ω} = {ω | x ≤ (∑ t ∈ univ, s t) ω} := by
      ext ω
      simp [Finset.sum_apply]
    rw [hset]
    refine key.trans_eq ?_
    have h1l : 1 - l = T / x := by rw [hl]; ring
    rw [h1l, one_div_div, mul_comm]
    congr 1
    rw [hl]
    congr 1
    field_simp
    ring

/-- **With independent seeds uniform on $[0, 1]$, the token that maximizes $u_y^{1/p(y)}$ among
the tokens of positive probability has mean score $\sum_y p(y) H(1/p(y))$, where
$H(x) = \sum_{n \ge 0} (1/(n + 1) - 1/(n + 1 + x))$.** Let $V$ be a finite set of tokens, $p$ a
probability law on $V$, and $u_y$, $y \in V$, independent random variables, each uniform on
$[0, 1]$. For a token $y$ with $p(y) > 0$ let $W_y$ be the event that
$u_z^{1/p(z)} < u_y^{1/p(y)}$ for every other token $z$ with $p(z) > 0$, so that the events $W_y$
are disjoint and, almost surely, one of them holds. Then the mean of
$\sum_y [W_y] \bigl(-\log(1 - u_y)\bigr)$, the score of the chosen token on the event that the
maximizer is unique, is

$$\sum_{y \in V} p(y)\, H\bigl(1/p(y)\bigr),$$

with $\log 0 = 0$, $[W_y] = 0$ for $p(y) = 0$, and for such a token $1/p(y)$ read as $0$, so
that its term $p(y) H(0)$ is $0$.

Source: the score is that of the watermark of S. Aaronson, talk (2022); the choice by the
largest $u_y^{1/p(y)}$ is also the exponential minimum sampling of R. Kuditipudi, J. Thickstun,
T. Hashimoto and P. Liang, *Robust Distortion-free Watermarks for Language Models*, Transactions
on Machine Learning Research (2024). In substance, the mean score is in P. Fernandez, A. Chaffin,
K. Tit, V. Chappelier and T. Furon, *Three Bricks to Consolidate Watermarks for Large Language
Models*, IEEE International Workshop on Information Forensics and Security (2023), written with
the digamma function, $H(x) = \psi(x + 1) + \gamma_{\mathrm{E}}$. Derived here: its proof. -/
theorem mean_score_of_marked (p : PMF V) :
    let w : V → ℝ := fun z => (p z).toReal
    let μ := Measure.pi fun _ : V => volume.restrict (Set.Icc (0 : ℝ) 1)
    let H : ℝ → ℝ := fun x => ∑' n : ℕ, (1 / ((n : ℝ) + 1) - 1 / (n + 1 + x))
    ∫ u, ∑ y, Set.indicator {u | w y ≠ 0 ∧ ∀ z, z ≠ y → w z ≠ 0 → u z ^ (w z)⁻¹ < u y ^ (w y)⁻¹}
      (fun u => -Real.log (1 - u y)) u ∂μ = ∑ y, w y * H (w y)⁻¹ := by
  intro w μ H
  classical
  have hw : ∀ j, 0 ≤ w j := fun j => ENNReal.toReal_nonneg
  have hsum : ∑ j, w j = 1 := MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one p
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := isProbabilityMeasure_unif
  -- Almost surely every seed lies in `[0, 1]`.
  have hae : ∀ i, ∀ᵐ u ∂μ, u i ∈ Set.Icc (0 : ℝ) 1 := by
    intro i
    have h0 : μ ((fun u : V → ℝ => u i) ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ) = 0 :=
      Measure.pi_eval_preimage_null _ (by rw [Measure.restrict_apply' measurableSet_Icc]; simp)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with u hu
    simpa using hu
  set F : V → (V → ℝ) → ℝ := fun i => Set.indicator
    {u | w i ≠ 0 ∧ ∀ j, j ≠ i → w j ≠ 0 → u j ^ (w j)⁻¹ < u i ^ (w i)⁻¹}
    (fun u => -Real.log (1 - u i)) with hF
  have hFm : ∀ i, Measurable (F i) := fun i => by
    refine Measurable.indicator (by fun_prop) ?_
    by_cases hi : w i = 0
    · simp [hi]
    · simpa [hi] using measurableSet_win w i
  have hFnn : ∀ i, 0 ≤ᵐ[μ] F i := fun i => by
    filter_upwards [hae i] with u hu
    simp only [hF, Set.indicator_apply]
    split_ifs
    · have := Real.log_nonpos (by linarith [hu.2]) (by linarith [hu.1] : 1 - u i ≤ 1)
      simp only [Pi.zero_apply]
      linarith
    · exact le_rfl
  have hH : ∀ i, 0 ≤ w i * H (w i)⁻¹ := fun i => mul_nonneg (hw i) (tsum_nonneg fun n => by
    have := inv_nonneg.2 (hw i)
    have := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (n : ℝ) + 1)
      (by linarith : (n : ℝ) + 1 ≤ n + 1 + (w i)⁻¹)
    linarith)
  have hlint : ∀ i, ∫⁻ u, ENNReal.ofReal (F i u) ∂μ = ENNReal.ofReal (w i * H (w i)⁻¹) := by
    intro i
    by_cases hi : w i = 0
    · simp [hF, hi]
    · have hwi : 0 < w i := lt_of_le_of_ne (hw i) (Ne.symm hi)
      have hle : w i ≤ 1 := by
        have := Finset.single_le_sum (fun j _ => hw j) (mem_univ i)
        linarith
      have hpt : (fun u => ENNReal.ofReal (F i u)) =
          Set.indicator {u : V → ℝ | ∀ j, j ≠ i → w j ≠ 0 → u j ^ (w j)⁻¹ < u i ^ (w i)⁻¹}
            (fun u => ENNReal.ofReal (-Real.log (1 - u i))) := by
        funext u
        simp only [hF, Set.indicator_apply, Set.mem_ofPred_eq, hi, ne_eq, not_false_eq_true,
          true_and]
        split_ifs <;> simp
      rw [hpt, lintegral_win w hw hsum hi (g := fun t => ENNReal.ofReal (-Real.log (1 - t)))
        (by fun_prop), lintegral_score (one_le_inv_iff₀.2 ⟨hwi, hle⟩)]
      congr 1
      simp only [H]
      rw [← tsum_mul_left]
      congr 1
      funext n
      have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have : (0 : ℝ) < (n : ℝ) + 1 + (w i)⁻¹ := by positivity
      field_simp
      ring
  have hint : ∀ i, Integrable (F i) μ := fun i =>
    ⟨(hFm i).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (hFnn i)).2 (by rw [hlint i]; exact ENNReal.ofReal_lt_top)⟩
  rw [integral_finsetSum _ fun i _ => hint i]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_eq_lintegral_of_nonneg_ae (hFnn i) (hFm i).aestronglyMeasurable, hlint i,
    ENNReal.toReal_ofReal (hH i)]

/-- **For a law with $k$ tokens of positive probability, the mean score $\sum_y p(y) H(1/p(y))$
of the watermarked token lies between $1$ and the harmonic number $H_k$; it is $1$ exactly when
the next token is certain, and $H_k$ exactly when the law is uniform on its $k$ tokens.** Let $V$
be a finite set of tokens, $p$ a probability law on $V$, $k$ the number of tokens $y$ with
$p(y) > 0$, and $H(x) = \sum_{n \ge 0} (1/(n + 1) - 1/(n + 1 + x))$ for real $x$; for a token of
probability $0$, $1/p(y)$ is read as $0$, so that its term $p(y) H(0)$ is $0$. Let
$Q = \sum_y p(y) H(1/p(y))$. Then

1. $H(m) = H_m = 1 + 1/2 + \dots + 1/m$ for every natural number $m$;
2. $1 \le Q \le H_k$;
3. $Q = 1$ if and only if $p(y) = 1$ for some token $y$;
4. $Q = H_k$ if and only if $p(y) = 1/k$ for every token $y$ with $p(y) > 0$.

Source: derived here. -/
theorem mean_score_bounds (p : PMF V) :
    let w : V → ℝ := fun z => (p z).toReal
    let H : ℝ → ℝ := fun x => ∑' n : ℕ, (1 / ((n : ℝ) + 1) - 1 / (n + 1 + x))
    let k := #{y | p y ≠ 0}
    (∀ m : ℕ, H m = harmonic m) ∧
      1 ≤ ∑ y, w y * H (w y)⁻¹ ∧ ∑ y, w y * H (w y)⁻¹ ≤ harmonic k ∧
      (∑ y, w y * H (w y)⁻¹ = 1 ↔ ∃ y, p y = 1) ∧
      (∑ y, w y * H (w y)⁻¹ = harmonic k ↔ ∀ y, p y ≠ 0 → w y = 1 / k) := by
  intro w H k
  classical
  have hw : ∀ j, 0 ≤ w j := fun j => ENNReal.toReal_nonneg
  have hsum : ∑ j, w j = 1 := MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one p
  have hwp : ∀ i, w i ≠ 0 ↔ p i ≠ 0 := fun i => by
    simp [w, ENNReal.toReal_eq_zero_iff, p.apply_ne_top i]
  have hle : ∀ i, w i ≤ 1 := fun i => by
    have := Finset.single_le_sum (fun j _ => hw j) (mem_univ i)
    linarith
  have ha : ∀ i, 0 ≤ (w i)⁻¹ := fun i => inv_nonneg.2 (hw i)
  have hH : ∀ m : ℕ, H m = harmonic m := tsum_term_natCast
  have hH1 : H 1 = 1 := by simpa using hH 1
  -- The weighted mean of the points `1 / w i` is the number of tokens of positive probability.
  have hmean : ∑ i, w i * (w i)⁻¹ = k := by
    rw [show k = #{y | p y ≠ 0} from rfl, ← sum_boole]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : w i = 0
    · simp [hi, show p i = 0 from not_not.1 fun h => (hwp i).2 h hi]
    · simp [mul_inv_cancel₀ hi, (hwp i).1 hi]
  -- The mean score as one series.
  have hsplit : ∑ i, w i * H (w i)⁻¹ =
      ∑' n : ℕ, (1 / ((n : ℝ) + 1) - ∑ i, w i * (1 / ((n : ℝ) + 1 + (w i)⁻¹))) := by
    simp only [H]
    simp_rw [← tsum_mul_left]
    rw [← Summable.tsum_finsetSum fun i _ => (summable_term (ha i)).mul_left (w i)]
    refine tsum_congr fun n => ?_
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, hsum, one_mul]
  have hgap : ∀ n : ℕ, ∑ i, w i * (1 / ((n : ℝ) + 1 + (w i)⁻¹)) =
      1 / ((n : ℝ) + 1 + k) + ∑ i, w i * (((w i)⁻¹ - k) ^ 2 /
        (((n : ℝ) + 1 + k) ^ 2 * ((n : ℝ) + 1 + (w i)⁻¹))) := fun n =>
    sum_weight_inv w (fun i => (w i)⁻¹) ha hsum (Nat.cast_nonneg _) (by positivity) hmean
  have hgap_nn : ∀ n : ℕ, 0 ≤ ∑ i, w i * (((w i)⁻¹ - k) ^ 2 /
      (((n : ℝ) + 1 + k) ^ 2 * ((n : ℝ) + 1 + (w i)⁻¹))) := fun n =>
    sum_nonneg fun i _ => mul_nonneg (hw i) (div_nonneg (sq_nonneg _) (by
      have := ha i
      positivity))
  have hsum_le : ∀ n : ℕ, 1 / ((n : ℝ) + 1) - ∑ i, w i * (1 / ((n : ℝ) + 1 + (w i)⁻¹)) ≤
      1 / ((n : ℝ) + 1) - 1 / (n + 1 + k) := fun n => by
    rw [hgap n]
    linarith [hgap_nn n]
  have hsumm : Summable fun n : ℕ =>
      1 / ((n : ℝ) + 1) - ∑ i, w i * (1 / ((n : ℝ) + 1 + (w i)⁻¹)) := by
    refine (summable_sum (s := univ) fun i _ =>
      (summable_term (ha i)).mul_left (w i)).congr fun n => ?_
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, hsum, one_mul]
  -- Lower bound: `H x ≥ H 1 = 1` for `x ≥ 1`, strictly for `x > 1`.
  have hHge : ∀ i, w i ≠ 0 → 1 ≤ H (w i)⁻¹ := fun i hi => by
    have h1 : (1 : ℝ) ≤ (w i)⁻¹ := one_le_inv_iff₀.2 ⟨lt_of_le_of_ne (hw i) (Ne.symm hi), hle i⟩
    rw [← hH1]
    exact Summable.tsum_le_tsum (term_le zero_le_one h1) (summable_term zero_le_one)
      (summable_term (ha i))
  have hHgt : ∀ i, w i ≠ 0 → w i ≠ 1 → 1 < H (w i)⁻¹ := fun i hi hi1 => by
    have hwi : 0 < w i := lt_of_le_of_ne (hw i) (Ne.symm hi)
    have h1 : (1 : ℝ) < (w i)⁻¹ := one_lt_inv_iff₀.2 ⟨hwi, lt_of_le_of_ne (hle i) hi1⟩
    rw [← hH1]
    refine Summable.tsum_lt_tsum (i := 0) (term_le zero_le_one h1.le) ?_
      (summable_term zero_le_one) (summable_term (ha i))
    have := one_div_lt_one_div_of_lt (by positivity : (0 : ℝ) < (0 : ℕ) + 1 + 1)
      (by linarith : ((0 : ℕ) : ℝ) + 1 + 1 < (0 : ℕ) + 1 + (w i)⁻¹)
    linarith
  have hlow : ∀ i, w i ≤ w i * H (w i)⁻¹ := fun i => by
    by_cases hi : w i = 0
    · simp [hi]
    · have := hHge i hi
      nlinarith [hw i]
  refine ⟨hH, ?_, ?_, ?_, ?_⟩
  · calc (1 : ℝ) = ∑ i, w i := hsum.symm
      _ ≤ _ := sum_le_sum fun i _ => hlow i
  · rw [hsplit, ← hH k]
    exact Summable.tsum_le_tsum hsum_le hsumm (summable_term (Nat.cast_nonneg _))
  · constructor
    · intro hQ
      obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
        by_contra h
        push Not at h
        simp [h] at hsum
      refine ⟨i, (ENNReal.toReal_eq_one_iff _).1 ?_⟩
      by_contra hi1
      have hlt : w i < w i * H (w i)⁻¹ := by
        have := hHgt i hi hi1
        nlinarith [lt_of_le_of_ne (hw i) (Ne.symm hi)]
      have : ∑ j, w j < ∑ j, w j * H (w j)⁻¹ :=
        sum_lt_sum (fun j _ => hlow j) ⟨i, mem_univ i, hlt⟩
      linarith
    · rintro ⟨i, hi⟩
      have hwi : w i = 1 := by simp [w, hi]
      have hrest := add_sum_erase univ w (mem_univ i)
      rw [hsum, hwi] at hrest
      have hzero : ∀ j, j ≠ i → w j = 0 := fun j hj =>
        (sum_eq_zero_iff_of_nonneg fun l _ => hw l).1 (by linarith) j
          (mem_erase.2 ⟨hj, mem_univ _⟩)
      rw [sum_eq_single i (fun j _ hj => by rw [hzero j hj, zero_mul]) (by simp), hwi, inv_one,
        one_mul, hH1]
  · constructor
    · intro hQ i hi
      have hi' : w i ≠ 0 := (hwp i).2 hi
      by_contra hne
      have hik : (w i)⁻¹ ≠ k := fun h => hne (by
        rw [← h, one_div, inv_inv])
      -- The gap at `n = 0` is positive.
      have hpos : 0 < ∑ j, w j * (((w j)⁻¹ - k) ^ 2 /
          ((((0 : ℕ) : ℝ) + 1 + k) ^ 2 * (((0 : ℕ) : ℝ) + 1 + (w j)⁻¹))) := by
        refine lt_of_lt_of_le ?_ (single_le_sum (fun j _ => mul_nonneg (hw j)
          (div_nonneg (sq_nonneg _) (by have := ha j; positivity)))
            (mem_univ i))
        have : 0 < ((w i)⁻¹ - k) ^ 2 := by
          have : (w i)⁻¹ - k ≠ 0 := fun h => hik (by linarith)
          positivity
        have := ha i
        exact mul_pos (lt_of_le_of_ne (hw i) (Ne.symm hi')) (by positivity)
      have hlt : 1 / (((0 : ℕ) : ℝ) + 1) - ∑ j, w j * (1 / (((0 : ℕ) : ℝ) + 1 + (w j)⁻¹)) <
          1 / (((0 : ℕ) : ℝ) + 1) - 1 / ((0 : ℕ) + 1 + k) := by
        rw [hgap 0]
        linarith
      have := Summable.tsum_lt_tsum hsum_le hlt hsumm (summable_term (Nat.cast_nonneg k))
      have hk' : ∑' n : ℕ, (1 / ((n : ℝ) + 1) - 1 / (n + 1 + k)) = harmonic k := hH k
      rw [← hsplit, hk'] at this
      linarith
    · intro h
      have hk : (k : ℝ) ≠ 0 := by
        have hpos : 0 < k := by
          obtain ⟨i, hi⟩ : ∃ i, p i ≠ 0 := by
            by_contra hall
            push Not at hall
            simp [w, hall] at hsum
          exact card_pos.2 ⟨i, by simpa using hi⟩
        exact_mod_cast hpos.ne'
      have hterm : ∀ i, w i * H (w i)⁻¹ = w i * harmonic k := fun i => by
        by_cases hi : p i = 0
        · simp [w, hi]
        · rw [h i hi, one_div, inv_inv, hH k]
      rw [sum_congr rfl fun i _ => hterm i, ← sum_mul, hsum, one_mul]

end Cslib.MachineLearning.Sampling.DistortionFreeWatermark
