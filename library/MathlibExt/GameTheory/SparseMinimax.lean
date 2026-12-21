/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ZeroSumLP
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import MathlibExt.GameTheory.MixedPayoffProductMeasure
import MathlibExt.Probability.Concentration.HoeffdingPi
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic

public section

namespace MathlibExt.GameTheory.SparseMinimax

open Convexity Finset ProbabilityTheory MeasureTheory Matrix ZeroSumLP
open scoped ENNReal

private theorem sample_lt {I J : Type*} [Fintype I] [Fintype J] [Nonempty I]
    (D : I → J → ℝ) (p : StdSimplex ℝ J) {a b : ℝ} (hab : a < b)
    (hD : ∀ i j, D i j ∈ Set.Icc a b) {k : ℕ} (hk : 0 < k) {ε : ℝ} (he : 0 < ε)
    (hlog : Real.log (Fintype.card I) < 2 * k * ε ^ 2) : ∃ s : Fin k → J, ∀ i,
    (∑ j, p.weights j * D i j) - (∑ t, D i (s t)) / k < ε*(b-a) := by
  classical
  let _ : MeasurableSpace J := ⊤
  let μ := p.toPMF.toMeasure
  let P : Measure (Fin k → J) := Measure.pi fun _ => μ
  have : IsProbabilityMeasure P := by dsimp [P,μ]; infer_instance
  let mean (i : I) := ∑ j, p.weights j * D i j
  have expect i : ∫ j, D i j ∂μ = mean i := by
    rw [show μ = p.toPMF.toMeasure by rfl, PMF.integral_eq_sum]; simp [mean,StdSimplex.toPMF_apply]
  have K : 0 < (k : ℝ) := by exact_mod_cast hk
  let E (i : I) : Set (Fin k → J) := {s | k*ε*(b-a) ≤ -∑ t, (D i (s t)-mean i)}
  have tail i : P (E i) ≤ ENNReal.ofReal (Real.exp (-2 * k * ε ^ 2)) := by
    have H := measure_pi_le_neg_sum_sub_integral_le (μ := μ) (Measurable.of_discrete (f := D i))
      (hD i) (univ : Finset (Fin k)) (t := k*ε*(b-a)) (by positivity)
    simp only [expect,card_univ,Fintype.card_fin] at H
    convert H using 3; field_simp [K.ne',sub_ne_zero.mpr hab.ne']
  have small : ((Fintype.card I : ℕ) : ℝ) * Real.exp (-2 * k * ε ^ 2) < 1 := by
    have hi : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
    rw [← Real.exp_log hi, ← Real.exp_add, Real.exp_lt_one_iff]; linarith
  have bound : P (⋃ i, E i) < 1 := calc
    _ ≤ ∑ i, P (E i) := measure_iUnion_fintype_le P E
    _ ≤ ∑ _i : I, ENNReal.ofReal (Real.exp (-2 * k * ε ^ 2)) := sum_le_sum fun i _ => tail i
    _ < _ := by
      simp only [sum_const,card_univ,nsmul_eq_mul]
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      exact ENNReal.ofReal_lt_one.mpr small
  obtain ⟨s,hs⟩ : ∃ s, s ∉ ⋃ i, E i := by
    by_contra! h; rw [Set.eq_univ_of_forall h,measure_univ] at bound; exact lt_irrefl _ bound
  refine ⟨s,fun i => ?_⟩
  have avoid : ¬ k*ε*(b-a) ≤ -∑ t, (D i (s t)-mean i) := fun bad => hs (Set.mem_iUnion.mpr ⟨i,bad⟩)
  rw [sum_sub_distrib, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at avoid
  change mean i - _ < _
  rw [sub_lt_comm, lt_div_iff₀ K]; nlinarith

private theorem compact_finite {S I : Type*} [Finite S] [Nonempty S] [Finite I] [Nonempty I]
    (f : S → I → ℝ) {e : ℝ} (test : ∀ z > e, ∃ s, ∀ i, f s i < z) : ∃ s, ∀ i, f s i ≤ e := by
  classical
  let _ := Fintype.ofFinite S; let _ := Fintype.ofFinite I
  choose j _ top using fun s => exists_max_image (univ : Finset I) (f s) univ_nonempty
  obtain ⟨s,_,bot⟩ := exists_min_image (univ : Finset S) (fun t => f t (j t)) univ_nonempty
  refine ⟨s,fun i => (top s i (mem_univ _)).trans ?_⟩
  by_contra! bad; obtain ⟨z,hz⟩ := test (f s (j s)) bad
  exact (hz (j z)).not_ge (bot z (mem_univ z))

private theorem sample_le {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (D : I → J → ℝ) (p : StdSimplex ℝ J) {a b : ℝ} (hab : a ≤ b)
    (hD : ∀ i j, D i j ∈ Set.Icc a b) {k : ℕ} (hk : 0 < k) {ε : ℝ} (he : 0 < ε)
    (hl : Real.log (Fintype.card I) ≤ 2 * k * ε ^ 2) : ∃ s : Fin k → J, ∀ i,
    (∑ j, p.weights j * D i j) - (∑ t, D i (s t)) / k ≤ ε*(b-a) := by
  have K : 0 < (k : ℝ) := by exact_mod_cast hk
  rcases hab.eq_or_lt with rfl|lt
  · refine ⟨fun _ => Classical.choice inferInstance,fun i => ?_⟩
    have same j := le_antisymm (hD i j).2 (hD i j).1
    simp only [same,← sum_mul,p.total_of_fintype,one_mul,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,sub_self,mul_zero]; field_simp; ring_nf; rfl
  · apply compact_finite; intro z hz
    let η := z/(b-a)
    have width := sub_pos.mpr lt
    have more : ε < η := (lt_div_iff₀ width).mpr hz
    have step : ε ^ 2 < η^2 := by nlinarith only [sq_nonneg (η-ε),mul_pos he (sub_pos.mpr more)]
    obtain ⟨s,hs⟩ := sample_lt D p lt hD hk (he.trans more)
      (hl.trans_lt (mul_lt_mul_of_pos_left step (by positivity)))
    exact ⟨s,fun i => (hs i).trans_eq (div_mul_cancel₀ z width.ne')⟩

/-- **Uniform short lists secure the value of a matrix game approximately.** A finite
zero-sum game with $m,n>0$ has row payoffs between $a$ and $b$, inclusive. For $\varepsilon>0$,
a positive list length $k$ with $2k\varepsilon^2\ge\ln n$ suffices for the maximizing row
player; a positive length $l$ with $2l\varepsilon^2\ge\ln m$ suffices for the minimizing
column player. Each plays uniformly over its own list, permitting repeated actions. Against
every pure opposing action, their guarantees are respectively at least $v-\varepsilon(b-a)$
and at most $v+\varepsilon(b-a)$, where $v$ is the mixed minimax value.

Source: R. J. Lipton and N. E. Young, [*Simple Strategies for Large Zero-Sum Games with Applications to Complexity Theory*](https://arxiv.org/pdf/cs/0205035),
STOC 1994, §2, Theorem 2 (arXiv:cs/0205035v1, 18 May 2002). -/
theorem exists_uniform_security {m n k l : ℕ} (hm : 0 < m) (hn : 0 < n) (hk : 0 < k) (hl : 0 < l)
    (A : Matrix (Fin m) (Fin n) ℝ) {a b ε : ℝ} (hab : a ≤ b) (he : 0 < ε)
    (hA : ∀ i j, A i j ∈ Set.Icc a b)
    (hr : Real.log n ≤ 2 * k * ε ^ 2) (hc : Real.log m ≤ 2 * l * ε ^ 2) :
    (∃ s : Fin k → Fin m, ∀ j, matrixGameValue A - ε*(b-a) ≤ (∑ t, A (s t) j) / k) ∧
    (∃ t : Fin l → Fin n, ∀ i, (∑ z, A i (t z)) / l ≤ matrixGameValue A + ε*(b-a)) := by
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨u,w,hu,hw,eu,ew⟩ := exists_isRowLPOptimal_isColLPOptimal hm hn A
  obtain ⟨x,_,hx⟩ := hu.1.exists_stdSimplex; rw [eu] at hx
  obtain ⟨y,_,hy⟩ := hw.1.exists_stdSimplex; rw [ew] at hy
  obtain ⟨s,hs⟩ := sample_le (fun j i => A i j) x hab (fun j i => hA i j) hk he
    (by simpa using hr)
  obtain ⟨t,ht⟩ := sample_le (fun i j => -A i j) y (a := -b) (b := -a) (neg_le_neg hab)
    (fun i j => ⟨neg_le_neg (hA i j).2,neg_le_neg (hA i j).1⟩) hl he (by simpa using hc)
  refine ⟨⟨s,fun j => ?_⟩,⟨t,fun i => ?_⟩⟩
  · have xj := hx j; simp only [vecMul,dotProduct] at xj; linarith [hs j]
  · have yi := hy i; simp only [mulVec,dotProduct] at yi
    have h := ht i; simp only [mul_neg, sum_neg_distrib,neg_div,neg_sub_neg] at h
    rw [show (∑ j, y.weights j * A i j) = ∑ j, A i j * y.weights j by simp only [mul_comm]] at h
    linarith

/-- **Strict security above the sampling threshold.** In a finite zero-sum matrix game with
nonempty move sets and row payoffs in $[a,b]$, assume $a<b$ and $\varepsilon>0$. If
$2k\varepsilon^2>\ln n$ and $2l\varepsilon^2>\ln m$ for positive integers $k,l$, uniform
play over lists of those lengths (with repetitions allowed) secures strictly more than
$v-\varepsilon(b-a)$ for the row player and strictly less than $v+\varepsilon(b-a)$ against
the column player. Here $m,n$ count the available rows and columns and $v$ is the mixed value;
the strict comparisons hold for every pure response by the opponent.

Source: R. J. Lipton and N. E. Young, [*Simple Strategies for Large Zero-Sum Games with Applications to Complexity Theory*](https://arxiv.org/pdf/cs/0205035),
STOC 1994, §2, Theorem 2, strict case (arXiv:cs/0205035v1, 18 May 2002). -/
theorem exists_uniform_security_strict {m n k l : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hk : 0 < k) (hl : 0 < l) (A : Matrix (Fin m) (Fin n) ℝ) {a b ε : ℝ} (hab : a < b)
    (he : 0 < ε) (hA : ∀ i j, A i j ∈ Set.Icc a b)
    (hr : Real.log n < 2 * k * ε ^ 2) (hc : Real.log m < 2 * l * ε ^ 2) :
    (∃ s : Fin k → Fin m, ∀ j, matrixGameValue A - ε*(b-a) < (∑ t, A (s t) j) / k) ∧
    (∃ t : Fin l → Fin n, ∀ i, (∑ z, A i (t z)) / l < matrixGameValue A + ε*(b-a)) := by
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨u,w,hu,hw,eu,ew⟩ := exists_isRowLPOptimal_isColLPOptimal hm hn A
  obtain ⟨x,_,hx⟩ := hu.1.exists_stdSimplex; rw [eu] at hx
  obtain ⟨y,_,hy⟩ := hw.1.exists_stdSimplex; rw [ew] at hy
  obtain ⟨s,hs⟩ := sample_lt (fun j i => A i j) x hab (fun j i => hA i j) hk he
    (by simpa using hr)
  obtain ⟨t,ht⟩ := sample_lt (fun i j => -A i j) y (a := -b) (b := -a) (neg_lt_neg hab)
    (fun i j => ⟨neg_le_neg (hA i j).2,neg_le_neg (hA i j).1⟩) hl he (by simpa using hc)
  refine ⟨⟨s,fun j => ?_⟩,⟨t,fun i => ?_⟩⟩
  · have xj := hx j; simp only [vecMul,dotProduct] at xj; linarith [hs j]
  · have yi := hy i; simp only [mulVec,dotProduct] at yi
    have h := ht i; simp only [mul_neg, sum_neg_distrib,neg_div,neg_sub_neg] at h
    rw [show (∑ j, y.weights j * A i j) = ∑ j, A i j * y.weights j by simp only [mul_comm]] at h
    linarith

end MathlibExt.GameTheory.SparseMinimax
