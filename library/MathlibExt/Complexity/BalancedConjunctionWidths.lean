/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Combinatorics
open Finset Real

private lemma tangent {a x : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    let d := a * log (x/a) + (1-a) * log ((1-x)/(1-a))
    d ≤ 0 ∧ (d = 0 ↔ x = a) := by
  intro d
  have ap := ha.1; have bp := sub_pos.mpr ha.2
  have l := log_le_sub_one_of_pos (div_pos hx.1 ap)
  have r := log_le_sub_one_of_pos (div_pos (sub_pos.mpr hx.2) bp)
  have lin : a*(x/a-1)+(1-a)*((1-x)/(1-a)-1) = 0 := by field_simp; ring
  dsimp only [d]; constructor
  · nlinarith only [lin,mul_le_mul_of_nonneg_left l ap.le,mul_le_mul_of_nonneg_left r bp.le]
  · constructor
    · intro eq; by_contra ne
      have strict := log_lt_sub_one_of_pos (div_pos hx.1 ap)
        (fun h => ne ((div_eq_one_iff_eq ap.ne').mp h))
      nlinarith only [lin,eq,mul_lt_mul_of_pos_left strict ap,mul_le_mul_of_nonneg_left r bp.le]
    · rintro rfl; simp [ap.ne',bp.ne']

/-- **Moving one bit to the shorter of two blocks increases the failure product.**
Let $0<p<1$ and let $b<c$ be natural numbers ($b=0$ is allowed). Then
$(1-p^{b+1})(1-p^c)-(1-p^b)(1-p^{c+1})=(1-p)(p^b-p^c)$, and this difference is
positive. -/
theorem two_block_transfer (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (b c : ℕ) (lt : b < c) :
    (1-p^(b+1))*(1-p^c)-(1-p^b)*(1-p^(c+1)) = (1-p)*(p^b-p^c) ∧
      0 < (1-p)*(p^b-p^c) := by
  refine ⟨by rw [pow_succ,pow_succ]; ring, ?_⟩
  exact mul_pos (sub_pos.mpr hp.2) (sub_pos.mpr (pow_lt_pow_right_of_lt_one₀ hp.1 hp.2 lt))

/-- **Equal block widths maximize the probability that all independent conjunctions fail.**
Suppose bits succeed independently with common probability $0<p<1$. Let $I$ be a finite
index set of $L$ blocks with positive integer widths $k_i$ summing to $La$, for a positive
integer $a$. Then the failure product $\prod_i(1-p^{k_i})$ is at most $(1-p^a)^L$, with
equality if and only if every width is $a$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Fact 4.10, p. 96, which gives the probability that all equal-width
tribes fail under fair bits. The optimization of the failure product over unequal positive
widths at a common interior bias, including strictness, is proved here. -/
theorem balanced_conjunction_widths {I : Type*} [Fintype I] (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (k : I → ℕ) (a : ℕ) (ha : 0 < a) (hk : ∀ i, 0 < k i)
    (budget : (∑ i, k i) = Fintype.card I * a) :
    (∏ i, (1 - p^(k i))) ≤ (1 - p^a)^(Fintype.card I) ∧
      ((∏ i, (1-p^(k i))) = (1-p^a)^(Fintype.card I) ↔ ∀ i, k i = a) := by
  classical
  let A := p^a
  let X := fun i => p^(k i)
  have interior (l : ℕ) (hl : 0 < l) : p^l ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨pow_pos hp.1 _,pow_lt_one₀ hp.1.le hp.2 hl.ne'⟩
  have ap : 0 < A := (interior a ha).1
  have bp : 0 < 1-A := sub_pos.mpr (interior a ha).2
  have xp i : 0 < X i := (interior _ (hk i)).1
  have yp i : 0 < 1-X i := sub_pos.mpr (interior _ (hk i)).2
  let D := fun i => A*log (X i/A)+(1-A)*log ((1-X i)/(1-A))
  have point i := tangent (interior a ha) (interior _ (hk i))
  have z : (∑ i, log (X i / A)) = 0 := by
    dsimp only [X,A]; simp_rw [log_div (pow_ne_zero _ hp.1.ne') (pow_ne_zero _ hp.1.ne'),
      log_pow,sum_sub_distrib,← sum_mul,sum_const,card_univ,nsmul_eq_mul, ← Nat.cast_sum,budget]
    push_cast; ring
  let P := ∏ i, (1-X i)
  let Q := (1-A)^Fintype.card I
  have pp : 0 < P := prod_pos fun i _ => yp i
  have qp : 0 < Q := pow_pos bp _
  have agg : (∑ i, D i) = (1-A)*(log P - log Q) := by
    dsimp only [D,P,Q]; rw [log_prod (fun i _ => (yp i).ne'),log_pow]
    simp_rw [sum_add_distrib,← mul_sum,z,log_div (yp _).ne' bp.ne',sum_sub_distrib,sum_const,
      card_univ,nsmul_eq_mul]; ring
  have neg := sum_nonpos (s := univ) fun i _ => (point i).1
  change (∑ i, D i) ≤ 0 at neg
  have le : P ≤ Q := (log_le_log_iff pp qp).mp (by rw [agg] at neg; nlinarith)
  refine ⟨le, ?_⟩
  change P = Q ↔ _; constructor
  · intro eq i; have zero : (∑ i, D i) = 0 := agg.trans (by rw [eq]; ring)
    have atI := (sum_eq_zero_iff_of_nonpos fun i _ => (point i).1).mp zero i (mem_univ _)
    exact pow_right_injective₀ hp.1 hp.2.ne ((point i).2.mp atI)
  · intro all; simp [P,Q,X,A,all]

end MathlibExt.Combinatorics
