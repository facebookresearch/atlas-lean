/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Polynomial
open scoped BigOperators

/-- **Rank-reporting confusion is identified together with the pooled parent readings.**
For $N\ge2$ true order-statistic ranks, each reported rank is a mixture of the true
ranks, with the same matrix at all thresholds. Assume both row and column sums are
one. For $N$ independent draws from the common parent with CDF odds $u$ at a threshold, the
count at or below it is $\operatorname{Binomial}(N,u/(1+u))$. Conditional on count $j$, precisely
the first $j$ true ranks are at or below the threshold. Observing all
reported-rank CDFs at $N-1$ distinct positive baseline-odds readings identifies those
odds and every matrix entry. Neither the parent readings nor the reporting matrix
have to be known beforehand. The conclusion also permits more thresholds.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.31(a), p. 239, asks to compare three laws on binary strings,
including a random ordering and a common Bernoulli bias. The rank-error matrix inverse under
balanced sampling of order statistics is proved here. -/
theorem rank_report_matrix_inverse (N : ℕ) (pN : 2 ≤ N) (T : Finset ℝ) (many : N ≤ T.card + 1)
    (u v : ℝ → ℝ) (pu : ∀ x ∈ T, 0 < u x) (pv : ∀ x ∈ T, 0 < v x) (inj : Set.InjOn u T)
    (A B : ℕ → ℕ → ℝ) :
    let ok := fun M : ℕ → ℕ → ℝ => (∀ i<N,(∑ k∈range N,M i k)=1) ∧ ∀ j<N,(∑ i∈range N,M i j)=1
    let cum := fun (M : ℕ → ℕ → ℝ) i j => ∑ k∈range j,M i k
    let G := fun M i (z : ℝ) => (∑ j∈range (N+1),(N.choose j:ℝ)*cum M i j*z^j)/(1+z)^N
    ok A → ok B → ((∀ x∈T,∀ i<N,G A i (u x)=G B i (v x)) ↔
      (∀ x∈T,u x=v x) ∧ ∀ i<N,∀ j<N,A i j=B i j) := by
  classical
  intro ok cum G oa ob; have pos : 0<(N:ℝ) := by exact_mod_cast (by omega : 0<N)
  have pool (M : ℕ → ℕ → ℝ) (hm : ok M) z (pz : 0<z) : (∑ i∈range N,G M i z)=N*z/(1+z) := by
    have c j (hj : j≤N) : (∑ i∈range N,cum M i j)=(j:ℝ) := by
      dsimp only [cum]; rw [sum_comm]; trans ∑ _k∈range j,(1:ℝ)
      · apply sum_congr rfl; intro k hk; exact hm.2 k ((mem_range.mp hk).trans_le hj)
      · simp
    dsimp only [G]; rw [←sum_div,sum_comm]
    have row j (hj : j∈range (N+1)) : (∑ i∈range N,(N.choose j:ℝ)*cum M i j*z^j)=
        (N.choose j:ℝ)*(j:ℝ)*z^j := by
          rw [←sum_mul,←mul_sum,c _ (by have := mem_range.mp hj; omega)]
    rw [sum_congr rfl row,sum_range_succ']; simp only [Nat.cast_zero,mul_zero,zero_mul,add_zero]
    have id : N=N-1+1 := by omega
    have term j : (N.choose (j+1):ℝ)*(j+1:ℕ)*z^(j+1)=N*z*((N-1).choose j:ℝ)*z^j := by
      have h := Nat.add_one_mul_choose_eq (N-1) j; rw [←id] at h
      have e : (N:ℝ)*((N-1).choose j:ℝ)=(N.choose (j+1):ℝ)*(j+1:ℕ) := by exact_mod_cast h
      rw [pow_succ]; linear_combination -(z^j*z)*e
    simp_rw [term];
    have bin : (∑ j∈range N,((N-1).choose j:ℝ)*z^j)=(1+z)^(N-1) := by
      rw [add_comm 1 z,add_pow]; simp only [one_pow,mul_one,←id]
      apply sum_congr rfl; intro j _; ring
    simp_rw [mul_assoc (N*z)]
    rw [←mul_sum,bin,show (1+z)^N=(1+z)^(N-1)*(1+z) by conv_lhs => rw [id,pow_succ]]; field_simp
  constructor
  · intro data
    have uv x (hx : x∈T) : u x=v x := by
      have h := sum_congr (s₁ := range N) rfl (fun i hi => data x hx i (mem_range.mp hi))
      rw [pool A oa _ (pu x hx),pool B ob _ (pv x hx)] at h
      have eq := (div_eq_div_iff (by have := pu x hx; positivity)
        (by have := pv x hx; positivity)).mp h
      apply mul_left_cancel₀ pos.ne'; linarith only [eq]
    refine ⟨uv,?_⟩; intro i hi
    let P := fun M : ℕ → ℕ → ℝ => ∑ j∈range N,C ((N.choose j:ℝ)*cum M i j)*X^j
    have ev M z (pz : 0<z) (hm : ok M) : (P M).eval z+z^N=G M i z*(1+z)^N := by
      dsimp only [P,G]; rw [sum_range_succ,show cum M i N=1 from hm.1 i hi]
      simp [eval_finsetSum,show 1+z≠0 by positivity]
    have deg M : (P M).natDegree<N := by
      apply Nat.lt_of_le_of_lt (m := N-1) _ (by omega); apply natDegree_sum_le_of_forall_le
      intro j hj; have h := mem_range.mp hj
      exact (natDegree_C_mul_le ..).trans (by rw [natDegree_X_pow]; omega)
    let S := T.image u; have no : 0∉S := by
      rintro h; obtain ⟨x,hx,eq⟩ := mem_image.mp h; exact (pu _ hx).ne' eq
    have eq : P A=P B := by
      apply eq_of_natDegree_lt_card_of_eval_eq' _ _ (insert 0 S)
      · intro y hy; rcases mem_insert.mp hy with rfl|h
        · dsimp only [P]; simp [eval_finsetSum,cum,zero_pow_eq]
        · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
          have d := data x hx i hi; rw [←uv x hx] at d
          linarith only [ev A (u x) (pu x hx) oa,ev B (u x) (pu x hx) ob,
            congrArg (·*(1+u x)^N) d]
      · rw [card_insert_of_notMem no]; dsimp only [S]; rw [card_image_of_injOn inj]
        exact (max_lt (deg A) (deg B)).trans_le many
    have get M j (hj : j<N) : (P M).coeff j=(N.choose j:ℝ)*cum M i j := by
      dsimp only [P]; rw [finsetSum_coeff]; simp only [coeff_C_mul_X_pow]; simp [hj]
    have prefixEq j (hj : j≤N) : cum A i j=cum B i j := by
      rcases hj.lt_or_eq with lt|rfl
      · have h := congrArg (fun P : ℝ[X] => P.coeff j) eq; rw [get A j lt,get B j lt] at h
        exact mul_left_cancel₀ (by exact_mod_cast (Nat.choose_pos lt.le).ne' : (N.choose j:ℝ)≠0) h
      · exact (oa.1 i hi).trans (ob.1 i hi).symm
    intro j hj; have h := prefixEq (j+1) hj; dsimp only [cum] at h
    rw [sum_range_succ,sum_range_succ] at h
    linarith only [h,prefixEq j hj.le]
  · rintro ⟨eq,same⟩ x hx i hi; rw [eq x hx]; dsimp only [G]; congr 1
    apply sum_congr rfl; intro j hj
    have e : cum A i j=cum B i j := by
      apply sum_congr rfl; intro k hk; exact same i hi k (by
        have := mem_range.mp hk; have := mem_range.mp hj; omega)
    rw [e]

end MathlibExt.Probability
