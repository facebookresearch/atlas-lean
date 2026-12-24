/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic
public import Mathlib.Analysis.Real.Sqrt
public import MathlibExt.Analysis.Fourier.BooleanCubeNoiseStability

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

open BooleanCube Real

/-- **Upper bound on the thinned OXR spectral expression.**
Let $f$ be a mean-zero table in $[-1,1]$ on $n$ uniform signs and write $c_S$ for its
parity coefficients. Suppose $|c_J|\le a$ on nonempty sets of at most $t$ coordinates,
where $a\ge0$. In the OXR spectral formula, thin each $S$ to $J$ by retaining every
position independently with probability $1-d$, where $0 < d\le1/2$. The formula consists
of $3/4$ minus one quarter of the noise stability at $-d$ and minus one quarter of
$\sum_S c_S^2\mathbb E_J[(-1)^{|J|}c_J]$. Its value is at most
$(3+d+\max\{a,\sqrt{(1-d)^t}\})/4$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Exercise 7.29(b–d), p. 201, asks for the OXR formula (7.7) and estimates in
the odd-function test used for Theorem 7.41. The finite upper bound in the stated mean-zero
setting with the supplied low-degree coefficient control is proved here. Exercise 7.29(b) shows
that for odd $f$ the expression (7.7) is the acceptance probability of Håstad's OXR test; that
identity is not proved here. -/
theorem oxr_thinning_soundness {n t : ℕ} (f : BoolCube n → ℝ) (unit : ∀ x, |f x| ≤ 1)
    (mean : (𝔼 x, f x) = 0) (d a : ℝ) (d0 : 0 < d) (d1 : d ≤ 1 / 2) (a0 : 0 ≤ a)
    (small : ∀ J : Finset (Fin n), J.Nonempty → J.card≤t → |boolFourierCoeff n f J|≤a) :
    let c := boolFourierCoeff n f
    let P := fun (S J : Finset (Fin n)) => d^(S.card-J.card)*(1-d)^J.card
    let v := ∑ S, c S^2 * ∑ J ∈ S.powerset,P S J*((-1:ℝ)^J.card*c J)
    (3-boolNoiseStab (-d) f-v)/4 ≤ (3+d+max a (sqrt ((1-d)^t)))/4 := by
  classical
  intro c P v
  have em : c ∅=0 := (expect_eq_boolFourierCoeff_empty f).symm.trans mean
  have energy : ∑ S,c S^2 ≤ 1 := by
    rw [← expect_sq_eq_sum_boolFourierCoeff_sq]
    apply (expect_le_expect (s := univ) _).trans_eq (Fintype.expect_const _)
    intro x _; nlinarith [sq_abs (f x),pow_le_pow_left₀ (abs_nonneg _) (unit x) 2]
  have pos S J : 0≤P S J := mul_nonneg (pow_nonneg d0.le _) (pow_nonneg (by linarith) _)
  have mass S : ∑ J ∈ S.powerset,P S J=1 := by
    simpa only [P,mul_comm (d^_),sub_add_cancel,one_pow] using
      sum_pow_mul_eq_add_pow (1-d) d S
  let b := max a (sqrt ((1-d)^t))
  have each (S : Finset (Fin n)) : |∑ J ∈ S.powerset,P S J*((-1:ℝ)^J.card*c J)| ≤ b := by
    calc _ ≤ ∑ J ∈ S.powerset, P S J*|c J| :=
           (abs_sum_le_sum_abs ..).trans_eq (by simp [abs_mul,abs_of_nonneg (pos ..),abs_pow])
         _ ≤ _ := by
           by_cases le : S.card≤t
           · have near (J) (hj : J∈S.powerset) : |c J|≤a := by
               rcases J.eq_empty_or_nonempty with eq|ne
               · simpa [eq,em] using a0
               · exact small J ne ((card_le_card (mem_powerset.mp hj)).trans le)
             calc _ ≤ ∑ J ∈ S.powerset,P S J*a := sum_le_sum fun J hj =>
                      mul_le_mul_of_nonneg_left (near J hj) (pos ..)
                  _ ≤ b := by rw [← sum_mul,mass,one_mul]; exact le_max_left ..
           · have atom J (hj : J∈S.powerset) : P S J≤(1-d)^t := by
               calc _ ≤ (1-d)^(S.card-J.card)*(1-d)^J.card := by
                         exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ d0.le (by linarith) _)
                           (pow_nonneg (by linarith) _)
                    _ = (1-d)^S.card := by
                      rw [← pow_add,Nat.sub_add_cancel (card_le_card (mem_powerset.mp hj))]
                    _ ≤ _ := pow_le_pow_of_le_one (by linarith) (by linarith) (by omega)
             have cs := sum_mul_sq_le_sq_mul_sq S.powerset (fun J => sqrt (P S J))
               (fun J => sqrt (P S J)*|c J|)
             have e J : sqrt (P S J)*(sqrt (P S J)*|c J|)=P S J*|c J| := by
               rw [← mul_assoc,mul_self_sqrt (pos ..)]
             simp_rw [e,mul_pow,sq_sqrt (pos ..),sq_abs,mass,one_mul] at cs
             have q : (∑ J ∈ S.powerset,P S J*c J^2) ≤ (1-d)^t := by
               calc _ ≤ ∑ J ∈ S.powerset,(1-d)^t*c J^2 := sum_le_sum fun J hj =>
                         mul_le_mul_of_nonneg_right (atom J hj) (sq_nonneg _)
                    _ ≤ ∑ J,(1-d)^t*c J^2 := sum_le_univ_sum_of_nonneg fun _ =>
                         mul_nonneg (pow_nonneg (by linarith) _) (sq_nonneg _)
                    _ ≤ _ := by
                      rw [← mul_sum]; simpa using
                        mul_le_mul_of_nonneg_left energy (pow_nonneg (by linarith : 0≤1-d) t)
             exact (le_sqrt_of_sq_le (cs.trans q)).trans (le_max_right ..)
  have lower : -d≤boolNoiseStab (-d) f := by
    rw [boolNoiseStab_eq_sum]; change -d ≤ ∑ S,(-d)^S.card*c S^2
    calc _ ≤ -d*∑ S,c S^2 := by nlinarith [mul_nonneg d0.le (sub_nonneg.mpr energy)]
         _ ≤ _ := by
           rw [mul_sum]; apply sum_le_sum; intro S _; by_cases z : S=∅
           · simp [z,em]
           · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
             apply (neg_le.mpr _).trans (neg_abs_le _)
             rw [abs_pow,abs_neg,abs_of_pos d0]
             simpa using pow_le_pow_of_le_one d0.le (by linarith : d≤1)
               (card_pos.mpr (nonempty_iff_ne_empty.mpr z))
  have vlow : -b≤v := by
    have bp := a0.trans (le_max_left a (sqrt ((1-d)^t)))
    calc _ ≤ (∑ S,c S^2)*(-b) := by nlinarith [mul_nonneg bp (sub_nonneg.mpr energy)]
         _ ≤ _ := by
           rw [sum_mul]; exact sum_le_sum fun S _ =>
             mul_le_mul_of_nonneg_left (abs_le.mp (each S)).1 (sq_nonneg _)
  dsimp only [b] at vlow; linarith

end BooleanCube
