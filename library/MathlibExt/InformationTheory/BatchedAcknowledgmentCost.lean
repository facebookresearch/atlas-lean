/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

namespace InformationTheory
open Finset

/-- **Choosing how often to ask for acknowledgment during retries.** An attempt costs $c>0$ and
fails independently with chance $q$ strictly between zero and one. A check after a positive batch
costs $h>0$ and detects any earlier success. Repeating batches of $m$ attempts costs
$(cm+h)/(1-q^m)$ in expectation. Put $D_j=c(q^{-j}-1)-(1-q)(cj+h)$. Size $m$ is optimal exactly when
$D_m\ge0$ and either $m=1$ or $D_{m-1}\le0$. For any policy with nonnegative expected visit counts
$w_m$ of the batch sizes, with $\sum_m w_m(1-q^m)=1$ and finite total expected cost
$\sum_m w_m(cm+h)$, a minimizing size used repeatedly costs no more. Equality requires every size
visited with positive weight to minimize the same ratio.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.4, p. 175 (geometric trial counts).
Proved here: the optimal acknowledgment interval and the equality criterion for mixed visits.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem batched_acknowledgment_cost (q c h : ℝ) (hq : q ∈ Set.Ioo 0 1)
    (hc : 0 < c) (hh : 0 < h) :
    let p := fun k : ℕ => 1-q^(k+1)
    let cost := fun k : ℕ => c*(k+1:ℝ)+h
    let F := fun k => cost k/p k
    let D := fun j : ℕ => c*(1/q^j-1)-(1-q)*(c*j+h)
    (∀ k,0<F k ∧ HasSum (fun n : ℕ => (q^(k+1))^n*cost k) (F k)) ∧
      (∀ k,(∀ j,F k≤F j) ↔ (k=0 ∨ D k≤0) ∧ 0≤D (k+1)) ∧
      ∀ (k : ℕ),(∀ j,F k≤F j) → ∀ w : ℕ → ℝ,(∀ j,0≤w j) → HasSum (fun j => w j*p j) 1 →
      ∀ A,HasSum (fun j => w j*cost j) A → F k≤A ∧ (F k=A ↔ ∀ j,0<w j → F j=F k) := by
  intro p cost F D
  have powlt k : q^(k+1)<1 := pow_lt_one₀ hq.1.le hq.2 (by omega)
  have pp k : 0<p k := sub_pos.mpr (powlt k)
  have val k : F k*p k=cost k := div_mul_cancel₀ _ (pp k).ne'
  have dc j : D j<D (j+1) := by
    have id : D (j+1)-D j=c*(1-q)*(1-q^(j+1))/q^(j+1) := by
      dsimp only [D]; push_cast; rw [pow_succ]; field_simp [hq.1.ne']; ring
    rw [←sub_pos,id]
    exact div_pos (mul_pos (mul_pos hc (sub_pos.mpr hq.2)) (pp j)) (pow_pos hq.1 _)
  have inc : StrictMono D := strictMono_nat_of_lt_succ dc
  have step k : (F k≤F (k+1) ↔ 0≤D (k+1)) ∧ (F (k+1)≤F k ↔ D (k+1)≤0) := by
    have id : cost (k+1)*p k-cost k*p (k+1)=q^(k+1)*D (k+1) := by
      dsimp only [cost,p,D]; push_cast; rw [pow_succ q (k+1)]; field_simp [hq.1.ne']; ring
    dsimp only [F]; rw [div_le_div_iff₀ (pp k) (pp _),div_le_div_iff₀ (pp _) (pp k),←sub_nonneg,
      id,mul_nonneg_iff_of_pos_left (pow_pos hq.1 _)]; refine ⟨Iff.rfl,?_⟩
    constructor
    · intro le; have e := sub_nonpos.mpr le; rw [id] at e
      exact nonpos_of_mul_nonpos_right e (pow_pos hq.1 _)
    · intro le; apply sub_nonpos.mp; rw [id]
      exact mul_nonpos_of_nonneg_of_nonpos (pow_pos hq.1 _).le le
  refine ⟨fun k => ?_,?_,?_⟩
  · refine ⟨div_pos (add_pos (mul_pos hc (by positivity)) hh) (pp k),?_⟩
    convert (hasSum_geometric_of_lt_one (pow_pos hq.1 _).le (powlt k)).mul_right (cost k) using 1
    dsimp [F,p]; ring
  · intro k; constructor
    · intro best; refine ⟨?_,(step k).1.mp (best _)⟩
      cases k with
      | zero => exact Or.inl rfl
      | succ k => exact Or.inr ((step k).2.mp (best k))
    · rintro ⟨lower,upper⟩ j; rcases le_total k j with kj|jk
      · induction j,kj using Nat.le_induction with
        | base => rfl
        | succ j kj ih => exact ih.trans ((step j).1.mpr (upper.trans (inc.monotone (by omega))))
      · have down (i : ℕ) (ji : j ≤ i) (hi : i≤k) : F i≤F j := by
          induction i,ji using Nat.le_induction with
          | base => rfl
          | succ i ji ih =>
            have z : D (i+1)≤0 := by
              rcases lower with eq|l
              · omega
              · exact (inc.monotone hi).trans l
            exact ((step i).2.mpr z).trans (ih (by omega))
        exact down k jk le_rfl
  · intro k best w wn norm A total
    have diff := total.sub (norm.mul_left (F k)); simp only [mul_one] at diff
    have eq j : w j*cost j-F k*(w j*p j)=w j*p j*(F j-F k) := by rw [←val j]; ring
    have pos j : 0≤w j*cost j-F k*(w j*p j) := by
      rw [eq]; exact mul_nonneg (mul_nonneg (wn j) (pp j).le) (sub_nonneg.mpr (best j))
    have non := diff.nonneg pos; refine ⟨sub_nonneg.mp non,⟨?_,?_⟩⟩
    · intro e j wp; have z := diff.summable.le_tsum j (fun i _ => pos i)
      rw [diff.tsum_eq,←e,sub_self,eq] at z
      have zd := nonpos_of_mul_nonpos_right z (mul_pos wp (pp j)); linarith only [zd,best j]
    · intro eqv; have zero j : w j*cost j-F k*(w j*p j)=0 := by
        rw [eq]; rcases (wn j).eq_or_lt with z|z
        · rw [←z]; ring
        · rw [eqv j z]; ring
      have z := diff.unique (show HasSum (fun j => w j*cost j-F k*(w j*p j)) 0 from by
        simp_rw [zero]; exact hasSum_zero); linarith only [z]

end InformationTheory
