/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! # Caps on training repayment and mobility under a common contract -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.TrainingRepaymentMobility
open Real

/-- **Negotiated average net wage for a public outside-pay schedule.** Outside wages
are uniformly spread from zero to $M>0$. The incumbent pays $w$, and leavers repay a
fixed amount $f$. The retention cutoff is $q=w+f$. For $0≤q≤M$ the average net pay is
$w+(M-q)^2/(2M)$: the extra term is the average improvement over staying. A retained
worker produces $a$ for the employer; a departure yields the repayment only.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.3.7, p. 209, describes gains from
trade. The public outside wage schedule and training contract are specified here. -/
def avg (M w f : ℝ) := w + (M - (w + f)) ^ 2 / (2 * M)

/-- **A repayment cap bounds retention even if the wage can change freely.** Fix average
net pay $R$ with $M/2≤R$, repayment cap $C>0$ with $R+C<M$, and productivity $a$.
At each attainable retention cutoff $q$ the contract is unique: repayment is
$M/2-R+q^2/(2M)$ and wage is the remainder of $q$. The feasible band is exactly
$[L,U]$ with $L=\sqrt{2M(R-M/2)}$ and $U=\sqrt{2M(R+C-M/2)}$. The profit-maximizing
cutoff is $a$ clipped to that band. Without the fee restrictions the physical benchmark
clips $a$ to $[0,M]$. The employer loses the difference between the squared distances
from $a$ to those two bands, divided by $2M$. Either repayment bound can cause a loss.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.3.7, p. 209, concerns joint gains
from trade. The retention band with a negotiated average wage is derived here. -/
theorem band (M R C a : ℝ) (mass : 0 < M) (reservation : M / 2 ≤ R) (cap : 0 < C)
    (interior : R + C < M) :
    let fee := fun q : ℝ => M / 2 - R + q ^ 2 / (2 * M)
    let L := sqrt (2 * M * (R - M / 2)); let U := sqrt (2 * M * (R + C - M / 2))
    let fit := fun w f q => q ∈ Set.Icc 0 M ∧ w + f=q ∧ 0 ≤ w ∧ f ∈ Set.Icc 0 C ∧ avg M w f=R
    let K := max L (min a U)
    let profit := fun q => (a - (q - fee q)) * q / M + fee q * (1 - q / M)
    (∀ w f q, fit w f q ↔ q ∈ Set.Icc L U ∧ f=fee q ∧ w=q - f) ∧
      K ∈ Set.Icc L U ∧ (∀ q ∈ Set.Icc L U, profit q ≤ profit K ∧ (profit q=profit K ↔ q=K)) ∧
      profit a - profit K=(K - a) ^ 2 / (2 * M) ∧ (profit a=profit K ↔ a ∈ Set.Icc L U) ∧
      (a < L → K=L) ∧ (U < a → K=U) ∧
      (let Q := max 0 (min a M); (∀ q ∈ Set.Icc 0 M, profit q ≤ profit Q) ∧
        profit Q - profit K=((K - a) ^ 2 - (Q - a) ^ 2) / (2 * M)) := by
  intro fee L U fit K profit
  have den : 0 < 2 * M := by positivity
  have r0 : 0 ≤ R - M / 2 := sub_nonneg.mpr reservation
  have r1 : 0 < R + C - M / 2 := by linarith
  have ls : L ^ 2=2 * M * (R - M / 2) := sq_sqrt (mul_nonneg den.le r0)
  have us : U ^ 2=2 * M * (R + C - M / 2) := sq_sqrt (mul_pos den r1).le
  have ln : 0 ≤ L := sqrt_nonneg _; have un : 0 ≤ U := sqrt_nonneg _
  have lu : L < U := by nlinarith only [ls, us, ln, un, mul_pos den cap]
  have um : U < M := by nlinarith only [us, mul_pos den (sub_pos.mpr interior), mass, un]
  have iden q : fee q * (2 * M)=(M / 2 - R) * (2 * M) + q ^ 2 := by dsimp [fee]; field_simp
  have bounds q (nonneg : 0 ≤ q) : fee q ∈ Set.Icc 0 C ↔ q ∈ Set.Icc L U := by
    constructor
    · rintro ⟨lo, hi⟩; constructor
      · nlinarith only [ls, iden q, mul_nonneg lo den.le, ln, nonneg]
      · nlinarith only [us, iden q, mul_le_mul_of_nonneg_right hi den.le, un, nonneg]
    · rintro ⟨lo, hi⟩; constructor
      · apply nonneg_of_mul_nonneg_left (b := 2 * M) _ den
        nlinarith only [ls, iden q, sq_le_sq₀ ln nonneg |>.2 lo]
      · apply le_of_mul_le_mul_right (a := 2 * M) _ den
        nlinarith only [us, iden q, sq_le_sq₀ nonneg un |>.2 hi]
  have inK : K ∈ Set.Icc L U := ⟨le_max_left .., max_le lu.le (min_le_right ..)⟩
  have loss q : profit a - profit q=(q - a) ^ 2 / (2 * M) := by
    dsimp [profit, fee]; field_simp; ring
  have unique q (hq : q ∈ Set.Icc L U) :
      (K - a) ^ 2 ≤ (q - a) ^ 2 ∧ ((K - a) ^ 2=(q - a) ^ 2 ↔ q=K) := by
    rcases lt_or_ge a L with below|left
    · have e : K=L := max_eq_left ((min_le_left ..).trans below.le); rw [e]
      constructor
      · exact (sq_le_sq₀ (by linarith) (by linarith [hq.1])).2 (by linarith [hq.1])
      · rw [sq_eq_sq₀ (by linarith) (by linarith [hq.1])]; constructor <;> intro h <;> linarith
    · rcases le_or_gt a U with hi|above
      · rw [show K=a from by dsimp [K]; rw [min_eq_left hi, max_eq_right left],
          sub_self, zero_pow (by decide)]
        exact ⟨sq_nonneg _, by rw [eq_comm, sq_eq_zero_iff, sub_eq_zero]⟩
      · rw [show K=U from by dsimp [K]; rw [min_eq_right above.le, max_eq_right lu.le]]
        have e q' : (q'-a) ^ 2=(a - q') ^ 2 := by ring
        rw [e U, e q]; constructor
        · exact (sq_le_sq₀ (by linarith) (by linarith [hq.2])).2 (by linarith [hq.2])
        · rw [sq_eq_sq₀ (by linarith) (by linarith [hq.2])]; constructor <;> intro h <;> linarith
  refine ⟨?_, inK, ?_, loss K, ?_, fun h => max_eq_left ((min_le_left ..).trans h.le), ?_⟩
  · intro w f q; constructor
    · rintro ⟨h, eq, _, fe, pay⟩; dsimp [avg] at pay; rw [eq] at pay
      have v := (div_eq_iff den.ne').1 (show (M - q) ^ 2 / (2 * M)=R - w by linarith only [pay])
      have e : f=fee q := by
        apply mul_right_cancel₀ den.ne'
        nlinarith only [iden q, v, show (w + f) * (2 * M)=q * (2 * M) by rw [eq]]
      exact ⟨(bounds _ h.1).1 (e ▸ fe), e, by linarith only [eq]⟩
    · rintro ⟨hq, rfl, rfl⟩; have qn := ln.trans hq.1; have qm := hq.2.trans um.le
      refine ⟨⟨qn, qm⟩, by ring, ?_, (bounds q qn).2 hq, ?_⟩
      · apply nonneg_of_mul_nonneg_left (b := 2 * M) _ den
        nlinarith only [iden q, mul_nonneg qn (sub_nonneg.mpr qm), mul_nonneg den.le r0,
          mul_nonneg qn mass.le]
      · dsimp [avg, fee]; field_simp; ring
  · intro q hq; have h := unique q hq; have l := loss q; have k := loss K
    refine ⟨by linarith only [l, k, div_le_div_of_nonneg_right h.1 den.le],⟨?_, ?_⟩⟩
    · intro e; apply h.2.1
      have z : (K - a) ^ 2 / (2 * M)=(q - a) ^ 2 / (2 * M) := by linarith only [k, l, e]
      exact (div_left_inj₀ den.ne').1 z
    · rintro rfl; rfl
  · constructor
    · intro e; have z := loss K
      rw [e, sub_self, eq_comm, div_eq_zero_iff, or_iff_left den.ne', sq_eq_zero_iff,
        sub_eq_zero] at z; exact z ▸ inK
    · rintro ⟨u, v⟩; rw [show K=a from by dsimp [K]; rw [min_eq_left v, max_eq_right u]]
  · refine ⟨fun h => by dsimp [K]; rw [min_eq_right h.le, max_eq_right lu.le], ?_⟩
    intro Q; constructor
    · intro q hq; have near : (Q - a) ^ 2 ≤ (q - a) ^ 2 := by
        rcases lt_or_ge a 0 with l|l
        · rw [show Q=0 from max_eq_left ((min_le_left ..).trans l.le)]
          exact (sq_le_sq₀ (by linarith) (by linarith [hq.1])).2 (by linarith [hq.1])
        · rcases le_or_gt a M with r|r
          · rw [show Q=a from by dsimp [Q]; rw [min_eq_left r, max_eq_right l],
                sub_self, zero_pow (by decide)]
            exact sq_nonneg _
          · rw [show Q=M from by dsimp [Q]; rw [min_eq_right r.le, max_eq_right mass.le]]
            have e z : (z - a) ^ 2=(a - z) ^ 2 := by ring
            rw [e M, e q]
            exact (sq_le_sq₀ (by linarith) (by linarith [hq.2])).2 (by linarith [hq.2])
      linarith only [loss Q, loss q, div_le_div_of_nonneg_right near den.le]
    · rw [sub_div]; linarith only [loss K, loss Q]

end MathlibExt.GameTheory.TrainingRepaymentMobility
