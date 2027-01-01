/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Credited and genuine load reduction under adjustable historical baselines -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.BaselineRebateResponse

/-- **Return on capped demand-response credit.** The customer adds $x,y≥0$ to two
historical meter readings and actually reduces demand by $z≥0$ on the event date.
With baseline weight $u$ on the first day and $1-u$ on the second, the credited amount
is $ux+(1-u)y+z$. A rebate at rate $r$ pays on no more than $D$ units. Effort costs
have positive quadratic coefficients $a,b,c$ respectively. Raising a past reading is
not counted as a genuine reduction, though it increases the credited amount when
that reading has positive weight.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 4.4.1, p. 85, concerns congestion.
The historical readings, event rebate and costs are specified here. -/
def net (a b c r D u x y z : ℝ) :=
  r * min D (u * x + (1 - u) * y + z) - (a * x ^ 2 + b * y ^ 2 + c * z ^ 2) / 2

/-- **Recover genuine curtailment costs even when the rebate cap binds.** Assume
$a,b,c,r,D>0$ and a fixed historical weight $0≤u≤1$. Put $W=u^2/a+(1-u)^2/b$,
$M=W+1/c$ and $t=\min(r,D/M)$. The unique optimal baseline increases and physical
reduction are $(tu/a,t(1-u)/b,t/c)$. Total measured response $Q$ equals $\min(rM,D)$.
With physical reduction $z$, the event-day cost coefficient is $(Q/z-1)/W$. The cash
rate is identified by $Q/M$ if the cap is slack; when the cap binds, the observed
quantities are identical for all rates at least $D/M$. No choice of the historical
weights is optimized in this result.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 4.4.1, p. 85, describes congestion
incentives. The capped-meter response and identification are derived here. -/
theorem design (a b c r D : ℝ) (ap : 0 < a) (bp : 0 < b) (cp : 0 < c)
    (rate : 0 < r) (limit : 0 < D) :
    ∀ u ∈ Set.Icc (0 : ℝ) 1, let W := u ^ 2 / a + (1 - u) ^ 2 / b; let M := W + 1 / c
    let t := min r (D / M); let x := t * u / a; let y := t * (1 - u) / b; let z := t / c
    let Q := u * x + (1 - u) * y + z
    Q=min (r * M) D ∧ z / Q=1 / (c * M) ∧ x ≥ 0 ∧ y ≥ 0 ∧ z > 0 ∧
      c=(Q / z - 1) / W ∧ (Q < D → r=Q / M) ∧ (Q=D ↔ D / M ≤ r) ∧
      (∀ s ≥ D / M, Q=D → min s (D / M)=t) ∧
      ∀ X Y Z : ℝ, net a b c r D u X Y Z ≤ net a b c r D u x y z ∧
        (net a b c r D u X Y Z=net a b c r D u x y z ↔ X=x ∧ Y=y ∧ Z=z) := by
  intro u hu W M t x y z Q
  have wp : 0 < W := by
    rcases eq_or_lt_of_le hu.1 with eq|pos
    · dsimp [W]; rw [← eq]; positivity
    · exact add_pos_of_pos_of_nonneg (div_pos (sq_pos_of_pos pos) ap)
        (div_nonneg (sq_nonneg _) bp.le)
  have mp : 0 < M := add_pos wp (one_div_pos.mpr cp)
  have tp : 0 < t := lt_min rate (div_pos limit mp)
  have tx : a * x=t * u := by dsimp [x]; field_simp
  have ty : b * y=t * (1 - u) := by dsimp [y]; field_simp
  have tz : c * z=t := by dsimp [z]; field_simp
  have qty : Q=t * M := by dsimp [Q, x, y, z, M, W]; ring
  have qn := mul_pos tp mp
  have lower : t ≤ r := min_le_left ..; have upper : t ≤ D / M := min_le_right ..
  have qd : Q ≤ D := qty ▸ (le_div_iff₀ mp).1 upper
  have qs : Q=min (r * M) D := by
    rcases le_total r (D / M) with l|l
    · rw [qty, show t=r from min_eq_left l, min_eq_left ((le_div_iff₀ mp).1 l)]
    · rw [qty, show t=D / M from min_eq_right l, div_mul_cancel₀ _ mp.ne',
        min_eq_right ((div_le_iff₀ mp).1 l)]
  refine ⟨qs, ?_, div_nonneg (mul_nonneg tp.le hu.1) ap.le,
    div_nonneg (mul_nonneg tp.le (sub_nonneg.mpr hu.2)) bp.le, div_pos tp cp, ?_, ?_, ?_, ?_, ?_⟩
  · rw [qty]; dsimp [z]; field_simp
  · rw [qty]; dsimp [z, M]; field_simp; ring
  · intro slack; rw [qs] at slack ⊢
    have less : r * M < D := by
      by_contra! h; rw [min_eq_right h] at slack; exact (lt_irrefl _ slack)
    rw [min_eq_left less.le, mul_div_cancel_right₀ _ mp.ne']
  · rw [qs, min_eq_right_iff, div_le_iff₀ mp]
  · intro s hi hit; rw [min_eq_right hi]; symm; apply min_eq_right
    apply (div_le_iff₀ mp).2; rw [qs] at hit; exact (min_eq_right_iff.mp hit)
  · intro X Y Z; let q := u * X + (1 - u) * Y + Z
    have supp : r * (min D q - Q) ≤ t * (q - Q) := by
      rcases le_total r (D / M) with l|l
      · rw [show t=r from min_eq_left l]; exact mul_le_mul_of_nonneg_left
          (sub_le_sub_right (min_le_right ..) _) rate.le
      · have e := qty.trans (show t * M=D by
          rw [show t=D / M from min_eq_right l, div_mul_cancel₀ _ mp.ne'])
        rw [e]; have cut := sub_nonpos.mpr (min_le_left D q)
        exact (mul_le_mul_of_nonpos_right lower cut).trans
          (mul_le_mul_of_nonneg_left (sub_le_sub_right (min_le_right ..) _) tp.le)
    have loss : (a * (X - x) ^ 2 + b * (Y - y) ^ 2 + c * (Z - z) ^ 2) / 2 ≤
        net a b c r D u x y z - net a b c r D u X Y Z := by
      dsimp only [net]; change _ ≤ r * min D Q - _- (r * min D q - _)
      rw [min_eq_right qd]; dsimp [Q, q] at supp ⊢
      linear_combination supp + (x - X) * tx + (y - Y) * ty + (z - Z) * tz
    have px := mul_nonneg ap.le (sq_nonneg (X - x))
    have py := mul_nonneg bp.le (sq_nonneg (Y - y))
    have pz := mul_nonneg cp.le (sq_nonneg (Z - z))
    refine ⟨by linarith only [loss, px, py, pz],⟨?_, ?_⟩⟩
    · intro e; rw [e, sub_self] at loss
      refine ⟨?_, ?_, ?_⟩
      · by_contra ne
        linarith only [loss, py, pz, mul_pos ap (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))]
      · by_contra ne
        linarith only [loss, px, pz, mul_pos bp (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))]
      · by_contra ne
        linarith only [loss, px, py, mul_pos cp (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))]
    · rintro ⟨rfl, rfl, rfl⟩; rfl

end MathlibExt.GameTheory.BaselineRebateResponse
