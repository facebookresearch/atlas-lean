/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Coordinating the volume and promotion of consigned goods -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ConsignmentEffortShare

/-- **Distributor's return under three contract terms.** Selling $q$ units with promotion
$e$ yields unit price $v-q+te$. The distributor keeps fraction $s$ of sales receipts,
pays a wholesale charge $w$ per unit, and bears fraction $h$ of the promotion cost
$b e^2/2$. There is no fixed fee in this payoff. A fixed transfer independent of volume
and effort would not change the distributor's choices.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 15.3.1, p. 269, concerns surplus.
The two-choice consignment contract is defined here. -/
def pay (v t b s w h q e : ℝ) := s * (v - q + t * e) * q - w * q - h * b * e ^ 2 / 2

/-- **The effort-cost share must match the distributor's retained revenue share.** For
$v>c≥0$, $t,b>0$, and $2b>t^2$, let $Q=b(v-c)/(2b-t^2)$ and $E=tQ/b$. These are the
unique integrated choices of nonnegative quantity and effort. If $0<s≤1$ and $0<h≤1$,
the distributor weakly prefers $(Q,E)$ to every nonnegative pair exactly when its unit
charge is $sc$ and its effort-cost share is $s$. In that case its payoff at every pair
is $s$ times integrated surplus. The surplus gap is a positive quadratic form: it is
$b/2$ times the squared effort error after subtracting $t/b$ times the quantity error,
plus $(2b-t^2)/(2b)$ times the squared quantity error. Thus even a correctly chosen unit
charge cannot fix a mismatch in cost sharing.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 15.3.1, p. 269, evaluates value
from an allocation. The consignment implementation and its uniqueness are proved here. -/
theorem coordinate (v c t b : ℝ) (cost : 0 ≤ c) (demand : c < v) (promo : 0 < t)
    (curv : 0 < b) (joint : t ^ 2 < 2 * b) :
    let W := pay v t b 1 c 1; let D := 2 * b - t ^ 2; let Q := b * (v - c) / D; let E := t * Q / b
    let good := fun U : ℝ → ℝ → ℝ => ∀ q ≥ 0,∀ e ≥ 0, U q e ≤ U Q E
    0 < Q ∧ 0 < E ∧ 0 ≤ v - Q + t * E ∧ good W ∧
      (∀ q e, W Q E - W q e=b / 2 * ((e - E) - t / b * (q - Q)) ^ 2 + D / (2 * b) * (q - Q) ^ 2) ∧
      ∀ s ∈ Set.Ioc (0 : ℝ) 1,∀ h ∈ Set.Ioc (0 : ℝ) 1,∀ w : ℝ,
        (good (pay v t b s w h) ↔ w=s * c ∧ h=s) ∧
        (w=s * c → h=s → ∀ q e, pay v t b s w h q e=s * W q e) := by
  intro W D Q E good
  have dp : 0 < D := sub_pos.mpr joint
  have qp : 0 < Q := div_pos (mul_pos curv (sub_pos.mpr demand)) dp
  have ep : 0 < E := div_pos (mul_pos promo qp) curv
  have qD : Q * D=b * (v - c) := div_mul_cancel₀ _ dp.ne'
  have eb : E * b=t * Q := div_mul_cancel₀ _ curv.ne'
  have eq : v - 2 * Q + t * E=c := by
    apply mul_right_cancel₀ curv.ne'; dsimp [D] at qD; linear_combination -qD + t * eb
  have gap q e : W Q E - W q e=
      b / 2 * ((e - E) - t / b * (q - Q)) ^ 2 + D / (2 * b) * (q - Q) ^ 2 := by
    calc
      _ = (q - Q) ^ 2 - t * (e - E) * (q - Q) + b * (e - E) ^ 2 / 2 := by
        dsimp [W, pay]; linear_combination (Q - q) * eq + (e - E) * eb
      _ = _ := by
        have complete (x y : ℝ) : x ^ 2 - t * y * x + b * y ^ 2 / 2=
            b / 2 * (y - t / b * x) ^ 2 + (2 * b - t ^ 2) / (2 * b) * x ^ 2 := by
          field_simp [curv.ne']; ring
        exact complete (q - Q) (e - E)
  have best : good W := by
    intro q _ e _; have z := gap q e
    linarith only [z, mul_nonneg (by linarith : 0 ≤ b / 2) (sq_nonneg ((e - E) - t / b * (q - Q))),
      mul_nonneg (div_nonneg dp.le (by linarith : 0 ≤ 2 * b)) (sq_nonneg (q - Q))]
  have stationary (x a m : ℝ) (px : 0 < x) (pa : 0 < a)
      (opt : ∀ z ≥ -x, m * z ≤ a * z ^ 2) : m=0 := by
    by_contra ne; let k := min x (|m|/(2 * a))
    have pk : 0 < k := lt_min px (div_pos (abs_pos.mpr ne) (by linarith))
    have limit := (le_div_iff₀ (by linarith : 0 < 2 * a)).1 (min_le_right x (|m|/(2 * a)))
    change k * (2 * a) ≤ |m| at limit
    rcases lt_or_gt_of_ne ne with n|p
    · rw [abs_of_neg n] at limit; have h := opt (-k) (neg_le_neg (min_le_left ..))
      nlinarith only [h, mul_le_mul_of_nonneg_right limit pk.le, mul_pos pa (sq_pos_of_pos pk)]
    · rw [abs_of_pos p] at limit; have h := opt k (by linarith)
      nlinarith only [h, mul_le_mul_of_nonneg_right limit pk.le, mul_pos pa (sq_pos_of_pos pk)]
  refine ⟨qp, ep, by linarith only [eq, cost, qp], best, gap, ?_⟩; intro s hs h hh w
  have scale (z : w=s * c) (y : h=s) q e : pay v t b s w h q e=s * W q e := by
    dsimp [pay, W]; rw [z, y]; ring
  refine ⟨⟨?_, ?_⟩, scale⟩
  · intro opt
    have volume := stationary Q s (s * (v - 2 * Q + t * E) - w) qp hs.1 (fun z nz => by
      have a := opt (Q + z) (by linarith) E ep.le; dsimp [pay] at a; linarith only [a])
    have effort := stationary E (h * b / 2) (s * t * Q - h * b * E) ep
      (div_pos (mul_pos hh.1 curv) (by norm_num)) (fun z nz => by
      have a := opt Q qp.le (E + z) (by linarith); dsimp [pay] at a; linarith only [a])
    rw [eq] at volume; refine ⟨by linarith only [volume], ?_⟩
    apply mul_right_cancel₀ (mul_pos promo qp).ne'
    nlinarith only [effort, show h * (E * b - t * Q)=0 by rw [eb]; ring]
  · rintro ⟨a, z⟩ q nq e ne; rw [scale a z, scale a z]
    exact mul_le_mul_of_nonneg_left (best q nq e ne) hs.1.le

end MathlibExt.GameTheory.ConsignmentEffortShare
