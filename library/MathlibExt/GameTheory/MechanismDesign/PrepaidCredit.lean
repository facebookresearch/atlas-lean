/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # The value to a store of nonrefundable purchase credit -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.PrepaidCredit

/-- **Shopping with a prepaid balance.** Spending $x≥0$ in retail-price units yields
gross value $ax-x^2/(2b)$. A nonnegative balance $B$ pays for the first $B$ units of
spending. Unused credit expires with no cash redemption. Utility here excludes the
upfront price of obtaining the card, which is already sunk when purchases are chosen.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 15.3.1, p. 269, concerns aggregate
value. The in-store spending problem with prepaid credit is defined here. -/
def utility (a b B x : ℝ) := a * x - x ^ 2 / (2 * b) - max 0 (x - B)

/-- **The unique profit-maximizing face value implements efficient spending.** Let $a>1$,
$b>0$ and let unit production cost be $0<c<1$. Without credit spending is $L=b(a-1)$;
with free purchases it would be $H=ba$. The unique choice at face value $B≥0$ is $B$
clipped to $[L,H]$. The most the customer will pay upfront is its optimized utility
gain over no card. Charging this price, the store has a unique best face value
$S=b(a-c)$, strictly between $L$ and $H$. Its profit loss at any other face value is the
square of the difference between actual spending and $S$, divided by $2b$. Relative to
no card the profit gain is $b(1-c)^2/2$. Participation is weak at the quoted card price.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 15.3.1, p. 269, describes surplus.
The spending response and optimal prepaid balance are proved here. -/
theorem face (a b c : ℝ) (active : 1 < a) (curv : 0 < b) (cost : c ∈ Set.Ioo 0 1) :
    let L := b * (a - 1); let H := b * a; let S := b * (a - c)
    let Q := fun B : ℝ => max L (min H B)
    let fee := fun B => utility a b B (Q B) - utility a b 0 L
    let profit := fun B => fee B + max 0 (Q B - B) - c * Q B
    0 < L ∧ L < S ∧ S < H ∧ (∀ B ≥ 0, 0 ≤ fee B ∧ ∀ x ≥ 0,
      utility a b B x ≤ utility a b B (Q B) ∧ (utility a b B x=utility a b B (Q B) ↔ x=Q B)) ∧
      (∀ B ≥ 0, profit S - profit B=(Q B - S) ^ 2 / (2 * b) ∧ (profit S=profit B ↔ B=S)) ∧
        profit S - profit 0=b * (1 - c) ^ 2 / 2 := by
  intro L H S Q fee profit
  have lp : 0 < L := mul_pos curv (sub_pos.mpr active)
  have ls : L < S := mul_lt_mul_of_pos_left (by linarith [cost.2]) curv
  have sh : S < H := mul_lt_mul_of_pos_left (by linarith [cost.1]) curv
  have lh := ls.trans sh; have den : 0 < 2 * b := by linarith
  let U := fun x : ℝ => a * x - x ^ 2 / (2 * b)
  have peak (k y : ℝ) (e : y=b * (a - k)) x :
      U y - k * y - (U x - k * x)=(x - y) ^ 2 / (2 * b) := by
    dsimp [U]; rw [e]; field_simp [curv.ne']; ring
  have repr B x : utility a b B x=min (U x) (U x - x + B) := by
    change U x - max 0 (x - B)=_; rcases le_total x B with low|high
    · rw [max_eq_left (sub_nonpos.mpr low), sub_zero, min_eq_left (by linarith)]
    · rw [max_eq_right (sub_nonneg.mpr high), min_eq_right (by linarith)]; ring
  have best B x (ne : x ≠ Q B) : utility a b B x < utility a b B (Q B) := by
    have sq := div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)) den
    rw [repr, repr]; rcases le_or_gt B L with low|low
    · have eq : Q B=L := max_eq_left ((min_le_right ..).trans low)
      rw [eq] at sq ⊢; rw [min_eq_right (by linarith : U L - L + B ≤ U L)]
      apply lt_of_le_of_lt (min_le_right ..); linarith only [peak 1 L rfl x, sq]
    · rcases le_or_gt H B with high|high
      · have eq : Q B=H := by dsimp [Q]; rw [min_eq_left high, max_eq_right lh.le]
        rw [eq] at sq ⊢; rw [min_eq_left (by linarith : U H ≤ U H - H + B)]
        apply lt_of_le_of_lt (min_le_left ..); have h := peak 0 H (by dsimp [H]; ring) x
        linarith only [h, sq]
      · have eq : Q B=B := by dsimp [Q]; rw [min_eq_right high.le, max_eq_right low.le]
        rw [eq] at ne ⊢; rw [sub_add_cancel, min_self]
        rcases lt_or_gt_of_ne ne with lt|gt
        · apply lt_of_le_of_lt (min_le_left ..); have u := peak 0 H (by dsimp [H]; ring) x
          have v := peak 0 H (by dsimp [H]; ring) B
          have h : (B - H) ^ 2 / (2 * b) < (x - H) ^ 2 / (2 * b) := by
            apply div_lt_div_of_pos_right _ den
            nlinarith only [mul_pos (sub_pos.mpr lt) (by linarith : 0 < 2 * H - B - x)]
          linarith only [h, u, v]
        · apply lt_of_le_of_lt (min_le_right ..); have u := peak 1 L rfl x; have v := peak 1 L rfl B
          have h : (B - L) ^ 2 / (2 * b) < (x - L) ^ 2 / (2 * b) := by
            apply div_lt_div_of_pos_right _ den
            nlinarith only [mul_pos (sub_pos.mpr gt) (by linarith : 0 < x + B - 2 * L)]
          linarith only [h, u, v]
  have weak B x : utility a b B x ≤ utility a b B (Q B) := by
    rcases eq_or_ne x (Q B) with eq|ne; · rw [eq]
    exact (best B x ne).le
  have s : Q S=S := by dsimp [Q]; rw [min_eq_right sh.le, max_eq_right ls.le]
  have bill B : profit B=U (Q B) - c * Q B - utility a b 0 L := by
    dsimp [profit, fee, U, utility]; ring
  have diff B : profit S - profit B=(Q B - S) ^ 2 / (2 * b) := by
    rw [bill, bill, s]; linarith only [peak c S rfl (Q B)]
  refine ⟨lp, ls, sh, ?_, ?_, ?_⟩
  · intro B non; refine ⟨?_, ?_⟩
    swap
    · intro x _; refine ⟨weak B x,⟨?_, fun eq => by rw [eq]⟩⟩
      intro eq; by_contra ne; exact (best B x ne).ne eq
    have u : utility a b 0 L ≤ utility a b B L := by
      dsimp [utility]; have h := max_le_max_left 0 (show L - B ≤ L - 0 by linarith); linarith
    dsimp [fee]; linarith only [u, weak B L]
  · intro B _; refine ⟨diff B,⟨?_, ?_⟩⟩
    · intro eq; have y : Q B=S := by
        by_contra ne; linarith only [eq, diff B,
          div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)) den]
      by_cases low : B ≤ L
      · have e : Q B=L := max_eq_left ((min_le_right ..).trans low); linarith only [e, y, ls]
      · by_cases high : H ≤ B
        · have e : Q B=H := by dsimp [Q]; rw [min_eq_left high, max_eq_right lh.le]
          linarith only [e, y, sh]
        · simpa only [Q, min_eq_right (le_of_not_ge high), max_eq_right (le_of_not_ge low)] using y
    · rintro rfl; rfl
  · rw [diff, show Q 0=L from max_eq_left ((min_le_right ..).trans lp.le)]
    dsimp [L, S]; field_simp [curv.ne']; ring

end MathlibExt.GameTheory.PrepaidCredit
