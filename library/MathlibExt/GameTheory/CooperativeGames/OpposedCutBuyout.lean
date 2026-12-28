/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # A discontinuous physical division under a continuously adjustable cash cap -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.OpposedCutBuyout

/-- **Product of bargaining gains for a cut and a cash transfer.** The two
assigned pieces have lengths $1/2-w$ and $1/2+w$; each owner values its assigned
piece at its squared length. Transfer $z$ from the second owner to the first and
measure gains over zero. Reflecting the cut and reversing the transfer exchanges
the roles of the two owners. A positive transfer does not change the total gain.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares payoffs
under alternative actions. The physical values and joint choice are specified here. -/
def gains (w z : ℝ) := ((1 / 2 - w) ^ 2 + z) * ((1 / 2 + w) ^ 2 - z)

/-- **The cash cap can switch the optimum from an interior cut to a complete buyout.**
By reflection take $0≤w≤1/2$. With $0≤b≤1/6$ and transfers in $[-b,b]$, the best
transfer at each cut is the lesser of $b$ and $w$. At cap $B=2/27$ exactly the cuts
$w=1/6$ and $w=1/2$ maximize the product. Above $B$ only the latter works; below
$B$ every cut beyond $1/6$ is strictly beaten by the cut at $1/6$. Thus the jump
is in the chosen pieces, not merely a change of the payment for the same pieces.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, supplies the feasible
comparison convention. The discontinuity and its critical cap are derived here. -/
theorem division : let I := Set.Icc (0 : ℝ) (1 / 2); let B : ℝ := 2 / 27; let t : ℝ := 1 / 6
    let V := fun b w : ℝ => gains w (min b w)
    (∀ w z, gains (-w) (-z)=gains w z) ∧
      (∀ b≥0,∀ w ∈ I,∀ z ∈ Set.Icc (-b) b, gains w z≤V b w ∧
        (gains w z=V b w ↔ z=min b w)) ∧
      (∀ w ∈ I, V B w≤V B t ∧ (V B w=V B t ↔ w=t ∨ w=1 / 2)) ∧
      (∀ b ∈ Set.Ioc B t,∀ w ∈ I, V b w≤V b (1 / 2) ∧ (V b w=V b (1 / 2) ↔ w=1 / 2)) ∧
      ∀ b ∈ Set.Ico 0 B,∀ w ∈ Set.Ioc t (1 / 2), V b w<V b t := by
  intro I B t V
  have square w z : gains w z=(1 / 4 + w ^ 2) ^ 2 - (w - z) ^ 2 := by dsimp [gains]; ring
  let F := fun b w : ℝ => gains w b
  have diff w : F B t - F B w=(w - t) ^ 2 * (1 / 2 - w) * (w + 5 / 6) := by
    dsimp [F, B, t, gains]; ring
  have crit w (hw : w ∈ I) : F B w≤F B t := by
    nlinarith only [diff w, mul_nonneg (mul_nonneg (sq_nonneg (w - t)) (sub_nonneg.mpr hw.2))
      (show 0≤w + 5 / 6 by linarith [hw.1])]
  have atEnd : F B (1 / 2)=F B t := by dsimp [F, B, t, gains]; norm_num
  have bc : B<t := by norm_num [B, t]
  have th : t<1 / 2 := by norm_num [t]
  have bz : 0<B := by norm_num [B]
  have less w b (wp : 0≤w) (low : w<b) : V b w<F b b := by
    dsimp [V, F]; rw [min_eq_right low.le, square, square]; simp only [sub_self]
    have h : w ^ 2<b ^ 2 := by nlinarith only [mul_self_lt_mul_self wp low]
    have step : 1 / 4 + w ^ 2<1 / 4 + b ^ 2 := by linarith
    nlinarith only [mul_self_lt_mul_self (show 0≤1 / 4 + w ^ 2 by positivity) step]
  have shift b x y : F b x - F b y=F B x - F B y + 2 * (b - B) * (x - y) := by
    dsimp [F, gains]; ring
  refine ⟨fun w z => by dsimp [gains]; ring, ?_, ?_, ?_, ?_⟩
  · intro b bn w hw z hz; dsimp [V]; rw [square, square]
    rcases le_total b w with l|r
    · rw [min_eq_left l]; by_cases e : z=b
      · simp [e]
      · have below := lt_of_le_of_ne hz.2 e
        have strict := mul_self_lt_mul_self (sub_nonneg.mpr l) (show w - b<w - z by linarith)
        have hit : (1 / 4 + w ^ 2) ^ 2 - (w - z) ^ 2<(1 / 4 + w ^ 2) ^ 2 - (w - b) ^ 2 := by
          nlinarith only [strict]
        exact ⟨hit.le, iff_of_false hit.ne e⟩
    · rw [min_eq_right r, sub_self]; constructor
      · nlinarith only [sq_nonneg (w - z)]
      · constructor
        · intro eq; by_contra ne
          nlinarith only [eq, sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm ne))]
        · rintro rfl; ring
  · intro w hw
    have atT : V B t=F B t := by simp [V, F, bc.le]
    rw [atT]
    rcases lt_or_ge w B with low|high
    · have e := (less w B hw.1 low).trans_le (crit B ⟨bz.le, bc.le.trans th.le⟩)
      exact ⟨e.le, iff_of_false e.ne
        (fun h => h.elim (low.trans bc).ne ((low.trans bc).trans th).ne)⟩
    · have eq : V B w=F B w := by simp [V, F, high]
      rw [eq]; refine ⟨crit w hw, ?_, ?_⟩
      · intro hit; by_contra! bad
        nlinarith only [diff w, hit, mul_pos (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr bad.1))
          (sub_pos.mpr (lt_of_le_of_ne hw.2 bad.2))) (show 0<w + 5 / 6 by linarith [hw.1])]
      · rintro (h|h)
        · rw [h]
        · rw [h, atEnd]
  · intro b hb w hw; have bh := hb.2.trans th.le
    have up x (hx : x ∈ I) (l : x<1 / 2) : F b x<F b (1 / 2) := by
      nlinarith only [shift b (1 / 2) x, atEnd, crit x hx,
        mul_pos (sub_pos.mpr hb.1) (sub_pos.mpr l)]
    have e : V b (1 / 2)=F b (1 / 2) := by dsimp only [V, F]; rw [min_eq_left bh]
    by_cases full : w=1 / 2
    · simp [full]
    · have h := lt_of_le_of_ne hw.2 full; rw [e]; have win : V b w<F b (1 / 2) := by
        rcases lt_or_ge w b with low|high
        · exact (less w b hw.1 low).trans (up b ⟨(bz.trans hb.1).le, bh⟩ (hb.2.trans_lt th))
        · simpa [V, F, high] using up w hw h
      exact ⟨win.le, iff_of_false win.ne full⟩
  · intro b hb w hw; have bt := hb.2.trans bc; have bw := bt.trans hw.1
    have e := shift b w t; have c := crit w ⟨by linarith [hw.1, bc, bz], hw.2⟩
    dsimp [V]; rw [min_eq_left bw.le, min_eq_left bt.le]; change F b w<F b t
    nlinarith only [e, c, mul_neg_of_neg_of_pos (sub_neg.mpr hb.2) (sub_pos.mpr hw.1)]

end MathlibExt.GameTheory.OpposedCutBuyout
