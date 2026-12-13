/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # When consolidation helps a trader facing a fixed venue fee -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.PoolFeePriceSwitch

/-- **Net trading gain at one constant-product reserve pool.** The pool initially holds
$k$ units of the asset and $kc^2$ units of cash; the outside asset price is $t^2$. An
active trade leaves a positive multiple $x$ of the initial asset reserve and the
reciprocal multiple of the cash reserve. Charge a fixed fee $F$ on activation, even
when $x=1$. A separate decision not to activate receives zero and pays no fee.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.3.7, p. 209, concerns gains
from exchange. The reserve technology and activation charge are defined here. -/
def gain (k c t F x : ℝ) := k * ((1 - x) * t ^ 2 + c ^ 2 * (1 - 1 / x)) - F

/-- **Consolidation's fee saving wins exactly below a reference-price cutoff.**
Two pools each hold one unit of the asset; their cash reserves are $a^2$ and $49a^2$.
The consolidated pool has two units and $50a^2$ cash. Suppose $a>0$, $t>0$ and $0<F<a^2/2$.
Each venue may be skipped independently and the outside price $t^2$ is positive. Optimizing over
all feasible trades, the merged venue beats the separate pair exactly for $t<F/(4a)$,
ties at that threshold and loses above it. At $t=5a$ it allows no positive gain, but
both original pools have profitable trades. Thus saving an activation fee does not
always compensate for eliminating the difference between the two internal quotes.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.3.7, p. 209, describes trade
surplus. The sharp cutoff under optional venue activation is proved here. -/
theorem consolidation (a F : ℝ) (scale : 0 < a) (fee : 0 < F) (small : F < a ^ 2 / 2) :
    let V := fun k c t : ℝ => max 0 (k * (t - c) ^ 2 - F)
    let sep := fun t => V 1 a t + V 1 (7 * a) t; let pool := V 2 (5 * a)
    (∀ t>0,∀ k>0,∀ c>0, IsGreatest {u : ℝ | u=0 ∨ ∃ x>0, u=gain k c t F x} (V k c t)) ∧
      (∀ t>0, (sep t<pool t ↔ 4 * a * t<F) ∧ (sep t=pool t ↔ 4 * a * t=F) ∧
        (pool t<sep t ↔ F<4 * a * t)) ∧
      pool (5 * a)=0 ∧ 0<V 1 a (5 * a) ∧ 0<V 1 (7 * a) (5 * a) := by
  intro V sep pool
  have aa := sq_pos_of_pos scale
  have opt (t k c : ℝ) (tp : 0<t) (kp : 0<k) (cp : 0<c) x (xp : 0<x) :
      k * (t - c) ^ 2 - F - gain k c t F x=k * (t * x - c) ^ 2 / x := by
    dsimp [gain]; field_simp; ring
  refine ⟨?_, ?_, ?_⟩
  · intro t tp k kp c cp; constructor
    · by_cases pos : 0<k * (t - c) ^ 2 - F
      · right; refine ⟨c / t, div_pos cp tp, ?_⟩; dsimp [V]; rw [max_eq_right pos.le]
        have eq := opt t k c tp kp cp (c / t) (div_pos cp tp)
        rw [mul_div_cancel₀ _ tp.ne', sub_self, zero_pow (by decide), mul_zero, zero_div] at eq
        linarith only [eq]
      · left; exact max_eq_left (le_of_not_gt pos)
    · intro u hu; rcases hu with rfl|⟨x, xp, rfl⟩
      · exact le_max_left ..
      · apply le_trans _ (le_max_right ..)
        linarith only [opt t k c tp kp cp x xp,
          div_nonneg (mul_nonneg kp.le (sq_nonneg (t * x - c))) xp.le]
  · intro t tp
    let A := (t - a) ^ 2 - F; let B := (t - 7 * a) ^ 2 - F; let P := 2 * (t - 5 * a) ^ 2 - F
    have diff : P - (A + B)=F - 4 * a * t := by dsimp [P, A, B]; ring
    have eq : sep t=max 0 A + max 0 B := by simp [sep, V, A, B]
    have pp : pool t=max 0 P := rfl
    rw [eq, pp]
    by_cases low : 4 * a * t≤F
    · have lt : t<a / 8 := by
        apply lt_of_mul_lt_mul_left (a := 4 * a) _ (by positivity); nlinarith only [small, low]
      have Apos : 0<A := by
        dsimp [A]; nlinarith only [small, aa,
          mul_pos (show 0<a / 8 - t by linarith only [lt])
            (show 0<a - t + 7 * a / 8 by linarith only [lt, scale])]
      have Bpos : 0<B := by
        dsimp [B]; nlinarith only [small, aa,
          mul_pos (show 0<a / 8 - t by linarith only [lt])
            (show 0<7 * a - t + 55 * a / 8 by linarith only [lt, scale])]
      have Ppos : 0<P := by linarith only [diff, low, Apos, Bpos]
      rw [max_eq_right Apos.le, max_eq_right Bpos.le, max_eq_right Ppos.le]
      refine ⟨?_, ?_, ?_⟩ <;> constructor <;> intro h <;> linarith only [diff, h]
    · have profitable : 0<A ∨ 0<B := by
        by_contra! h; dsimp [A, B] at h; nlinarith only [h.1, h.2, small, aa, sq_nonneg (t - 4 * a)]
      have strict : max 0 P<max 0 A + max 0 B := by
        apply max_lt
        · rcases profitable with h | h <;> linarith only [le_max_left 0 A, le_max_left 0 B,
            le_max_right 0 A, le_max_right 0 B, h]
        · linarith only [diff, low, le_max_right 0 A, le_max_right 0 B]
      refine ⟨iff_of_false strict.asymm (by linarith only [low]),
        iff_of_false strict.ne' (by linarith only [low]), iff_of_true strict (lt_of_not_ge low)⟩
  · dsimp [pool, V]; constructor
    · rw [sub_self]; simp [fee.le]
    · constructor <;> apply lt_of_lt_of_le _ (le_max_right ..) <;> nlinarith only [small, aa]

end MathlibExt.GameTheory.PoolFeePriceSwitch
