/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # The unanimity rent of combining two invitation clocks -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.PooledInvitationUnanimity

/-- **Marked partner's pivotal credit in a weighted unanimity roll call.** The marked
partner has invitation rate one; the two others have positive relative rates $a,b$.
At each step pick an uninvited partner with probability proportional to its rate.
Only the last partner enables production of one unit. The marked partner is last
either after the order $a,b$ or after $b,a$. If the other partners consolidate,
they become one identity of rate $a+b$; the chance of being invited first is
unchanged for the marked partner, but the chance of being last need not be.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, concerns joint
rather than separate production. The weighted recognition experiment is specified here. -/
def last (a b : ℝ) := a / (1 + a + b) * (b / (1 + b)) + b / (1 + a + b) * (a / (1 + a))

/-- **The smallest merger gain occurs at equal rival rates, and the gain identifies their split.**
At any fixed positive total rival rate $T$, keep both rival rates strictly positive.
The marked partner's gain in pivotal credit from their consolidation is at least
$2T/((1+T)(2+T))$, attained only at equal rates, and is strictly below $T/(1+T)$.
The upper bound can be approached as one rate tends to zero. The marked first-call
probability identifies $T$; at that total two positive rate splits give the same gain
exactly when they agree up to interchanging the rivals. No independent observation
of either unmarked partner's invitation position or identity is required.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, compares separate
and joint claims. The merger rent comparison and inverse are derived here. -/
theorem gainRange (T : ℝ) (total : 0 < T) :
    let F := 1 / (1 + T); let M := T / (1 + T); let G := fun a b => M - last a b
    let L := 2 * T / ((1 + T) * (2 + T))
    (∀ a b : ℝ, 0<a → 0<b → a + b=T → L≤G a b ∧ (G a b=L ↔ a=b) ∧ G a b<M) ∧
      (∀ e>0,∃ a b : ℝ, 0<a ∧ 0<b ∧ a + b=T ∧ M - e<G a b) ∧
      ∀ a b c d : ℝ, 0<a → 0<b → 0<c → 0<d → a + b=T →
        (1 / (1 + c + d)=F ∧ (c + d) / (1 + c + d) - last c d=G a b ↔
          (c=a ∧ d=b) ∨ (c=b ∧ d=a)) := by
  intro F M G L; have D : 0<1 + T := by linarith
  have D2 : 0<2 + T := by linarith
  have form a b (ap : 0<a) (bp : 0<b) (s : a + b=T) :
      G a b=(2 + T) / (1 + T + a * b) - 2 / (1 + T) := by
    dsimp [G, M, last]; rw [← s]; field_simp; ring
  have even : L=(2 + T) / (1 + T + (T / 2) ^ 2) - 2 / (1 + T) := by dsimp [L]; field_simp; ring
  have maxGain a b (ap : 0<a) (bp : 0<b) : 0<last a b := by dsimp [last]; positivity
  refine ⟨?_, ?_, ?_⟩
  · intro a b ap bp s; have den : 0<1 + T + a * b := by positivity
    have den2 : 0<1 + T + (T / 2) ^ 2 := by positivity
    have sq : (T / 2) ^ 2 - a * b=(a - b) ^ 2 / 4 := by rw [← s]; ring
    have le : a * b≤(T / 2) ^ 2 := by nlinarith only [sq, sq_nonneg (a - b)]
    have low : L≤G a b := by
      rw [even, form _ _ ap bp s]; apply sub_le_sub_right
      exact div_le_div_of_nonneg_left D2.le den (by linarith only [le])
    refine ⟨low, ?_, by dsimp [G]; linarith only [maxGain a b ap bp]⟩
    rw [even, form _ _ ap bp s, sub_left_inj, div_eq_div_iff den.ne' den2.ne']; constructor
    · intro eq; by_contra no; have p := mul_pos D2 (sq_pos_of_ne_zero (sub_ne_zero.mpr no))
      nlinarith only [eq, p, congrArg (fun z : ℝ => z * (2 + T)) sq]
    · rintro rfl; rw [← s]; ring
  · intro e ep; let a := min (T / 2) (e / 4)
    have ap : 0<a := lt_min (by positivity) (by positivity)
    have atwo : a≤T / 2 := min_le_left ..; have ae : a≤e / 4 := min_le_right ..
    let b := T - a; have bp : 0<b := by dsimp [b]; linarith
    have s : a + b=T := by dsimp [b]; ring
    have one : a / (1 + a + b)≤a := (div_le_iff₀ (by positivity)).2 (by
      nlinarith only [sq_nonneg a, mul_pos ap bp])
    have small : b / (1 + b)≤1 := (div_le_one (by positivity)).2 (by linarith)
    have two : b / (1 + a + b)≤1 := (div_le_one (by positivity)).2 (by linarith)
    have less : a / (1 + a)≤a := (div_le_iff₀ (by positivity)).2 (by nlinarith only [sq_nonneg a])
    refine ⟨a, b, ap, bp, s, ?_⟩; dsimp only [G, last]
    have l := mul_le_mul one small (by positivity) ap.le
    have r := mul_le_mul two less (by positivity) zero_le_one
    nlinarith only [l, r, ae, ep]
  · intro a b c d ap bp cp dp s; constructor
    · rintro ⟨first, second⟩; dsimp [F] at first
      have sum : c + d=T := by
        rw [div_eq_div_iff (by positivity : 1 + c + d≠0) D.ne'] at first; linarith only [first]
      have k : G c d=G a b := by
        change T / (1 + T) - last c d=G a b
        rw [← sum,← add_assoc]; exact second
      rw [form _ _ cp dp sum, form _ _ ap bp s, sub_left_inj] at k
      rw [div_eq_div_iff (by positivity) (by positivity)] at k
      have prod : c * d=a * b := by
        apply (mul_left_cancel₀ D2.ne'); nlinarith only [k]
      have z : (c - a) * (c - b)=0 := by
        nlinarith only [prod, congrArg (fun t : ℝ => c * t) (s.trans sum.symm)]
      rcases mul_eq_zero.mp z with h | h
      · exact Or.inl ⟨sub_eq_zero.mp h, by linarith only [sum, s, h]⟩
      · exact Or.inr ⟨sub_eq_zero.mp h, by linarith only [sum, s, h]⟩
    · rintro (⟨rfl, rfl⟩|⟨rfl, rfl⟩) <;>
        dsimp [F, G, M, last] <;> rw [← s] <;> constructor <;> ring_nf

end MathlibExt.GameTheory.PooledInvitationUnanimity
