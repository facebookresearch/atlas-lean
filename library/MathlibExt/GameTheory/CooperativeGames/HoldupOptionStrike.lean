/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Option prices and the hold-up of investment -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.HoldupOptionStrike

/-- **Investment followed by bargaining or a purchase option.** An investor produces
surplus $x≥0$ at private cost $x^2/(2v)$, with $v>0$. After investment it can take the
bargained share $t x$, or pay strike $K$ and keep all the surplus. The strike is a transfer
and does not reduce social surplus. Both choices are available after every effort level,
and an investor indifferent between them can take either.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §12.4, pp. 210–211, studies bargaining over
gains. The investment problem with an optional asset purchase is defined here. -/
def payoff (v t K x : ℝ) := max (t * x) (x - K) - x ^ 2 / (2 * v)

/-- **A purchase strike that switches relationship-specific investment discontinuously.**
For a bargaining share $0≤t<1$, productive scale $v>0$, and nonnegative strike $K$, set
$H=v(1-t^2)/2$. Below $H$ only first-best effort $v$ maximizes private payoff and the
option is exercised strictly. Above $H$ only $tv$ is optimal and bargaining strictly
beats purchase. At $H$ both distinct efforts maximize and their continuation decisions
remain strict. The lost social surplus at the bargaining effort is $v(1-t)^2/2$.
More generally the private regret of any feasible effort is the smaller of two quadratic
losses, each augmented by the shortfall in its branch's peak payoff. This identifies
near-optimal investments even at the switch.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §12.4, pp. 210–211, treats two-party
settlement. The strike, the investment jump and the regret formula are proved here. -/
theorem investment (v t K : ℝ) (scale : 0 < v) (share : t ∈ Set.Ico 0 1) (strike : 0 ≤ K) :
    let H := v * (1 - t ^ 2) / 2; let A := t ^ 2 * v / 2; let B := v / 2 - K; let P := max A B
    let social := fun x : ℝ => x - x ^ 2 / (2 * v)
    0 < H ∧ H ≤ v / 2 ∧ 0 ≤ P ∧ P ≤ v / 2 ∧ IsGreatest {y | ∃ x : ℝ, 0 ≤ x ∧ payoff v t K x=y} P ∧
      (∀ x, P - payoff v t K x=
      min (P - A + (x - t * v) ^ 2 / (2 * v)) (P - B + (x - v) ^ 2 / (2 * v))) ∧
      (∀ x, payoff v t K x=P ↔ (x=t * v ∧ H ≤ K) ∨ (x=v ∧ K ≤ H)) ∧
      (K ≤ H → t * v < v - K) ∧ (H ≤ K → t * v - K < t * (t * v)) ∧
      (∀ x, social x ≤ social v ∧ (social x=social v ↔ x=v)) ∧
      social v - social (t * v)=v * (1 - t) ^ 2 / 2 := by
  intro H A B P social
  obtain ⟨nt, st⟩ := share
  have prod := mul_pos (sub_pos.mpr st) (show 0 < 1 + t by linarith)
  have ht : 0 < H := by dsimp [H]; nlinarith only [mul_pos scale prod]
  have den : 0 < 2 * v := by linarith
  have ha : 0 ≤ A := by dsimp [A]; positivity
  have diff : B - A=H - K := by dsimp [A, B, H]; ring
  let f := fun x : ℝ => t * x - x ^ 2 / (2 * v); let g := fun x : ℝ => x - K - x ^ 2 / (2 * v)
  have fa x : A - f x=(x - t * v) ^ 2 / (2 * v) := by dsimp [A, f]; field_simp [scale.ne']; ring
  have gb x : B - g x=(x - v) ^ 2 / (2 * v) := by dsimp [B, g]; field_simp [scale.ne']; ring
  have e x : payoff v t K x=max (f x) (g x) := by dsimp [payoff, f, g]; grind
  have ident x : P - payoff v t K x=
      min (P - A + (x - t * v) ^ 2 / (2 * v)) (P - B + (x - v) ^ 2 / (2 * v)) := by
    rw [e,← fa,← gb]; grind
  have fcap x : f x ≤ A := by linarith [fa x, div_nonneg (sq_nonneg (x - t * v)) den.le]
  have gcap x : g x ≤ B := by linarith [gb x, div_nonneg (sq_nonneg (x - v)) den.le]
  have maxim x : payoff v t K x ≤ P := by rw [e]; exact max_le_max (fcap x) (gcap x)
  have ftop x : f x=A ↔ x=t * v := by
    constructor
    · intro z; by_contra ne
      linarith only [z, fa x, div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)) den]
    · intro e; rw [e]; have z := fa (t * v); simp at z; linarith only [z]
  have gtop x : g x=B ↔ x=v := by
    constructor
    · intro z; by_contra ne
      linarith only [z, gb x, div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)) den]
    · intro e; rw [e]; have z := gb v; simp at z; linarith only [z]
  have rule x : payoff v t K x=P ↔ (x=t * v ∧ H ≤ K) ∨ (x=v ∧ K ≤ H) := by
    rw [e]; change max _ _=max A B ↔ _; have u := fcap x; have w := gcap x
    have l := ftop x; have r := gtop x
    constructor
    · intro eq; rcases le_total (f x) (g x) with fg|gf
      · rw [max_eq_right fg] at eq; have hb := le_max_right A B; have ha := le_max_left A B
        exact Or.inr ⟨r.1 (by linarith only [w, eq, hb]), by linarith only [eq, ha, w, diff]⟩
      · rw [max_eq_left gf] at eq; have ha := le_max_left A B; have hb := le_max_right A B
        exact Or.inl ⟨l.1 (by linarith only [u, eq, ha]), by linarith only [eq, hb, u, diff]⟩
    · rintro (⟨same, hi⟩|⟨same, lo⟩)
      · rw [l.2 same, max_eq_left (by linarith only [w, diff, hi] : g x ≤ A),
          max_eq_left (by linarith only [diff, hi] : B ≤ A)]
      · rw [r.2 same, max_eq_right (by linarith only [u, diff, lo] : f x ≤ B),
          max_eq_right (by linarith only [diff, lo] : A ≤ B)]
  have half : H ≤ v / 2 := by dsimp [H]; nlinarith [mul_nonneg scale.le (sq_nonneg t)]
  refine ⟨ht, half, ha.trans (le_max_left ..),
    max_le (by dsimp [A]; dsimp [H] at ht; linarith only [ht])
    (by dsimp [B]; linarith),⟨?_, by rintro _ ⟨x, _, rfl⟩; exact maxim x⟩,
    ident, rule, ?_, ?_, ?_, ?_⟩
  · rcases le_total K H with lo|hi
    · exact ⟨v, scale.le, (rule _).2 (Or.inr ⟨rfl, lo⟩)⟩
    · exact ⟨t * v, mul_nonneg nt scale.le, (rule _).2 (Or.inl ⟨rfl, hi⟩)⟩
  · intro lo; dsimp [H] at lo
    nlinarith only [lo, mul_pos scale (sq_pos_of_ne_zero (sub_ne_zero.mpr st.ne'))]
  · intro hi; dsimp [H] at hi
    nlinarith only [hi, mul_pos scale (sq_pos_of_ne_zero (sub_ne_zero.mpr st.ne'))]
  · intro x; have value : social v=v / 2 := by dsimp [social]; field_simp [scale.ne']; ring
    have z : social x=g x + K := by dsimp [social, g]; ring
    have u := gcap x; have r := gtop x; dsimp [B] at u r; rw [z, value]; grind
  · dsimp [social]; field_simp [scale.ne']; ring

end MathlibExt.GameTheory.HoldupOptionStrike
