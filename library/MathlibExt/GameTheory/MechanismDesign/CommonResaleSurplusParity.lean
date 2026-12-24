/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Fixed resale quotes versus prices tailored to the owner's value -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.CommonResaleSurplusParity

/-- **Physical gains from a posted resale quote with a seller veto.** The current
owner's use value is uniform from zero to $h>0$; the visitor's value is independent
and uniform on the unit interval. A common quote $q$ trades only if the owner values
the item at most at $q$ and the visitor values it at least at $q$. The positive
trade rectangle has width $\min(q,h)$ in the owner's coordinate. The expression is
its mass times the two sides' conditional mean difference in values.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares alternative
choices. The veto rule and the public draws are specified here. -/
def fixedGain (h q : ℝ) := let m := min q h; m / h * (1 - q) * (1 + q - m) / 2

/-- **Optimal fixed resale quote against closed forms for quotes tailored to the owner.**
Suppose $0<h≤1$. For an owner of value $x\in[0,h]$, the quote $(1+x)/2$ is the unique
maximizer over $q\in[0,1]$ of $(q-x)(1-q)$, the owner's expected gain from posting $q$
before the visitor's value is drawn. The unique maximizer of `fixedGain h` on $[0,1]$ is
$Q=\min(h,1/2)$. The closed form $G=\tfrac38(1-h+h^2/3)$ satisfies $G\le$ `fixedGain h Q`,
with equality exactly when $h=1$, and for $h\ge1/2$ the difference is $(1-h)^3/(8h)$. At
$h=1$, the fixed quote's trade rate $\min(Q,h)(1-Q)/h$ equals $(1-h/2)/2$, $G=1/8$,
$Q^2(1-Q)/(2h)=1/16$ and $(1-h+h^2/3)/4=1/12$.

Read economically, $G$, $(1-h+h^2/3)/4$ and $(1-h/2)/2$ are the expected surplus, the
owner's expected gain and the trade rate when the owner posts $(1+x)/2$ after seeing its
value $x$, by a hand average over the owner's uniform value; the theorem proves the displayed
optimality statements, identities and inequalities, not this reading.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, supplies the payoff
comparison. The optimal quotes and the closed-form comparison are proved here. -/
theorem resale (h : ℝ) (support : h ∈ Set.Ioc 0 1) :
    let I := Set.Icc (0 : ℝ) 1; let Q := min h (1 / 2)
    let owner := fun x q : ℝ => (q - x) * (1 - q)
    let opt := fun x : ℝ => (1 + x) / 2
    let G := 3 / 8 * (1 - h + h ^ 2 / 3); let seller := (1 - h + h ^ 2 / 3) / 4
    let trade := fun q : ℝ => min q h / h * (1 - q)
    (∀ x ∈ Set.Icc 0 h, opt x ∈ I ∧ ∀ q ∈ I, owner x q≤owner x (opt x) ∧
        (owner x q=owner x (opt x) ↔ q=opt x)) ∧
      Q ∈ I ∧ (∀ q ∈ I, fixedGain h q≤fixedGain h Q ∧ (fixedGain h q=fixedGain h Q ↔ q=Q)) ∧
      G≤fixedGain h Q ∧ (G=fixedGain h Q ↔ h=1) ∧
      (1 / 2≤h → fixedGain h Q - G=(1 - h) ^ 3 / (8 * h)) ∧
        (h=1 → trade Q=(1 - h / 2) / 2 ∧ G=1 / 8 ∧
          Q ^ 2 * (1 - Q) / (2 * h)=1 / 16 ∧ seller=1 / 12) := by
  intro I Q owner opt G seller trade; have hp := support.1; have hu := support.2
  have qi : Q ∈ I := ⟨le_min hp.le (by norm_num), (min_le_right ..).trans (by norm_num)⟩
  have inside z (lo : z≤h) : fixedGain h z * h=z * (1 - z) / 2 := by
    dsimp [fixedGain]; rw [min_eq_left lo]; field_simp; ring
  have outside z (hi : h≤z) : fixedGain h z=(1 - z) * (1 + z - h) / 2 := by
    dsimp [fixedGain]; rw [min_eq_right hi, div_self hp.ne']; ring
  have first z (le : z≤h) (diff : z≠Q) : fixedGain h z<fixedGain h Q := by
    apply (mul_lt_mul_iff_left₀ hp).1; rw [inside _ le, inside _ (min_le_left ..)]
    rcases le_total h (1 / 2) with low|high
    · have q : Q=h := min_eq_left low; rw [q] at diff; rw [min_eq_left low]
      have smaller := lt_of_le_of_ne le diff
      nlinarith only [mul_pos (sub_pos.mpr smaller) (show 0<1 - h - z by linarith)]
    · have q : Q=1 / 2 := min_eq_right high; rw [q] at diff; rw [min_eq_right high]
      nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr diff)]
  have strict z (diff : z≠Q) : fixedGain h z<fixedGain h Q := by
    rcases le_or_gt z h with l|r
    · exact first _ l diff
    · have comp : fixedGain h z<fixedGain h h := by
        rw [outside _ r.le, outside _ le_rfl]
        nlinarith only [mul_pos (sub_pos.mpr r) (hp.trans r)]
      by_cases e : h=Q
      · exact comp.trans_eq (congrArg (fixedGain h) e)
      · exact comp.trans (first _ le_rfl e)
  have formula (high : 1 / 2≤h) : fixedGain h Q - G=(1 - h) ^ 3 / (8 * h) := by
    have q : Q=1 / 2 := min_eq_right high; have key := inside Q (min_le_left ..); rw [q] at key ⊢
    dsimp [G]; apply (eq_div_iff (by positivity : 8 * h≠0)).2; nlinarith only [key]
  have no (low : h<1) : G<fixedGain h Q := by
    rcases le_total h (1 / 2) with l|r
    · have q : Q=h := min_eq_left l; rw [q, outside _ le_rfl]; dsimp [G]
      nlinarith only [mul_self_le_mul_self hp.le l, l]
    · have e := formula r; linarith only [e, div_pos (pow_pos (sub_pos.mpr low) 3)
          (show 0<8 * h by positivity)]
  refine ⟨?_, qi, ?_, ?_, ?_, formula, ?_⟩
  · intro x hx
    refine ⟨⟨by dsimp [opt]; linarith [hx.1], by dsimp [opt]; linarith [hx.2]⟩, ?_⟩
    intro q _
    have e : owner x (opt x) - owner x q=(q - opt x) ^ 2 := by dsimp [owner, opt]; ring
    refine ⟨by nlinarith only [e, sq_nonneg (q - opt x)], ?_, ?_⟩
    · intro eq; by_contra ne; nlinarith only [e, eq, sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
    · rintro rfl; rfl
  · intro q _; by_cases e : q=Q
    · rw [e]; exact ⟨le_rfl, iff_of_true rfl rfl⟩
    · exact ⟨(strict _ e).le, iff_of_false (strict _ e).ne e⟩
  · rcases lt_or_eq_of_le hu with l|e
    · exact (no l).le
    · subst h; norm_num [Q, G, fixedGain]
  · constructor
    · intro e; by_contra ne; exact (no (lt_of_le_of_ne hu ne)).ne e
    · rintro rfl; norm_num [Q, G, fixedGain]
  · rintro rfl; norm_num [trade, Q, G, seller]

end MathlibExt.GameTheory.CommonResaleSurplusParity
