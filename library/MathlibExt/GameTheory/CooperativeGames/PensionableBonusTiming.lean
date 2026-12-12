/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Negotiating the timing of a bonus under successive pensionable-pay caps -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.PensionableBonusTiming

/-- **Two-year credited pay after a fixed bonus is split across years.** The base wage
and initial credited wage are both $w$. Of total bonus $B$, the first year receives $x$
and the second receives $B-x$. Each year's credited wage is at most $r$ times the
preceding *credited* wage, even if the actual wage was greater. Add the two credited
wages; a plan based on their average divides this total by two.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 12.4.2, p. 210, uses a set of
feasible negotiated outcomes. The two successive wage caps are defined here. -/
def credit (w r B x : ℝ) :=
  let p := min (w + x) (r * w); p + min (w + B - x) (r * p)

/-- **Maximum credited pay saturates at the two-year cap; the optimal timing band
also changes at the first-year cap.** Let $w>0$, $r>1$ and $B≥0$.
Write $L=(r-1)w$ and $K=(r+2)L$. The largest total credited wage is
$2w+\min(B,K)$, always attained by putting $\min(B,L)$ in the first year. If $B≤K$,
exactly the feasible first-year amounts $x≤L$ with $B-L≤(1+r)x$ credit every dollar.
If $B≥K$, exactly the feasible amounts $L≤x≤w+B-r^2 w$ attain the two-year ceiling.
For any feasible split the shortfall from the best is the sum of the two positive
annual excesses over their caps, less the unavoidable excess $\max(0,B-K)$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 12.4.2, p. 210, concerns feasible
agreements. The credited-pay frontier and its timing bands are derived here. -/
theorem timing (w r B : ℝ) (wage : 0 < w) (growth : 1 < r) (bonus : 0 ≤ B) :
    let L := (r - 1) * w; let K := (r + 2) * L; let top := 2 * w + min B K
    IsGreatest (credit w r B '' Set.Icc 0 B) top ∧ credit w r B (min B L)=top ∧
      (∀ x ∈ Set.Icc 0 B, B ≤ K → (credit w r B x=top ↔ x ≤ L ∧ B - L ≤ (1 + r) * x)) ∧
      (∀ x ∈ Set.Icc 0 B, K ≤ B → (credit w r B x=top ↔ L ≤ x ∧ x ≤ w + B - r ^ 2 * w)) ∧
      ∀ x ∈ Set.Icc 0 B, top - credit w r B x=max 0 (w + x - r * w)+
        max 0 (w + B - x - r * min (w + x) (r * w)) - max 0 (B - K) := by
  intro L K top
  have rp : 0 < r := by linarith
  have lp : 0 < L := mul_pos (sub_pos.mpr growth) wage
  have idL : w + L=r * w := by dsimp [L]; ring
  have idK : 2 * w + K=r * w + r * (r * w) := by dsimp [K, L]; ring
  have KL : L ≤ K := by dsimp only [K]; nlinarith only [lp, mul_pos rp lp]
  have cash x : credit w r B x ≤ 2 * w + B := by
    dsimp [credit]; have a := min_le_left (w + x) (r * w)
    linarith only [a, min_le_left (w + B - x) (r * min (w + x) (r * w))]
  have ceiling x : credit w r B x ≤ 2 * w + K := by
    dsimp [credit]; have a := min_le_right (w + x) (r * w)
    linarith only [a, mul_le_mul_of_nonneg_left a rp.le,
      min_le_right (w + B - x) (r * min (w + x) (r * w)), idK]
  have full x : credit w r B x=2 * w + B ↔ x ≤ L ∧ B - L ≤ (1 + r) * x := by
    dsimp [credit]; by_cases h : w + x ≤ r * w
    · rw [min_eq_left h]; have lo : x ≤ L := by linarith only [h, idL]
      rw [and_iff_right lo]; constructor
      · intro eq; have z := min_le_right (w + B - x) (r * (w + x)); dsimp [L]; linarith only [eq, z]
      · intro e; dsimp [L] at e; rw [min_eq_left (by linarith only [e])]; ring
    · rw [min_eq_right (le_of_not_ge h)]; have hi : ¬ x ≤ L := by linarith only [h, idL]
      exact iff_of_false (by have := min_le_left (w + B - x) (r * (r * w)); linarith only [h, this])
        (fun z => hi z.1)
  have saturated x : credit w r B x=2 * w + K ↔ L ≤ x ∧ x ≤ w + B - r ^ 2 * w := by
    dsimp [credit]; rw [idK]; by_cases h : r * w ≤ w + x
    · rw [min_eq_right h]; have hi : L ≤ x := by linarith only [idL, h]
      rw [and_iff_right hi]; constructor
      · intro eq; have le := min_le_left (w + B - x) (r * (r * w)); linarith only [eq, le]
      · intro le; rw [min_eq_right (by linarith only [le])]
    · rw [min_eq_left (le_of_not_ge h)]; have lo : ¬ L ≤ x := by linarith only [h, idL]
      refine iff_of_false ?_ (fun z => lo z.1); intro e
      have z := min_le_right (w + B - x) (r * (w + x))
      linarith only [e, z, h, mul_lt_mul_of_pos_left (lt_of_not_ge h) rp]
  have best : credit w r B (min B L)=top := by
    rcases le_total B K with low|high
    · dsimp only [top]; rw [min_eq_left low, full]; refine ⟨min_le_right .., ?_⟩
      rcases le_total B L with a|a
      · rw [min_eq_left a]; nlinarith only [lp, mul_nonneg rp.le bonus]
      · rw [min_eq_right a]; dsimp only [K] at low; linarith only [low]
    · dsimp only [top]; rw [min_eq_right high, saturated, min_eq_right (KL.trans high)]
      exact ⟨le_rfl, by linarith only [high, idK, idL]⟩
  refine ⟨⟨⟨_,⟨le_min bonus lp.le, min_le_left ..⟩, best⟩, ?_⟩, best, ?_, ?_, ?_⟩
  · rintro _ ⟨x, _, rfl⟩; dsimp only [top]; rcases le_total B K with h | h
    · rw [min_eq_left h]; exact cash x
    · rw [min_eq_right h]; exact ceiling x
  · intro x _ h; dsimp only [top]; rw [min_eq_left h]; exact full x
  · intro x _ h; dsimp only [top]; rw [min_eq_right h]; exact saturated x
  · intro x _; dsimp only [top, credit]; have eq (a b : ℝ) : a - min a b=max 0 (a - b) := by grind
    rw [← eq,← eq,← eq]; ring

end MathlibExt.GameTheory.PensionableBonusTiming
