/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! # A common contest handicap for two reciprocal configurations -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ReciprocalHandicap

/-- **Combined effort in two reciprocal contest configurations.** At effective odds
$z>0$ the contest's normalized effort response is $z/(1+z)^2$, the product of the two
winning shares. In equally weighted configurations baseline odds are $d$ and $1/d$.
The organizer scales both by the same positive handicap $h$. The score is the sum of
the two effort responses; taking the average simply halves it.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, describes individual
incentives. The design criterion given the two effort responses is defined here. -/
def score (d h : ℝ) := h * d / (1 + h * d) ^ 2 + (h / d) / (1 + h / d) ^ 2

/-- **When symmetry of contest conditions no longer favors neutral treatment.** Assume
$d≥1$ and put $c=d+1/d$. The best possible objective is $(cT+4)/(c+T)^2$, where
$T=\max(2,c-8/c)$. A handicap wins exactly when $h+1/h=T$. For $c≤4$ only the neutral
handicap $1$ wins. For $c>4$ there are precisely two positive maximizers, both strictly
better than neutrality: the larger is $(T+\sqrt{T^2-4})/2$ and the smaller is its
reciprocal. These are design choices across configurations, not two new within-contest
equilibria. Both positive handicap directions are admissible.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, concerns strategic
choices. The reciprocal design threshold and all maximizing handicaps are proved here. -/
theorem design (d : ℝ) (odds : 1 ≤ d) :
    let c := d + 1 / d; let T := max 2 (c - 8 / c); let G := fun t : ℝ => (c * t + 4) / (t + c) ^ 2
    let H := (T + Real.sqrt (T ^ 2 - 4)) / 2
    IsGreatest {z | ∃ h : ℝ, 0 < h ∧ score d h=z} (G T) ∧ 1 ≤ H ∧
      (∀ h : ℝ, 0 < h → (score d h=G T ↔ h=H ∨ h=1 / H)) ∧ (H=1 ↔ c ≤ 4) ∧
      (4 < c → score d 1 < G T) := by
  intro c T G H
  have dp : 0 < d := by linarith
  have two (x : ℝ) (pos : 0 < x) : 2 ≤ x + 1 / x := by
    apply (mul_le_mul_iff_left₀ pos).1
    rw [add_mul, div_mul_cancel₀ _ pos.ne']; nlinarith [sq_nonneg (x - 1)]
  have cc : 2 ≤ c := two d dp; have cp : 0 < c := by linarith
  have tt : 2 ≤ T := le_max_left ..; have tp : 0 < T := by linarith
  have non : 0 ≤ T ^ 2 - 4 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr tt) (show 0 ≤ T + 2 by linarith)]
  have root := Real.sq_sqrt non
  have rn := Real.sqrt_nonneg (T ^ 2 - 4); have big : 1 ≤ H := by dsimp [H]; linarith only [tt, rn]
  have hp : 0 < H := by linarith
  have eqH : H ^ 2 - T * H + 1=0 := by dsimp [H]; linear_combination root / 4
  have sumH : H + 1 / H=T := by
    apply mul_right_cancel₀ hp.ne'; rw [add_mul, div_mul_cancel₀ _ hp.ne']; linarith only [eqH]
  have shape h (p : 0 < h) : score d h=G (h + 1 / h) := by
    dsimp [score, G, c]; field_simp [p.ne', dp.ne']; ring
  have cut : T=2 ↔ c ≤ 4 := by
    dsimp [T]; rw [max_eq_left_iff]; rw [sub_le_iff_le_add',← sub_le_iff_le_add, le_div_iff₀ cp]
    constructor
    · intro h; by_contra! bad
      nlinarith only [h, mul_pos (sub_pos.mpr bad) (show 0 < c + 2 by linarith)]
    · intro h; nlinarith only [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ c + 2 by linarith)]
  have peak t (at2 : 2 ≤ t) : G t ≤ G T ∧ (G t=G T ↔ t=T) := by
    have pos1 : 0 < (T + c) ^ 2 := sq_pos_of_pos (add_pos tp cp)
    have pos2 : 0 < (t + c) ^ 2 := sq_pos_of_pos (by linarith)
    by_cases same : t=T
    · simp [same]
    · have first := mul_pos (show 0 < c * T + 4 by nlinarith only [mul_pos cp tp])
          (sq_pos_of_ne_zero (sub_ne_zero.mpr same))
      have second : 0 ≤ (t - T) * (c * T + 8 - c ^ 2) := by
        rcases le_total (c - 8 / c) 2 with l|l
        · rw [show T=2 from max_eq_left l]; apply mul_nonneg (sub_nonneg.mpr at2)
          have eq := div_mul_cancel₀ (8 : ℝ) cp.ne'
          nlinarith only [mul_le_mul_of_nonneg_right l cp.le, eq]
        · have v : T=c - 8 / c := max_eq_right l
          have z : c * T + 8 - c ^ 2=0 := by rw [v]; field_simp; ring
          rw [z, mul_zero]
      have lt : G t < G T := by
        dsimp [G]; apply (div_lt_div_iff₀ pos2 pos1).2
        nlinarith only [first, mul_nonneg (add_pos tp cp).le second]
      exact ⟨lt.le, iff_of_false lt.ne same⟩
  have factor h (p : 0 < h) : h + 1 / h=T ↔ h=H ∨ h=1 / H := by
    have u := div_mul_cancel₀ (1 : ℝ) hp.ne'; have v := div_mul_cancel₀ (1 : ℝ) p.ne'
    constructor
    · intro eq; have z : (h - H) * (h - 1 / H)=0 := by
        linear_combination h * eq - h * sumH + u - v
      rcases mul_eq_zero.mp z with l|l <;> grind
    · rintro (rfl|eq)
      · exact sumH
      · rw [eq, one_div, one_div, inv_inv, add_comm]; simpa only [one_div] using sumH
  have atH : score d H=G T := by rw [shape H hp, sumH]
  have neutral : H=1 ↔ T=2 := by
    constructor
    · intro e; rw [e] at sumH; linarith only [sumH]
    · intro e; dsimp [H]; rw [e]; norm_num
  refine ⟨⟨⟨H, hp, atH⟩, ?_⟩, big, ?_, neutral.trans cut, ?_⟩
  · rintro _ ⟨h, p, rfl⟩; rw [shape h p]; exact (peak _ (two h p)).1
  · intro h p; rw [shape h p, (peak _ (two h p)).2]; exact factor h p
  · intro gt; rw [shape 1 zero_lt_one]; norm_num only [div_one, one_add_one_eq_two]
    have ne : 2 ≠ T := fun e => gt.not_ge (cut.1 e.symm)
    exact lt_of_le_of_ne (peak 2 le_rfl).1 (fun eq => ne ((peak 2 le_rfl).2.1 eq))

end MathlibExt.GameTheory.ReciprocalHandicap
