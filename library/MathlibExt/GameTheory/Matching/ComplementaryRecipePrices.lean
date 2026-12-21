/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Clearing prices when each buyer needs two complements -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ComplementaryRecipePrices

/-- **Clearing with two fixed consumption recipes.** Each good has unit supply. One buyer
consumes bundles $(x,ax)$ and the other $(by,y)$, with $0<a,b<1$. Income shares are $k$
and $1-k$. Normalize the two prices to $p,1-p$. Each buyer spends its budget on complete
bundles. Demand cannot exceed supply, and any slack good has price zero. A buyer does not
take extra free units beyond its complete bundles.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 17.2.1, p. 301, treats demand at
posted prices for indivisible goods. The divisible fixed-recipe market is defined here. -/
def Clears (a b k p : ℝ) :=
  let x := k / (p + a * (1 - p)); let y := (1 - k) / (b * p + 1 - p)
  p ∈ Set.Icc 0 1 ∧ x + b * y ≤ 1 ∧ a * x + y ≤ 1 ∧
    p * (1 - x - b * y)=0 ∧ (1 - p) * (1 - a * x - y)=0

/-- **A clearing price with two free-good thresholds.** Let $0<a<1$ and $0<b<1$ be the recipe
parameters and $0<k<1$ the income share of the buyer who consumes bundles $(x,ax)$ (the other
buyer has $1-k$), as in `Clears`, and put $X=(1-b)/(1-ab)$ and $Y=(1-a)/(1-ab)$. Then
`Clears a b k p` holds for exactly one real $p$: the number $(k/X-a)/(1-a)$ clipped to $[0,1]$.
This clearing price is zero exactly for $k≤aX$ and one exactly for $k≥X$. When it lies strictly
between $0$ and $1$, the two buyers purchase exactly $X$ and $Y$ bundles respectively:
redistributing income inside that region moves the price but changes neither consumption
quantity. Equality at a threshold is included in the corresponding free-good region. At the
clearing price both buyers purchase a positive number of bundles.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 17.2.1, p. 301, relates prices to
demand. The clearing formula and the constant-consumption region are proved here. -/
theorem clearing (a b k : ℝ) (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1)
    (hk : k ∈ Set.Ioo 0 1) :
    let X := (1 - b) / (1 - a * b); let Y := (1 - a) / (1 - a * b); let t := (k / X - a) / (1 - a)
    let P := max 0 (min 1 t)
    (∀ p, Clears a b k p ↔ p=P) ∧ (P=0 ↔ k ≤ a * X) ∧ (P=1 ↔ X ≤ k) ∧
      (0 < P → P < 1 → k / (P + a * (1 - P))=X ∧ (1 - k) / (b * P + 1 - P)=Y) ∧
      0 < k / (P + a * (1 - P)) ∧ 0 < (1 - k) / (b * P + 1 - P) := by
  intro X Y t P
  have hab : 0 < 1 - a * b := by nlinarith [mul_pos ha.1 (sub_pos.mpr hb.2), ha.2]
  have xx : 0 < X := div_pos (sub_pos.mpr hb.2) hab
  have ax : 0 < (1 - a) * X := mul_pos (sub_pos.mpr ha.2) xx
  have ex : X * (1 - a * b)=1 - b := (div_mul_cancel₀ _ hab.ne')
  have et : t * ((1 - a) * X)=k - a * X := by
    dsimp [t]; field_simp [xx.ne', (sub_pos.mpr ha.2).ne']
  have pc : 0 ≤ P ∧ P ≤ 1 := ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩
  have den p (z : p ∈ Set.Icc 0 1) : 0 < p + a * (1 - p) ∧ 0 < b * p + 1 - p := by
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr ha.2.le) z.1, ha.1]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hb.2.le) (sub_nonneg.mpr z.2), hb.1]
  have cond p (z : p ∈ Set.Icc 0 1) : Clears a b k p ↔
      (p=1 ∨ t ≤ p) ∧ (p=0 ∨ p ≤ t) := by
    let D := p + a * (1 - p); let F := b * p + 1 - p
    have ⟨pd, pf⟩ := den p z; have nz : 0 < D * F := mul_pos pd pf
    let S := ((1 - a) * X) * (1 - a * b)
    have ps : 0 < S := mul_pos ax hab
    have num : (t - p) * S=k * (1 - a * b) - (1 - b) * D := by
      dsimp [S, D]; linear_combination (1 - a * b) * et - (a + p * (1 - a)) * ex
    have e₁ : (k / D + b * ((1 - k) / F) - 1) * (D * F)=(1 - p) * ((t - p) * S) := by
      rw [num]; field_simp [show D ≠ 0 from pd.ne', show F ≠ 0 from pf.ne']; dsimp [D, F]; ring
    have e₂ : (a * (k / D) + (1 - k) / F - 1) * (D * F)= -p * ((t - p) * S) := by
      rw [num]; field_simp [show D ≠ 0 from pd.ne', show F ≠ 0 from pf.ne']; dsimp [D, F]; ring
    let U := k / D + b * ((1 - k) / F) - 1; let V := a * (k / D) + (1 - k) / F - 1
    change U * (D * F)=_ at e₁; change V * (D * F)=_ at e₂
    have bind : Clears a b k p ↔ U ≤ 0 ∧ V ≤ 0 ∧ p * U=0 ∧ (1 - p) * V=0 := by
      dsimp only [Clears, U, V, D, F]; constructor
      · rintro ⟨_, u, v, e, f⟩; refine ⟨by linarith only [u], by linarith only [v], ?_, ?_⟩
        · linear_combination -e
        · linear_combination -f
      · rintro ⟨u, v, e, f⟩; refine ⟨z, by linarith only [u], by linarith only [v], ?_, ?_⟩
        · linear_combination -e
        · linear_combination -f
    rw [bind]; constructor
    · rintro ⟨u, v, _, _⟩; constructor
      · by_contra! bad; have h := mul_pos (sub_pos.mpr (lt_of_le_of_ne z.2 bad.1))
            (mul_pos (sub_pos.mpr bad.2) ps)
        linarith only [e₁, h, mul_nonpos_of_nonpos_of_nonneg u nz.le]
      · by_contra! bad; have h := mul_pos (lt_of_le_of_ne z.1 bad.1.symm)
            (mul_pos (sub_pos.mpr bad.2) ps)
        linarith only [e₂, h, mul_nonpos_of_nonpos_of_nonneg v nz.le]
    · rintro ⟨l, r⟩
      rcases l with e|l <;> rcases r with f|r
      · linarith only [e, f]
      · rw [e] at e₁ e₂ r ⊢; simp only [sub_self, zero_mul, neg_one_mul] at e₁ e₂
        have u := (mul_eq_zero.mp e₁).resolve_right nz.ne'
        have v : V ≤ 0 := by
          by_contra! positive
          linarith only [e₂, mul_pos positive nz, mul_nonneg (sub_nonneg.mpr r) ps.le]
        simp [u, v]
      · rw [f] at e₁ e₂ l ⊢; simp only [sub_zero, neg_zero, zero_mul, one_mul] at e₁ e₂
        have v := (mul_eq_zero.mp e₂).resolve_right nz.ne'
        have u : U ≤ 0 := by
          by_contra! positive
          linarith only [e₁, mul_pos positive nz, mul_nonpos_of_nonpos_of_nonneg l ps.le]
        simp [u, v]
      · have eq := le_antisymm l r; rw [eq, sub_self, zero_mul, mul_zero] at e₁ e₂
        simp [(mul_eq_zero.mp e₁).resolve_right nz.ne', (mul_eq_zero.mp e₂).resolve_right nz.ne']
  have clip (p : ℝ) (z : p ∈ Set.Icc 0 1) : ((p=1 ∨ t ≤ p) ∧ (p=0 ∨ p ≤ t)) ↔ p=P := by
    dsimp [P]; rcases z with ⟨lo, hi⟩; simp only [min_def, max_def]; split_ifs <;> grind
  have interior (lo : 0 < P) (hi : P < 1) : t=P := by
    obtain ⟨l, r⟩ := (clip P pc).2 rfl; grind
  refine ⟨?_, ?_, ?_, ?_, div_pos hk.1 (den P pc).1, div_pos (sub_pos.mpr hk.2) (den P pc).2⟩
  · intro p; constructor
    · intro h; exact (clip p h.1).1 ((cond p h.1).1 h)
    · rintro rfl; exact (cond P pc).2 ((clip P pc).2 rfl)
  · have z := clip 0 (by constructor <;> norm_num); simp at z
    constructor
    · intro e; have h : t ≤ 0 := by grind
      nlinarith [mul_nonpos_of_nonpos_of_nonneg h ax.le]
    · intro le; have h : t ≤ 0 := by by_contra! bad; nlinarith [mul_pos bad ax]
      grind
  · have z := clip 1 (by constructor <;> norm_num); simp at z
    constructor
    · intro e; have h : 1 ≤ t := by grind
      nlinarith [mul_nonneg (sub_nonneg.mpr h) ax.le]
    · intro le; have h : 1 ≤ t := by by_contra! bad; nlinarith [mul_pos (sub_pos.mpr bad) ax]
      grind
  · intro lo hi; have e := interior lo hi; rw [e] at et
    constructor
    · apply (div_eq_iff (den P pc).1.ne').2; linarith
    · apply (div_eq_iff (den P pc).2.ne').2; dsimp [Y]; field_simp
      linear_combination (1 - a * b) * et - (a + P * (1 - a)) * ex

end MathlibExt.GameTheory.ComplementaryRecipePrices
