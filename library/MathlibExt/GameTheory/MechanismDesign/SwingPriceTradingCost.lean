/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Trading-cost pass-through at a single open-end fund price -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.SwingPriceTradingCost

/-- **Change in the assets backing the old unit value.** Units initially back $v$ each.
Signed order $x$ is subscriptions less redemptions; cash exchanged is $px$ at a common
price $p$. Net trading incurs cost $f+g p|x|$ on a nonzero order, and no execution cost
on zero. Subtract the change $vx$ in the assets required to keep old per-unit backing.
A positive result benefits continuing investors; a negative result dilutes them.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.3.3, p. 208, concerns ownership
units. The net-order settlement and cost-adjusted backing are defined here. -/
def change (v f g x p : ℝ) := (p - v) * x - (if x=0 then 0 else f + g * p*|x|)

/-- **When $(1-g)h>gv$, the minimum positive redemption volume is smaller than the
minimum positive subscription volume.** Let the old
value $v$, fixed execution cost $f$ and allowed price swing $h$ be positive, with
$h<v$ and proportional cost rate $0<g<1$. For nonzero net volume $z>0$, zero dilution
requires subscription price $(v+f/z)/(1-g)$ or redemption price $(v-f/z)/(1+g)$.
A permitted subscription price exists exactly when $z((1-g)h-gv)≥f$; for redemption
replace $1-g$ by $1+g$. Thus redemption feasibility contains subscription feasibility.
When $(1-g)h>gv$, the nonempty interval from $f/((1+g)h-gv)$ inclusive to
$f/((1-g)h-gv)$ exclusive permits redemptions but not subscriptions. Orders netting
to zero produce no dilution at any permitted price.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.3.3, p. 208, describes shares.
The feasible swing window with fixed and proportional costs is derived here. -/
theorem window (v f g h : ℝ) (cost : 0 < f) (spread : g ∈ Set.Ioo 0 1)
    (limit : 0 < h) (cap : h < v) :
    let I := Set.Icc (v - h) (v + h); let A := (1 - g) * h - g * v; let B := (1 + g) * h - g * v
    let fit := fun x => ∃ p ∈ I, change v f g x p=0
    (∀ p, change v f g 0 p=0) ∧ (∀ z>0, (∀ p, change v f g z p=0 ↔ p=(v + f / z) / (1 - g)) ∧
      (∀ p, change v f g (-z) p=0 ↔ p=(v - f / z) / (1 + g)) ∧
      (fit z ↔ f ≤ z * A) ∧ (fit (-z) ↔ f ≤ z * B)) ∧
      (0 < A → f / B < f / A ∧ ∀ z>0, (fit (-z) ∧ ¬fit z ↔ z ∈ Set.Ico (f / B) (f / A))) := by
  intro I A B fit
  have vp := limit.trans cap; have gp := spread.1; have minus := sub_pos.mpr spread.2
  have plus : 0 < 1 + g := by linarith
  have ab : A < B := by dsimp [A, B]; nlinarith only [mul_pos gp limit]
  have law z (zp : 0 < z) :
      (∀ p, change v f g z p=0 ↔ p=(v + f / z) / (1 - g)) ∧
      (∀ p, change v f g (-z) p=0 ↔ p=(v - f / z) / (1 + g)) ∧
      (fit z ↔ f ≤ z * A) ∧ (fit (-z) ↔ f ≤ z * B) := by
    have fz := div_mul_cancel₀ f zp.ne'; have fp := div_pos cost zp
    have buy p : change v f g z p=0 ↔ p=(v + f / z) / (1 - g) := by
      dsimp [change]; rw [ite_eq_right zp.ne', abs_of_pos zp, eq_div_iff minus.ne']
      constructor
      · intro e; apply mul_right_cancel₀ zp.ne'; linarith only [e, fz]
      · intro e; linear_combination z * e + fz
    have sell p : change v f g (-z) p=0 ↔ p=(v - f / z) / (1 + g) := by
      dsimp [change]
      rw [ite_eq_right (neg_ne_zero.mpr zp.ne'), abs_neg, abs_of_pos zp, eq_div_iff plus.ne']
      constructor
      · intro e; apply mul_right_cancel₀ zp.ne'; linarith only [e, fz]
      · intro e; linear_combination -z * e + fz
    refine ⟨buy, sell, ?_, ?_⟩
    · change (∃ p ∈ Set.Icc (v - h) (v + h), change v f g z p=0) ↔ _
      simp only [buy, exists_eq_right]
      rw [Set.mem_Icc, le_div_iff₀ minus, div_le_iff₀ minus]
      have lower : (v - h) * (1 - g) ≤ v + f / z := by
        nlinarith only [mul_pos (sub_pos.mpr cap) gp, limit, fp]
      rw [and_iff_right lower]; change _ ↔ f ≤ z * ((1 - g) * h - g * v)
      constructor
      · intro e; linarith only [mul_le_mul_of_nonneg_right e zp.le, fz]
      · intro e; apply le_of_mul_le_mul_right (a := z) _ zp; linarith only [e, fz]
    · change (∃ p ∈ Set.Icc (v - h) (v + h), change v f g (-z) p=0) ↔ _
      simp only [sell, exists_eq_right]
      rw [Set.mem_Icc, le_div_iff₀ plus, div_le_iff₀ plus]
      have upper : v - f / z ≤ (v + h) * (1 + g) := by
        nlinarith only [mul_pos vp gp, mul_pos gp limit, limit, fp]
      rw [and_iff_left upper]; change _ ↔ f ≤ z * ((1 + g) * h - g * v)
      constructor
      · intro e; linarith only [mul_le_mul_of_nonneg_right e zp.le, fz]
      · intro e; apply le_of_mul_le_mul_right (a := z) _ zp; linarith only [e, fz]
  refine ⟨by intro p; simp [change], law, ?_⟩; intro pos
  have bp := pos.trans ab
  refine ⟨(div_lt_div_iff₀ bp pos).2 (mul_lt_mul_of_pos_left ab cost), ?_⟩
  intro z zp; rw [(law z zp).2.2.1, (law z zp).2.2.2, not_le, Set.mem_Ico,
    div_le_iff₀ bp, lt_div_iff₀ pos]

end MathlibExt.GameTheory.SwingPriceTradingCost
