/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

/-! # Crowding out budget carryover across two grants -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.RolloverGrantSlope
open Finset

/-- **Cost of reserving current funds for a future grant period.** A reserve $x$ costs
$cx+bx^2/2$ today and contributes $rx$ to tomorrow's spending power in addition to grant
$G$. Scenario $i$ requires $z_i$; unmet demand costs one half its squared shortfall, with
nonnegative scenario weight $p_i$. Surplus future budget has no salvage value.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 15.3.1, p. 269, concerns aggregate
value. The carryover and future shortage cost function is defined here. -/
def bill {I : Type*} [Fintype I] (p z : I → ℝ) (b c r G x : ℝ) :=
  c * x + b * x ^ 2 / 2+∑ i, p i * (max 0 (z i - G - r * x)) ^ 2 / 2

/-- **Exact displacement of interior reserves by a larger grant.** Assume $b>0$,
$0<r≤1$ and finite nonnegative scenario weights. At each of two increasing grant levels
let a positive reserve equate current marginal cost with the weighted sum of avoided marginal
shortfalls. Each such reserve is the unique global optimum. Effective future spending power
strictly increases even as reserves weakly fall. Write $m$ for the drop in total weighted
shortfall divided by the rise in spending power. This is a weighted sum (with weights $p_i$)
of the fractions of that interval over which each scenario is short; it lies between the total
weights short at its right and left ends. Reserves fall by exactly $rm/(b+r^2m)$ times
the grant increase. In particular the whole effective grant increase is never undone.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 15.3.1, p. 269, evaluates surplus.
The interior reserve certificate and cross-grant displacement are proved here. -/
theorem compareGrants {I : Type*} [Fintype I] (p z : I → ℝ) (mass : ∀ i, 0 ≤ p i)
    (b c r : ℝ) (curv : 0 < b) (eff : r ∈ Set.Ioc 0 1) (G H x y : ℝ) (rise : G < H)
    (first : 0 < x) (second : 0 < y) :
    let S := fun t : ℝ => ∑ i, p i * max 0 (z i - t)
    let tail := fun t : ℝ => ∑ i, if t < z i then p i else 0
    let u := G + r * x; let v := H + r * y; let m := (S u - S v) / (v - u)
    c + b * x=r * S u → c + b * y=r * S v →
      (∀ g k : ℝ, c + b * k=r * S (g + r * k) → ∀ t : ℝ, k ≠ t →
        bill p z b c r g k < bill p z b c r g t) ∧
      0 < u - G ∧ 0 < v - H ∧ u < v ∧ y ≤ x ∧ tail v ≤ m ∧ m ≤ tail u ∧
        x - y=r * m * (H - G) / (b + r ^ 2 * m) ∧ v - u=b * (H - G) / (b + r ^ 2 * m) ∧
        (H - G)/ (1 + r ^ 2 * (∑ i, p i) / b) ≤ v - u := by
  intro S tail u v m eq1 eq2
  have mono : Antitone S := by
    intro a b ab; exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
      (max_le_max_left _ (sub_le_sub_left ab _)) (mass i))
  have uv : u < v := by
    by_contra! back; have h := mul_le_mul_of_nonneg_left (mono back) eff.1.le
    have xy : x ≤ y := (mul_le_mul_iff_right₀ curv).1 (by linarith only [eq1, eq2, h])
    dsimp [u, v] at back; linarith only [back, rise, mul_le_mul_of_nonneg_left xy eff.1.le]
  have xy : y ≤ x := (mul_le_mul_iff_right₀ curv).1 (by
    linarith only [eq1, eq2, mul_le_mul_of_nonneg_left (mono uv.le) eff.1.le])
  have dm := sub_pos.mpr uv; have mn : 0 ≤ m := div_nonneg (sub_nonneg.mpr (mono uv.le)) dm.le
  have den : 0 < b + r ^ 2 * m := add_pos_of_pos_of_nonneg curv (mul_nonneg (sq_nonneg r) mn)
  have avg : m * (v - u)=S u - S v := div_mul_cancel₀ _ dm.ne'
  have diff : b * (x - y)=r * m * (v - u) := by linear_combination eq1 - eq2 - r * avg
  have rr : v - u=(H - G) - r * (x - y) := by dsimp [u, v]; ring
  have dy : x - y=r * m * (H - G) / (b + r ^ 2 * m) := by
    apply (eq_div_iff den.ne').2; linear_combination diff + r * m * rr
  have dv : v - u=b * (H - G) / (b + r ^ 2 * m) := by
    apply (eq_div_iff den.ne').2; linear_combination b * rr - r * diff
  have layer i : (if v < z i then 1 else 0 : ℝ) * (v - u) ≤ max 0 (z i - u) - max 0 (z i - v) ∧
      max 0 (z i - u) - max 0 (z i - v) ≤ (if u < z i then 1 else 0 : ℝ) * (v - u) := by
    rcases le_or_gt (z i) u with a|a
    · simp only [ite_eq_right a.not_gt, ite_eq_right (a.trans uv.le).not_gt,
        max_eq_left (sub_nonpos.mpr a), max_eq_left (sub_nonpos.mpr (a.trans uv.le))]; grind
    · rcases le_or_gt (z i) v with b|b
      · simp only [ite_eq_right b.not_gt, ite_eq_left a, max_eq_right (sub_nonneg.mpr a.le),
          max_eq_left (sub_nonpos.mpr b)]; constructor <;> linarith only [a, b]
      · simp only [ite_eq_left b, ite_eq_left a, max_eq_right (sub_nonneg.mpr a.le),
          max_eq_right (sub_nonneg.mpr b.le)]; constructor <;> linarith
  have area : tail v * (v - u) ≤ S u - S v ∧ S u - S v ≤ tail u * (v - u) := by
    have e t i : (if t < z i then p i else 0)=p i * (if t < z i then 1 else 0) := by
      split_ifs <;> ring
    dsimp [tail, S]; simp_rw [e]; rw [← sum_sub_distrib, sum_mul, sum_mul]
    constructor <;> apply sum_le_sum <;> intro i _
    · linarith only [mul_le_mul_of_nonneg_left (layer i).1 (mass i)]
    · linarith only [mul_le_mul_of_nonneg_left (layer i).2 (mass i)]
  have mt : m ≤ tail u := (div_le_iff₀ dm).2 area.2
  refine ⟨?_, by dsimp [u]; nlinarith only [mul_pos eff.1 first],
    by dsimp [v]; nlinarith only [mul_pos eff.1 second],
    uv, xy, (le_div_iff₀ dm).2 area.1, mt, dy, dv, ?_⟩
  · intro g k marginal t ne
    have tangent i : -(p i * max 0 (z i - (g + r * k))) * (r * (t - k)) ≤
        p i * (max 0 (z i - g - r * t)) ^ 2 / 2 - p i * (max 0 (z i - g - r * k)) ^ 2 / 2 := by
      let a := z i - (g + r * k); let w := z i - (g + r * t)
      have e : w - a= -(r * (t - k)) := by dsimp [w, a]; ring
      change -(p i * max 0 a) * (r * (t - k)) ≤ _
      rw [show z i - g - r * t=w by dsimp [w]; ring, show z i - g - r * k=a by dsimp [a]; ring]
      have localBound : (max 0 a) * (w - a) ≤ (max 0 w) ^ 2 / 2 - (max 0 a) ^ 2 / 2 := by
        rcases le_total a 0 with lo|lo
        · rw [max_eq_left lo]; nlinarith [sq_nonneg (max 0 w)]
        · rw [max_eq_right lo]; rcases le_total w 0 with v|v
          · rw [max_eq_left v]; nlinarith only [sq_nonneg a, mul_nonpos_of_nonneg_of_nonpos lo v]
          · rw [max_eq_right v]; nlinarith only [sq_nonneg (w - a)]
      rw [e] at localBound; nlinarith only [mul_le_mul_of_nonneg_left localBound (mass i)]
    have all := sum_le_sum (fun i (_ : i ∈ univ) => tangent i)
    rw [← sum_mul, sum_sub_distrib] at all; simp only [Finset.sum_neg_distrib] at all
    change -(S (g + r * k)) * (r * (t - k)) ≤ _ at all; dsimp [bill]
    nlinarith only [all, mul_pos curv (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)),
      show (c + b * k - r * S (g + r * k)) * (t - k)=0 by rw [marginal]; ring]
  · have bound : tail u ≤ ∑ i, p i := by apply sum_le_sum; intro i _; split_ifs <;> grind [mass i]
    have wt := mt.trans bound; have non := sum_nonneg (fun i (_ : i ∈ univ) => mass i)
    rw [dv]; have d2 : 0 < 1 + r ^ 2 * (∑ i, p i) / b := by positivity
    apply (div_le_div_iff₀ d2 den).2
    have cancel := div_mul_cancel₀ (r ^ 2 * (∑ i, p i)) curv.ne'
    nlinarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr rise.le) (sq_nonneg r))
      (sub_nonneg.mpr wt),
      show (H - G) * (r ^ 2 * (∑ i, p i) / b * b - r ^ 2 * (∑ i, p i))=0 by rw [cancel]; ring]

end MathlibExt.GameTheory.RolloverGrantSlope
