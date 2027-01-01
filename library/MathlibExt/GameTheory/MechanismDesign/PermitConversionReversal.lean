/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Local cleanups under a common permit market with unequal damage rates -/

@[expose] public section
namespace MathlibExt.GameTheory.PermitConversionReversal

/-- **Emissions demand after a price reduction and a local cleanup.** At the initial
price let $x$ be a site’s baseline unconstrained demand. For a site requiring $w$ permits
per unit, a reduction $z$ in the common permit price adds $wz$ to its unconstrained
demand before truncation at zero. A technology change lowers the demand
intercept by $d$. Emissions cannot be negative. This is the demand from linear marginal
benefits with unit downward slope; price changes are measured from the baseline.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 17.2.1, p. 301, compares individual
demands at prices. The emissions demand and weighted permit market are specified here. -/
def emit (x d w z : ℝ) := max 0 (x - d + w * z)

/-- **Only one permit conversion avoids a local cleanup raising total damage.**
Two sites start above the positive cleanup size $d$, using one and $r>0$ permits per
unit. Damages are linear in emissions with constant positive marginal damages $u,v$,
respectively. Compare identical intercept reductions at either site. At an unchanged price,
both reduce total damage. Under an unchanged weighted cap the two price responses are
unique, and the damage changes have opposite signs unless the conversion $r$ equals
the ratio of site two's marginal damage to site one's. Thus at any incorrect conversion
there is a site where cleaner technology strictly raises total damage under the cap.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 17.2.1, p. 301, concerns demand at
prices. The comparison between weighted cap and fixed-price cleanups is derived here. -/
theorem cleanup (x y r d u v : ℝ) (step : 0 < d) (first : d < x) (second : d < y)
    (rate : 0 < r) (harm : 0 < u) (other : 0 < v) :
    let clears := fun a b z => emit x a 1 z + r * emit y b r z=x + r * y
    let D := fun a b z => u * emit x a 1 z + v * emit y b r z
    let base := u * x + v * y; let h := d / (1 + r ^ 2); let k := r * h
    (∀ z, (clears d 0 z ↔ z=h) ∧ (clears 0 d z ↔ z=k)) ∧
      D d 0 0<base ∧ D 0 d 0<base ∧
      (base<D d 0 h ↔ r<v / u) ∧ (base<D 0 d k ↔ v / u<r) ∧
      (D d 0 h≤base ∧ D 0 d k≤base ↔ r=v / u) := by
  intro clears D base h k
  have den : 0<1 + r ^ 2 := by positivity
  have hp : 0<h := div_pos step den; have kp : 0<k := mul_pos rate hp
  have id : h * (1 + r ^ 2)=d := div_mul_cancel₀ _ den.ne'
  have unique a b t (A : 0<x - a + t) (B : 0<y - b + r * t)
      (eq : (x - a + t) + r * (y - b + r * t)=x + r * y) z :
      clears a b z ↔ z=t := by
    dsimp [clears, emit]; simp only [one_mul]; constructor
    · intro mz; rcases lt_trichotomy z t with l|e|l
      · have L : max 0 (x - a + z)<x - a + t := max_lt A (by linarith only [l])
        have R : max 0 (y - b + r * z)≤y - b + r * t :=
          max_le B.le (by linarith only [mul_lt_mul_of_pos_left l rate])
        linarith only [L, mul_le_mul_of_nonneg_left R rate.le, mz, eq]
      · exact e
      · have L := le_max_right 0 (x - a + z); have R := le_max_right 0 (y - b + r * z)
        nlinarith only [mz, L, mul_le_mul_of_nonneg_left R rate.le, eq, l,
          mul_pos (sq_pos_of_pos rate) (sub_pos.mpr l)]
    · rintro rfl; rw [max_eq_right A.le, max_eq_right B.le]; exact eq
  have pos1 : 0<x - d + h := by linarith
  have pos2 : 0<y + r * h := by linarith only [second, step, kp]
  have pos3 : 0<x + k := by linarith
  have pos4 : 0<y - d + r * k := by linarith only [second, mul_pos rate kp]
  have L : D d 0 h - base=k * (v - r * u) := by
    dsimp [D, base, emit]; rw [one_mul, sub_zero, max_eq_right pos1.le, max_eq_right pos2.le]
    dsimp [k]; linear_combination u * id
  have R : D 0 d k - base=h * (r * u - v) := by
    dsimp [D, base, emit]; rw [one_mul, sub_zero, max_eq_right pos3.le, max_eq_right pos4.le]
    dsimp [k]; linear_combination v * id
  have rise : (base<D d 0 h ↔ r<v / u) ∧ (base<D 0 d k ↔ v / u<r) := by
    rw [lt_div_iff₀ harm, div_lt_iff₀ harm]; constructor
    · calc _ ↔ 0<k * (v - r * u) := by rw [← L, sub_pos]
           _ ↔ _ := by rw [mul_pos_iff_of_pos_left kp, sub_pos]
    · calc _ ↔ 0<h * (r * u - v) := by rw [← R, sub_pos]
           _ ↔ _ := by rw [mul_pos_iff_of_pos_left hp, sub_pos]
  refine ⟨?_, ?_, ?_, rise.1, rise.2, ?_⟩
  · intro z; constructor
    · apply unique _ _ _ pos1 (by simpa using pos2) _ z; linarith only [id]
    · apply unique _ _ _ (by simpa using pos3) pos4 _ z; dsimp [k]; linear_combination r * id
  · dsimp [D, base, emit]
    simp [max_eq_right (sub_pos.mpr first).le, max_eq_right (step.trans second).le]
    nlinarith only [mul_pos harm step]
  · dsimp [D, base, emit]
    simp [max_eq_right (step.trans first).le, max_eq_right (sub_pos.mpr second).le]
    nlinarith only [mul_pos other step]
  · grind [rise.1, rise.2]

end MathlibExt.GameTheory.PermitConversionReversal
