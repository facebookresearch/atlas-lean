/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # A manipulation-resistant historical baseline with a calibrated mean age -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.CalibratedBaselineWeights
open Finset

/-- **Historical inflation per unit of rebate.** A customer's best response to a
unit rebate increases historical reading $i$ by its meter weight divided by its
positive marginal-cost coefficient $c_i$, as for a private cost $c_i z_i^2/2$.
Take these responses as given. Weight the increases by the same historical weights
to get the rise in the billed baseline. The design problem holds genuine cuts and
the rebate rate fixed; only the historical weights may change.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares unilateral
returns. The historical response and the baseline design criterion are specified here. -/
def inflation {I : Type*} [Fintype I] (c w : I → ℝ) := ∑ i, w i ^ 2 / c i

/-- **Calibrating the average age can make older readings useless in the optimal baseline.**
On a finite roster give each reading a real age and a positive manipulation cost
coefficient. Choose a cutoff above at least one age. Set the target mean age using
weights proportional to cost times the positive part of cutoff minus age. Among all
nonnegative weights summing to one with precisely that same mean, these weights
uniquely minimize induced inflation. In particular all readings at or beyond the
cutoff have zero weight even when costly to manipulate. Excess inflation is the
squared weight change divided by cost, summed over readings, plus a linear penalty
on weight shifted strictly beyond the cutoff. No uniqueness of the cutoff is assumed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, concerns individual
choices. The optimum subject to a mean-age requirement is obtained here. -/
theorem calibrated {I : Type*} [Fintype I] (d c : I → ℝ) (H : ℝ)
    (cost : ∀ i, 0 < c i) (active : ∃ j, d j < H) :
    let a := fun i => max 0 (H - d i); let Z := ∑ i, c i * a i; let w := fun i => c i * a i / Z
    let μ := ∑ i, d i * w i
    let ok := fun u : I → ℝ => (∀ i, 0 ≤ u i) ∧ (∑ i, u i)=1 ∧ (∑ i, d i * u i)=μ
    ok w ∧ (∀ i, w i=0 ↔ H≤d i) ∧ ∀ u, ok u →
      inflation c u - inflation c w=(∑ i, (u i - w i) ^ 2 / c i)+
        (2 / Z) * (∑ i, max 0 (d i - H) * u i) ∧
      inflation c w ≤ inflation c u ∧ (inflation c u=inflation c w ↔ u=w) := by
  classical
  intro a Z w μ ok; obtain ⟨j, hj⟩ := active
  have an i : 0≤a i := le_max_left ..
  have zp : 0<Z := sum_pos' (fun i _ => mul_nonneg (cost i).le (an i))
    ⟨j, mem_univ _, mul_pos (cost j) (lt_of_lt_of_le (sub_pos.mpr hj) (le_max_right ..))⟩
  have sumw : ∑ i, w i=1 := by dsimp [w]; rw [← sum_div, div_self zp.ne']
  refine ⟨⟨fun i => div_nonneg (mul_nonneg (cost i).le (an i)) zp.le, sumw, rfl⟩, ?_, ?_⟩
  · intro i; dsimp [w, a]; simp [(cost i).ne', zp.ne']
  · intro u h; let delta := fun i => u i - w i
    have zero : ∑ i, delta i=0 := by dsimp [delta]; rw [sum_sub_distrib, h.2.1, sumw, sub_self]
    have moment : ∑ i, d i * delta i=0 := by
      dsimp [delta]; simp_rw [mul_sub]; rw [sum_sub_distrib, h.2.2]; exact sub_self _
    have affine : ∑ i, (H - d i) * delta i=0 := by
      simp_rw [sub_mul]; rw [sum_sub_distrib,← mul_sum, zero, moment]; ring
    have atom i : u i ^ 2 / c i - w i ^ 2 / c i=delta i ^ 2 / c i + (2 / Z)*
        ((H - d i) * delta i + max 0 (d i - H) * u i) := by
      dsimp [delta, w, a]; rcases le_total H (d i) with l|r
      · rw [max_eq_left (sub_nonpos.mpr l), max_eq_right (sub_nonneg.mpr l)]
        field_simp [(cost i).ne', zp.ne']; ring
      · rw [max_eq_right (sub_nonneg.mpr r), max_eq_left (sub_nonpos.mpr r)]
        field_simp [(cost i).ne', zp.ne']; ring
    have loss : inflation c u - inflation c w=(∑ i, delta i ^ 2 / c i)+
        (2 / Z)*∑ i, max 0 (d i - H) * u i := by
      dsimp [inflation]; rw [← sum_sub_distrib]; simp_rw [atom]; rw [sum_add_distrib,← mul_sum,
        sum_add_distrib, affine, zero_add]
    have sq i : 0≤delta i ^ 2 / c i := div_nonneg (sq_nonneg _) (cost i).le
    have pen : 0≤(2 / Z)*∑ i, max 0 (d i - H) * u i := mul_nonneg (by positivity)
      (sum_nonneg fun i _ => mul_nonneg (le_max_left ..) (h.1 i))
    refine ⟨loss, by linarith only [loss, pen, sum_nonneg (fun i (_ : i ∈ univ) => sq i)], ?_, ?_⟩
    · intro eq; funext i; have z := single_le_sum (fun j (_ : j ∈ univ) => sq j) (mem_univ i)
      have e : delta i ^ 2 / c i=0 := le_antisymm (by linarith only [eq, loss, pen, z]) (sq i)
      have zz := (div_eq_zero_iff.mp e).resolve_right (cost i).ne'; dsimp [delta] at zz
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp zz)
    · rintro rfl; rfl

end MathlibExt.GameTheory.CalibratedBaselineWeights
