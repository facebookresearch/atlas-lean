/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith

/-!
# Extracting a narrow degree cluster from a bounded-energy population

The cluster lies in a narrow bin for the augmentation theorem and in a possibly wider window
about the interpolated degree, whose variation is controlled independently of the bin choices.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Finset

/-- Suppose `0 < R` and the total squared distance of the labels of `M` from `a` is at most
`|M| R²/4`. For any `r > 0` and bin count `q` with `2R < q r`, there is a class containing
at least `|M|/(2q)` members of `M`. Their labels are within `r` of one centre and within `R`
of `a`. -/
public theorem energy_cluster {X : Type*} (M : Finset X) (f : X → ℝ) {a R r : ℝ} {q : ℕ}
    (hR : 0 < R) (hr : 0 < r) (hq : 2 * R < q * r)
    (heng : ∑ x ∈ M, (f x - a) ^ 2 ≤ M.card * R ^ 2 / 4) :
    ∃ T ⊆ M, ∃ w : ℝ, M.card ≤ 2 * q * T.card ∧ ∀ x ∈ T, |f x - w| ≤ r ∧ |f x - a| ≤ R := by
  classical
  let good x := |f x - a| ≤ R
  let S := M.filter good
  let E := M.filter fun x => ¬good x
  have hE : (E.card : ℝ) * R^2 ≤ M.card * R^2 / 4 := by
    calc
      _ = ∑ _x ∈ E, R^2 := by simp
      _ ≤ ∑ x ∈ E, (f x - a)^2 := by
        apply sum_le_sum
        intro x hx
        rw [← sq_abs (f x - a)]
        exact pow_le_pow_left₀ hR.le (le_of_lt (lt_of_not_ge (mem_filter.mp hx).2)) 2
      _ ≤ ∑ x ∈ M, (f x - a)^2 := sum_le_sum_of_subset_of_nonneg (filter_subset ..)
        (fun _ _ _ => sq_nonneg _)
      _ ≤ _ := heng
  have hc := card_filter_add_card_filter_not (s := M) good
  change S.card + E.card = M.card at hc
  have hE₁ : 4 * E.card ≤ M.card := by
    have hmul : (4*(E.card : ℝ))*R^2 ≤ M.card*R^2 := by linarith only [hE]
    exact_mod_cast (le_of_mul_le_mul_right hmul (sq_pos_of_pos hR))
  have hqpos : 0 < q := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hq; linarith
  let bin x := ⌊(f x - a + R) / r⌋₊
  have hxwin (x : X) (hx : x ∈ S) := abs_le.mp (show |f x - a| ≤ R from (mem_filter.mp hx).2)
  have hmap : Set.MapsTo bin S (range q) := by
    intro x hx
    apply mem_range.mpr
    apply (Nat.floor_lt (div_nonneg (by linarith only [(hxwin x hx).1]) hr.le)).mpr
    apply (div_lt_iff₀ hr).mpr
    linarith only [(hxwin x hx).2,hq]
  let cls j := S.filter fun x => bin x = j
  obtain ⟨j,hj,hmax⟩ := exists_max_image (range q) (fun j => (cls j).card)
    ⟨0,mem_range.mpr hqpos⟩
  have hcS : S.card ≤ q * (cls j).card := calc
    _ = ∑ i ∈ range q, (cls i).card := card_eq_sum_card_fiberwise hmap
    _ ≤ ∑ _i ∈ range q, (cls j).card := sum_le_sum hmax
    _ = _ := by simp
  refine ⟨cls j,(filter_subset ..).trans (filter_subset ..),a - R + j*r,?_,?_⟩
  · rw [Nat.mul_assoc]
    omega
  · intro x hx
    obtain ⟨hxS,he⟩ := mem_filter.mp hx
    refine ⟨?_,(mem_filter.mp hxS).2⟩
    have hlo := Nat.floor_le (div_nonneg (by linarith only [(hxwin x hxS).1]) hr.le :
      0 ≤ (f x-a+R)/r)
    have hhi := Nat.lt_floor_add_one ((f x-a+R)/r)
    change bin x = j at he
    change (bin x : ℝ) ≤ _ at hlo
    change _ < (bin x : ℝ) + 1 at hhi
    rw [he] at hlo hhi
    obtain ⟨hl,hu⟩ := And.intro ((le_div_iff₀ hr).mp hlo) ((div_lt_iff₀ hr).mp hhi)
    apply abs_le.mpr
    constructor <;> linarith only [hl,hu,hr]

end MathlibExt.GraphTheory.RamseyInducedSizes
