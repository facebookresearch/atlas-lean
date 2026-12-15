/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksExtended.Classes
public import Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksExtended.Coefficients
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-!
# Generating functions of classes of stacks

The generating function `gf P` of a class `P` is the power series in `y` (arcs) over the power
series ring in `z` (vertices) whose coefficient of $y^k z^L$ is the number of sets of `k` arcs
of class `P` on the interval $[0, L)$. Concatenation of two classes multiplies their generating
functions when the cut is unique and the right class is shift-invariant (the empty sets on an
interval of length `1`, for example, can have two cuts). Wrapping a shift-invariant class that
contains the empty set on the empty interval multiplies by $yz^2$ what is left after that empty
interior is removed. The wrappings with one shared end multiply by $yz$ (for a shared right end the
class is also shift-invariant) and the wrapping with both ends shared multiplies by $y$, when the
class vanishes on intervals of length below `3` (`Van 3`) and, for both ends shared, does not
already contain the arc that joins them.

## Main results

* `gf_or`, `gf_concat`, `gf_wrap`, `gf_wrapL`, `gf_wrapR`, `gf_wrapLR`.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksExtended

open PowerSeries Finset

/-- **The generating function of a class: $\sum_{k, L} c_{k,L}\,y^k z^L$.**

Source: derived here. -/
noncomputable def gf (P : Cls) : (ℚ⟦X⟧)⟦X⟧ := mk fun k => mk fun L => (cnt P 0 L k : ℚ)

theorem coeff_gf (P : Cls) (k L : ℕ) : coeff L (coeff k (gf P)) = (cnt P 0 L k : ℚ) := by
  rw [gf, coeff_mk, coeff_mk]

theorem gf_ext {F G : (ℚ⟦X⟧)⟦X⟧} (h : ∀ k L, coeff L (coeff k F) = coeff L (coeff k G)) :
    F = G :=
  PowerSeries.ext fun k => PowerSeries.ext fun L => h k L

open Classical in
/-- Nothing lives on the empty interval but the empty set of arcs. -/
private theorem cnt_zero_zero (P : Cls) (k : ℕ) :
    cnt P 0 0 k = if k = 0 ∧ P 0 0 ∅ then 1 else 0 := by
  classical
  unfold cnt
  have hbox : box 0 0 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    have := mem_box.mp hp
    omega
  rw [hbox, Finset.powerset_empty]
  split_ifs with h
  · rw [Finset.card_eq_one]
    exact ⟨∅, by
      ext D
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hD, -⟩
        exact hD
      · rintro rfl
        exact ⟨rfl, h.2, by simp [h.1]⟩⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro D hD
    rw [Finset.mem_singleton] at hD
    subst hD
    rintro ⟨hP, hk⟩
    rw [Finset.card_empty] at hk
    exact h ⟨hk.symm, hP⟩

/-- **The class vanishes on the intervals $[0, L)$ with $L < m$.**

Source: derived here. -/
def Van (m : ℕ) (P : Cls) : Prop := ∀ L k, L < m → cnt P 0 L k = 0

private theorem van_of_le {m m' : ℕ} {P : Cls} (h : Van m P) (hm : m' ≤ m) : Van m' P :=
  fun L k hL => h L k (by omega)

/-! ### Sums -/

/-- **Generating function of a disjoint union of classes.**

Source: derived here. -/
theorem gf_or {P Q : Cls} (h : ∀ a b D, P a b D → Q a b D → False) :
    gf (Or P Q) = gf P + gf Q := by
  refine gf_ext fun k L => ?_
  rw [map_add, map_add, coeff_gf, coeff_gf, coeff_gf, cnt_or h]
  push_cast
  ring

/-! ### Concatenation -/

/-- **Generating function of a concatenation.**

Source: derived here. -/
theorem gf_concat {P Q : Cls} (hQ : ShiftInv Q) (hU : CutUnique P Q) :
    gf (Concat P Q) = gf P * gf Q := by
  refine gf_ext fun k L => ?_
  rw [coeff_gf, coeff_mul, map_sum, cnt_concat hQ hU, Finset.sum_comm]
  push_cast
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  push_cast
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [coeff_gf, coeff_gf]

/-! ### Wrappings -/

theorem coeff_X_mul {F : (ℚ⟦X⟧)⟦X⟧} (k : ℕ) : coeff (k + 1) (X * F) = coeff k F :=
  coeff_succ_X_mul k F

theorem coeff_zero_X_mul' {F : (ℚ⟦X⟧)⟦X⟧} : coeff 0 (X * F) = 0 := by simp

private theorem coeff_zz_pow_mul (e : ℕ) (f : ℚ⟦X⟧) (L : ℕ) :
    coeff L (zz ^ e * f) = if e ≤ L then coeff (L - e) f else 0 :=
  coeff_X_pow_mul' f e L

/-- The coefficients of `1`. -/
private theorem coeff_coeff_one (k L : ℕ) :
    coeff L (coeff k (1 : (ℚ⟦X⟧)⟦X⟧)) = if k = 0 then (if L = 0 then 1 else 0) else 0 := by
  rw [coeff_one]
  split_ifs with h1 h2
  · rw [h2, coeff_zero_eq_constantCoeff, map_one]
  · rw [coeff_one, ite_eq_right h2]
  · rw [map_zero]

open Classical in
/-- **Generating function of a wrapped class.**

Source: derived here. -/
theorem gf_wrap {P : Cls} (hP : ShiftInv P) (hE : P 0 0 ∅) :
    gf (Wrap P) = X * C (zz ^ 2) * (gf P - 1) := by
  refine gf_ext fun k L => ?_
  rw [mul_assoc]
  rcases k with _ | k
  · rw [coeff_gf, coeff_zero_X_mul']
    simp only [map_zero, Nat.cast_eq_zero]
    refine cnt_wrap_zero fun D hD => ?_
    obtain ⟨D', -, -, rfl, -⟩ := hD
    exact ⟨_, Finset.mem_insert_self _ _⟩
  rw [coeff_X_mul, coeff_gf, cnt_wrap hP, coeff_C_mul, coeff_zz_pow_mul, map_sub, map_sub,
    coeff_gf, coeff_coeff_one]
  rcases Nat.lt_or_ge L 2 with hL | hL
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simp
  rw [ite_eq_left hL]
  rcases Nat.lt_or_ge L 3 with hL3 | hL3
  · have hL2 : L - 2 = 0 := by omega
    rw [ite_eq_right (by omega), hL2, cnt_zero_zero, ite_eq_left rfl]
    by_cases hk : k = 0
    · subst hk
      rw [ite_eq_left ⟨rfl, hE⟩, ite_eq_left rfl]
      simp
    · rw [ite_eq_right (by simp [hk]), ite_eq_right hk]
      simp
  · rw [ite_eq_left hL3, ite_eq_right (show ¬ L - 2 = 0 by omega)]
    simp

/-- **Generating function of a class wrapped with a shared left end.**

Source: derived here. -/
theorem gf_wrapL {P : Cls} (hV : Van 3 P) : gf (WrapL P) = X * C (zz ^ 1) * gf P := by
  refine gf_ext fun k L => ?_
  rw [mul_assoc]
  rcases k with _ | k
  · rw [coeff_gf, coeff_zero_X_mul']
    simp only [map_zero, Nat.cast_eq_zero]
    refine cnt_wrap_zero fun D hD => ?_
    obtain ⟨D', -, -, rfl, -⟩ := hD
    exact ⟨_, Finset.mem_insert_self _ _⟩
  rw [coeff_X_mul, coeff_gf, cnt_wrapL, coeff_C_mul, coeff_zz_pow_mul]
  split_ifs with h1 h2 h2
  · exact (coeff_gf P k (L - 1)).symm
  · omega
  · rw [coeff_gf, hV (L - 1) k (by omega)]
  · simp

/-- **Generating function of a class wrapped with a shared right end.**

Source: derived here. -/
theorem gf_wrapR {P : Cls} (hP : ShiftInv P) (hV : Van 3 P) :
    gf (WrapR P) = X * C (zz ^ 1) * gf P := by
  refine gf_ext fun k L => ?_
  rw [mul_assoc]
  rcases k with _ | k
  · rw [coeff_gf, coeff_zero_X_mul']
    simp only [map_zero, Nat.cast_eq_zero]
    refine cnt_wrap_zero fun D hD => ?_
    obtain ⟨D', -, -, rfl, -⟩ := hD
    exact ⟨_, Finset.mem_insert_self _ _⟩
  rw [coeff_X_mul, coeff_gf, cnt_wrapR hP, coeff_C_mul, coeff_zz_pow_mul]
  split_ifs with h1 h2 h2
  · exact (coeff_gf P k (L - 1)).symm
  · omega
  · rw [coeff_gf, hV (L - 1) k (by omega)]
  · simp

/-- **Generating function of a class wrapped with both ends shared.**

Source: derived here. -/
theorem gf_wrapLR {P : Cls} (hP : ∀ a b D, P a b D → (a, b - 1) ∉ D) (hV : Van 3 P) :
    gf (WrapLR P) = X * gf P := by
  refine gf_ext fun k L => ?_
  rcases k with _ | k
  · rw [coeff_gf, coeff_zero_X_mul']
    simp only [map_zero, Nat.cast_eq_zero]
    refine cnt_wrap_zero fun D hD => ?_
    obtain ⟨D', -, -, -, rfl, -⟩ := hD
    exact ⟨_, Finset.mem_insert_self _ _⟩
  rw [coeff_X_mul, coeff_gf, cnt_wrapLR hP, coeff_gf]
  split_ifs with h1
  · rfl
  · rw [hV L k (by omega)]

/-! ### Vanishing -/

theorem van_wrap {P : Cls} : Van 3 (Wrap P) := by
  intro L k hL
  refine cnt_zero_of_forall fun D _ hD _ => ?_
  obtain ⟨-, h, -, -⟩ := hD
  omega

private theorem van_wrapL {P : Cls} : Van 3 (WrapL P) := by
  intro L k hL
  refine cnt_zero_of_forall fun D _ hD _ => ?_
  obtain ⟨-, h, -, -⟩ := hD
  omega

private theorem van_wrapR {P : Cls} : Van 3 (WrapR P) := by
  intro L k hL
  refine cnt_zero_of_forall fun D _ hD _ => ?_
  obtain ⟨-, h, -, -⟩ := hD
  omega

private theorem van_wrapLR {P : Cls} : Van 3 (WrapLR P) := by
  intro L k hL
  refine cnt_zero_of_forall fun D _ hD _ => ?_
  obtain ⟨-, h, -, -, -⟩ := hD
  omega

theorem van_concat_left {P Q : Cls} {m : ℕ} (hP : Van m P) : Van m (Concat P Q) := by
  intro L k hL
  refine cnt_zero_of_forall fun D _ hD _ => ?_
  obtain ⟨c, D₁, D₂, h0c, hcL, h₁, h₂, rfl, hP', -⟩ := hD
  have : cnt P 0 c D₁.card = 0 := hP c D₁.card (by omega)
  have hpos : 0 < cnt P 0 c D₁.card := by
    classical
    refine Finset.card_pos.mpr ⟨D₁, ?_⟩
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨h₁, hP', rfl⟩
  omega

theorem van_concat_right {P Q : Cls} {m : ℕ} (hQ : Van m Q) (hs : ShiftInv Q) :
    Van m (Concat P Q) := by
  intro L k hL
  refine cnt_zero_of_forall fun D _ hD _ => ?_
  obtain ⟨c, D₁, D₂, h0c, hcL, h₁, h₂, rfl, -, hQ'⟩ := hD
  have hz : cnt Q 0 (L - c) D₂.card = 0 := hQ (L - c) D₂.card (by omega)
  have hpos : 0 < cnt Q 0 (L - c) D₂.card := by
    classical
    rw [← cnt_eq_cnt_zero hs hcL]
    refine Finset.card_pos.mpr ⟨D₂, ?_⟩
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨h₂, hQ', rfl⟩
  omega

end Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksExtended
