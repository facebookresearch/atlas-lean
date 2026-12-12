/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Order.Interval.Set.ProjIcc
public import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A concave quadratic on a closed interval

For `c > 0` and a nonempty closed interval, the vertex of `e ↦ a * e - c * e ^ 2`, projected onto
the interval, is its unique maximizer there. For `c > 0` and a control between `0` and `u ≥ 0`, the
maximum has three regimes.
-/

@[expose] public section

namespace ConcaveQuadratic

open Set

/-- For `a, c, l, u` in a linearly ordered field with `0 < c` and `l ≤ u`, let `k` be the
projection of `a / (2c)` onto `[l,u]`. Every `e ∈ [l,u]` different from `k` satisfies
`ae - ce² < ak - ck²`. This also allows a singleton interval.

Sources: The ATLAS page “HJB feedback harvesting effort under multiplicative environmental noise”
cites Pramanik and Johora, §2.4, <https://doi.org/10.3390/joi1010004>, for the real harvesting model.
The arbitrary lower endpoint and ordered-field result are derived here. -/
theorem lt_at_projIcc {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {a c l u e : K} (hc : 0 < c) (hlu : l ≤ u) (he : e ∈ Icc l u)
    (hne : e ≠ (projIcc l u hlu (a / (2 * c)) : K)) :
    a * e - c * e ^ 2 <
      a * (projIcc l u hlu (a / (2 * c)) : K) - c * (projIcc l u hlu (a / (2 * c)) : K) ^ 2 := by
  set z := a / (2 * c)
  set k := (projIcc l u hlu z).val
  have hz : 2 * c * z = a := by
    change 2 * c * (a / (2 * c)) = a
    exact (mul_comm _ _).trans
      (div_mul_cancel₀ _ (mul_pos (by norm_num : (0 : K) < 2) hc).ne')
  have hnormal : 0 ≤ (z - k) * (k - e) := by
    by_cases hleft : z ≤ l
    · have hk : k = l := congrArg Subtype.val (projIcc_of_le_left hlu hleft)
      rw [hk]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hleft) (sub_nonpos.mpr he.1)
    by_cases hright : u ≤ z
    · have hk : k = u := congrArg Subtype.val (projIcc_of_right_le hlu hright)
      rw [hk]
      exact mul_nonneg (sub_nonneg.mpr hright) (sub_nonneg.mpr he.2)
    have hk : k = z := congrArg Subtype.val (projIcc_of_mem hlu ⟨(lt_of_not_ge hleft).le,
      (lt_of_not_ge hright).le⟩)
    simp [hk]
  have hgap : 0 < c * (k - e) ^ 2 + (2 * c) * ((z - k) * (k - e)) :=
    add_pos_of_pos_of_nonneg (mul_pos hc (sq_pos_of_ne_zero (sub_ne_zero.mpr hne.symm)))
      (mul_nonneg (mul_nonneg (by norm_num) hc.le) hnormal)
  apply sub_pos.mp
  calc
    0 < _ := hgap
    _ = (a * k - c * k ^ 2) - (a * e - c * e ^ 2) := by rw [← hz]; ring

/-- For `a, c, u` in a linearly ordered field, the bounded quadratic value formula is zero
if `a ≤ 0`, is `a²/(4c)` if `0 < a < 2cu`, and is `au - cu²` otherwise. It gives the
maximum of `ae - ce²` on `[0,u]` when `c > 0` and `u ≥ 0`.

Sources: The ATLAS harvesting page cites Pramanik and Johora, §2.4, for the constrained
Hamiltonian before (10), <https://doi.org/10.3390/joi1010004>. The ordered-field version is
derived here. -/
def boundedValue {K : Type*} [Field K] [LinearOrder K] (a c u : K) : K :=
  if a ≤ 0 then 0 else if a < 2 * c * u then a ^ 2 / (4 * c) else a * u - c * u ^ 2

private theorem eval_projIcc {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {a c u : K} (hc : 0 < c) (hu : 0 ≤ u) :
    let k : K := projIcc 0 u hu (a / (2 * c))
    a * k - c * k ^ 2 = boundedValue a c u := by
  dsimp only
  have hc' : 0 < 2 * c := mul_pos (by norm_num) hc
  by_cases h0 : a ≤ 0
  · rw [projIcc_of_le_left hu (div_nonpos_of_nonpos_of_nonneg h0 hc'.le)]
    simp [boundedValue, h0]
  by_cases h1 : a < 2 * c * u
  · have hm : a / (2 * c) ∈ Icc 0 u :=
      ⟨div_nonneg (le_of_lt (lt_of_not_ge h0)) hc'.le,
        (div_le_iff₀ hc').2 (by simpa [mul_comm] using h1.le)⟩
    rw [projIcc_of_mem hu hm]
    simp only [boundedValue, ite_eq_right h0, ite_eq_left h1]
    field_simp
    ring
  · have hr : u ≤ a / (2 * c) :=
      (le_div_iff₀ hc').2 (by simpa [mul_comm] using le_of_not_gt h1)
    rw [projIcc_of_right_le hu hr]
    simp [boundedValue, h0, h1]

/-- For `a, c, u` in a linearly ordered field with `0 < c` and `0 ≤ u`, the image of
`[0,u]` under `e ↦ ae - ce²` has greatest element `boundedValue a c u`: zero if `a ≤ 0`,
`a²/(4c)` if `0 < a < 2cu`, and `au - cu²` in the remaining saturation regime.

Sources: The ATLAS harvesting page cites Pramanik and Johora, §2.4, for the constrained
Hamiltonian before (10), <https://doi.org/10.3390/joi1010004>. The ordered-field version is
derived here. -/
theorem isGreatest_image {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {a c u : K} (hc : 0 < c) (hu : 0 ≤ u) :
    IsGreatest ((fun e ↦ a * e - c * e ^ 2) '' Icc 0 u) (boundedValue a c u) := by
  let k := projIcc 0 u hu (a / (2 * c))
  have hk : a * k - c * (k : K) ^ 2 = boundedValue a c u := eval_projIcc hc hu
  refine ⟨⟨k, k.property, hk⟩, ?_⟩
  rintro _ ⟨e, he, rfl⟩
  by_cases h : e = (k : K)
  · simpa only [h] using hk.le
  · exact (lt_at_projIcc hc hu he h).le.trans hk.le

end ConcaveQuadratic
