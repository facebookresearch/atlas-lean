/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Prefix areas under a running minimum

A list of `(height,width)` pairs specifies consecutive segments. Starting from a ceiling
`p`, lower the height whenever a smaller height is encountered. Integrate this step
profile over a prefix of prescribed width, with height zero past the end. Two monotone
remainders describe exactly where raising the initial ceiling can make a difference.
-/

@[expose] public section
namespace RunningMinimum
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Prefix area at a given initial height ceiling.** The recursion is `area p [] x = 0`
and `area p ((q, d) :: l) x = min p q * min x d + area (min p q) l (max (x - d) 0)`.
When every width is nonnegative and `0 ≤ x`, this is the integral over `[0, x]` of the
step function equal to `min p q₁ … qᵢ` on the `i`-th segment and to `0` past the last
segment. For a negative width or a negative `x` the recursion is applied as written.

Source: defined here. -/
def area (p : K) : List (K × K) → K → K
  | [],_ => 0
  | (q,d)::l,x => min p q * min x d + area (min p q) l (max (x-d) 0)

/-- **Width before the first strictly lower height**, or the total remaining width if
no such height exists. Equal-height segments are included.

Source: prefix stopping rule defined here. -/
def horizon (p : K) : List (K × K) → K
  | [] => 0
  | (q,d)::l => if q < p then 0 else d + horizon p l

/-- **Deficit below the constant height rectangle.** This accounts also for a prefix
extending beyond the end of the profile.

Source: prefix area identity here. -/
def deficit (p : K) (l : List (K × K)) (x : K) := p*x - area p l x

/-- **Extra area obtained by raising the initial ceiling.**

Source: difference of two running-minimum profiles defined here. -/
def spread (h p : K) (l : List (K × K)) (x : K) := area h l x - area p l x

/-- **Regular segments have nonnegative heights and widths.** Zero widths are allowed.

Source: domain used for the finite prefix-area inequalities here. -/
def Regular (l : List (K × K)) := ∀ s ∈ l, 0 ≤ s.1 ∧ 0 ≤ s.2

omit [IsStrictOrderedRing K] in
private lemma tail_reg {s : K × K} {l} (hl : Regular (s::l)) : Regular l :=
  fun a m => hl a (.tail _ m)

/-- **The stopping width cannot be negative on regular segments.**

Source: induction along the prefix. -/
theorem horizon_nonneg (p : K) (l) (hl : Regular l) : 0 ≤ horizon p l := by
  induction l with
  | nil => exact le_rfl
  | cons s l ih =>
    rw [horizon]; split
    · exact le_rfl
    · exact add_nonneg (hl s (.head _)).2 (ih (tail_reg hl))

/-- **Zero width has zero area.** If every segment of `l` has nonnegative height and
width (zero widths allowed), then `area p l 0 = 0`.

Source: proved here. -/
theorem area_zero (p : K) (l) (hl : Regular l) : area p l 0 = 0 := by
  induction l generalizing p with
  | nil => rfl
  | cons s l ih =>
    obtain ⟨q,d⟩ := s; have hd := (hl (q,d) (.head _)).2
    simp [area,min_eq_left hd,max_eq_right (neg_nonpos.mpr hd),ih _ (tail_reg hl)]

private theorem split_width (x d : K) : min x d + max (x-d) 0 = x := by
  rcases le_total x d with le|le
  · rw [min_eq_left le,max_eq_right (sub_nonpos.mpr le),add_zero]
  · rw [min_eq_right le,max_eq_left (sub_nonneg.mpr le)]; ring

private theorem deficit_cons (p q d : K) (l) (x) : deficit p ((q,d)::l) x =
    (p-min p q)*x + deficit (min p q) l (max (x-d) 0) := by
  unfold deficit; rw [area]; linear_combination -(min p q) * split_width x d

/-- **The deficit is nondecreasing for a nonnegative ceiling and regular segments.**
The running height never exceeds that ceiling, including the zero height beyond the final
segment.

Source: segmentwise deficit decomposition proved here. -/
theorem deficit_mono (p : K) (l) (hp : 0 ≤ p) (hl : Regular l) : Monotone (deficit p l) := by
  induction l generalizing p with
  | nil => intro x y le; simpa [deficit,area] using mul_le_mul_of_nonneg_left le hp
  | cons s l ih =>
    obtain ⟨q,d⟩ := s; intro x y le; rw [deficit_cons,deficit_cons]
    exact add_le_add (mul_le_mul_of_nonneg_left le (sub_nonneg.mpr (min_le_left ..)))
      (ih _ (le_min hp (hl _ (.head _)).1) (tail_reg hl)
        (max_le_max_right 0 (sub_le_sub_right le d)))

/-- **Before a strictly lower segment the prefix has no deficit.** If every segment of `l`
has nonnegative height and width and `0 ≤ x ≤ horizon p l`, then `deficit p l x = 0`.

Source: proved here. -/
theorem deficit_until (p : K) (l) (hl : Regular l) {x : K} (nn : 0 ≤ x) (le : x ≤ horizon p l) :
    deficit p l x = 0 := by
  induction l generalizing x with
  | nil => have eq : x = 0 := le_antisymm le nn; simp [eq,deficit,area]
  | cons s l ih =>
    obtain ⟨q,d⟩ := s; by_cases lt : q < p
    · have eq : x = 0 := le_antisymm (by simpa [horizon,lt] using le) nn
      simp [eq,deficit,area_zero _ _ hl]
    · rw [horizon,ite_eq_right lt] at le; rw [deficit_cons,min_eq_left (le_of_not_gt lt)]
      have after := max_le (show x-d ≤ horizon p l by linarith) (horizon_nonneg p l (tail_reg hl))
      simp [ih (tail_reg hl) (le_max_right ..) after]

omit [IsStrictOrderedRing K] in
private theorem spread_cons (h p q d : K) (l) (x) : spread h p ((q,d)::l) x =
    (min h q-min p q)*min x d + spread (min h q) (min p q) l (max (x-d) 0) := by
  simp only [spread,area]; ring

/-- **Raising the ceiling yields nondecreasing extra area in the prefix width.**

Source: difference of the clipped segment contributions, proved here. -/
theorem spread_mono {p h : K} (le : p ≤ h) (l) : Monotone (spread h p l) := by
  induction l generalizing h p with
  | nil => intro x y _; rfl
  | cons s l ih =>
    obtain ⟨q,d⟩ := s; intro x y xy; rw [spread_cons,spread_cons]
    have cmp := min_le_min_right q le
    exact add_le_add (mul_le_mul_of_nonneg_left (min_le_min_right d xy) (sub_nonneg.mpr cmp))
      (ih cmp (max_le_max_right 0 (sub_le_sub_right xy d)))

/-- **After the first strictly lower height, extra area has saturated.** If `p ≤ h`,
every segment of `l` has nonnegative height and width, and both `x` and `y` are at least
`horizon p l`, then `spread h p l x = spread h p l y`. If no lower height occurs,
the extra area is constant from the destination onwards, possibly earlier.

Source: equal running minima beyond the stopping point, proved here. -/
theorem spread_after {p h : K} (le : p ≤ h) (l) (hl : Regular l) {x y}
    (hx : horizon p l ≤ x) (hy : horizon p l ≤ y) : spread h p l x = spread h p l y := by
  induction l generalizing p h x y with
  | nil => rfl
  | cons s l ih =>
    obtain ⟨q,d⟩ := s; by_cases lt : q < p
    · simp [spread,area,min_eq_right lt.le,min_eq_right (lt.le.trans le)]
    · rw [horizon,ite_eq_right lt] at hx hy
      have pos := horizon_nonneg p l (tail_reg hl)
      have dx : d ≤ x := by linarith
      have dy : d ≤ y := by linarith
      rw [spread_cons,spread_cons,min_eq_left (le_of_not_gt lt),min_eq_right dx,min_eq_right dy]
      rw [ih (le_min le (le_of_not_gt lt)) (tail_reg hl)
        (show horizon p l ≤ max (x-d) 0 from le_trans (by linarith) (le_max_left ..))
        (show horizon p l ≤ max (y-d) 0 from le_trans (by linarith) (le_max_left ..))]

end RunningMinimum
