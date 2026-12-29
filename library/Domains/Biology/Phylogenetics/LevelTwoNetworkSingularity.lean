/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.LevelTwoNetworkEnumeration
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-! # Positive characteristic points for the eight level-two root specifications

Write `w=t/(1-t)` for the weight of a nonempty side. In this coordinate the inverse curve
is `(w-∑ aᵢ wⁱ⁺²/4)/(1+w)²`, with nonnegative integer `aᵢ`. Its derivative has the sign
of `1-criticalLoad(w)`. This isolates the positive branch without selecting a root of a
high-degree equation by an unverified numerical solver.
-/

@[expose] public section

namespace Phylogenetics.LevelTwo

/-- For each planarity flag and structural class, the nonnegative integer coefficients `aᵢ`
in `4(1+w)²x = 4w-∑ aᵢw^(i+2)`, in increasing order. Missing coefficients are zero.
Sources: derived from the root decomposition, Bouvel, Gambette and Mansouri,
arXiv:1909.10460v3, §7.1, and Liu, Lu, Wu and Yu, arXiv:2601.21578v1, §3. -/
def sideCoeffs : Bool → Family → List ℕ
  | false, .general => [32, 114, 189, 188, 111, 36, 5]
  | false, .treeChild => [2, 26, 84, 130, 99, 36, 5]
  | false, .galled => [8, 36, 77, 100, 75, 30, 5]
  | false, .galledTreeChild => [2, 14, 42, 76, 69, 30, 5]
  | true, .general => [26, 82, 106, 76, 28, 4]
  | true, .treeChild => [2, 22, 54, 60, 28, 4]
  | true, .galled => [6, 26, 42, 40, 20, 4]
  | true, .galledTreeChild => [2, 14, 30, 36, 20, 4]

/-- For a planarity flag and structural class the inverse curve in the side weight `w` is
`w/(1+w)² - (1/4)∑ aᵢ w^(i+2)/(1+w)²`; real division is total at `w=-1`.
Sources: derived from Liu, Lu, Wu and Yu, arXiv:2601.21578v1, §3, and the rooted generators
in Bouvel, Gambette and Mansouri, arXiv:1909.10460v3, §7.1. -/
noncomputable def sideCurve (outer : Bool) (f : Family) (w : ℝ) : ℝ :=
  w / (1 + w) ^ 2 - (∑ i ∈ Finset.range 7,
    (sideCoeffs outer f).getD i 0 * (w ^ (i + 2) / (1 + w) ^ 2)) / 4

/-- For each of the eight cases and each real `w ≥ 0`, the side curve equals `t` minus the
non-leaf root weight at `t=w/(1+w)` and `u=1+w`.
Sources: derived from Bouvel, Gambette and Mansouri, arXiv:1909.10460v3, Fig. 4, and
Liu, Lu, Wu and Yu, arXiv:2601.21578v1, Lemma 3.1. -/
theorem sideCurve_eq (outer : Bool) (f : Family) {w : ℝ} (hw : 0 ≤ w) :
    sideCurve outer f w = w / (1 + w) - rootWeight outer f (w / (1 + w)) (1 + w) := by
  have h : 1 + w ≠ 0 := by positivity
  cases outer <;> cases f <;>
    norm_num [sideCurve, rootWeight, sideCoeffs, Finset.sum_range_succ] <;> field_simp [h] <;> ring

/-- For a flag, family and real `w`, the characteristic load is
`w + ∑ aᵢ ((i+2)w^(i+1) + i w^(i+2))/4`. Its crossing of one locates the critical point.
Sources: derived here by differentiating the inverse curve in the method of
Liu, Lu, Wu and Yu, arXiv:2601.21578v1, §3. -/
noncomputable def criticalLoad (outer : Bool) (f : Family) (w : ℝ) : ℝ :=
  w + (∑ i ∈ Finset.range 7, (sideCoeffs outer f).getD i 0 *
    (((i : ℝ) + 2) * w ^ (i + 1) + i * w ^ (i + 2))) / 4

private theorem term_deriv (i : ℕ) {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt (fun z : ℝ => z ^ (i + 2) / (1 + z) ^ 2)
      ((((i : ℝ) + 2) * w ^ (i + 1) + i * w ^ (i + 2)) / (1 + w) ^ 3) w := by
  have h : 1 + w ≠ 0 := by positivity
  convert! (hasDerivAt_pow (i + 2) w).fun_div (((hasDerivAt_id w).const_add 1).pow 2)
    (pow_ne_zero _ h) using 1
  simp only [Pi.pow_apply, show i + 2 - 1 = i + 1 by omega, id_eq, Nat.cast_add, Nat.cast_ofNat,
    Nat.reduceSub, pow_one]
  field_simp
  ring

/-- At every real `w ≥ 0`, for any structural class and planarity flag, the derivative of
the inverse curve is `(1-criticalLoad(w))/(1+w)³`.
Sources: differentiation of the inverse curve, following Liu, Lu, Wu and Yu,
arXiv:2601.21578v1, §3, characteristic equation. -/
theorem sideCurve_hasDerivAt (outer : Bool) (f : Family) {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt (sideCurve outer f) ((1 - criticalLoad outer f w) / (1 + w) ^ 3) w := by
  have h : 1 + w ≠ 0 := by positivity
  have hb : HasDerivAt (fun z : ℝ => z / (1 + z) ^ 2) ((1 - w) / (1 + w) ^ 3) w := by
    convert! (hasDerivAt_id w).fun_div (((hasDerivAt_id w).const_add 1).pow 2)
      (pow_ne_zero _ h) using 1
    simp only [Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp
    ring
  have hs := HasDerivAt.fun_sum (u := Finset.range 7) (fun i _ =>
    (term_deriv i hw).const_mul ((sideCoeffs outer f).getD i 0 : ℝ))
  convert! hb.sub (hs.div_const 4) using 1
  unfold criticalLoad
  simp_rw [← mul_div_assoc, ← Finset.sum_div]
  ring

/-- For each structural class and planarity flag the characteristic load is strictly increasing
on the nonnegative reals. The linear term alone is strictly increasing; all others are monotone.
Sources: derived here from the nonnegative coefficients in the rooted-generator decomposition,
Liu, Lu, Wu and Yu, arXiv:2601.21578v1, §3. -/
theorem criticalLoad_strictMonoOn (outer : Bool) (f : Family) :
    StrictMonoOn (criticalLoad outer f) (Set.Ici 0) := by
  intro a ha b _ hab
  change 0 ≤ a at ha
  unfold criticalLoad
  apply add_lt_add_of_lt_of_le hab
  gcongr

/-- Lower endpoint numerator in an isolating interval of width `10⁻⁸` for the critical
side weight, indexed by planarity flag and structural class.
Sources: rational isolations derived here for the equations of Liu, Lu, Wu and Yu,
arXiv:2601.21578v1, §3, and the restricted root decompositions. -/
def lowerIndex : Bool → Family → ℕ
  | false, .general => 4654338
  | false, .treeChild => 13976810
  | false, .galled => 10877581
  | false, .galledTreeChild => 17080794
  | true, .general => 5597338
  | true, .treeChild => 15536794
  | true, .galled => 13172445
  | true, .galledTreeChild => 18272993

private theorem bracket (outer : Bool) (f : Family) :
    criticalLoad outer f (lowerIndex outer f / 10 ^ 8) < 1 ∧
      1 < criticalLoad outer f ((lowerIndex outer f + 1 : ℝ) / 10 ^ 8) := by
  cases outer <;> cases f <;>
    norm_num [criticalLoad, sideCoeffs, lowerIndex, Finset.sum_range_succ]

/-- For each structural class and planarity flag there is precisely one nonnegative real
side weight at which the load is one, and this point lies strictly between the two specified
rational endpoints separated by `10⁻⁸`. Equivalently the inverse curve is stationary there.
Sources: Liu, Lu, Wu and Yu, arXiv:2601.21578v1, §3; isolating intervals derived here. -/
theorem criticalSide_exists (outer : Bool) (f : Family) :
    ∃ w : ℝ, lowerIndex outer f / 10 ^ 8 < w ∧ w < (lowerIndex outer f + 1 : ℝ) / 10 ^ 8 ∧
      criticalLoad outer f w = 1 ∧ ∀ z, 0 ≤ z → criticalLoad outer f z = 1 → z = w := by
  let a : ℝ := lowerIndex outer f / 10 ^ 8
  let b : ℝ := (lowerIndex outer f + 1 : ℝ) / 10 ^ 8
  obtain ⟨ha, hb⟩ := bracket outer f
  change criticalLoad outer f a < 1 at ha
  change 1 < criticalLoad outer f b at hb
  have hab : a ≤ b := by dsimp [a, b]; gcongr; linarith
  have hc : Continuous (criticalLoad outer f) := by unfold criticalLoad; fun_prop
  obtain ⟨w, ⟨hw₁, hw₂⟩, he⟩ := intermediate_value_Icc hab hc.continuousOn ⟨ha.le, hb.le⟩
  have haw : a < w := lt_of_le_of_ne hw₁ (fun h => by subst w; linarith)
  have hwb : w < b := lt_of_le_of_ne hw₂ (fun h => by subst w; linarith)
  refine ⟨w, haw, hwb, he, ?_⟩
  intro z hz hzz
  apply (criticalLoad_strictMonoOn outer f).injOn hz _ (hzz.trans he.symm)
  exact le_trans (show 0 ≤ a by dsimp [a]; positivity) haw.le

/-- For a structural class and planarity flag, the unique nonnegative solution `w` of
`criticalLoad(w)=1`, chosen from its certified rational isolating interval.
Sources: Liu, Lu, Wu and Yu, arXiv:2601.21578v1, §3; positive-coordinate characterization
and isolations derived here. -/
noncomputable def criticalSide (outer : Bool) (f : Family) : ℝ :=
  (criticalSide_exists outer f).choose

/-- For every structural class and planarity flag the derivative of the inverse curve
vanishes at its isolated positive characteristic side weight.
Sources: Liu, Lu, Wu and Yu, arXiv:2601.21578v1, §3, characteristic equation. -/
theorem criticalSide_stationary (outer : Bool) (f : Family) :
    HasDerivAt (sideCurve outer f) 0 (criticalSide outer f) := by
  obtain ⟨hl, _, he, _⟩ := (criticalSide_exists outer f).choose_spec
  have h := sideCurve_hasDerivAt outer f (le_trans (by positivity) hl.le)
  simpa [he, criticalSide] using h

end Phylogenetics.LevelTwo
