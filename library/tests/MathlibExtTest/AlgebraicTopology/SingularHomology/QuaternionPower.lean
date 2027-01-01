/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularHomology.QuaternionPower.Roots
import Mathlib.Tactic

/-!
# Quaternion powers and noncommuting polynomial coefficients
-/

noncomputable section
open CategoryTheory AlgebraicTopology AlgebraicTopology.QuaternionPower Metric
open scoped Quaternion
namespace QuaternionPowerTest
local macro "S" : term => `(TopCat.sphere.{0} 3)
local notation "Z" => AddCommGrpCat.of ℤ
private abbrev qi : ℍ := ⟨0,1,0,0⟩
private abbrev qj : ℍ := ⟨0,0,1,0⟩
private abbrev qk : ℍ := ⟨0,0,0,1⟩
private lemma qi_ne : qi ≠ 0 := fun h =>
  (by norm_num : (1 : ℝ) ≠ 0) (congrArg (fun q : ℍ => q.imI) h)
private lemma qj_ne : qj ≠ 0 := fun h =>
  (by norm_num : (1 : ℝ) ≠ 0) (congrArg (fun q : ℍ => q.imJ) h)

example (e : S ≃ₜ sphere (0 : ℍ) 1) : reducedSphereDegreeEndomorphism Z 3
    ((TopCat.isoOfHomeo e).hom ≫ unitPower (-2) ≫ (TopCat.isoOfHomeo e).inv) 1 = -2 := by
  rw [degree]; change (-2 : ℤ) • (1 : ℤ) = -2; decide
example (e : S ≃ₜ sphere (0 : ℍ) 1) : reducedSphereDegreeEndomorphism Z 3
    ((TopCat.isoOfHomeo e).hom ≫ unitPower 0 ≫ (TopCat.isoOfHomeo e).inv) = 0 := by
  rw [degree, zero_zsmul]
example (e : S ≃ₜ sphere (0 : ℍ) 1) : reducedSphereDegreeEndomorphism (AddCommGrpCat.of (ZMod 5)) 3
    ((TopCat.isoOfHomeo e).hom ≫ unitPower 7 ≫ (TopCat.isoOfHomeo e).inv) 1 = 2 := by
  rw [degree]; change (7 : ℤ) • (1 : ZMod 5) = 2; decide
example (y : S) :
    ¬ Nonempty (TopCat.Homotopy (power (-1)) (TopCat.ofHom (ContinuousMap.const S y))) :=
  not_null (-1) (by decide) y

private abbrev quadratic (x : ℍ) := qi * x^2 * qj + qk * x * qi + qj
private lemma quadratic_value (x : ℍ) : evaluate 2 (fun j => if j = 1 then qk else 0)
    (fun _ => qi) qj qi qj x = quadratic x := by
  simp [evaluate, quadratic]

example : Function.Surjective quadratic := by
  intro y; obtain ⟨x, hx⟩ := surjective 2 (fun j => if j = 1 then qk else 0) (fun _ => qi) qj
    (by decide) qi qj qi_ne qj_ne y
  exact ⟨x, (quadratic_value x).symm.trans hx⟩
example (r : ℝ) : quadratic (r : ℍ) ≠ 0 := by
  intro h; have hk := congrArg (fun q : ℍ => q.imK) h; have hj := congrArg (fun q : ℍ => q.imJ) h
  simp [quadratic, sq, qi, qj, qk] at hk hj
  nlinarith
example (a b : ℕ → ℍ) (c : ℍ) : ∃ x, monic 5 a b c x = 0 := monic_root 5 a b c (by decide)
example (a b : ℕ → ℍ) (c x : ℍ) : homogeneous 3 a b c (-2) ((-2 : ℝ) • x) =
    (-8 : ℝ) • monic 3 a b c x := by rw [rescale]; norm_num
example (a b : ℕ → ℍ) (c x : ℍ) : homogeneous 3 a b c 0 x = x^3 := at_zero 3 a b c (by decide) x

example (y : ℍ) : ∃ x : ℍ, x^4 = y := by
  obtain ⟨x, hx⟩ := surjective 4 (fun _ => 0) (fun _ => 0) 0 (by decide) 1 1 one_ne_zero
    one_ne_zero y
  exact ⟨x, by simpa [evaluate] using hx⟩
example (b : ℕ → ℍ) : ∃ x, evaluate 8 (fun j => (j : ℍ) + qi) b qk qj qi x = 0 :=
  exists_zero 8 _ b _ (by decide) qj qi qj_ne qi_ne

-- Two independent degree-one leading words are not a single two-sided leading word.
example (x : ℍ) : qi * x - x * qi + 1 ≠ 0 := by
  intro h; have e := congrArg (fun q : ℍ => q.re) h; simp [qi] at e

end QuaternionPowerTest
