/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Zsqrtd.Basic
public import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Two explicit failures of cube extraction for comaximal factors

## References

* P. L. Clark, [*Number Theory: A Contemporary Introduction*](https://web.archive.org/web/20210407160157id_/http://alpha.math.uga.edu/~pete/4400FULL2018.pdf),
  Chapter 6, pp. 85–86.
-/

namespace MetaMathlibExt
private lemma small_im {D : ℤ} (x : Zsqrtd (-D)) (hD : 0 < D) (h : x.norm.natAbs < D) :
    x.im=0 := by
  have hn := Zsqrtd.norm_nonneg (show -D≤0 by omega) x
  rw [Int.natAbs_of_nonneg hn] at h
  change x.re*x.re-(-D)*x.im*x.im < D at h
  by_contra! hi
  have hh : 1 ≤ x.im^2 := sq_pos_of_ne_zero hi
  nlinarith [sq_nonneg x.re,mul_nonneg hD.le (sub_nonneg.mpr hh)]

private lemma not_cube {D : ℤ} (x : Zsqrtd (-D)) (hi : x.im ≠ 0) (m : ℕ)
    (hn : x.norm.natAbs = m ^ 3) (hD : 1 < D) (hm : (m : ℤ) < D) :
    ∀ z : Zsqrtd (-D), ¬Associated x (z^3) := by
  intro z; rintro ⟨u,hu⟩
  have H := congrArg (fun t : Zsqrtd (-D) ↦ t.norm.natAbs) hu
  have hunit := Zsqrtd.norm_eq_one_iff.mpr u.isUnit
  simp only [Zsqrtd.norm_mul,Int.natAbs_mul,hunit,mul_one,pow_succ,pow_zero,one_mul] at H
  have hN : z.norm.natAbs=m := Nat.pow_left_injective (by decide : 3≠0) (by
    change z.norm.natAbs^3=m^3; rw [← hn,H]; ring)
  have hz := small_im z (by omega) (by simpa only [hN] using hm)
  -- The inverse unit also has zero radical coordinate.
  have hUi := small_im (↑u⁻¹ : Zsqrtd (-D)) (by omega) (by
    rw [Zsqrtd.norm_eq_one_iff.mpr u⁻¹.isUnit]; exact hD)
  have he : x=z^3*(↑u⁻¹ : Zsqrtd (-D)) := by rw [← hu]; simp
  apply hi; rw [he]; simp [pow_succ,Zsqrtd.im_mul,hz,hUi]

/-- **Comaximal factors of cubes need not be cubes up to units in two quadratic rings.**
In $\mathbb Z[\sqrt{-53}]$ the conjugate pair $26\pm\sqrt{-53}$ is comaximal and its product
is $9^3$. In $\mathbb Z[\sqrt{-109}]$ the conjugate pair $4\pm\sqrt{-109}$ is comaximal and
its product is $5^3$. In each pair neither factor is associated to a cube in that ring.

Source: P. L. Clark, [*Number Theory: A Contemporary Introduction*](https://web.archive.org/web/20210407160157id_/http://alpha.math.uga.edu/~pete/4400FULL2018.pdf),
Chapter 6, Theorem 6.7 and the examples on pp. 85–86. The specific comaximal witnesses
are derived here from the integral points in the examples. -/
public theorem comaximal_cubes_minus_53_and_109 :
    let A : Zsqrtd (-53) := ⟨26,1⟩; let B : Zsqrtd (-53) := ⟨26,-1⟩
    let C : Zsqrtd (-109) := ⟨4,1⟩; let E : Zsqrtd (-109) := ⟨4,-1⟩
    (IsCoprime A B ∧ A*B=9^3 ∧ ∀ z, ¬Associated A (z^3) ∧ ¬Associated B (z^3)) ∧
    (IsCoprime C E ∧ C*E=5^3 ∧ ∀ z, ¬Associated C (z^3) ∧ ¬Associated E (z^3)) := by
  refine ⟨⟨⟨⟨12,-1⟩,-14,by decide +kernel⟩,by decide +kernel,?_⟩,
    ⟨⟨⟨-58,-5⟩,-78,by decide +kernel⟩,by decide +kernel,?_⟩⟩
  · intro z; exact ⟨not_cube _ (by decide) 9 rfl (by decide) (by decide) z,
      not_cube _ (by decide) 9 rfl (by decide) (by decide) z⟩
  · intro z; exact ⟨not_cube _ (by decide) 5 rfl (by decide) (by decide) z,
      not_cube _ (by decide) 5 rfl (by decide) (by decide) z⟩

end MetaMathlibExt
