/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.Relativity.CelestialSphere.Basic
public import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Spinor factors of future null events

Every future null matrix has a rank-one factor unique up to a scalar of modulus one.

## i. Overview

For a Hermitian matrix with diagonal entries `a, d` and upper entry `b`, nullity gives
`a d = |b|²`. Positive trace implies `d ≥ 0`. When `d > 0`, divide the last column by
`√d`. When `d = 0`, the off-diagonal entries vanish and the first column gives the
factor. Comparing one nonzero column proves uniqueness and independence of the ray scale.

## ii. Key results

- `factor_ray` produces a spinor, its phase ambiguity and its stereographic coordinate.
- `same_line` identifies the projective points obtained at two positive times.

## iii. Table of contents

- A. Factoring the Hermitian matrix
- B. Uniqueness and the affine chart
- C. Independence of the time section

## iv. References

- [R. Penrose and W. Rindler, *Spinors and Space-Time, Volume 1*
  (Chapter 1, p. 10, (1.2.6))][penroseRindler1984spinors1] gives the north-pole chart.
  The rank-one computation below is derived here for the stated matrix convention.
-/

namespace LorentzGroup.CelestialSphere

open Matrix
open scoped LinearAlgebra.Projectivization

noncomputable section

/-! ## A. Factoring the Hermitian matrix -/

private lemma factor_entries (a d : ℝ) (b : ℂ) (ht : 0 < a + d)
    (hdet : a * d = Complex.normSq b) :
    ∃ ξ : Fin 2 → ℂ, ξ ≠ 0 ∧
      (a : ℂ) = ξ 0 * star (ξ 0) ∧ b = ξ 0 * star (ξ 1) ∧
      (d : ℂ) = ξ 1 * star (ξ 1) := by
  have hd : 0 ≤ d := by
    by_contra! hneg
    have hneg' := mul_neg_of_pos_of_neg (show 0 < a by linarith) hneg
    exact hneg'.not_ge (hdet.symm ▸ Complex.normSq_nonneg b)
  rcases hd.eq_or_lt with hzero | hpos
  · subst d
    have ha : 0 < a := by simpa using ht
    have hb : b = 0 := Complex.normSq_eq_zero.mp (by simpa using hdet.symm)
    refine ⟨![(↑(Real.sqrt a) : ℂ), 0], ?_, ?_, ?_, ?_⟩
    · intro h
      exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ha).ne' (congrFun h 0)
    · simp [← Complex.ofReal_mul, Real.mul_self_sqrt ha.le]
    · simp [hb]
    · simp
  let s : ℂ := ↑(Real.sqrt d)
  have hs : s ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'
  have hss : s * s = (d : ℂ) := by
    rw [show s = (↑(Real.sqrt d) : ℂ) from rfl, ← Complex.ofReal_mul,
      Real.mul_self_sqrt hpos.le]
  have hstar : star s = s := by simp [s]
  refine ⟨![b / s, s], fun h => hs (congrFun h 1), ?_, ?_, ?_⟩
  · change (a : ℂ) = (b / s) * star (b / s)
    rw [star_div₀, hstar, div_mul_div_comm, eq_div_iff (mul_ne_zero hs hs), hss,
      ← Complex.ofReal_mul, hdet, Complex.star_def, Complex.mul_conj]
  · change b = b / s * star s
    rw [hstar, div_mul_cancel₀ b hs]
  · change (d : ℂ) = s * star s
    rw [hstar, hss]

private lemma factor_null (k : Event) (ht : 0 < k (.inl 0)) (hdet : (X k).det = 0) :
    ∃ ξ : Fin 2 → ℂ, ξ ≠ 0 ∧ X k = vecMulVec ξ (star ξ) := by
  let a := k (.inl 0) + k (.inr 2)
  let b : ℂ := ⟨k (.inr 0), k (.inr 1)⟩
  let d := k (.inl 0) - k (.inr 2)
  have h : a * d = Complex.normSq b := by
    rw [det_fin_two, sub_eq_zero] at hdet
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul, ← Complex.mul_conj]
    exact hdet
  obtain ⟨ξ, hξ, ha, hb, hd⟩ := factor_entries a d b (by dsimp [a, d]; linarith) h
  refine ⟨ξ, hξ, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j
  · exact ha
  · exact hb
  · change star b = ξ 1 * star (ξ 0)
    rw [hb, star_mul, star_star]
  · exact hd

/-! ## B. Uniqueness and the affine chart -/

private lemma phase {ξ η : Fin 2 → ℂ} (hξ : ξ ≠ 0)
    (h : vecMulVec ξ (star ξ) = vecMulVec η (star η)) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ η = u • ξ := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hξ
  have hn : ‖ξ j‖ = ‖η j‖ := by
    have hh := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => ‖M j j‖) h
    simp only [vecMulVec_apply, Pi.star_apply, norm_mul, norm_star] at hh
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by simpa only [sq] using hh)
  have hj' : η j ≠ 0 := norm_ne_zero_iff.mp (hn ▸ norm_ne_zero_iff.mpr hj)
  refine ⟨star (ξ j) / star (η j), ?_, ?_⟩
  · rw [norm_div, norm_star, norm_star, hn, div_self (norm_ne_zero_iff.mpr hj')]
  funext i
  change η i = star (ξ j) / star (η j) * ξ i
  rw [div_mul_eq_mul_div, eq_div_iff (star_ne_zero.mpr hj'), mul_comm (star (ξ j))]
  exact (congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M i j) h).symm

/-- For any unit direction and positive time, `X` factors as `ξ ξ†` with `ξ ≠ 0`.
All factors differ by a unit phase. The lower coordinate vanishes exactly at the
north pole. Else the ratio of coordinates is `(x + iy)/(t - z)`.

Source: [R. Penrose and W. Rindler, *Spinors and Space-Time, Volume 1*
(Chapter 1, p. 10, (1.2.6))][penroseRindler1984spinors1] for the chart.
The factorization and uniqueness are derived here. -/
public lemma factor_ray (p : Sky) (t : ℝ) (ht : 0 < t) :
    let k := t • ray p.val
    ∃ ξ : Fin 2 → ℂ, ξ ≠ 0 ∧ X k = vecMulVec ξ (star ξ) ∧
      (∀ η : Fin 2 → ℂ, X k = vecMulVec η (star η) →
        ∃ u : ℂ, ‖u‖ = 1 ∧ η = u • ξ) ∧
      (ξ 1 = 0 ↔ k (.inl 0) = k (.inr 2)) ∧
      (ξ 1 ≠ 0 → ξ 0 / ξ 1 =
        (⟨k (.inr 0), k (.inr 1)⟩ : ℂ) / ↑(k (.inl 0) - k (.inr 2))) := by
  intro k
  have hdet : (X k).det = 0 := by
    have hp : ∑ i, p.val i ^ 2 = 1 := by simpa [dotProduct, sq] using p.property
    simp [det_X, k, ray, mul_pow, ← Finset.mul_sum, hp]
  obtain ⟨ξ, hξ, h⟩ := factor_null k (by simpa [k, ray] using ht) hdet
  have hd : (↑(k (.inl 0) - k (.inr 2)) : ℂ) = ξ 1 * star (ξ 1) :=
    congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 1) h
  refine ⟨ξ, hξ, h, fun η he => phase hξ (h.symm.trans he), ?_, ?_⟩
  · rw [iff_comm, ← sub_eq_zero, ← Complex.ofReal_eq_zero, hd]
    simp
  · intro hn
    have hb : (⟨k (.inr 0), k (.inr 1)⟩ : ℂ) = ξ 0 * star (ξ 1) :=
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
    rw [hb, hd, mul_div_mul_right _ _ (star_ne_zero.mpr hn)]

/-! ## C. Independence of the time section -/

private lemma X_smul (r : ℝ) (k : Event) : X (r • k) = (r : ℂ) • X k := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [X] <;> ring

/-- Nonzero spinors factoring the same ray determine the same line
when the second time is positive. -/
public lemma same_line {p : Sky} {s t : ℝ} (ht : 0 < t)
    {ξ η : Fin 2 → ℂ} (hξ : ξ ≠ 0) (hη : η ≠ 0)
    (hx : X (s • ray p.val) = vecMulVec ξ (star ξ))
    (hy : X (t • ray p.val) = vecMulVec η (star η)) :
    Projectivization.mk ℂ ξ hξ = Projectivization.mk ℂ η hη := by
  have h : (s : ℂ) • vecMulVec η (star η) = (t : ℂ) • vecMulVec ξ (star ξ) := by
    rw [← hx, ← hy, ← X_smul, ← X_smul, smul_comm]
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hξ
  refine (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
    ⟨(s : ℂ) * star (η j) / ((t : ℂ) * star (ξ j)), ?_⟩
  have hj' := mul_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne') (star_ne_zero.mpr hj)
  funext i
  have hi : (s : ℂ) * (η i * star (η j)) = (t : ℂ) * (ξ i * star (ξ j)) :=
    congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M i j) h
  change _ / _ * η i = ξ i
  rw [div_mul_eq_mul_div, div_eq_iff hj']
  linear_combination hi

end

end LorentzGroup.CelestialSphere
