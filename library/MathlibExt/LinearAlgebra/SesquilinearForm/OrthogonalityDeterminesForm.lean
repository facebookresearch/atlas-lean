/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Orthogonality determines a positive definite Hermitian form up to scale

Two positive definite Hermitian forms on a real or complex vector space are proportional if
orthogonality for one implies orthogonality for the other. No topology or dimension bound on the
vector space is needed.

## Main results

* `LinearMap.exists_pos_mul_of_orthogonality_imp`: a single positive real scalar relates the two
  forms on every pair of vectors.
-/

public section

open RCLike

namespace LinearMap

/-- **Orthogonality determines a positive definite Hermitian form up to scale.** Let $A$ and $B$
be positive definite Hermitian forms on a real or complex vector space. If every pair orthogonal
for $B$ is orthogonal for $A$, there is a positive real number $c$ such that
$A(x,y)=cB(x,y)$ for every $x,y$.

Source: posed as an exercise in S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024,
[§6B, Exercise 15, p. 209](https://linear.axler.net/LADR4e.pdf#page=223), when the two inner
products have the same orthogonal pairs. The one-directional hypothesis is derived here. -/
theorem exists_pos_mul_of_orthogonality_imp {K V : Type*} [RCLike K] [AddCommGroup V] [Module K V]
    (A B : V →ₗ⋆[K] V →ₗ[K] K) (hA : A.IsSymm) (hB : B.IsSymm)
    (pA : ∀ x : V, x ≠ 0 → 0 < re (A x x)) (pB : ∀ x : V, x ≠ 0 → 0 < re (B x x))
    (ho : ∀ x y, B x y = 0 → A x y = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x y, A x y = (c : K) * B x y := by
  classical
  cases subsingleton_or_nontrivial V with
  | inl _ =>
    refine ⟨1, zero_lt_one, fun x y ↦ ?_⟩
    simp [Subsingleton.elim y 0]
  | inr _ =>
    have hrow (x : V) : ∃ k : K, A x = k • B x := by
      have hker : (B x).ker ≤ (A x).ker := fun y hy ↦ ho x y hy
      have h := mem_span_of_iInf_ker_le_ker (L := fun _ : Unit ↦ B x) (K := A x)
        (by simpa using hker)
      simpa only [Set.range_const, Submodule.mem_span_singleton, eq_comm] using h
    choose k hk using hrow
    have hxy (x y : V) : A x y = k x * B x y := LinearMap.congr_fun (hk x) y
    have hdiag {x : V} (hx : x ≠ 0) : B x x ≠ 0 := fun hz ↦
      (pB x hx).ne' (by rw [hz, map_zero])
    have hcross {x y : V} (h : B x y ≠ 0) : (starRingEnd K) (k x) = k y := by
      apply mul_right_cancel₀ (mt hB.eq_iff.mpr h)
      calc
        (starRingEnd K) (k x) * B y x = (starRingEnd K) (k x * B x y) := by rw [map_mul, hB.eq]
        _ = A y x := by rw [← hxy, hA.eq]
        _ = k y * B y x := hxy _ _
    have heq {x y : V} (h : B x y ≠ 0) : k x = k y := by
      have hx : x ≠ 0 := by rintro rfl; simp at h
      exact (hcross (hdiag hx)).symm.trans (hcross h)
    obtain ⟨u, hu⟩ := exists_ne (0 : V)
    have hreal : (re (k u) : K) = k u := conj_eq_iff_re.mp (hcross (hdiag hu))
    refine ⟨re (k u), ?_, fun x y ↦ ?_⟩
    · have hprod := congrArg re (hxy u u)
      rw [← hreal, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero] at hprod
      exact pos_of_mul_pos_left (hprod ▸ pA u hu) (pB u hu).le
    · by_cases hx : x = 0
      · simp [hx]
      rw [hxy, hreal]
      congr 1
      by_cases hxu : B x u = 0
      · have h₁ : B x (x + u) ≠ 0 := by simpa [map_add, hxu] using hdiag hx
        have h₂ : B u (x + u) ≠ 0 := by simpa [map_add, hB.eq_iff.mp hxu] using hdiag hu
        exact (heq h₁).trans (heq h₂).symm
      · exact heq hxu

end LinearMap
