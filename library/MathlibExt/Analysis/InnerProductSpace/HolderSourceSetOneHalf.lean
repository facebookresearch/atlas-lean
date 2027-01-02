/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.HolderSourceSet
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Range equivalence for Hölder source sets of order one half

For a bounded linear operator `T` between complex Hilbert spaces, the range of `(T† ∘L T) ^ (1 / 2)`
is the range of `T†`, and the Hölder source set of order `1 / 2` and radius `E` is the image under
`T†` of the closed ball of radius `E`.

## References

* H. W. Engl, M. Hanke and A. Neubauer, *Regularization of Inverse Problems*, Kluwer Academic
  Publishers, 1996, Sections 2.3 (pp. 42–48) and 3.2 (pp. 55–62) (not read; unverified),
  <https://doi.org/10.1007/978-94-009-1740-8>.
-/

namespace ContinuousLinearMap

open scoped InnerProduct

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

-- Extend the isometry `B x ↦ A x` to the closure of the range of `B`. Its adjoint
-- supplies preimages in that closure, even when the range itself is not closed.
private theorem exists_adjoint_preimage_of_norm_eq
    {H₃ : Type*} [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃] [CompleteSpace H₃]
    (A : H₁ →L[ℂ] H₂) (B : H₁ →L[ℂ] H₃) (h : ∀ x, ‖A x‖ = ‖B x‖) (w : H₂) :
    ∃ v ∈ B.range.topologicalClosure, ‖v‖ ≤ ‖w‖ ∧ (B†) v = (A†) w := by
  let e := B.toLinearMap.codRestrict B.range.topologicalClosure
    (fun x => B.range.le_topologicalClosure ⟨x, rfl⟩)
  have hd : DenseRange e := by
    intro y
    rw [closure_subtype, ← Set.range_comp]
    exact y.property
  let U := A.toLinearMap.extendOfIsometry hd h
  let C := U.toContinuousLinearMap
  have hC : ‖C†‖ ≤ 1 := (adjoint.norm_map C).le.trans U.norm_toContinuousLinearMap_le
  refine ⟨(C†) w, ((C†) w).property, ?_, ?_⟩
  · change ‖(C†) w‖ ≤ ‖w‖
    simpa only [one_mul] using C†.le_of_opNorm_le hC w
  · refine ext_inner_right ℂ fun x => ?_
    rw [adjoint_inner_left, adjoint_inner_left]
    change inner ℂ ((C†) w) (e x) = inner ℂ w (A x)
    rw [adjoint_inner_left, show C (e x) = A x from
      A.toLinearMap.extendOfIsometry_eq hd h x]

-- The two preimage estimates keep track of the radius as well as the range.
private theorem one_half_preimages (T : H₁ →L[ℂ] H₂) :
    (∀ w, ∃ v, ‖v‖ ≤ ‖w‖ ∧ (T†) v = ((T† ∘L T) ^ (1 / 2 : ℝ)) w) ∧
    (∀ v, ∃ w ∈ T.kerᗮ, ‖w‖ ≤ ‖v‖ ∧ ((T† ∘L T) ^ (1 / 2 : ℝ)) w = (T†) v) := by
  rw [← CFC.sqrt_eq_rpow]
  let S := CFC.sqrt (T† ∘L T)
  have hS : S† = S := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)).adjoint_eq
  have hSq : S† ∘L S = T† ∘L T := by
    rw [hS]
    exact CFC.sqrt_mul_sqrt_self _ (nonneg_iff_isPositive.mpr T.isPositive_adjoint_comp_self)
  have hnorm (x : H₁) : ‖S x‖ = ‖T x‖ := by
    rw [S.apply_norm_eq_sqrt_inner_adjoint_left, hSq, ← T.apply_norm_eq_sqrt_inner_adjoint_left]
  constructor
  · intro w
    obtain ⟨v, -, hv, heq⟩ := exists_adjoint_preimage_of_norm_eq S T hnorm w
    rw [hS] at heq
    exact ⟨v, hv, heq⟩
  · intro v
    obtain ⟨w, hw, hle, heq⟩ := exists_adjoint_preimage_of_norm_eq T S (fun x => (hnorm x).symm) v
    have hker : S.ker = T.ker := by
      rw [← S.ker_adjoint_comp_self, hSq, T.ker_adjoint_comp_self]
    rw [hS] at heq
    rw [← hS, ← orthogonal_ker, hker] at hw
    exact ⟨w, hw, hle, heq⟩

/-- **Range equivalence at $\nu = 1/2$.** Let $T : H_1 \to H_2$ be a bounded linear operator
between complex Hilbert spaces, with adjoint $T^*$. The range of $(T^* T)^{1/2}$ is the range of
$T^*$:

$$\operatorname{range}\bigl((T^* T)^{1/2}\bigr) = \operatorname{range}(T^*).$$

Here $(T^* T)^{1/2}$ is the operator that the continuous functional calculus of the positive
operator $T^* T$ assigns to $t \mapsto t^{1/2}$ on $[0, \infty)$, the positive square root of
$T^* T$.

Source: H. W. Engl, M. Hanke and A. Neubauer,
[*Regularization of Inverse Problems*](https://doi.org/10.1007/978-94-009-1740-8), Kluwer
Academic Publishers, 1996, Sections 2.3 (pp. 42–48) and 3.2 (pp. 55–62) (not read; unverified). -/
public theorem range_adjoint_comp_self_rpow_one_half_eq_range_adjoint (T : H₁ →L[ℂ] H₂) :
    ((T† ∘L T) ^ (1 / 2 : ℝ)).range = (T†).range := by
  obtain ⟨forward, backward⟩ := one_half_preimages T
  apply le_antisymm
  · rintro _ ⟨w, rfl⟩
    obtain ⟨v, -, hv⟩ := forward w
    exact ⟨v, hv⟩
  · rintro _ ⟨v, rfl⟩
    obtain ⟨w, -, -, hw⟩ := backward v
    exact ⟨w, hw⟩

/-- **Hölder source sets of order $1/2$.** Let $T : H_1 \to H_2$ be a bounded linear operator
between complex Hilbert spaces, with adjoint $T^*$, and let $E$ be a real number. The Hölder source
set of order $1/2$ and radius $E$ is the image under $T^*$ of the closed ball of radius $E$ of
$H_2$:

$$\{ (T^* T)^{1/2} w : w \in (\ker T)^\perp,\ \|w\| \le E \}
= \{ T^* v : v \in H_2,\ \|v\| \le E \}.$$

Here $(T^* T)^{1/2}$ is the operator that the continuous functional calculus of the positive
operator $T^* T$ assigns to $t \mapsto t^{1/2}$ on $[0, \infty)$. For $E < 0$ both sides are
empty, and for $E = 0$ both are $\{0\}$.

Source: H. W. Engl, M. Hanke and A. Neubauer,
[*Regularization of Inverse Problems*](https://doi.org/10.1007/978-94-009-1740-8), Kluwer
Academic Publishers, 1996, Sections 2.3 (pp. 42–48) and 3.2 (pp. 55–62) (not read; unverified). -/
public theorem holderSourceSet_one_half (T : H₁ →L[ℂ] H₂) (E : ℝ) :
    T.holderSourceSet (1 / 2) E = T† '' Metric.closedBall 0 E := by
  obtain ⟨forward, backward⟩ := one_half_preimages T
  simp only [holderSourceSet, Metric.closedBall, dist_zero_right]
  apply Set.Subset.antisymm
  · rintro _ ⟨w, ⟨-, hw⟩, rfl⟩
    obtain ⟨v, hle, hv⟩ := forward w
    exact ⟨v, hle.trans hw, hv⟩
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨w, hw, hle, heq⟩ := backward v
    exact ⟨w, ⟨hw, hle.trans hv⟩, heq⟩

end ContinuousLinearMap
