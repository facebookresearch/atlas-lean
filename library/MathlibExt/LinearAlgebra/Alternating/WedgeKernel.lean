/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Alternating.Wedge

import MathlibExt.LinearAlgebra.Dual.EvaluationMaps
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Wedging with independent linear forms

Over a field, the wedge product `φ 0 ∧ ⋯ ∧ φ (k - 1) ∧ η` of linearly independent linear forms
`φ i` with an alternating form `η` is zero exactly when `η` restricts to zero on the common kernel
of the `φ i` (`AlternatingMap.wedgeProd_wedgeFin_eq_zero_iff`). The forms may live on a vector
space of any dimension, and `η` may have any degree.

The proof evaluates the wedge product on a basis made of a basis of the common kernel and of
vectors dual to the `φ i`.

## References

* [R. Pemantle, M. C. Wilson and S. Melczer, *Analytic Combinatorics in Several Variables*
  (Appendix A, Exercises A.17–A.18, p. 480) (not read; unverified)][pemantle2024acsv]
-/

public section

open Equiv LinearMap Module

namespace AlternatingMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {k l : ℕ}

-- The wedge product is a signed sum over shuffles, so it vanishes where every term does.
private theorem wedge_apply_eq_zero (a : V [⋀^Fin k]→ₗ[K] K) (b : V [⋀^Fin l]→ₗ[K] K)
    (v : Fin k ⊕ Fin l → V)
    (h : ∀ σ : Perm (Fin k ⊕ Fin l),
      a (fun i ↦ v (σ (.inl i))) * b (fun i ↦ v (σ (.inr i))) = 0) :
    a.wedge b v = 0 := by
  rw [wedge, compAlternatingMap_apply, domCoprod_apply, sum_apply, map_sum]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  induction σ using Quotient.inductionOn' with | _ σ
  simp [domCoprod.summand_mk'', h σ]

-- If the last `l` vectors lie in the common kernel, only the identity shuffle contributes.
private theorem wedgeProd_wedge_sumElim {φ : Fin k → V →ₗ[K] K} (η : V [⋀^Fin l]→ₗ[K] K)
    (e : Fin k → V) (w : Fin l → V) (hw : ∀ i j, φ i (w j) = 0) :
    (wedgeProd φ).wedge η (Sum.elim e w) = (Matrix.of fun i j ↦ φ i (e j)).det * η w := by
  rw [wedge, compAlternatingMap_apply, domCoprod_apply, sum_apply, map_sum]
  refine (Fintype.sum_eq_single (Quotient.mk'' 1) fun σ hσ ↦ ?_).trans ?_
  · induction σ using Quotient.inductionOn' with | _ σ
    obtain ⟨j, c, hj⟩ : ∃ j c, σ (.inl j) = .inr c := by
      by_contra! h
      refine hσ (QuotientGroup.eq.mpr ?_)
      rw [mul_one, inv_mem_iff]
      refine Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl ?_
      rintro _ ⟨j, rfl⟩
      cases hj : σ (.inl j) with
      | inl i => exact ⟨i, rfl⟩
      | inr c => exact (h j c hj).elim
    have h0 : wedgeProd φ (fun i ↦ Sum.elim e w (σ (.inl i))) = 0 := by
      rw [wedgeProd_apply]
      exact Matrix.det_eq_zero_of_column_eq_zero j fun i ↦ by simp [hj, hw]
    simp [domCoprod.summand_mk'', h0]
  · simp [domCoprod.summand_mk'', wedgeProd_apply]

/-- **Wedging with independent linear forms detects restriction to their common kernel.** Let $V$
be a vector space of any dimension over a field $K$, let $\varphi_1, \dots, \varphi_k$ be linearly
independent linear forms on $V$, and let $\eta$ be an alternating $l$-form on $V$ with values in
$K$, where $k, l \ge 0$. Then $\varphi_1 \wedge \cdots \wedge \varphi_k \wedge \eta = 0$ if and only
if the restriction of $\eta$ to the common kernel $W = \bigcap_{i=1}^k \ker \varphi_i$ is zero, that
is, $\eta(w_1, \dots, w_l) = 0$ for all $w_1, \dots, w_l \in W$. For $k = 0$ the left side is $\eta$
and $W = V$.

Source: [R. Pemantle, M. C. Wilson and S. Melczer, *Analytic Combinatorics in Several Variables*
(Appendix A, Exercises A.17–A.18, p. 480) (not read; unverified)][pemantle2024acsv], for the
differentials of holomorphic functions and a holomorphic form of complementary degree. The version
for an arbitrary field, dimension and degree is derived here. -/
theorem wedgeProd_wedgeFin_eq_zero_iff {φ : Fin k → V →ₗ[K] K} (hφ : LinearIndependent K φ)
    (η : V [⋀^Fin l]→ₗ[K] K) :
    (wedgeProd φ).wedgeFin η = 0 ↔ η.compLinearMap (⨅ i, ker (φ i)).subtype = 0 := by
  have hsurj := (linearIndependent_iff_surjective_pi φ).mp hφ
  -- a basis of `V`: a basis of the common kernel, and vectors dual to the forms `φ i`
  let b := (Basis.ofVectorSpace K (ker (LinearMap.pi φ))).sumQuot
    ((Pi.basisFun K (Fin k)).map ((LinearMap.pi φ).quotKerEquivOfSurjective hsurj).symm)
  have hinl (c) : LinearMap.pi φ (b (.inl c)) = 0 := by simp [b]
  have hinr (j) : LinearMap.pi φ (b (.inr j)) = Pi.single j 1 := by
    change (LinearMap.pi φ).quotKerEquivOfSurjective hsurj (Submodule.Quotient.mk (b (.inr j))) = _
    rw [Basis.sumQuot_inr]
    simp
  constructor
  · intro h
    ext w
    have hw (i j) : φ i (w j) = 0 := by
      simpa using (Submodule.mem_iInf _).mp (w j).2 i
    have hdet : (Matrix.of fun i j ↦ φ i (b (.inr j))) = 1 := by
      ext i j
      simpa [Matrix.one_apply, Pi.single_apply] using congrFun (hinr j) i
    have := congr($h (Sum.elim (fun j ↦ b (.inr j)) (fun j ↦ (w j : V)) ∘ finSumFinEquiv.symm))
    simpa [wedgeFin, Function.comp_assoc, wedgeProd_wedge_sumElim η _ _ hw, hdet] using this
  · intro h
    suffices (wedgeProd φ).wedge η = 0 by rw [wedgeFin, this]; rfl
    refine b.ext_alternating fun v hv ↦ wedge_apply_eq_zero _ _ _ fun σ ↦ ?_
    by_cases hc : ∀ i, ∃ c, v (σ (.inr i)) = .inl c
    · -- `η` is evaluated on vectors of the common kernel
      choose c hc using hc
      have hker (i) : b (.inl (c i)) ∈ ⨅ i, ker (φ i) := by
        simpa [Submodule.mem_iInf] using fun j ↦ congrFun (hinl (c i)) j
      have := congr($h fun i ↦ ⟨b (.inl (c i)), hker i⟩)
      simp only [hc]
      rw [show η (fun i ↦ b (.inl (c i))) = 0 from this, mul_zero]
    · -- `η` uses up the vector dual to some `φ j`, which vanishes on all the others
      push Not at hc
      obtain ⟨i, hi⟩ := hc
      obtain ⟨j, hj⟩ : ∃ j, v (σ (.inr i)) = .inr j := by
        cases h' : v (σ (.inr i)) with
        | inl c => exact (hi c h').elim
        | inr j => exact ⟨j, rfl⟩
      rw [wedgeProd_apply, Matrix.det_eq_zero_of_row_eq_zero j, zero_mul]
      intro i'
      cases h' : v (σ (.inl i')) with
      | inl c => simpa [h'] using congrFun (hinl c) j
      | inr j' =>
        have hne : j ≠ j' := by
          rintro rfl
          simpa using σ.injective (hv (h'.trans hj.symm))
        simpa [h', hne] using congrFun (hinr j') j

end AlternatingMap
