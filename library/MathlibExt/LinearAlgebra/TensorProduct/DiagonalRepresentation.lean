/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Diagonal tensor representations

Let `v` be a linearly independent family in a vector space `V` and `x = ∑ cᵢ vᵢ`. If
`x ⊗ x = ∑ cᵢ (vᵢ ⊗ vᵢ)`, then either `x = 0` or `x = vᵢ` for some `i` with `cᵢ = 1`. Comparing
coefficients of `vᵢ ⊗ vⱼ` gives `cᵢ cⱼ = 0` for `i ≠ j` and `cᵢ² = cᵢ`, so at most one
coefficient is nonzero and it equals `1`.
-/

@[expose] public section

open scoped TensorProduct

namespace TensorProduct

section

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private lemma diag_relation (ι : Type*) (v : ι → V) (c : ι →₀ K)
    (hdiag : ∑ i ∈ c.support, c i • (v i ⊗ₜ[K] v i) =
      (∑ i ∈ c.support, c i • v i) ⊗ₜ[K]
       (∑ i ∈ c.support, c i • v i))
    (hv : LinearIndependent K (fun i : c.support => v i)) :
    ∀ i ∈ c.support, ∀ j ∈ c.support, i ≠ j → c i * c j = 0 := by
  let s : Finset ι := c.support
  let W : Submodule K V := Submodule.span K (Set.range (fun i : s => v i))
  intro i hi j hj hij
  have hi' : v i ∈ W :=
    Submodule.subset_span ⟨(⟨i, hi⟩ : s), rfl⟩
  have hj' : v j ∈ W :=
    Submodule.subset_span ⟨(⟨j, hj⟩ : s), rfl⟩
  let fiW : W →ₗ[K] K :=
    (FunLike.evalLinearMap K (s →₀ K) (⟨i, hi⟩ : s)).comp hv.repr
  let fjW : W →ₗ[K] K :=
    (FunLike.evalLinearMap K (s →₀ K) (⟨j, hj⟩ : s)).comp hv.repr
  obtain ⟨fi, hfi⟩ := LinearMap.exists_extend fiW
  obtain ⟨fj, hfj⟩ := LinearMap.exists_extend fjW
  have fii : fi (v i) = 1 := by
    rw [show fi (v i) = fiW ⟨v i, hi'⟩ by
      exact LinearMap.congr_fun hfi ⟨v i, hi'⟩]
    dsimp only [fiW]
    rw [LinearMap.comp_apply, FunLike.evalLinearMap_apply]
    rw [hv.repr_eq_single (⟨i, hi⟩ : s) ⟨v i, hi'⟩ rfl]
    simp
  have fij : fi (v j) = 0 := by
    rw [show fi (v j) = fiW ⟨v j, hj'⟩ by
      exact LinearMap.congr_fun hfi ⟨v j, hj'⟩]
    dsimp only [fiW]
    rw [LinearMap.comp_apply, FunLike.evalLinearMap_apply]
    rw [hv.repr_eq_single (⟨j, hj⟩ : s) ⟨v j, hj'⟩ rfl]
    simp [hij]
  have fjj : fj (v j) = 1 := by
    rw [show fj (v j) = fjW ⟨v j, hj'⟩ by
      exact LinearMap.congr_fun hfj ⟨v j, hj'⟩]
    dsimp only [fjW]
    rw [LinearMap.comp_apply, FunLike.evalLinearMap_apply]
    rw [hv.repr_eq_single (⟨j, hj⟩ : s) ⟨v j, hj'⟩ rfl]
    simp
  have fji : fj (v i) = 0 := by
    rw [show fj (v i) = fjW ⟨v i, hi'⟩ by
      exact LinearMap.congr_fun hfj ⟨v i, hi'⟩]
    dsimp only [fjW]
    rw [LinearMap.comp_apply, FunLike.evalLinearMap_apply]
    rw [hv.repr_eq_single (⟨i, hi⟩ : s) ⟨v i, hi'⟩ rfl]
    simp [Ne.symm hij]
  have himg := congrArg (TensorProduct.map fi fj) hdiag
  have himg' := congrArg (TensorProduct.lid K K) himg
  simp only [map_sum, TensorProduct.map_tmul, map_smul,
    TensorProduct.lid_tmul, smul_eq_mul] at himg'
  have hsum_i : ∑ x ∈ c.support, c x * fi (v x) = c i := by
    calc
      _ = c i * fi (v i) := by
        apply Finset.sum_eq_single i
        · intro x hx hxi
          have hne : x ≠ i := hxi
          have hmem : x ∈ c.support := hx
          have hiv : fi (v x) = 0 := by
            have hx' : v x ∈ W :=
              Submodule.subset_span ⟨(⟨x, hx⟩ : s), rfl⟩
            rw [show fi (v x) = fiW ⟨v x, hx'⟩ by
              exact LinearMap.congr_fun hfi ⟨v x, hx'⟩]
            dsimp only [fiW]
            rw [LinearMap.comp_apply]
            rw [hv.repr_eq_single (⟨x, hx⟩ : s) ⟨v x, hx'⟩ rfl]
            simp [hne]
          simp [hiv]
        · simp [fii]
      _ = c i := by simp [fii]
  have hsum_j : ∑ x ∈ c.support, c x * fj (v x) = c j := by
    calc
      _ = c j * fj (v j) := by
        apply Finset.sum_eq_single j
        · intro x hx hxj
          have hne : x ≠ j := hxj
          have hx' : v x ∈ W :=
            Submodule.subset_span ⟨(⟨x, hx⟩ : s), rfl⟩
          have hjv : fj (v x) = 0 := by
            rw [show fj (v x) = fjW ⟨v x, hx'⟩ by
              exact LinearMap.congr_fun hfj ⟨v x, hx'⟩]
            dsimp only [fjW]
            rw [LinearMap.comp_apply]
            rw [hv.repr_eq_single (⟨x, hx⟩ : s) ⟨v x, hx'⟩ rfl]
            simp [hne]
          simp [hjv]
        · simp [fjj]
      _ = c j := by simp [fjj]
  have hleft : ∑ x ∈ c.support, c x * (fi (v x) * fj (v x)) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    by_cases hxi : x = i
    · subst x
      simp [fji]
    · have hx' : v x ∈ W :=
        Submodule.subset_span ⟨(⟨x, hx⟩ : s), rfl⟩
      have hiv : fi (v x) = 0 := by
        rw [show fi (v x) = fiW ⟨v x, hx'⟩ by
          exact LinearMap.congr_fun hfi ⟨v x, hx'⟩]
        dsimp only [fiW]
        rw [LinearMap.comp_apply]
        rw [hv.repr_eq_single (⟨x, hx⟩ : s) ⟨v x, hx'⟩ rfl]
        simp [hxi]
      simp [hiv]
  rw [hleft, hsum_i, hsum_j] at himg'
  simpa [mul_assoc] using himg'.symm

end

/-- If `x = ∑ cᵢ vᵢ` for a linearly independent family `v` and `x ⊗ x = ∑ cᵢ (vᵢ ⊗ vᵢ)`, then
`x = 0` or `x = vᵢ` with `cᵢ = 1` for some `i`. -/
theorem eq_zero_or_exists_eq_of_sum_smul_tmul_self_eq
    {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    (v : ι → V) (x : V) (c : ι →₀ K)
    (hv : LinearIndependent K v)
    (hrepr : x = Finsupp.linearCombination K v c)
    (hdiag : ∑ i ∈ c.support, c i • (v i ⊗ₜ[K] v i) = x ⊗ₜ[K] x) :
    (x = 0) ∨ ∃ i : ι, c i = 1 ∧ x = v i := by
  have hrepr_sum : x = ∑ i ∈ c.support, c i • v i := by
    rw [hrepr]
    rfl
  have hdiag' : ∑ i ∈ c.support, c i • (v i ⊗ₜ[K] v i) =
      (∑ i ∈ c.support, c i • v i) ⊗ₜ[K]
      (∑ i ∈ c.support, c i • v i) := by
    rw [← hrepr_sum]
    exact hdiag
  have hv' : LinearIndependent K (fun i : c.support => v i) :=
    hv.comp _ Subtype.val_injective
  have hcross := diag_relation ι v c hdiag' hv'
  by_cases hc : c = 0
  · left
    rw [hc, map_zero] at hrepr
    exact hrepr
  · right
    have hsne : c.support.Nonempty := by
      exact Finsupp.support_nonempty_iff.mpr hc
    obtain ⟨i, hi⟩ := hsne
    have hci : c i ≠ 0 := Finsupp.mem_support_iff.mp hi
    have hother : ∀ j ∈ c.support, j ≠ i → c j = 0 := by
      intro j hj hji
      have hprod := hcross i hi j hj hji.symm
      exact (mul_eq_zero.mp hprod).resolve_left hci
    have hsum : ∑ j ∈ c.support, c j • v j = c i • v i := by
      apply Finset.sum_eq_single i
      · intro j hj hji
        rw [hother j hj hji]
        simp
      · intro hnot
        exact (hnot hi).elim
    have hdiag_single : c i • (v i ⊗ₜ[K] v i) =
        (c i • v i) ⊗ₜ[K] (c i • v i) := by
      rw [← hsum]
      rw [← hdiag']
      symm
      apply Finset.sum_eq_single i
      · intro j hj hji
        rw [hother j hj hji]
        simp
      · intro hnot
        exact (hnot hi).elim
    let vi : Unit → V := fun _ => v i
    have hvi : LinearIndependent K vi :=
      linearIndependent_unique_iff.mpr (hv.ne_zero i)
    let W : Submodule K V := Submodule.span K (Set.range vi)
    let fiW : W →ₗ[K] K :=
      (FunLike.evalLinearMap K (Unit →₀ K) ()).comp hvi.repr
    obtain ⟨fi, hfi⟩ := LinearMap.exists_extend fiW
    have hviW : v i ∈ W := Submodule.subset_span ⟨(), rfl⟩
    have fii : fi (v i) = 1 := by
      rw [show fi (v i) = fiW ⟨v i, hviW⟩ by
        exact LinearMap.congr_fun hfi ⟨v i, hviW⟩]
      dsimp only [fiW]
      rw [LinearMap.comp_apply, FunLike.evalLinearMap_apply]
      rw [hvi.repr_eq_single () ⟨v i, hviW⟩ rfl]
      simp
    have hscalar := congrArg (TensorProduct.map fi fi) hdiag_single
    have hscalar' := congrArg (TensorProduct.lid K K) hscalar
    simp only [map_smul, map_tmul, fii, lid_tmul, smul_eq_mul, mul_one, tmul_smul] at hscalar'
    have hci_one : c i = 1 := by
      have hfactor : c i * (1 - c i) = 0 := by
        calc
          c i * (1 - c i) = c i - c i * c i := by ring
          _ = 0 := sub_eq_zero.mpr hscalar'
      have hone : 1 - c i = 0 :=
        (mul_eq_zero.mp hfactor).resolve_left hci
      exact (sub_eq_zero.mp hone).symm
    refine ⟨i, hci_one, ?_⟩
    rw [hrepr_sum, hsum, hci_one, one_smul]

end TensorProduct
