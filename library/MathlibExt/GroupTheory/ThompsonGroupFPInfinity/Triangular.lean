/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Data.Finset.Max

/-!
# Triangular changes of an infinite free basis

Give the generators of a free left module ranks in a well-founded linear order.
Suppose a map fixes each generator up to terms of strictly lower rank. Induction
on the rank puts each generator in the image. On a nonzero vector, a maximal-rank
coefficient survives unchanged. Thus the map is invertible without any finiteness
assumption on the basis or commutativity assumption on the ring.
-/

public section

namespace ThompsonMorse

variable {R ι κ : Type*} [Ring R] [LinearOrder κ]

private theorem basis_sum (x : ι →₀ R) : (∑ i ∈ x.support, x i • Finsupp.single i 1) = x := by
  simp only [Finsupp.smul_single, smul_eq_mul, mul_one]
  exact x.sum_single

private theorem basis_mem {U : Submodule R (ι →₀ R)} {x : ι →₀ R}
    (hx : ∀ i ∈ x.support, Finsupp.single i (1 : R) ∈ U) : x ∈ U := by
  rw [← basis_sum x]
  exact Submodule.sum_mem _ fun i hi ↦ U.smul_mem _ (hx i hi)

private theorem image_coeff (A : (ι →₀ R) →ₗ[R] (ι →₀ R)) (x : ι →₀ R) (j : ι) :
    A x j = ∑ i ∈ x.support, x i * A (Finsupp.single i 1) j := by
  classical
  calc
    A x j = A (∑ i ∈ x.support, x i • Finsupp.single i 1) j := by rw [basis_sum]
    _ = _ := by simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
                            smul_eq_mul]

/-- A unitriangular map on a free module with well-founded ranks is bijective. -/
theorem triangular_bijective [WellFoundedLT κ] (rank : ι → κ) (A : (ι →₀ R) →ₗ[R] (ι →₀ R))
    (diag : ∀ i, A (Finsupp.single i 1) i = 1)
    (off : ∀ i j, i ≠ j → rank i ≤ rank j → A (Finsupp.single i 1) j = 0) :
    Function.Bijective A := by
  classical
  constructor
  · apply (injective_iff_map_eq_zero A).mpr
    intro x h
    by_contra! hx
    obtain ⟨j, hj, hm⟩ := x.support.exists_max_image rank (Finsupp.support_nonempty_iff.mpr hx)
    have hc : A x j = x j := by
      rw [image_coeff, Finset.sum_eq_single j, diag, mul_one]
      · intro i hi hij
        rw [off i j hij (hm i hi), mul_zero]
      · exact fun e ↦ False.elim (e hj)
    exact Finsupp.mem_support_iff.mp hj (hc.symm.trans (by rw [h]; rfl))
  · have basis (i : ι) : Finsupp.single i (1 : R) ∈ LinearMap.range A := by
      induction i using (InvImage.wf rank wellFounded_lt).induction with
      | h i ih =>
        let b := Finsupp.single i (1 : R)
        have hdiff : A b - b ∈ LinearMap.range A := by
          apply basis_mem
          intro j hj
          apply ih j
          change rank j < rank i
          by_contra! he
          apply Finsupp.mem_support_iff.mp hj
          by_cases hij : i = j
          · subst j; simp [b, diag]
          · simp [b, hij, off i j hij he]
        have him : A b ∈ LinearMap.range A := ⟨_, rfl⟩
        simpa only [sub_sub_cancel] using (LinearMap.range A).sub_mem him hdiff
    exact fun x ↦ basis_mem (U := LinearMap.range A) (x := x) (fun i _ ↦ basis i)

/-- For a free module whose basis ranks lie in a well-founded linear order, a triangular map
with self-inverse diagonal entries and off-diagonal terms of strictly lower rank is bijective. -/
theorem signed_triangular_bijective [WellFoundedLT κ] (rank : ι → κ)
    (A : (ι →₀ R) →ₗ[R] (ι →₀ R)) (diag : ∀ i, A (Finsupp.single i 1) i *
      A (Finsupp.single i 1) i = 1)
    (off : ∀ i j, i ≠ j → rank i ≤ rank j → A (Finsupp.single i 1) j = 0) :
    Function.Bijective A := by
  let t (i : ι) := A (Finsupp.single i 1) i
  let S := Finsupp.linearCombination R fun i ↦ Finsupp.single i (t i)
  have hs (i : ι) (r : R) : S (Finsupp.single i r) = Finsupp.single i (r * t i) := by
    simp only [S, Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul]
  have hh : S.comp S = LinearMap.id := by
    apply Finsupp.lhom_ext
    intro i r
    simp only [LinearMap.comp_apply, hs, mul_assoc, t, diag, mul_one, LinearMap.id_apply]
  have hs' : Function.Surjective S := fun x ↦ ⟨S x, DFunLike.congr_fun hh x⟩
  have hc (i j : ι) : (A.comp S) (Finsupp.single i 1) j = t i * A (Finsupp.single i 1) j := by
    change A (S (Finsupp.single i 1)) j = _
    rw [hs, one_mul, ← mul_one (t i)]
    change A (Finsupp.single i (t i • (1 : R))) j = _
    rw [← Finsupp.smul_single, map_smul, Finsupp.smul_apply, mul_one]
    rfl
  have h := triangular_bijective rank (A.comp S) (fun i ↦ (hc i i).trans (diag i))
    (fun i j hij hr ↦ by rw [hc, off i j hij hr, mul_zero])
  exact ⟨fun x y e ↦ by
    obtain ⟨a, rfl⟩ := hs' x
    obtain ⟨b, rfl⟩ := hs' y
    exact congrArg S (h.injective e), fun y ↦ by
    obtain ⟨a, ha⟩ := h.surjective y
    exact ⟨S a, ha⟩⟩

end ThompsonMorse
