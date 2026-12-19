/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.LinearCode
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.TFAE

/-!
# Single-symbol repair from a fixed set of coordinates

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §19.6, Exercise 19.2(1)–(2), pp. 387–388. The exercise asks for a
dual check and a linear recovery rule for a finite-field locally recoverable code. Here
determination, a supported dual check and linear repair are equivalent for one fixed set over
any field.
-/

public section

namespace Cslib.CodingTheory.LinearCode

open Finset Matrix

/-- **Dual checks and single-coordinate repair.** Let $C$ be a linear code, $R$ a set of
observed positions and $i\notin R$ an erased position. The observations determine $c_i$ if and
only if there is a check in $C^\perp$ supported on $R\cup\{i\}$ with a nonzero coefficient at
$i$. Equivalently, one choice of coefficients on $R$ recovers $c_i$ for every word of $C$.
The determination condition assumes no linearity of the decoder. The field need not be finite.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §19.6, Exercise 19.2(1)–(2), pp. 387–388, for a finite-field code
with bounded locality. The equivalences here hold for one specified repair set over any field.
-/
theorem repairSet_tfae {F ι : Type*} [Field F] [Fintype ι] (C : LinearCode F ι)
    (i : ι) (R : Finset ι) (hi : i ∉ R) :
    [∀ x ∈ C, ∀ y ∈ C, (∀ j ∈ R, x j = y j) → x i = y i,
     ∃ v ∈ dual C, v i ≠ 0 ∧ Function.support v ⊆ insert i (R : Set ι),
     ∃ w : R → F, ∀ x ∈ C, x i = ∑ j : R, w j * x j].TFAE := by
  classical
  tfae_have 1 → 3 := by
    intro h
    let ev (j : ι) : C →ₗ[F] F := (LinearMap.proj j).comp C.subtype
    have hk : (⨅ j : R, LinearMap.ker (ev j)) ≤ LinearMap.ker (ev i) := by
      intro x hx
      exact h x x.property 0 C.zero_mem fun j hj ↦ (Submodule.mem_iInf _).mp hx ⟨j, hj⟩
    obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp
      (mem_span_of_iInf_ker_le_ker hk)
    refine ⟨w, fun x hx ↦ ?_⟩
    simpa [ev, LinearMap.sum_apply] using (LinearMap.congr_fun hw (⟨x, hx⟩ : C)).symm
  tfae_have 3 → 2 := by
    rintro ⟨w, hw⟩
    let u : ι → F := ∑ j : R, Pi.single j.val (w j)
    have hu {k : ι} (hk : k ∉ R) : u k = 0 := by
      simp only [u, Finset.sum_apply]
      apply sum_eq_zero
      intro j _
      have hkj : k ≠ j.val := fun e ↦ hk (e.symm ▸ j.property)
      exact Pi.single_eq_of_ne hkj _
    refine ⟨Pi.single i 1 - u, mem_dual.mpr ?_, ?_, ?_⟩
    · intro x hx
      simp only [sub_dotProduct, u, sum_dotProduct, single_dotProduct, one_mul]
      exact sub_eq_zero.mpr (hw x hx)
    · simp [hu hi]
    · intro j hj
      by_contra hout
      have hji : j ≠ i := fun e ↦ hout (Set.mem_insert_iff.mpr (Or.inl e))
      have hjR : j ∉ R := fun h ↦ hout (Set.mem_insert_of_mem i h)
      exact hj (by simp [Pi.single_eq_of_ne hji, hu hjR])
  tfae_have 2 → 1 := by
    rintro ⟨v, hv, hvi, hs⟩ x hx y hy hagree
    have h := (mem_dual.mp hv) _ (C.sub_mem hx hy)
    rw [dotProduct, sum_eq_single i] at h
    · exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hvi)
    · intro j _ hji
      by_cases hj : j ∈ R
      · simp [hagree j hj]
      · have hvj : v j = 0 := by
          by_contra hn
          exact (Set.mem_insert_iff.mp (hs hn)).elim hji hj
        simp [hvj]
    · simp
  tfae_finish

end Cslib.CodingTheory.LinearCode
