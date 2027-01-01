/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Algebra.GelfandMazur
import Mathlib.Analysis.Normed.Unbundled.IsPowMulFaithful
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic

/-!
# Extending isometric field embeddings into `ℂ`

Let `F` be a complete normed field and `L` a normed field. If `i : F →+* ℂ` and
`s : F →+* L` both preserve norms, there is a norm-preserving embedding `f : L →+* ℂ`
whose restriction along `s` is exactly `i`: `f.comp s = i`.

## References

* [The mathlib Community, *Mathlib* (`Complex.subfield_eq_of_closed`,
  `NormedAlgebra.Real.nonempty_algEquiv_or`, `contraction_of_isPowMul`,
  `NumberField.InfinitePlace.mk_eq_iff`)][mathlib436]
-/

public section

namespace RingHom

private theorem exists_real_scalars {F : Type*} [NormedField F] [CompleteSpace F]
    (i : F →+* ℂ) (hi : ∀ a, ‖i a‖ = ‖a‖) : ∃ r : ℝ →+* F, ∀ x, ‖r x‖ = ‖x‖ := by
  have hc := (AddMonoidHomClass.isometry_of_norm i hi).isClosedEmbedding.isClosed_range
  have hr : Complex.ofRealHom.fieldRange ≤ i.fieldRange := by
    rcases Complex.subfield_eq_of_closed (K := i.fieldRange) hc with h | h
    · exact h.ge
    · exact h ▸ le_top
  let j := Complex.ofRealHom.codRestrict i.fieldRange fun x ↦ hr ⟨x, rfl⟩
  refine ⟨i.rangeRestrictFieldEquiv.symm.toRingHom.comp j, fun x ↦ ?_⟩
  change ‖i.rangeRestrictFieldEquiv.symm (j x)‖ = ‖x‖
  rw [← hi, i.rangeRestrictFieldEquiv_apply_symm_apply]
  exact Complex.norm_real x

-- Both directions of the equivalence are bounded; power multiplicativity makes both contractions.
private theorem norm_equiv {E L : Type*} [NormedField E] [NormedField L]
    [NormedAlgebra ℝ E] [NormedAlgebra ℝ L] [FiniteDimensional ℝ L] (e : E ≃ₐ[ℝ] L) (x : E) :
    ‖e x‖ = ‖x‖ := by
  let T := e.symm.toLinearEquiv.toContinuousLinearEquiv
  apply le_antisymm
  · exact contraction_of_isPowMul (fun a n _ ↦ norm_pow a n) (f := e.toRingHom)
      T.symm.toContinuousLinearMap.bound x
  · calc ‖x‖ = ‖e.symm (e x)‖ := by rw [e.symm_apply_apply]
         _ ≤ ‖e x‖ := contraction_of_isPowMul (fun a n _ ↦ norm_pow a n) (f := e.symm.toRingHom)
           T.toContinuousLinearMap.bound (e x)

private theorem exists_complex_embedding {L : Type*} [NormedField L]
    (r : ℝ →+* L) (hr : ∀ x, ‖r x‖ = ‖x‖) : ∃ f : L →+* ℂ, ∀ x, ‖f x‖ = ‖x‖ := by
  let realAlgebra : Algebra ℝ L := r.toAlgebra
  let normedRealAlgebra : NormedAlgebra ℝ L := ⟨fun a x ↦ by
    change ‖r a * x‖ ≤ ‖a‖ * ‖x‖
    rw [norm_mul, hr]⟩
  rcases NormedAlgebra.Real.nonempty_algEquiv_or L with h | h
  · obtain ⟨e⟩ := h
    exact ⟨Complex.ofRealHom.comp e.toRingHom, fun x ↦ (Complex.norm_real _).trans (norm_equiv e x)⟩
  · obtain ⟨e⟩ := h
    exact ⟨e.toRingHom, norm_equiv e⟩

/-- A norm-preserving embedding of a complete normed field into `ℂ` extends along any
norm-preserving homomorphism to another normed field. -/
theorem exists_normPreserving_complex_extension {F L : Type*} [NormedField F] [CompleteSpace F]
    [NormedField L] (i : F →+* ℂ) (hi : ∀ a, ‖i a‖ = ‖a‖) (s : F →+* L)
    (hs : ∀ a, ‖s a‖ = ‖a‖) : ∃ f : L →+* ℂ, (∀ x, ‖f x‖ = ‖x‖) ∧ f.comp s = i := by
  obtain ⟨r, hr⟩ := exists_real_scalars i hi
  obtain ⟨f, hf⟩ := exists_complex_embedding (s.comp r) (fun x ↦ (hs _).trans (hr x))
  have hplace : NumberField.InfinitePlace.mk (f.comp s) = NumberField.InfinitePlace.mk i :=
    NumberField.InfinitePlace.ext _ _ fun a ↦ (hf _).trans ((hs a).trans (hi a).symm)
  rcases NumberField.InfinitePlace.mk_eq_iff.mp hplace with h | h
  · exact ⟨f, hf, h⟩
  · exact ⟨NumberField.ComplexEmbedding.conjugate f, fun x ↦ (Complex.norm_conj _).trans (hf x), h⟩

end RingHom
