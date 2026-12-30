/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Trace.Basic

/-!
# Multiplication at algebraic points

Two different traces are needed. We descend a relation on the series to their ambient field,
but a relation among evaluations of monomials to the smaller field of rational functions.
-/

open MvPolynomial Finset Algebra

namespace AutomaticDecimalTranscendence

variable {k M Ω L σ ι κ : Type} [Field k] [Field M] [Field Ω] [Field L]
  [Algebra k M] [Algebra k Ω] [Algebra M Ω] [IsScalarTower k M Ω]
  [Fintype σ] [Fintype ι] [Fintype κ]

private theorem trace_one_ne_zero (K E : Type) [Field K] [CharZero K] [Field E]
    [Algebra K E] [FiniteDimensional K E] : trace K E 1 ≠ 0 := by
  rw [← map_one (algebraMap K E), trace_algebraMap, nsmul_eq_mul, mul_one]
  exact Nat.cast_ne_zero.mpr (Module.finrank_pos (R := K) (M := E)).ne'

private theorem descendForm [CharZero M] (G : σ → M) (r : σ → k)
    (hG : ∀ a : σ → M, (∀ i, IsIntegral k (a i)) → IsIntegral k (∑ i, a i * G i) →
      ∑ i, a i * algebraMap k M (r i) = 0)
    (x : σ → Ω) (hx : ∀ i, IsIntegral k (x i))
    (h : IsIntegral k (∑ i, x i * algebraMap M Ω (G i))) :
    ∑ i, x i * algebraMap k Ω (r i) = 0 := by
  let E := IntermediateField.adjoin M (Set.range x)
  have : FiniteDimensional M E := IntermediateField.finiteDimensional_adjoin <| by
    rintro _ ⟨i, rfl⟩
    exact (hx i).tower_top
  let u (i : σ) : E := ⟨x i, IntermediateField.subset_adjoin M _ (Set.mem_range_self _)⟩
  have hu (i : σ) : IsIntegral k (u i) :=
    (isIntegral_algHom_iff (E.val.restrictScalars k) E.val.injective).mp (hx i)
  let pair (f : σ → M) := ∑ i, f i • u i
  have hp (f : σ → M) : E.val (pair f) = ∑ i, x i * algebraMap M Ω (f i) := by
    simp only [pair, map_sum, Algebra.smul_def]
    exact sum_congr rfl fun i _ => mul_comm _ _
  have hpair : IsIntegral k (pair G) := by
    apply (isIntegral_algHom_iff (E.val.restrictScalars k) E.val.injective).mp
    change IsIntegral k (E.val (pair G))
    rwa [hp]
  let b := fun i => algebraMap k M (r i)
  have hb : IsIntegral k (pair b) := by
    refine IsIntegral.sum _ fun i _ => ?_
    rw [Algebra.smul_def]
    exact (isIntegral_algebraMap_iff.mpr isIntegral_algebraMap).mul (hu i)
  let a := fun i => trace M E ((pair b)⁻¹ * u i)
  have ht (f : σ → M) : trace M E ((pair b)⁻¹ * pair f) = ∑ i, a i * f i := by
    unfold pair
    rw [Finset.mul_sum, map_sum]
    apply sum_congr rfl
    intro i _
    rw [mul_smul_comm, map_smul, smul_eq_mul, mul_comm]
  have hg := hG a (fun i => isIntegral_trace (hb.inv.mul (hu i)))
    (by rw [← ht]; exact isIntegral_trace (hb.inv.mul hpair))
  have hz : pair b = 0 := by
    by_contra hn
    apply trace_one_ne_zero M E
    rw [← inv_mul_cancel₀ hn, ht]
    exact hg
  have he := hp b
  rw [hz, map_zero] at he
  simpa only [b, ← IsScalarTower.algebraMap_apply] using he.symm

private theorem traceProjection [CharZero k] [IsAlgClosed Ω]
    {E : Type} [Field E] [Algebra k E] [FiniteDimensional k E]
    (x : ι → E) (c : ι → Ω) (π : Ω →ₗ[k] k)
    (h : ∀ τ : E →ₐ[k] Ω, ∑ i, τ (x i) * c i = 0) :
    ∑ i, π (c i) • x i = 0 := by
  classical
  let w := ∑ i, π (c i) • x i
  by_contra hw
  have hr : ∑ i, algebraMap k Ω (trace k E (w⁻¹ * x i)) * c i = 0 := by
    simp_rw [trace_eq_sum_embeddings Ω, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply sum_eq_zero
    intro τ _
    simp_rw [map_mul, mul_assoc]
    rw [← Finset.mul_sum, h τ, mul_zero]
  have hπ := congrArg π hr
  simp only [map_sum, ← Algebra.smul_def, map_smul, smul_eq_mul, map_zero] at hπ
  apply trace_one_ne_zero k E
  rw [← inv_mul_cancel₀ (show w ≠ 0 from hw)]
  conv_lhs => rhs; rhs; unfold w
  rw [Finset.mul_sum, map_sum]
  simp_rw [mul_smul_comm, map_smul, smul_eq_mul]
  simpa only [mul_comm] using hπ

omit [Fintype σ] in
private theorem separateOpen [Finite σ] (A : Type) [Field A] [Algebra k A] [IsAlgClosed A]
    (I : Ideal (MvPolynomial σ k)) [I.IsPrime] (R f : MvPolynomial σ k)
    (hR : R ∉ I) (hf : f ∉ I) :
    ∃ x ∈ zeroLocus A I, aeval x R ≠ 0 ∧ aeval x f ≠ 0 := by
  by_contra! h
  have hv : R * f ∈ vanishingIdeal k (zeroLocus A I) := by
    apply mem_vanishingIdeal_iff.mpr
    intro x hx
    rw [map_mul, mul_eq_zero]
    exact or_iff_not_imp_left.mpr (h x hx)
  rw [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus] at hv
  exact (Ideal.IsPrime.mem_or_mem (inferInstance : I.IsPrime) hv).elim hR hf

omit [Fintype σ] in
private theorem separateVectors [Finite σ] [CharZero k] [IsAlgClosed Ω]
    (I : Ideal (MvPolynomial σ k)) [I.IsPrime] (R : MvPolynomial σ k) (hR : R ∉ I)
    (V : ι → MvPolynomial σ k) (hV : ∀ v : ι → k, (∑ i, v i • V i) ∈ I → v = 0)
    (c : ι → Ω) (hc : ∀ x ∈ zeroLocus Ω I, (∀ i, IsIntegral k (x i)) →
      aeval x R ≠ 0 → ∑ i, aeval x (V i) * c i = 0) : c = 0 := by
  funext j
  change c j = 0
  by_contra hj
  obtain ⟨π, hπ⟩ := Module.Projective.exists_dual_eq_one k hj
  let f := ∑ i, π (c i) • V i
  have hf : f ∉ I := by
    intro h
    have he := congrFun (hV (fun i => π (c i)) h) j
    exact one_ne_zero (hπ.symm.trans he)
  obtain ⟨x, hx, hR', hf'⟩ := separateOpen (AlgebraicClosure k) I R f hR hf
  let E := IntermediateField.adjoin k (Set.range x)
  have : FiniteDimensional k E := IntermediateField.finiteDimensional_adjoin
    (fun y _ => (Algebra.IsAlgebraic.isAlgebraic y).isIntegral)
  let y (i : σ) : E := ⟨x i, IntermediateField.subset_adjoin k _ (Set.mem_range_self _)⟩
  have hy (p : MvPolynomial σ k) : E.val (aeval y p) = aeval x p :=
    comp_aeval_apply y E.val p
  have hz : ∑ i, π (c i) • aeval y (V i) = 0 := by
    apply traceProjection _ c π
    intro τ
    simp_rw [comp_aeval_apply y τ]
    apply hc
    · apply mem_zeroLocus_iff.mpr
      intro p hp
      rw [← comp_aeval_apply y τ, map_eq_zero_iff τ τ.injective]
      exact (map_eq_zero_iff E.val E.val.injective).mp
        ((hy p).trans (mem_zeroLocus_iff.mp hx p hp))
    · exact fun i => (IsIntegral.of_finite k (y i)).map τ
    · rw [← comp_aeval_apply y τ, ne_eq, map_eq_zero_iff τ τ.injective]
      intro he
      apply hR'
      rw [← hy, he, map_zero]
  apply hf'
  rw [← hy]
  simp only [f, map_sum, map_smul, hz, map_zero]

/-- Let `M` extend the characteristic-zero field `k`. Let `Ω` be an algebraically closed
extension of `M` with compatible `k`-algebra structure. Suppose a finite polynomial family `V`
in finitely many variables over `k` is independent modulo the prime ideal `I`. Assume a linear
form `r` over `k`, nonzero modulo `I`, vanishes on every tuple in `M` algebraic over `k` whose
pairing with `G` is also algebraic over `k`. Let `A` be a matrix over a field `L` embedded in
`Ω`. If at each zero `x` of `I` in `Ω`, multiplying the evaluation row of `U` by `A` gives
the evaluation row of `V`
times `δ * (x · G - α)`, where `δ ≠ 0` and `α` is algebraic over `k` in `Ω`, then `A` is
injective on column vectors over `L`. -/
public theorem injective_mul_of_evaluations [CharZero k] [CharZero M] [IsAlgClosed Ω]
    (I : Ideal (MvPolynomial σ k)) [I.IsPrime] (G : σ → M) (r : σ → k)
    (hr : (∑ i, X i * C (r i)) ∉ I)
    (hG : ∀ a : σ → M, (∀ i, IsIntegral k (a i)) → IsIntegral k (∑ i, a i * G i) →
      ∑ i, a i * algebraMap k M (r i) = 0)
    (α : Ω) (hα : IsIntegral k α) (δ : Ω) (hδ : δ ≠ 0)
    (V : ι → MvPolynomial σ k) (hV : ∀ v : ι → k, (∑ i, v i • V i) ∈ I → v = 0)
    (U : κ → MvPolynomial σ k) (e : L →+* Ω) (A : Matrix κ ι L)
    (he : ∀ x ∈ zeroLocus Ω I, ∀ i, ∑ j, aeval x (U j) * e (A j i) =
      δ * ((∑ s, x s * algebraMap M Ω (G s)) - α) * aeval x (V i)) :
    Function.Injective A.mulVec := by
  intro u v huv
  let c := u - v
  have hc : A.mulVec c = 0 := by simp only [c, Matrix.mulVec_sub, huv, sub_self]
  have hz : (fun i => e (c i)) = 0 := by
    apply separateVectors I _ hr V hV
    intro x hx hi hne
    have hF : (∑ s, x s * algebraMap M Ω (G s)) - α ≠ 0 := by
      intro h
      apply hne
      simp only [map_sum, map_mul, aeval_X, aeval_C]
      apply descendForm G r hG x hi
      rw [sub_eq_zero.mp h]
      exact hα
    apply mul_left_cancel₀ (mul_ne_zero hδ hF)
    rw [mul_zero, Finset.mul_sum]
    simp_rw [← mul_assoc, ← he x hx, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply sum_eq_zero
    intro j _
    simp_rw [mul_assoc, ← map_mul]
    rw [← Finset.mul_sum, ← map_sum]
    change aeval x (U j) * e (A.mulVec c j) = 0
    simp [hc]
  apply sub_eq_zero.mp
  funext i
  apply e.injective
  change e (c i) = e 0
  rw [map_zero]
  exact congrFun hz i

end AutomaticDecimalTranscendence
