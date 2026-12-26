/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Mathlib.Data.Fintype.Pi
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Substitution
public import MathlibExt.GroupTheory.Perm.ConjClassesPartition
public import MathlibExt.NumberTheory.MultipleZeta.BradleyZhaoQuasiShuffle
public import MathlibExt.NumberTheory.MultipleZeta.CyclicSumFormula
public import MathlibExt.NumberTheory.MultipleZeta.OOZDuality
public import MathlibExt.NumberTheory.QMultipleZetaValuesCardConjClassesPermEqCardPartition
public import MathlibExt.NumberTheory.MultipleZeta.StanleyPartitions
public import MathlibExt.NumberTheory.MultipleZeta.TBZToSZ
public import MathlibExt.NumberTheory.MultipleZeta.OkounkovSpan
public import MathlibExt.NumberTheory.QMultipleZetaValuesCoeffOozQMZVSzBlockIndexEqSumChoose
public import MathlibExt.NumberTheory.QMultipleZetaValuesQMZVSpaceZeroEqSpanTbzQMZV
public import MathlibExt.NumberTheory.QMultipleZetaValuesOozQMZVEqSzStarQMZVSzDualIndex
public import MathlibExt.NumberTheory.QMultipleZetaValuesSzQMZVMulEqSumSzShuffle
public import MathlibExt.NumberTheory.QMultipleZetaValuesOozQMZVMulEqOfOozTEqStuffleComb
public import MathlibExt.NumberTheory.QMultipleZetaValuesTbzQMZVEqSumTbzQMZVSzToTBZSzDual
public import MathlibExt.NumberTheory.QMultipleZetaValuesQMZVSpaceZeroEqSpanSzQMZV
public import MathlibExt.NumberTheory.QMultipleZetaValuesQMZVSpaceEqSpanOozQMZV


/-!
# Spanning set of Bradley–Zhao q-multiple zeta values

`MetaMathlibExt.qMZVSpace_one_eq_span_bzQMZV` identifies the span of general qMZVs
whose numerator degrees are strictly below their weights with the span of admissible
Bradley–Zhao values, including the empty index.
-/

open PowerSeries

namespace MetaMathlibExt

@[expose] public section

section Helpers

private noncomputable def bzLetter (k : ℕ) : ℕ × Polynomial ℚ :=
  (k, Polynomial.X ^ (k - 1))

-- Linear combinations of cutoff sums use the same scalars at every cutoff.
private noncomputable def cutoffSpan (first : Bool) : Submodule ℚ (ℕ → ℚ⟦X⟧) :=
  Submodule.span ℚ {f | ∃ w : List ℕ, (∀ a ∈ w, 1 ≤ a) ∧
    (first = true → ∀ a ∈ w.head?, 2 ≤ a) ∧ f = qMZVPartial (w.map bzLetter)}

private noncomputable def prepend (k : ℕ) (Q : Polynomial ℚ) :
    (ℕ → ℚ⟦X⟧) →ₗ[ℚ] (ℕ → ℚ⟦X⟧) where
  toFun f M := ∑ m ∈ Finset.Ioo 0 M,
    Polynomial.aeval (X ^ m : ℚ⟦X⟧) Q * ((1 - X ^ m)⁻¹) ^ k * f m
  map_add' f g := by ext M; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c f := by ext M; simp [Finset.smul_sum]

private theorem bz_prepend_mem (first : Bool) (a : ℕ) (ha : first = true → 0 < a)
    {f : ℕ → ℚ⟦X⟧} (hf : f ∈ cutoffSpan false) :
    prepend (a + 1) (Polynomial.X ^ a) f ∈ cutoffSpan first := by
  have h : cutoffSpan false ≤
      (cutoffSpan first).comap (prepend (a + 1) (Polynomial.X ^ a)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w, hw, _, rfl⟩
    apply Submodule.subset_span
    refine ⟨(a + 1) :: w, List.forall_mem_cons.mpr ⟨by omega, hw⟩, ?_, ?_⟩
    · intro ht
      simpa using (show 2 ≤ a + 1 by have := ha ht; omega)
    · funext M
      change prepend (a + 1) (Polynomial.X ^ a) (qMZVPartial (w.map bzLetter)) M =
        qMZVPartial ((a + 1, Polynomial.X ^ a) :: w.map bzLetter) M
      rw [qMZVPartial_cons]
      simp [prepend]
  exact h hf

-- Increasing the exponent or lowering the weight reduces their gap by one.
private theorem monomial_prepend_mem (first : Bool) (a d : ℕ)
    (ha : first = true → 0 < a) {f : ℕ → ℚ⟦X⟧} (hf : f ∈ cutoffSpan false) :
    prepend (a + d + 1) (Polynomial.X ^ a) f ∈ cutoffSpan first := by
  induction d generalizing a with
  | zero => exact bz_prepend_mem first a ha hf
  | succ d ih =>
    have hs : prepend (a + (d + 1) + 1) (Polynomial.X ^ a) f =
        prepend (a + 1 + d + 1) (Polynomial.X ^ (a + 1)) f +
          prepend (a + d + 1) (Polynomial.X ^ a) f := by
      funext M
      simp only [prepend, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, map_pow,
        Polynomial.aeval_X, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro m hm
      have hm0 := (Finset.mem_Ioo.mp hm).1.ne'
      have hc := PowerSeries.mul_inv_cancel (1 - (X : ℚ⟦X⟧) ^ m) (by simp [hm0])
      rw [show a + (d + 1) + 1 = (a + d + 1) + 1 by omega,
        show a + 1 + d + 1 = (a + d + 1) + 1 by omega, pow_succ _ a,
        pow_succ _ (a + d + 1)]
      linear_combination ((X : ℚ⟦X⟧) ^ m) ^ a *
        ((1 - X ^ m)⁻¹) ^ (a + d + 1) * f m * hc
    rw [hs]
    exact (cutoffSpan first).add_mem (ih (a + 1) (by omega)) (ih a ha)

private theorem prepend_mem (first : Bool) (k : ℕ) (Q : Polynomial ℚ)
    (hdeg : Q.natDegree < k) (h0 : first = true → Q.coeff 0 = 0)
    {f : ℕ → ℚ⟦X⟧} (hf : f ∈ cutoffSpan false) :
    prepend k Q f ∈ cutoffSpan first := by
  have hs : prepend k Q f =
      ∑ a ∈ Q.support, Q.coeff a • prepend k (Polynomial.X ^ a) f := by
    funext M
    simp only [prepend, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
      Finset.smul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro m _
    conv_lhs => rw [Q.as_sum_support_C_mul_X_pow]
    simp [Finset.sum_mul, Algebra.smul_def, mul_assoc]
  rw [hs]
  apply Submodule.sum_mem
  intro a ha
  have hlt := (Polynomial.le_natDegree_of_mem_supp a ha).trans_lt hdeg
  have hac : first = true → 0 < a := by
    intro ht
    by_contra! hn
    have : a = 0 := by omega
    subst a
    exact (Polynomial.mem_support_iff.mp ha) (h0 ht)
  have he : a + (k - (a + 1)) + 1 = k := by omega
  exact (cutoffSpan first).smul_mem _ (he ▸ monomial_prepend_mem first a (k - (a + 1)) hac hf)

private theorem partial_mem (w : List (ℕ × Polynomial ℚ)) (first : Bool)
    (hw : ∀ p ∈ w, p.2.natDegree + 1 ≤ p.1)
    (h0 : first = true → ∀ p ∈ w.head?, p.2.coeff 0 = 0) :
    qMZVPartial w ∈ cutoffSpan first := by
  induction w generalizing first with
  | nil => exact Submodule.subset_span ⟨[], by simp, by simp, rfl⟩
  | cons p w ih =>
    obtain ⟨k, Q⟩ := p
    have hk := hw (k, Q) (List.mem_cons_self ..)
    exact prepend_mem first k Q (by simpa using hk) (fun ht => h0 ht (k, Q) (by simp))
      (ih false (fun p hp => hw p (List.mem_cons_of_mem _ hp)) (by simp))

private noncomputable def cutoffDiagonal : (ℕ → ℚ⟦X⟧) →ₗ[ℚ] ℚ⟦X⟧ where
  toFun f := PowerSeries.mk fun N => coeff N (f (N + 1))
  map_add' f g := by ext N; simp
  map_smul' c f := by ext N; simp

private theorem cutoffDiagonal_partial (w : List (ℕ × Polynomial ℚ))
    (h0 : ∀ p ∈ w.head?, p.2.coeff 0 = 0) : cutoffDiagonal (qMZVPartial w) = qMZV w := by
  ext N
  simpa [cutoffDiagonal] using (coeff_qMZV_eq_coeff_partial w h0 (Nat.lt_succ_self N)).symm

private theorem bzLetters_head_zero (k : List ℕ) (hk : ∀ a ∈ k.head?, 2 ≤ a) :
    ∀ p ∈ (k.map bzLetter).head?, p.2.coeff 0 = 0 := by
  cases k with
  | nil => simp
  | cons a k =>
    have ha := hk a (by simp)
    have hne : 0 ≠ a - 1 := by omega
    simp [bzLetter, Polynomial.coeff_X_pow, hne]

end Helpers

/-- **Spanning set of Bradley–Zhao qMZVs.** Let $\mathcal{Z}_{q,1}$ be the space
$\mathcal{Z}_{q,d}$ of general qMZVs for $d = 1$. Then $\mathcal{Z}_{q,1}$ is the
$\mathbb{Q}$-span of the Bradley–Zhao qMZVs $\zeta_q^{\mathrm{BZ}}(k_1, \dots, k_r)$ over all
admissible indices, that is, all indices of natural numbers with $k_i \ge 1$ for every $i$ and
$k_1 \ge 2$ when $r \ge 1$ (including the empty index, with
$\zeta_q^{\mathrm{BZ}}(\varnothing) = 1$).

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024),
Article A6, Proposition 4 (`integers-2024-A6-prop-4`). -/
public theorem qMZVSpace_one_eq_span_bzQMZV :
    qMZVSpace 1 = Submodule.span ℚ {f | ∃ k : List ℕ,
        (∀ kᵢ ∈ k, 1 ≤ kᵢ) ∧ (∀ k₁ ∈ k.head?, 2 ≤ k₁) ∧ f = bzQMZV k}
    := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨w, hw, h0, rfl⟩
    rw [← cutoffDiagonal_partial w h0]
    have h : cutoffSpan true ≤ (Submodule.span ℚ {f | ∃ k : List ℕ,
        (∀ kᵢ ∈ k, 1 ≤ kᵢ) ∧ (∀ k₁ ∈ k.head?, 2 ≤ k₁) ∧ f = bzQMZV k}).comap
        cutoffDiagonal := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k, hk, hhead, rfl⟩
      change cutoffDiagonal (qMZVPartial (k.map bzLetter)) ∈ Submodule.span ℚ _
      rw [cutoffDiagonal_partial _ (bzLetters_head_zero k (hhead rfl))]
      exact Submodule.subset_span ⟨k, hk, hhead rfl, rfl⟩
    exact h (partial_mem w true hw (fun _ => h0))
  · apply Submodule.span_le.mpr
    rintro _ ⟨k, hk, hhead, rfl⟩
    apply Submodule.subset_span
    refine ⟨k.map bzLetter, ?_, bzLetters_head_zero k hhead, rfl⟩
    intro p hp
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
    have h := hk a ha
    simp only [bzLetter, Polynomial.natDegree_X_pow]
    omega

end

end MetaMathlibExt
