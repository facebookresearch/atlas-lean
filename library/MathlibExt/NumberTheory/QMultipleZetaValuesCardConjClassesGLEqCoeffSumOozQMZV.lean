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
public import Mathlib.Data.Multiset.Fintype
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

import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.Polynomial.Module.FiniteDimensional
import Mathlib.LinearAlgebra.Quotient.Pi

/-!
# Class numbers of finite general linear groups via OOZ-qMZVs

* `MetaMathlibExt.card_conjClasses_GL_eq_coeff_sum_oozQMZV`
-/

open PowerSeries Finset

namespace MetaMathlibExt

@[expose] public section

section Helpers

noncomputable section

private abbrev Series := ℚ⟦X⟧

private noncomputable def classFactor (c : ℚ) (m : ℕ) : Series :=
  (1 - X ^ m) * (1 - C c * X ^ m)⁻¹

private lemma inverse_factor (c : ℚ) {m : ℕ} (hm : 0 < m) :
    (1 - C c * X ^ m : Series) * (1 - C c * X ^ m)⁻¹ = 1 := by
  apply PowerSeries.mul_inv_cancel
  simp [hm.ne']

private noncomputable def oozWeight (c : ℚ) : ℕ → Series
  | 0 => 1
  | m + 1 => (C c - X ^ m) * oozWeight c m * (1 - X ^ (m + 1))⁻¹

private lemma oozWeight_recurrence (c : ℚ) (m : ℕ) :
    (1 - X ^ (m + 1)) * oozWeight c (m + 1) =
      (C c - X ^ m) * oozWeight c m := by
  have hu : (1 - X ^ (m + 1) : Series) * (1 - X ^ (m + 1))⁻¹ = 1 := by
    simpa only [map_one, one_mul] using inverse_factor 1 (Nat.succ_pos m)
  rw [oozWeight]
  linear_combination (C c - X ^ m) * oozWeight c m * hu

private abbrev Jet (N : ℕ) := Series ⧸ Ideal.span {(X : Series) ^ (N + 1)}

private abbrev jet (N : ℕ) : Series →+* Jet N := Ideal.Quotient.mk _

private lemma jet_X_pow_eq_zero (N k : ℕ) (hk : N < k) :
    jet N (X ^ k) = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact pow_dvd_pow _ hk

private noncomputable def oozSum (c : ℚ) (N j : ℕ) : Series :=
  ∑ m ∈ range (N + 1), X ^ (j * m) * oozWeight c m

-- In the truncated ring, the shifted sum has no contribution from its last term.
private lemma oozSum_difference (c : ℚ) (N j : ℕ) (hj : 0 < j) :
    jet N (oozSum c N j - oozSum c N (j + 1)) =
      jet N (X ^ j * (C c * oozSum c N j - oozSum c N (j + 1))) := by
  have hdiff (m : ℕ) :
      (X ^ (j * m) * oozWeight c m - X ^ ((j + 1) * m) * oozWeight c m : Series) =
        X ^ (j * m) * ((1 - X ^ m) * oozWeight c m) := by
    rw [Nat.add_mul, one_mul, pow_add]
    ring
  have hnext (m : ℕ) :
      (X ^ (j * (m + 1)) * ((1 - X ^ (m + 1)) * oozWeight c (m + 1)) : Series) =
        X ^ j * (C c * (X ^ (j * m) * oozWeight c m) -
          X ^ ((j + 1) * m) * oozWeight c m) := by
    rw [oozWeight_recurrence, Nat.mul_add, mul_one, Nat.add_mul, one_mul, pow_add, pow_add]
    ring
  unfold oozSum
  rw [← sum_sub_distrib]
  simp_rw [hdiff]
  rw [sum_range_succ']
  simp only [pow_zero, sub_self, zero_mul, mul_zero, add_zero]
  simp_rw [hnext]
  rw [← mul_sum, sum_sub_distrib, ← mul_sum]
  let A := ∑ m ∈ range N, X ^ (j * m) * oozWeight c m
  let B := ∑ m ∈ range N, X ^ ((j + 1) * m) * oozWeight c m
  let W := oozWeight c N
  have hz₁ : jet N (X ^ (j + j * N) * C c * W) = 0 := by
    simp only [map_mul, jet_X_pow_eq_zero N _ (by nlinarith : N < j + j * N), zero_mul]
  have hz₂ : jet N (X ^ (j + (j + 1) * N) * W) = 0 := by
    simp only [map_mul, jet_X_pow_eq_zero N _ (by nlinarith : N < j + (j + 1) * N), zero_mul]
  have hsplit :
      X ^ j * (C c * (A + X ^ (j * N) * W) - (B + X ^ ((j + 1) * N) * W)) =
        X ^ j * (C c * A - B) + (X ^ (j + j * N) * C c * W -
          X ^ (j + (j + 1) * N) * W) := by
    rw [pow_add, pow_add]
    ring
  rw [sum_range_succ (fun m => X ^ (j * m) * oozWeight c m),
    sum_range_succ (fun m => X ^ ((j + 1) * m) * oozWeight c m)]
  change jet N (X ^ j * (C c * A - B)) = jet N _
  rw [hsplit, map_add, map_sub, hz₁, hz₂, sub_self, add_zero]


private lemma oozSum_step (c : ℚ) (N j : ℕ) (hj : 0 < j) :
    jet N (oozSum c N j) = jet N (classFactor c j) * jet N (oozSum c N (j + 1)) := by
  have h := oozSum_difference c N j hj
  simp only [map_sub, map_mul] at h
  have he :
      jet N (1 - C c * X ^ j) * jet N (oozSum c N j) =
        jet N (1 - X ^ j) * jet N (oozSum c N (j + 1)) := by
    simp only [map_sub, map_one, map_mul]
    linear_combination h
  have hu := congrArg (jet N) (inverse_factor c hj)
  simp only [map_mul, map_one] at hu
  unfold classFactor
  rw [map_mul]
  linear_combination jet N ((1 - C c * X ^ j)⁻¹) * he -
    jet N (oozSum c N j) * hu

private lemma oozSum_end (c : ℚ) (N : ℕ) :
    jet N (oozSum c N (N + 1)) = 1 := by
  unfold oozSum
  rw [sum_range_succ']
  simp only [map_add, map_sum, map_mul, Nat.mul_zero, pow_zero, oozWeight, map_one, mul_one]
  rw [sum_eq_zero, zero_add]
  intro m _
  rw [jet_X_pow_eq_zero N _ (by nlinarith), zero_mul]

private lemma oozSum_product (c : ℚ) (N j : ℕ) (hj : 0 < j) (hle : j ≤ N + 1) :
    jet N (oozSum c N j) = jet N (∏ m ∈ Ico j (N + 1), classFactor c m) := by
  revert hj
  induction hle using Nat.decreasingInduction with
  | self => simp [oozSum_end]
  | of_succ j hlt ih =>
    intro hj
    rw [oozSum_step c N j hj, ih (Nat.succ_pos _), ← map_mul,
      prod_eq_prod_Ico_succ_bot hlt]

private lemma coeff_eq_of_jet_eq {N : ℕ} {a b : Series} (h : jet N a = jet N b) :
    coeff N a = coeff N b := by
  have hz : jet N (a - b) = 0 := by rw [map_sub, h, sub_self]
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, X_pow_dvd_iff] at hz
  exact sub_eq_zero.mp (by simpa only [map_sub] using hz N (Nat.lt_succ_self _))

private lemma oozPartial_eq_zero {r m : ℕ} (h : m ≤ r) (hr : 0 < r) :
    oozQMZVPartial (List.replicate r 1) m = 0 := by
  induction r generalizing m with
  | zero => omega
  | succ r ih =>
    simp only [List.replicate_succ, oozQMZVPartial]
    apply sum_eq_zero
    intro j hj
    obtain ⟨hj₀, hjm⟩ := mem_Ioo.mp hj
    rw [ih (by omega) (by omega), mul_zero]

private lemma oozPartial_step (r m : ℕ) :
    oozQMZVPartial (List.replicate (r + 1) 1) (m + 2) =
      oozQMZVPartial (List.replicate (r + 1) 1) (m + 1) +
        (1 - X ^ (m + 1))⁻¹ * oozQMZVPartial (List.replicate r 1) (m + 1) := by
  have hI : Ioo 0 (m + 2) = insert (m + 1) (Ioo 0 (m + 1)) := by
    ext j
    simp only [mem_Ioo, mem_insert]
    omega
  simp only [List.replicate_succ, oozQMZVPartial, pow_one, hI]
  rw [sum_insert (fun h => (lt_irrefl _ (mem_Ioo.mp h).2)), add_comm]

private lemma sum_weighted_partial (a : ℚ) (M : ℕ) :
    (∑ r ∈ range (M + 1), C a ^ r * oozQMZVPartial (List.replicate r 1) (M + 1)) =
      ∏ m ∈ Ico 1 (M + 1), (1 + C a * (1 - X ^ m)⁻¹) := by
  induction M with
  | zero => simp [oozQMZVPartial]
  | succ M ih =>
    let f (m r : ℕ) := C a ^ r * oozQMZVPartial (List.replicate r 1) (m + 1)
    change ∑ r ∈ range (M + 2), f (M + 1) r = _
    rw [prod_Ico_succ_top (Nat.le_add_left 1 M), ← ih]
    change _ = (∑ r ∈ range (M + 1), f M r) * _
    rw [sum_range_succ' (f (M + 1)), mul_add, mul_one]
    have hf (r : ℕ) :
        f (M + 1) (r + 1) = f M (r + 1) +
          (C a * (1 - X ^ (M + 1))⁻¹) * f M r := by
      dsimp [f]
      rw [oozPartial_step, pow_succ]
      ring
    simp_rw [hf, sum_add_distrib, ← mul_sum]
    have h0 : f (M + 1) 0 = f M 0 := rfl
    rw [add_right_comm, h0, ← sum_range_succ' (f M), sum_range_succ (f M)]
    have hz : f M (M + 1) = 0 := by simp [f, oozPartial_eq_zero le_rfl (Nat.succ_pos M)]
    rw [hz, add_zero]
    ac_rfl

private lemma oozWeight_eq_prod (c : ℚ) (m : ℕ) :
    oozWeight c (m + 1) = C (c - 1) * (1 - X ^ (m + 1))⁻¹ *
      ∏ j ∈ Ico 1 (m + 1), (1 + C (c - 1) * (1 - X ^ j)⁻¹) := by
  induction m with
  | zero => simp [oozWeight, pow_zero, map_sub]
  | succ m ih =>
    rw [oozWeight, ih, prod_Ico_succ_top (Nat.le_add_left 1 m)]
    have hu : (1 - X ^ (m + 1) : Series) * (1 - X ^ (m + 1))⁻¹ = 1 := by
      have h := inverse_factor 1 (Nat.succ_pos m)
      simpa only [map_one, one_mul] using h
    simp only [map_sub, map_one]
    linear_combination
      (C c - 1) * (1 - X ^ (m + 2))⁻¹ *
        (∏ j ∈ Ico 1 (m + 1), (1 + (C c - 1) * (1 - X ^ j)⁻¹)) * hu

private lemma coeff_gl_class_product_eq_sum_ooz (c : ℚ) (N R : ℕ) (hR : N ≤ R) :
    coeff N (∏ m ∈ Ico 1 (N + 1), classFactor c m) =
      ∑ r ∈ range (R + 1), (c - 1) ^ r * coeff N (oozQMZV (List.replicate r 1)) := by
  rw [← coeff_eq_of_jet_eq (oozSum_product c N 1 (by omega) (by omega))]
  rw [sum_range_succ' (fun r => (c - 1) ^ r * coeff N (oozQMZV (List.replicate r 1)))]
  simp only [List.replicate_zero, oozQMZV_nil, pow_zero, one_mul]
  simp_rw [List.replicate_succ, coeff_oozQMZV_cons, pow_one, map_sum, mul_sum]
  rw [sum_comm]
  unfold oozSum
  rw [sum_range_succ']
  simp only [pow_zero, oozWeight.eq_1, one_mul, map_add, map_sum]
  congr 1
  rw [← Ico_add_one_left_eq_Ioo, zero_add, sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel]
  apply sum_congr rfl
  intro m hm
  simp only [add_comm 1 m]
  rw [oozWeight_eq_prod, ← sum_weighted_partial]
  simp only [mul_sum, map_sum]
  symm
  have hle : m + 1 ≤ R := by
    have := mem_range.mp hm
    omega
  let f (r : ℕ) := (c - 1) ^ (r + 1) *
    coeff N (X ^ (m + 1) * (1 - X ^ (m + 1))⁻¹ *
      oozQMZVPartial (List.replicate r 1) (m + 1))
  calc
    (∑ r ∈ range R, f r) = ∑ r ∈ range (m + 1), f r := by
      symm
      refine sum_subset (range_mono hle) fun r _ hr => ?_
      have h : m + 1 ≤ r := by simpa using hr
      simp [f, oozPartial_eq_zero h (by omega)]
    _ = _ := by
      apply sum_congr rfl
      intro r _
      dsimp [f]
      rw [← coeff_C_mul N _ ((c - 1) ^ (r + 1)), map_pow C, pow_succ (C (c - 1)) r]
      congr 1
      ring

open scoped Polynomial

variable {K : Type*} [Field K] {N : ℕ}

-- The factor of size m counts monic polynomials by m times their degree.
private abbrev MonicWithConstant (K : Type*) [Field K] (m d : ℕ) :=
  {p : K[X] // p.Monic ∧ p.coeff 0 ≠ 0 ∧ m * p.natDegree = d}

private abbrev DegreeAllocation (N : ℕ) := (Ico 1 (N + 1)).finsuppAntidiag N

private abbrev ClassData (K : Type*) [Field K] (N : ℕ) :=
  Σ w : DegreeAllocation N, ∀ m : Ico 1 (N + 1), MonicWithConstant K m (w.val m)

private noncomputable def polyOfCoeffs {d : ℕ} (f : Fin d → K) : K[X] :=
  Polynomial.monomial d 1 + ∑ i : Fin d, Polynomial.monomial i (f i)

private lemma coeff_polyOfCoeffs {d : ℕ} (f : Fin d → K) (n : ℕ) :
    (polyOfCoeffs f).coeff n = if h : n < d then f ⟨n, h⟩ else if n = d then 1 else 0 := by
  classical
  simp only [polyOfCoeffs, Polynomial.coeff_add, Polynomial.coeff_monomial,
    Polynomial.finsetSum_coeff, Finsupp.single_apply]
  by_cases hn : n < d
  · have hnd : n ≠ d := by omega
    simp only [dite_eq_left hn, ite_eq_right hnd, zero_add]
    rw [sum_eq_single (⟨n, hn⟩ : Fin d)]
    · simp
    · intro b _ hb
      exact ite_eq_right fun he => hb (Fin.ext he.symm)
    · simp
  · simp only [dite_eq_right hn]
    have hsum : (∑ b : Fin d, if n = b.val then f b else 0) = 0 :=
      sum_eq_zero fun b _ => ite_eq_right fun (he : n = b.val) => hn (he.symm ▸ b.isLt)
    rw [hsum, add_zero]

private lemma polyOfCoeffs_monic {d : ℕ} (f : Fin d → K) :
    (polyOfCoeffs f).Monic ∧ (polyOfCoeffs f).natDegree = d := by
  let p : Polynomial.MonicDegreeEq K d := ⟨polyOfCoeffs f,
    by simp [coeff_polyOfCoeffs], fun i hi => by
      simp [coeff_polyOfCoeffs, show ¬ i < d by omega, hi.ne']⟩
  exact ⟨p.monic, p.natDegree⟩

private noncomputable def positiveDegreeEquiv (d : ℕ) :
    MonicWithConstant K 1 (d + 1) ≃ Kˣ × (Fin d → K) where
  toFun p :=
    (Units.mk0 (p.val.coeff 0) p.property.2.1, fun j => p.val.coeff (j.val + 1))
  invFun f := by
    let g : Fin (d + 1) → K := Fin.cons (f.1 : K) f.2
    refine ⟨polyOfCoeffs g, (polyOfCoeffs_monic g).1, ?_, by simp [(polyOfCoeffs_monic g).2]⟩
    simp [coeff_polyOfCoeffs, g]
  left_inv p := by
    apply Subtype.ext
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro n
    have hp : p.val.natDegree = d + 1 := by simpa using p.property.2.2
    rw [coeff_polyOfCoeffs]
    split_ifs with hn he
    · change _ = p.val.coeff (⟨n, hn⟩ : Fin (d + 1)).val
      refine Fin.cases ?_ (fun j => ?_) (⟨n, hn⟩ : Fin (d + 1)) <;> rfl
    · subst n
      exact (hp ▸ p.property.1.coeff_natDegree : _).symm
    · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
  right_inv f := by
    apply Prod.ext
    · apply Units.ext
      simp [coeff_polyOfCoeffs]
    · funext j
      simp [coeff_polyOfCoeffs, show j.val + 1 < d + 1 by omega,
        show (⟨j.val + 1, by omega⟩ : Fin (d + 1)) = j.succ from rfl]

private lemma card_monic_with_constant (K : Type*) [Field K] [Fintype K] {m : ℕ}
    (hm : 0 < m) (d : ℕ) :
    (Nat.card (MonicWithConstant K m d) : ℚ) =
      if d = 0 then 1 else if m ∣ d then
        ((Fintype.card K : ℚ) - 1) * (Fintype.card K : ℚ) ^ (d / m - 1) else 0 := by
  classical
  by_cases hd : m ∣ d
  · let e : MonicWithConstant K m d ≃ MonicWithConstant K 1 (d / m) :=
      Equiv.subtypeEquivRight fun p => by
        simp only [one_mul, and_congr_right_iff]
        intro _ _
        constructor
        · intro h
          rw [← h, Nat.mul_comm, Nat.mul_div_cancel _ hm]
        · intro h
          rw [h, Nat.mul_comm, Nat.div_mul_cancel hd]
    rw [Nat.card_congr e]
    by_cases h0 : d = 0
    · subst d
      simp only [Nat.zero_div, ite_true]
      have : Unique (MonicWithConstant K 1 0) :=
        ⟨⟨⟨1, Polynomial.monic_one, by simp, by simp⟩⟩, fun p => Subtype.ext
          (p.property.1.natDegree_eq_zero.mp (by simpa using p.property.2.2))⟩
      simp
    · rw [ite_eq_right h0, ite_eq_left hd]
      have hpos : 0 < d / m := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hd) hm
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      simp only [hk, Nat.succ_sub_one]
      rw [Nat.card_congr (positiveDegreeEquiv (K := K) k), Nat.card_prod, Nat.card_fun,
        Nat.card_fin, Nat.card_units, Nat.card_eq_fintype_card, Nat.cast_mul, Nat.cast_pow,
        Nat.cast_sub (Fintype.card_pos (α := K)), Nat.cast_one]
  · have : IsEmpty (MonicWithConstant K m d) :=
      ⟨fun p => hd ⟨p.val.natDegree, p.property.2.2.symm⟩⟩
    have h0 : d ≠ 0 := fun h => hd (h ▸ dvd_zero _)
    simp [h0, hd]

private lemma finite_monic_with_constant (K : Type*) [Field K] [Finite K] {m : ℕ}
    (hm : 0 < m) (d : ℕ) : Finite (MonicWithConstant K m d) := by
  apply Finite.of_injective (fun p (i : Fin (d + 1)) => p.val.coeff i)
  intro p q h
  apply Subtype.ext
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  by_cases hi : i < d + 1
  · exact congrFun h ⟨i, hi⟩
  · have hp := Nat.le_mul_of_pos_left p.val.natDegree hm
    have hq := Nat.le_mul_of_pos_left q.val.natDegree hm
    rw [p.property.2.2] at hp
    rw [q.property.2.2] at hq
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

private lemma coeff_classFactor (c : ℚ) {m : ℕ} (hm : 0 < m) (d : ℕ) :
    coeff d (classFactor c m) =
      if d = 0 then 1 else if m ∣ d then (c - 1) * c ^ (d / m - 1) else 0 := by
  let g : Series := PowerSeries.mk fun n => if m ∣ n then c ^ (n / m) else 0
  have hdvd (n : ℕ) (hn : m ≤ n) : m ∣ n - m ↔ m ∣ n := by
    constructor
    · intro h
      simpa [Nat.sub_add_cancel hn] using Nat.dvd_add h (dvd_refl m)
    · exact fun h => Nat.dvd_sub h (dvd_refl m)
  have hdiv (n : ℕ) (hn : m ≤ n) : n / m = (n - m) / m + 1 := by
    conv_lhs => rw [← Nat.sub_add_cancel hn]
    rw [Nat.add_div_right _ hm]
  have hg : (1 - C c * X ^ m) * g = 1 := by
    ext n
    rw [sub_mul, one_mul, mul_assoc, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_one]
    by_cases hn : m ≤ n
    · simp only [g, coeff_mk, hn, ite_true, hdvd n hn, show n ≠ 0 by omega, ite_false]
      split_ifs
      · rw [hdiv n hn, pow_succ, mul_comm c, sub_self]
      · simp
    · obtain rfl | hpos := Nat.eq_zero_or_pos n
      · simp [g, hm.ne']
      · have hd : ¬ m ∣ n := fun h => hn (Nat.le_of_dvd hpos h)
        simp [g, hn, hd, hpos.ne']
  have hu : IsUnit (1 - C c * X ^ m : Series) := IsUnit.of_mul_eq_one _ hg
  unfold classFactor
  rw [hu.mul_left_cancel ((inverse_factor c hm).trans hg.symm), sub_mul, one_mul,
    map_sub, coeff_X_pow_mul']
  by_cases hn : m ≤ d
  · simp only [g, coeff_mk, hn, ite_true, hdvd d hn, show d ≠ 0 by omega, ite_false]
    split_ifs
    · rw [hdiv d hn, Nat.add_sub_cancel, pow_succ]
      ring
    · simp
  · obtain rfl | hpos := Nat.eq_zero_or_pos d
    · simp [g, hm.ne']
    · have hd : ¬ m ∣ d := fun h => hn (Nat.le_of_dvd hpos h)
      simp [g, hn, hd, hpos.ne']

private lemma coeff_class_product_eq_card_data (K : Type*) [Field K] [Fintype K] (N : ℕ) :
    coeff N (∏ m ∈ Ico 1 (N + 1), classFactor (Fintype.card K) m) =
      (Nat.card (ClassData K N) : ℚ) := by
  classical
  have hm (m : Ico 1 (N + 1)) : 0 < (m : ℕ) := (mem_Ico.mp m.property).1
  let (w : DegreeAllocation N) (m : Ico 1 (N + 1)) :
      Finite (MonicWithConstant K m (w.val m)) := finite_monic_with_constant K (hm m) _
  rw [coeff_prod, Nat.card_sigma, Nat.cast_sum, ← sum_attach]
  apply sum_congr rfl
  intro w _
  rw [Nat.card_pi, Nat.cast_prod, ← prod_attach]
  exact prod_congr rfl fun m _ =>
    (coeff_classFactor _ (hm m) _).trans (card_monic_with_constant K (hm m) _).symm

private abbrev Cyclic (p : K[X]) := K[X] ⧸ Ideal.span ({p} : Set K[X])

private abbrev PrimePoly (K : Type*) [Field K] :=
  {p : K[X] // p.Monic ∧ Irreducible p ∧ p.coeff 0 ≠ 0}

private abbrev Block (K : Type*) [Field K] := PrimePoly K × ℕ

private def blockWeight (b : Block K) : ℕ := b.1.val.natDegree * (b.2 + 1)

open Classical in
private abbrev BlockIndex (s : Multiset (Block K)) := ↥s.toEnumFinset

private noncomputable def blockAt (s : Multiset (Block K)) : BlockIndex s → Block K := by
  classical
  exact fun i => i.val.1

private def blockModulus (b : Block K) : K[X] := b.1.val ^ (b.2 + 1)

private abbrev BlockModule (s : Multiset (Block K)) :=
  ∀ i : BlockIndex s, Cyclic (blockModulus (blockAt s i))

private lemma block_sum (s : Multiset (Block K)) (f : Block K → ℕ) :
    (∑ i : BlockIndex s, f (blockAt s i)) = (s.map f).sum := by
  classical
  rw [Multiset.sum_map_eq_sum_toEnumFinset]
  exact Finset.sum_coe_sort s.toEnumFinset (fun i => f i.1)

private noncomputable def block_reindex {ι : Type*} [Fintype ι] (b : ι → Block K) :
    (∀ i, Cyclic (blockModulus (b i))) ≃ₗ[K[X]] BlockModule (univ.val.map b) := by
  classical
  let s : Multiset (Block K) := univ.val.map b
  have hcounts (a : Block K) :
      Nat.card {i // b i = a} = Nat.card {j // blockAt s j = a} := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
      Fintype.card_subtype]
    change (univ.filter fun i => b i = a).card =
      (univ.filter fun j : BlockIndex s => blockAt s j = a).card
    have h : (univ.filter fun i => b i = a).card = s.count a := by
      simp [s, Multiset.count_map, ← filter_val, eq_comm (a := a)]
    rw [h]
    symm
    change (univ.filter fun j : ↥s.toEnumFinset => j.val.1 = a).card = s.count a
    have hh := congrArg Finset.card (Multiset.toEnumFinset_filter_eq s a)
    rw [card_filter]
    change (∑ j : ↥s.toEnumFinset, (fun i : Block K × ℕ => if i.1 = a then 1 else 0) j.val) =
      s.count a
    refine (Finset.sum_coe_sort s.toEnumFinset (fun i => if i.1 = a then 1 else 0)).trans ?_
    simpa only [card_filter, sum_filter, card_product, card_singleton, card_range, one_mul] using hh
  let e (a : Block K) := Fintype.equivOfCardEq (by
    simpa only [Nat.card_eq_fintype_card] using hcounts a)
  let E := Equiv.ofFiberEquiv e
  let Q (j : BlockIndex s) := Cyclic (blockModulus (blockAt s j))
  let e' (i : ι) : Cyclic (blockModulus (b i)) ≃ₗ[K[X]] Q (E i) :=
    Submodule.quotEquivOfEq _ _ (congrArg (fun b : Block K =>
      (Ideal.span {blockModulus b} : Submodule K[X] K[X]))
        (Equiv.ofFiberEquiv_map e i).symm)
  exact (LinearEquiv.piCongrRight e').trans (LinearEquiv.piCongrLeft K[X] Q E)

private lemma blockModule_finrank (s : Multiset (Block K)) :
    Module.finrank K (BlockModule s) = (s.map blockWeight).sum := by
  let (i : BlockIndex s) : Module.Finite K (Cyclic (blockModulus (blockAt s i))) :=
    ((blockAt s i).1.property.1.pow _).finite_quotient
  rw [Module.finrank_pi_fintype]
  rw [← block_sum s blockWeight]
  apply sum_congr rfl
  intro i _
  change Module.finrank K (K[X] ⧸ Ideal.span {blockModulus (blockAt s i)}) = _
  rw [finrank_quotient_span_eq_natDegree, blockModulus, Polynomial.natDegree_pow]
  exact mul_comm _ _

private lemma isCoprime_of_monic_irreducible_ne {p q : K[X]}
    (hp : p.Monic) (hq : q.Monic) (hpi : Irreducible p) (hqi : Irreducible q) (hne : p ≠ q) :
    IsCoprime p q :=
  hpi.prime.coprime_iff_not_dvd.mpr fun hd =>
    hne (Polynomial.eq_of_monic_of_associated hp hq (hpi.associated_of_dvd hqi hd))

private abbrev ScalarRange (p : K[X]) (M : Type*) [AddCommGroup M] [Module K[X] M] :=
  LinearMap.range (LinearMap.lsmul K[X] M p)

private lemma mem_scalarRange {M : Type*} [AddCommGroup M] [Module K[X] M]
    (p : K[X]) (x : M) : x ∈ ScalarRange p M ↔ ∃ y : M, p • y = x := Iff.rfl

private lemma scalarRange_equiv {M N : Type*} [AddCommGroup M] [Module K[X] M]
    [AddCommGroup N] [Module K[X] N] (p : K[X]) (e : M ≃ₗ[K[X]] N) :
    (ScalarRange p M).map e.toLinearMap = ScalarRange p N := by
  ext x
  constructor
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨e y, (e.map_smul p y).symm⟩
  · rintro ⟨y, rfl⟩
    exact ⟨p • e.symm y, ⟨e.symm y, rfl⟩, by simp⟩

private lemma scalarRange_pi {ι : Type*} (M : ι → Type*) [∀ i, AddCommGroup (M i)]
    [∀ i, Module K[X] (M i)] (p : K[X]) :
    ScalarRange p (∀ i, M i) = Submodule.pi Set.univ (fun i => ScalarRange p (M i)) := by
  classical
  ext x
  simp only [mem_scalarRange, Submodule.mem_pi, Set.mem_univ, forall_const]
  constructor
  · rintro ⟨y, rfl⟩ i
    exact ⟨y i, rfl⟩
  · intro h
    choose y hy using h
    exact ⟨y, funext hy⟩

private lemma scalarRange_cyclic (p a : K[X]) :
    ScalarRange p (Cyclic a) =
      ((Ideal.span ({p} : Set K[X])).map
        (Ideal.Quotient.mk (Ideal.span {a}))).restrictScalars K[X] := by
  rw [Ideal.map_span, Set.image_singleton]
  ext x
  change x ∈ ScalarRange p (Cyclic a) ↔ x ∈ Ideal.span {Ideal.Quotient.mk (Ideal.span {a}) p}
  rw [mem_scalarRange, Ideal.mem_span_singleton']
  exact exists_congr fun y => by
    change Ideal.Quotient.mk (Ideal.span {a}) p * y = x ↔ _
    rw [mul_comm]

private noncomputable def cyclic_scalarQuot_equiv (p a : K[X]) :
    (Cyclic a ⧸ ScalarRange p (Cyclic a)) ≃ₗ[K[X]]
      K[X] ⧸ Ideal.span ({a, p} : Set K[X]) := by
  let I : Ideal K[X] := Ideal.span {a}
  let J : Ideal K[X] := Ideal.span {p}
  let J' := J.map (Ideal.Quotient.mk I)
  rw [scalarRange_cyclic, Ideal.span_insert]
  exact (Submodule.Quotient.restrictScalarsEquiv K[X] J').trans
    (DoubleQuot.quotQuotEquivQuotSupₐ K[X] I J).toLinearEquiv

open Classical in
private lemma span_prime_powers (p q : PrimePoly K) (a j : ℕ) :
    Ideal.span ({q.val ^ a, p.val ^ j} : Set K[X]) =
      Ideal.span ({if q = p then p.val ^ min a j else 1} : Set K[X]) := by
  classical
  by_cases h : q = p
  · subst q
    rw [ite_eq_left rfl, Ideal.span_insert]
    rcases le_total a j with haj | hja
    · rw [min_eq_left haj, sup_eq_left.mpr
        (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ haj))]
    · rw [min_eq_right hja, sup_eq_right.mpr
        (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ hja))]
  · rw [ite_eq_right h, Ideal.span_insert, Ideal.span_singleton_one]
    exact Ideal.isCoprime_iff_sup_eq.mp
      ((Ideal.isCoprime_span_singleton_iff _ _).mpr
        ((isCoprime_of_monic_irreducible_ne p.property.1 q.property.1 p.property.2.1
          q.property.2.1 (fun he => h (Subtype.ext he.symm))).symm.pow_left.pow_right))

open Classical in
private lemma scalarQuot_finrank (s : Multiset (Block K)) (p : PrimePoly K) (j : ℕ) :
    Module.finrank K (BlockModule s ⧸ ScalarRange (p.val ^ j) (BlockModule s)) =
      (s.map fun b => if b.1 = p then p.val.natDegree * min (b.2 + 1) j else 0).sum := by
  classical
  let a (i : BlockIndex s) := blockAt s i
  let f (i : BlockIndex s) : K[X] :=
    if (a i).1 = p then p.val ^ min ((a i).2 + 1) j else 1
  have hmonic (i : BlockIndex s) : (f i).Monic := by
    dsimp [f]
    split_ifs
    · exact p.property.1.pow _
    · exact Polynomial.monic_one
  let (i : BlockIndex s) : Module.Finite K (Cyclic (f i)) := (hmonic i).finite_quotient
  let e (i : BlockIndex s) :
      (Cyclic (blockModulus (a i)) ⧸ ScalarRange (p.val ^ j) (Cyclic (blockModulus (a i)))) ≃ₗ[K[X]]
        Cyclic (f i) :=
    (cyclic_scalarQuot_equiv _ _).trans (Submodule.quotEquivOfEq _ _
      (span_prime_powers p (a i).1 ((a i).2 + 1) j))
  let E : (BlockModule s ⧸ ScalarRange (p.val ^ j) (BlockModule s)) ≃ₗ[K[X]]
      (∀ i : BlockIndex s, Cyclic (f i)) :=
    (Submodule.quotEquivOfEq _ _ (scalarRange_pi _ _)).trans
      ((Submodule.quotientPi _).trans (LinearEquiv.piCongrRight e))
  rw [(E.restrictScalars K).finrank_eq, Module.finrank_pi_fintype, ← block_sum]
  apply sum_congr rfl
  intro i _
  change Module.finrank K (K[X] ⧸ Ideal.span {f i}) = _
  rw [finrank_quotient_span_eq_natDegree]
  by_cases h : (a i).1 = p <;> simp [f, a, h, Polynomial.natDegree_pow, mul_comm]

-- Second differences of the quotient dimensions recover the multiplicity of each block.
private lemma blockModule_unique (s t : Multiset (Block K))
    (e : BlockModule s ≃ₗ[K[X]] BlockModule t) : s = t := by
  classical
  apply Multiset.ext.mpr
  rintro ⟨p, k⟩
  let w (j : ℕ) (b : Block K) := if b.1 = p then min (b.2 + 1) j else 0
  have h (j : ℕ) : (s.map (w j)).sum = (t.map (w j)).sum := by
    have hh := ((Submodule.Quotient.equiv _ _ e
      (scalarRange_equiv (p.val ^ j) e)).restrictScalars K).finrank_eq
    rw [scalarQuot_finrank s p j, scalarQuot_finrank t p j] at hh
    have he (r : Multiset (Block K)) :
        (r.map fun b => if b.1 = p then p.val.natDegree * min (b.2 + 1) j else 0).sum =
          p.val.natDegree * (r.map (w j)).sum := by
      induction r using Multiset.induction with
      | empty => simp
      | cons b r ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons, ih, mul_add]
        by_cases hb : b.1 = p <;> simp [w, hb]
    rw [he s, he t] at hh
    exact Nat.eq_of_mul_eq_mul_left (Irreducible.natDegree_pos p.property.2.1) hh
  have hcount (r : Multiset (Block K)) :
      (r.map (w (k + 1))).sum + (r.map (w (k + 1))).sum =
        (r.map (w k)).sum + (r.map (w (k + 2))).sum + r.count (p, k) := by
    induction r using Multiset.induction with
    | empty => simp
    | cons b r ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.count_cons]
      have hb :
          w (k + 1) b + w (k + 1) b =
            w k b + w (k + 2) b + (if (p, k) = b then 1 else 0) := by
        rcases b with ⟨q, l⟩
        simp only [w, Prod.mk.injEq]
        by_cases hpq : q = p
        · subst q
          simp only [ite_true, true_and]
          split_ifs <;> omega
        · simp [hpq, Ne.symm hpq]
      omega
  have hs := hcount s
  rw [h k, h (k + 1), h (k + 2)] at hs
  have ht := hcount t
  omega

private abbrev Aut (K : Type*) [Field K] (N : ℕ) :=
  (Fin N → K) ≃ₗ[K] (Fin N → K)

private abbrev PolyModule {N : ℕ} (A : Aut K N) :=
  Module.AEval' A.toLinearMap

private lemma isConj_iff_module_equiv {N : ℕ} (A B : Aut K N) :
    IsConj A B ↔ Nonempty (PolyModule A ≃ₗ[K[X]] PolyModule B) := by
  constructor
  · rintro ⟨g, hg⟩
    let G : Aut K N := g.val
    have hG (x : Fin N → K) : G (A x) = B (G x) := by
      exact congrArg (fun T : Aut K N => T x) hg.eq
    let e := (G.trans (Module.AEval'.of B.toLinearMap))
    exact ⟨LinearEquiv.ofAEval A.toLinearMap e fun x => by
      change Module.AEval'.of B.toLinearMap (G (A x)) =
        (Polynomial.X : K[X]) • Module.AEval'.of B.toLinearMap (G x)
      rw [hG, Module.AEval'.X_smul_of]
      rfl⟩
  · rintro ⟨e⟩
    let G : Aut K N :=
      (Module.AEval'.of A.toLinearMap).trans
        ((e.restrictScalars K).trans (Module.AEval'.of B.toLinearMap).symm)
    refine ⟨⟨G, G⁻¹, mul_inv_cancel G, inv_mul_cancel G⟩, ?_⟩
    change G * A = B * G
    ext x i
    change G (A.toLinearMap x) i = B.toLinearMap (G x) i
    have h := e.map_smul (Polynomial.X : K[X]) (Module.AEval'.of A.toLinearMap x)
    rw [Module.AEval'.X_smul_of] at h
    simpa only [G, LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply,
      Module.AEval.of_symm_X_smul, Module.End.smul_def] using
      congrArg (fun z => (Module.AEval'.of B.toLinearMap).symm z i) h

private lemma x_smul_bijective {N : ℕ} (A : Aut K N) :
    Function.Bijective (fun x : PolyModule A => (Polynomial.X : K[X]) • x) := by
  let e := Module.AEval'.of A.toLinearMap
  convert (e.bijective.comp A.bijective).comp e.symm.bijective using 1
  funext x
  obtain ⟨y, rfl⟩ := e.surjective x
  simp [e, Module.AEval'.X_smul_of]

private lemma coeff_ne_zero_of_x_smul_surjective {p : K[X]} {e : ℕ} (he : e ≠ 0)
    (h : Function.Surjective (fun x : Cyclic (p ^ e) => (Polynomial.X : K[X]) • x)) :
    p.coeff 0 ≠ 0 := by
  intro hp
  let π := Ideal.Quotient.mk (Ideal.span ({p ^ e} : Set K[X]))
  obtain ⟨a, ha⟩ := h 1
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
  have hb : π ((Polynomial.X : K[X]) * b - 1) = 0 := by
    rw [map_sub, map_one, sub_eq_zero]
    exact ha
  have hd : p ^ e ∣ (Polynomial.X : K[X]) * b - 1 :=
    (Ideal.Quotient.eq_zero_iff_dvd _ _).mp hb
  have hx : (Polynomial.X : K[X]) ∣ (Polynomial.X : K[X]) * b - 1 :=
    (Polynomial.X_dvd_iff.mpr hp).trans ((dvd_pow_self p he).trans hd)
  simp [Polynomial.X_dvd_iff, Polynomial.mul_coeff_zero] at hx

private lemma x_smul_bijective_cyclic {p : K[X]} (hp : p.coeff 0 ≠ 0) :
    Function.Bijective (fun x : Cyclic p => (Polynomial.X : K[X]) • x) := by
  let π := Ideal.Quotient.mk (Ideal.span ({p} : Set K[X]))
  obtain ⟨u, v, huv⟩ := (Polynomial.prime_X.coprime_iff_not_dvd.mpr
    (mt Polynomial.X_dvd_iff.mp hp) : IsCoprime (Polynomial.X : K[X]) p)
  have hu : π u * π Polynomial.X = 1 := by
    have hpπ : π p = 0 := (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr (dvd_refl _)
    simpa only [map_add, map_mul, map_one, hpπ, mul_zero, add_zero] using congrArg π huv
  change Function.Bijective (fun x : Cyclic p => π Polynomial.X * x)
  exact ⟨fun x y h => by simpa [← mul_assoc, hu] using congrArg (π u * ·) h,
    fun x => ⟨π u * x, by
      change π Polynomial.X * (π u * x) = x
      rw [← mul_assoc, mul_comm (π Polynomial.X), hu, one_mul]⟩⟩

private lemma polyModule_exists_blocks {N : ℕ} (A : Aut K N) :
    ∃ s : Multiset (Block K), Nonempty (PolyModule A ≃ₗ[K[X]] BlockModule s) := by
  classical
  obtain ⟨ι, _, p, hp, e, ⟨D⟩⟩ := Module.equiv_directSum_of_isTorsion
    (Module.AEval.isTorsion_of_finiteDimensional K (Fin N → K) A.toLinearMap)
  let E : PolyModule A ≃ₗ[K[X]] (∀ i : ι, Cyclic (p i ^ e i)) :=
    D.trans (DirectSum.linearEquivFunOnFintype K[X] ι _)
  have hsurj (i : ι) :
      Function.Surjective (fun x : Cyclic (p i ^ e i) => (Polynomial.X : K[X]) • x) := by
    intro x
    obtain ⟨y, hy⟩ := (x_smul_bijective A).2 (E.symm (Pi.single i x))
    have h := congrArg (fun z => E z i) hy
    rw [E.map_smul] at h
    exact ⟨E y i, by simpa using h⟩
  let J := {i : ι // e i ≠ 0}
  let b (i : J) : Block K :=
    let p' := normalize (p i)
    ⟨⟨p', Polynomial.monic_normalize (hp i).ne_zero, (associated_normalize _).irreducible
      (hp i), by
        have h0 := coeff_ne_zero_of_x_smul_surjective i.property (hsurj i)
        intro h
        exact h0 (Polynomial.X_dvd_iff.mp
          ((Polynomial.X_dvd_iff.mpr h).trans (associated_normalize (p i)).symm.dvd))⟩,
      e i - 1⟩
  let L : (∀ i : ι, Cyclic (p i ^ e i)) →ₗ[K[X]] (∀ i : J, Cyclic (p i ^ e i)) :=
    LinearMap.pi fun i : J => LinearMap.proj (i : ι)
  have hzero (i : ι) (h : e i = 0) (x : Cyclic (p i ^ e i)) : x = 0 := by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    apply (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr
    simp [h]
  let E' := LinearEquiv.ofBijective L ⟨fun x y h => by
    funext i
    by_cases hi : e i = 0
    · rw [hzero i hi (x i), hzero i hi (y i)]
    · exact congrFun h ⟨i, hi⟩,
    fun x => ⟨fun i => if hi : e i ≠ 0 then x ⟨i, hi⟩ else 0, by
      funext i
      change (if hi : e i.val ≠ 0 then x ⟨i.val, hi⟩ else 0) = x i
      rw [dite_eq_left i.property]⟩⟩
  let E'' : (∀ i : J, Cyclic (p i ^ e i)) ≃ₗ[K[X]]
      (∀ i : J, Cyclic (blockModulus (b i))) :=
    LinearEquiv.piCongrRight fun i => Submodule.quotEquivOfEq _ _ (by
      apply Ideal.span_singleton_eq_span_singleton.mpr
      change Associated (p i ^ e i) (normalize (p i) ^ (e i - 1 + 1))
      rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero i.property)]
      exact (associated_normalize (p i)).pow_pow)
  exact ⟨univ.val.map b, ⟨E.trans (E'.trans (E''.trans (block_reindex b)))⟩⟩

private lemma blocks_realized (s : Multiset (Block K)) (N : ℕ)
    (hs : (s.map blockWeight).sum = N) :
    ∃ A : Aut K N, Nonempty (PolyModule A ≃ₗ[K[X]] BlockModule s) := by
  classical
  let (i : BlockIndex s) : Module.Finite K (Cyclic (blockModulus (blockAt s i))) :=
    ((blockAt s i).1.property.1.pow _).finite_quotient
  let E : (Fin N → K) ≃ₗ[K] BlockModule s :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun, blockModule_finrank, hs])
  let T := Algebra.lsmul K K (BlockModule s) (Polynomial.X : K[X])
  have hT : Function.Bijective T := by
    have h (i : BlockIndex s) := x_smul_bijective_cyclic
      (p := blockModulus (blockAt s i)) (by
        rw [blockModulus, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow,
          ← Polynomial.coeff_zero_eq_eval_zero]
        exact pow_ne_zero _ (blockAt s i).1.property.2.2)
    exact ⟨fun x y he => funext fun i => (h i).1 (congrFun he i),
      fun x => by
        choose y hy using fun i => (h i).2 (x i)
        exact ⟨y, funext hy⟩⟩
  let A := E.trans ((LinearEquiv.ofBijective T hT).trans E.symm)
  exact ⟨A, ⟨LinearEquiv.ofAEval A.toLinearMap E fun x => by
    change E (E.symm (T (E x))) = T (E x)
    exact E.apply_symm_apply _⟩⟩

private abbrev BlockData (K : Type*) [Field K] (N : ℕ) :=
  {s : Multiset (Block K) // (s.map blockWeight).sum = N}

private noncomputable def blocksEquivConj (K : Type*) [Field K] (N : ℕ) :
    ConjClasses (Aut K N) ≃ BlockData K N := by
  classical
  let s (A : Aut K N) : Multiset (Block K) := (polyModule_exists_blocks A).choose
  let E (A : Aut K N) : PolyModule A ≃ₗ[K[X]] BlockModule (s A) :=
    (polyModule_exists_blocks A).choose_spec.some
  let data (A : Aut K N) : BlockData K N := ⟨s A, by
    rw [← blockModule_finrank, ← ((Module.AEval'.of A.toLinearMap).trans
      ((E A).restrictScalars K)).finrank_eq, Module.finrank_fin_fun]⟩
  let f : ConjClasses (Aut K N) → BlockData K N :=
    Quotient.lift data fun A B h => Subtype.ext (blockModule_unique _ _
      ((E A).symm.trans (((isConj_iff_module_equiv A B).mp h).some.trans (E B))))
  apply Equiv.ofBijective f
  constructor
  · intro a b hab
    obtain ⟨A, rfl⟩ := ConjClasses.mk_surjective a
    obtain ⟨B, rfl⟩ := ConjClasses.mk_surjective b
    have h : s A = s B := congrArg Subtype.val hab
    exact ConjClasses.mk_eq_mk_iff_isConj.mpr ((isConj_iff_module_equiv A B).mpr
      ⟨(E A).trans (h ▸ (E B).symm)⟩)
  · intro t
    obtain ⟨A, ⟨E'⟩⟩ := blocks_realized t.val N t.property
    exact ⟨ConjClasses.mk A, Subtype.ext (blockModule_unique _ _ ((E A).symm.trans E'))⟩

-- Group the irreducible factors by block exponent, retaining their multiplicities.
private def blockSlice (k : ℕ) : Multiset (Block K) →+ Multiset (PrimePoly K) where
  toFun s := (s.filter fun b => b.2 = k).map Prod.fst
  map_zero' := by simp
  map_add' s t := by simp

open Classical in
private lemma blockSlice_count (s : Multiset (Block K)) (p : PrimePoly K) (k : ℕ) :
    (blockSlice k s).count p = s.count (p, k) := by
  induction s using Multiset.induction with
  | empty => simp
  | cons b s ih =>
    rcases b with ⟨q, l⟩
    change Multiset.count p (Multiset.map Prod.fst (((q, l) ::ₘ s).filter (fun a => a.2 = k))) =
      Multiset.count (p, k) ((q, l) ::ₘ s)
    change Multiset.count p ((s.filter fun a => a.2 = k).map Prod.fst) =
      Multiset.count (p, k) s at ih
    by_cases h : l = k
    · subst l
      simp [Multiset.count_cons, ih]
    · simp [Ne.symm h, h, ih]

private noncomputable def packSlice (s : Multiset (PrimePoly K)) : K[X] :=
  (s.map Subtype.val).prod

private lemma packSlice_monic (s : Multiset (PrimePoly K)) : (packSlice s).Monic := by
  apply Polynomial.monic_multiset_prod_of_monic
  exact fun p _ => p.property.1

private lemma packSlice_coeff_ne_zero (s : Multiset (PrimePoly K)) :
    (packSlice s).coeff 0 ≠ 0 := by
  rw [packSlice, Polynomial.coeff_zero_multiset_prod, Multiset.map_map]
  apply Multiset.prod_ne_zero
  simp only [Multiset.mem_map, not_exists, not_and]
  exact fun p _ h => p.property.2.2 h

private lemma packSlice_natDegree (s : Multiset (PrimePoly K)) :
    (packSlice s).natDegree = (s.map fun p => p.val.natDegree).sum := by
  rw [packSlice, Polynomial.natDegree_multiset_prod_of_monic, Multiset.map_map]
  · rfl
  · intro p hp
    obtain ⟨q, _, rfl⟩ := Multiset.mem_map.mp hp
    exact q.property.1

private lemma packSlice_injective : Function.Injective (packSlice (K := K)) := by
  classical
  intro s t h
  apply Multiset.map_injective Subtype.val_injective
  have hh (u : Multiset (PrimePoly K)) :
      UniqueFactorizationMonoid.normalizedFactors (packSlice u) = u.map Subtype.val := by
    rw [packSlice, UniqueFactorizationMonoid.normalizedFactors_prod_eq, Multiset.map_map]
    · exact Multiset.map_congr rfl (fun p _ => p.property.1.normalize_eq_self)
    · simp only [Multiset.mem_map, forall_exists_index, and_imp]
      rintro _ p _ rfl
      exact p.property.2.1
  rw [← hh s, ← hh t, h]

private lemma block_exponent_lt (s : BlockData K N) {b : Block K} (hb : b ∈ s.val) :
    b.2 < N := by
  have hn : blockWeight b ≤ N := by
    rw [← s.property]
    exact Multiset.le_sum_of_mem (Multiset.mem_map_of_mem blockWeight hb)
  have h := Nat.le_mul_of_pos_left (b.2 + 1)
    (Irreducible.natDegree_pos b.1.property.2.1)
  exact Nat.lt_of_succ_le (h.trans hn)

private lemma weight_sum_slices (s : Multiset (Block K)) (N : ℕ)
    (hs : ∀ b ∈ s, b.2 < N) :
    (∑ m ∈ Ico 1 (N + 1), m * (packSlice (blockSlice (m - 1) s)).natDegree) =
      (s.map blockWeight).sum := by
  induction s using Multiset.induction with
  | empty => simp [packSlice]
  | cons b s ih =>
    have hb : b.2 + 1 ∈ Ico 1 (N + 1) := mem_Ico.mpr
      ⟨Nat.succ_pos _, Nat.succ_lt_succ (hs b (Multiset.mem_cons_self _ _))⟩
    specialize ih (fun a ha => hs a (Multiset.mem_cons_of_mem ha))
    have hstep (m : ℕ) :
        m * (packSlice (blockSlice (m - 1) (b ::ₘ s))).natDegree =
          m * (packSlice (blockSlice (m - 1) s)).natDegree +
            (if b.2 = m - 1 then m * b.1.val.natDegree else 0) := by
      simp only [packSlice_natDegree]
      change m * ((((b ::ₘ s).filter (fun a => a.2 = m - 1)).map Prod.fst).map
        (fun a : PrimePoly K => a.val.natDegree)).sum =
          m * (((s.filter (fun a => a.2 = m - 1)).map Prod.fst).map
            (fun a : PrimePoly K => a.val.natDegree)).sum +
            (if b.2 = m - 1 then m * b.1.val.natDegree else 0)
      by_cases h : b.2 = m - 1 <;>
        simp [h, mul_add, add_comm]
    simp_rw [hstep]
    rw [sum_add_distrib, ih, sum_eq_single_of_mem (b.2 + 1) hb]
    · simp [blockWeight, mul_comm, add_comm]
    · intro m hm hn
      exact ite_eq_right (by have := (mem_Ico.mp hm).1; omega)

private noncomputable def packBlocks (s : BlockData K N) : ClassData K N := by
  let f (m : ℕ) := packSlice (blockSlice (m - 1) s.val)
  let w := Finsupp.onFinset (Ico 1 (N + 1))
    (fun m => if m ∈ Ico 1 (N + 1) then m * (f m).natDegree else 0) (by
      intro m hm
      by_contra hn
      exact hm (ite_eq_right hn))
  have hw (m : ℕ) (hm : m ∈ Ico 1 (N + 1)) : w m = m * (f m).natDegree := by
    rw [Finsupp.onFinset_apply, ite_eq_left hm]
  refine ⟨⟨w, mem_finsuppAntidiag.mpr ⟨?_, Finsupp.support_onFinset_subset⟩⟩,
    fun m => ⟨f m, packSlice_monic _, packSlice_coeff_ne_zero _, (hw m m.property).symm⟩⟩
  refine (sum_congr rfl hw).trans ?_
  exact (weight_sum_slices s.val N (fun _ => block_exponent_lt s)).trans s.property

private lemma packBlocks_injective : Function.Injective (packBlocks (K := K) (N := N)) := by
  classical
  intro s t h
  apply Subtype.ext
  apply Multiset.ext.mpr
  rintro ⟨p, k⟩
  by_cases hk : k < N
  · let m : Ico 1 (N + 1) := ⟨k + 1, mem_Ico.mpr ⟨Nat.succ_pos _, Nat.succ_lt_succ hk⟩⟩
    have he := congrArg (fun a : ClassData K N => (a.2 m).val) h
    change packSlice (blockSlice (k + 1 - 1) s.val) =
      packSlice (blockSlice (k + 1 - 1) t.val) at he
    have hslice := packSlice_injective he
    simp only [Nat.add_sub_cancel] at hslice
    rw [← blockSlice_count, ← blockSlice_count, hslice]
  · have hs : (p, k) ∉ s.val := fun hm => hk (block_exponent_lt s hm)
    have ht : (p, k) ∉ t.val := fun hm => hk (block_exponent_lt t hm)
    simp [Multiset.count_eq_zero_of_notMem, hs, ht]

open Classical in
private noncomputable def primeFactors {p : K[X]} (hp : p.Monic) (h0 : p.coeff 0 ≠ 0) :
    Multiset (PrimePoly K) :=
  (UniqueFactorizationMonoid.normalizedFactors p).attach.map fun q =>
    have h := (UniqueFactorizationMonoid.mem_normalizedFactors_iff' hp.ne_zero).mp q.property
    ⟨q.val, (Polynomial.normalize_eq_self_iff_monic h.1.ne_zero).mp h.2.1, h.1,
      fun hz => h0 (Polynomial.X_dvd_iff.mp ((Polynomial.X_dvd_iff.mpr hz).trans h.2.2))⟩

private lemma packSlice_primeFactors {p : K[X]} (hp : p.Monic) (h0 : p.coeff 0 ≠ 0) :
    packSlice (primeFactors hp h0) = p := by
  classical
  rw [packSlice, primeFactors, Multiset.map_map]
  have hmap :
      ((UniqueFactorizationMonoid.normalizedFactors p).attach.map
        (fun q => q.val)) = UniqueFactorizationMonoid.normalizedFactors p :=
    Multiset.attach_map_val _
  change ((UniqueFactorizationMonoid.normalizedFactors p).attach.map
    (fun q => q.val)).prod = p
  rw [hmap, UniqueFactorizationMonoid.prod_normalizedFactors_eq hp.ne_zero, hp.normalize_eq_self]

private noncomputable def unpackBlocks (x : ClassData K N) : Multiset (Block K) :=
  ∑ m : Ico 1 (N + 1), (primeFactors (x.2 m).property.1 (x.2 m).property.2.1).map
    (fun p => (p, m.val - 1))

private lemma unpackBlocks_slice (x : ClassData K N) (m : Ico 1 (N + 1)) :
    blockSlice (m.val - 1) (unpackBlocks x) =
      primeFactors (x.2 m).property.1 (x.2 m).property.2.1 := by
  rw [unpackBlocks, map_sum, Fintype.sum_eq_single m]
  · change Multiset.map Prod.fst (Multiset.filter _ (Multiset.map _ _)) = _
    simp [Multiset.filter_map, Multiset.map_map]
  · intro n hn
    have hne : n.val - 1 ≠ m.val - 1 := by
      have h₁ := (mem_Ico.mp n.property).1
      have h₂ := (mem_Ico.mp m.property).1
      exact fun h => hn (Subtype.ext (by omega))
    change Multiset.map Prod.fst (Multiset.filter _ (Multiset.map _ _)) = _
    simp [Multiset.filter_map, hne]

private lemma classData_eq_of_polys_eq {x y : ClassData K N}
    (h : ∀ m, (x.2 m).val = (y.2 m).val) : x = y := by
  obtain ⟨w, f⟩ := x
  obtain ⟨v, g⟩ := y
  have he : w = v := by
    apply Subtype.ext
    ext m
    by_cases hm : m ∈ Ico 1 (N + 1)
    · let i : Ico 1 (N + 1) := ⟨m, hm⟩
      exact (f i).property.2.2.symm.trans
        ((congrArg (fun p : K[X] => m * p.natDegree) (h i)).trans (g i).property.2.2)
    · have hh (a : DegreeAllocation N) : a.val m = 0 := by
        apply Finsupp.notMem_support_iff.mp
        exact fun ha => hm ((mem_finsuppAntidiag.mp a.property).2 ha)
      exact (hh w).trans (hh v).symm
  subst v
  congr
  exact funext fun m => Subtype.ext (h m)

private lemma packBlocks_surjective : Function.Surjective (packBlocks (K := K) (N := N)) := by
  intro x
  let s := unpackBlocks x
  have hbound (b : Block K) (hb : b ∈ s) : b.2 < N := by
    change b ∈ ∑ m : Ico 1 (N + 1), (primeFactors (x.2 m).property.1
      (x.2 m).property.2.1).map (fun p => (p, m.val - 1)) at hb
    obtain ⟨m, _, hm⟩ := Multiset.mem_sum.mp hb
    obtain ⟨p, _, hp⟩ := Multiset.mem_map.mp hm
    rw [← hp]
    have hh := (mem_Ico.mp m.property).2
    change m.val - 1 < N
    have hlo := (mem_Ico.mp m.property).1
    omega
  have hweight : (s.map blockWeight).sum = N := by
    rw [← weight_sum_slices s N hbound]
    refine (sum_congr rfl (fun m hm => ?_)).trans (mem_finsuppAntidiag.mp x.1.property).1
    have h := unpackBlocks_slice x ⟨m, hm⟩
    change blockSlice (m - 1) s = _ at h
    rw [h, packSlice_primeFactors]
    exact (x.2 ⟨m, hm⟩).property.2.2
  refine ⟨⟨s, hweight⟩, classData_eq_of_polys_eq fun m => ?_⟩
  change packSlice (blockSlice (m.val - 1) s) = _
  exact (congrArg packSlice (unpackBlocks_slice x m)).trans (packSlice_primeFactors _ _)

private def conjClassesCongr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    ConjClasses G ≃ ConjClasses H where
  toFun := ConjClasses.map e.toMonoidHom
  invFun := ConjClasses.map e.symm.toMonoidHom
  left_inv x := by
    obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective x
    exact congrArg ConjClasses.mk (e.symm_apply_apply g)
  right_inv x := by
    obtain ⟨h, rfl⟩ := ConjClasses.mk_surjective x
    exact congrArg ConjClasses.mk (e.apply_symm_apply h)

private lemma coeff_gl_class_product (K : Type*) [Field K] [Fintype K] (N : ℕ) :
    coeff N (∏ m ∈ Ico 1 (N + 1), classFactor (Fintype.card K) m) =
      (Nat.card (ConjClasses (GL (Fin N) K)) : ℚ) := by
  let e : GL (Fin N) K ≃* Aut K N :=
    Matrix.GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv _ _)
  let E := (conjClassesCongr e).trans ((blocksEquivConj K N).trans
    (Equiv.ofBijective packBlocks ⟨packBlocks_injective, packBlocks_surjective⟩))
  rw [coeff_class_product_eq_card_data, Nat.card_congr E]

end

end Helpers

/-- **Class numbers of finite general linear groups via OOZ-qMZVs.** Let $K$ be a finite field
with $c$ elements and, for $n \ge 0$, let $a_{n,K}$ be the number of conjugacy classes of
$\mathrm{GL}_n(K)$, so that $a_{0,K} = 1$ because $\mathrm{GL}_0(K)$ is the trivial group. Write
$\{1\}^r$ for the index consisting of $r$ ones and $\zeta_q^{\mathrm{OOZ}}$ for the
Ohno–Okuda–Zudilin qMZV. Then for all natural numbers $N \le R$, $a_{N,K}$ equals the coefficient
of $q^N$ in $\sum_{r=0}^{R} (c - 1)^r \zeta_q^{\mathrm{OOZ}}(\{1\}^r)$.

Since the summands with $r > N$ have no $q^N$ term, this is the identity of formal power series
$\sum_{n \ge 0} a_{n,K} q^n = \sum_{r \ge 0} (c - 1)^r \zeta_q^{\mathrm{OOZ}}(\{1\}^r)$.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024),
Article A6, Theorem 20 (`integers-2024-A6-thm-20`). -/
public theorem card_conjClasses_GL_eq_coeff_sum_oozQMZV (K : Type*) [Field K]
    [Fintype K] (N R : ℕ) (hR : N ≤ R) :
    (Nat.card (ConjClasses (GL (Fin N) K)) : ℚ) =
      ∑ r ∈ Finset.range (R + 1),
        ((Fintype.card K : ℚ) - 1) ^ r * coeff N (oozQMZV (List.replicate r 1))
    := by
  rw [← coeff_gl_class_product K N, coeff_gl_class_product_eq_sum_ooz _ N R hR]


end

end MetaMathlibExt
