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

import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# Coefficients of qMZVs in Stanley coordinates

The theorem `exists_mvPolynomial_coeff_qMZV_eq_sum_stanleyPartitions` expresses qMZV
coefficients as sums of polynomial evaluations over partitions.
-/

open PowerSeries Finset

namespace MetaMathlibExt

@[expose] public section

section Helpers

private noncomputable def letter (k : ℕ) (Q : Polynomial ℚ) (m : ℕ) : ℚ⟦X⟧ :=
  Polynomial.aeval (X ^ m : ℚ⟦X⟧) Q * ((1 - X ^ m)⁻¹) ^ k

private theorem letter_expand (k : ℕ) (Q : Polynomial ℚ) {m : ℕ} (hm : m ≠ 0) :
    letter k Q m = expand m hm (letter k Q 1) := by
  have hInv : expand m hm ((1 - X : ℚ⟦X⟧)⁻¹) = (1 - X ^ m)⁻¹ := by
    apply Eq.symm
    apply (inv_eq_iff_mul_eq_one (by simp [hm])).2
    have he := congrArg (expand m hm)
      (PowerSeries.inv_mul_cancel (1 - (X : ℚ⟦X⟧)) (by simp))
    simpa only [map_mul, map_sub, map_one, PowerSeries.expand_X] using he
  simp only [letter, pow_one, map_mul, map_pow, hInv]
  rw [← Polynomial.aeval_algHom_apply, PowerSeries.expand_X]

private theorem inv_pow_eq (r : ℕ) :
    ((1 - X : ℚ⟦X⟧)⁻¹) ^ (r + 1) = mk (fun n => ((r + n).choose r : ℚ)) := by
  have h := PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one ℚ r
  calc
    _ = (((1 - X)⁻¹) ^ (r + 1)) *
        (mk (fun n => ((r + n).choose r : ℚ)) * (1 - X) ^ (r + 1)) := by rw [h, mul_one]
    _ = _ := by
      rw [mul_left_comm, ← mul_pow, PowerSeries.inv_mul_cancel _ (by simp), one_pow, mul_one]

-- The degree bound keeps the upper binomial argument nonnegative at positive exponents.
private noncomputable def binomShift (r a : ℕ) : Polynomial ℚ :=
  Polynomial.C ((r.factorial : ℚ)⁻¹) *
    ∏ i ∈ range r, (Polynomial.X + Polynomial.C ((r : ℚ) - a - i))

private theorem binomShift_eval (r a n : ℕ) (ha : a ≤ r + 1) (hn : 0 < n) :
    (binomShift r a).eval (n : ℚ) = if a ≤ n then (((r + n - a).choose r : ℕ) : ℚ) else 0 := by
  have hnat : a ≤ r + n := by omega
  have hx : ((r + n - a : ℕ) : ℚ) = r + n - a := by
    push_cast [Nat.cast_sub hnat]
    rfl
  have hprod : (∏ i ∈ range r, ((n : ℚ) + ((r : ℚ) - a - i))) =
      ((r + n - a).descFactorial r : ℚ) := by
    by_cases h : r ≤ r + n - a
    · rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      apply Finset.prod_congr rfl
      intro i hi
      rw [Nat.cast_sub (by have := mem_range.mp hi; omega), hx]
      ring
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero]
      apply Finset.prod_eq_zero (mem_range.mpr (show r + n - a < r by omega))
      rw [hx]
      ring
  simp only [binomShift, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
    Polynomial.eval_add, Polynomial.eval_X, hprod, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul, inv_mul_cancel_left₀ (by positivity : (r.factorial : ℚ) ≠ 0)]
  split
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

private theorem letter_polynomial (k : ℕ) (Q : Polynomial ℚ) (hQ : Q.natDegree ≤ k) :
    ∃ P : Polynomial ℚ, ∀ n : ℕ, 0 < n → coeff n (letter k Q 1) = P.eval (n : ℚ) := by
  cases k with
  | zero =>
    refine ⟨0, fun n hn => ?_⟩
    rw [Polynomial.eq_C_of_natDegree_le_zero hQ]
    simpa [letter] using (coeff_C n (Q.coeff 0)).trans (ite_eq_right hn.ne')
  | succ r =>
    refine ⟨∑ a ∈ range (r + 2), Polynomial.C (Q.coeff a) * binomShift r a, fun n hn => ?_⟩
    have hsum : ∑ a ∈ range (r + 2), Polynomial.C (Q.coeff a) * Polynomial.X ^ a = Q :=
      Polynomial.as_sum_range_C_mul_X_pow' Q (by omega) |>.symm
    simp only [letter, pow_one]
    rw [inv_pow_eq]
    conv_lhs => rw [← hsum]
    simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      Finset.sum_mul, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
    apply Finset.sum_congr rfl
    intro a ha
    rw [mul_assoc, PowerSeries.algebraMap_apply, coeff_C_mul, coeff_X_pow_mul',
      binomShift_eval r a n (by have := mem_range.mp ha; omega) hn]
    split_ifs
    · simp only [coeff_mk]
      rw [show r + (n - a) = r + n - a by omega]
      simp
    · simp

private theorem letter_constant (k : ℕ) (Q : Polynomial ℚ) :
    coeff 0 (letter k Q 1) = Q.coeff 0 := by
  rw [coeff_zero_eq_constantCoeff_apply]
  simp only [letter, pow_one, map_mul, map_pow, constantCoeff_inv, map_sub,
    map_one, constantCoeff_X, sub_zero, inv_one, one_pow, mul_one, Polynomial.aeval_def,
    Polynomial.hom_eval₂]
  rw [show constantCoeff.comp (algebraMap ℚ ℚ⟦X⟧) = RingHom.id ℚ by
    ext x
    simp]
  exact (Polynomial.coeff_zero_eq_eval_zero (p := Q)).symm

private noncomputable def positivePart (P : Polynomial ℚ) (m : ℕ) : ℚ⟦X⟧ :=
  mk fun j => if 0 < j ∧ m ∣ j then P.eval ((j / m : ℕ) : ℚ) else 0

private theorem letter_eq (k : ℕ) (Q P : Polynomial ℚ)
    (hP : ∀ n : ℕ, 0 < n → coeff n (letter k Q 1) = P.eval (n : ℚ)) {m : ℕ} (hm : 0 < m) :
    letter k Q m = C (Q.coeff 0) + positivePart P m := by
  rw [letter_expand k Q hm.ne']
  ext j
  rw [coeff_expand, map_add, coeff_C, positivePart, coeff_mk]
  by_cases hj : j = 0
  · subst j
    simp [letter_constant]
  · by_cases hd : m ∣ j
    · obtain ⟨l, hl⟩ := hd
      have hl₀ : 0 < l := Nat.pos_of_ne_zero (by rintro rfl; simp_all)
      simp [hl, hm.ne', hl₀.ne', hP l hl₀]
    · simp [hj, hd]

private abbrev Parts (s : ℕ) := (Fin s → ℕ) × (Fin s → ℕ)

private abbrev PartPoly (s : ℕ) := MvPolynomial (Fin s ⊕ Fin s) ℚ

private def coords {s : ℕ} (p : Parts s) : Fin s ⊕ Fin s → ℚ :=
  Sum.elim (fun j => p.1 j) fun j => p.2 j

private def top {s : ℕ} (p : Parts s) : ℕ :=
  if h : 0 < s then p.1 ⟨0, h⟩ else 0

private def bounded (s M N : ℕ) : Finset (Parts s) :=
  (stanleyPartitions s N).filter fun p => top p < M

private def prepend {s : ℕ} (m n : ℕ) (p : Parts s) : Parts (s + 1) :=
  (Fin.cons m p.1, Fin.cons n p.2)

private def remove {s : ℕ} (p : Parts (s + 1)) : Parts s :=
  (Fin.tail p.1, Fin.tail p.2)

private theorem mem_bounded_prepend {s M N m n : ℕ} {p : Parts s} :
    prepend m n p ∈ bounded (s + 1) M N ↔
      m < M ∧ 0 < n ∧ m * n ≤ N ∧ p ∈ bounded s m (N - m * n) := by
  rw [bounded, bounded, mem_filter, mem_filter, mem_stanleyPartitions, mem_stanleyPartitions]
  simp only [prepend, top, Nat.zero_lt_succ,
    dite_true, Fin.cons_zero, Fin.sum_univ_succ, Fin.cons_succ]
  constructor
  · rintro ⟨⟨hanti, hm, hn, hw⟩, hM⟩
    refine ⟨hM, hn 0, by omega, ⟨⟨?_, fun j => hm j.succ, fun j => hn j.succ,
      by omega⟩, ?_⟩⟩
    · exact fun i j hij => hanti i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij)
    · split
      · next hs => exact hanti 0 (Fin.succ ⟨0, hs⟩) (Fin.succ_pos _)
      · exact hm 0
  · rintro ⟨hM, hn, hw, ⟨⟨hanti, hm, hp, hsum⟩, htop⟩⟩
    have hm₀ : 0 < m := by
      split at htop
      · next hs => exact (hm ⟨0, hs⟩).trans htop
      · exact htop
    refine ⟨⟨?_, Fin.cases hm₀ hm, Fin.cases hn hp, by omega⟩, hM⟩
    intro i j
    refine Fin.cases ?_ (fun i' => ?_) i
    · refine Fin.cases (fun h => (lt_irrefl _ h).elim) (fun j' _ => ?_) j
      simp only [Fin.cons_zero, Fin.cons_succ]
      let j₀ : Fin s := ⟨0, Nat.zero_lt_of_lt j'.isLt⟩
      have h0 : p.1 j₀ < m := by
        simpa [j₀, Nat.zero_lt_of_lt j'.isLt] using htop
      exact (StrictAnti.antitone hanti (show j₀ ≤ j' from Nat.zero_le _)).trans_lt h0
    · refine Fin.cases (fun h => (Nat.not_lt_zero _ h).elim)
        (fun j' h => ?_) j
      exact hanti i' j' (Fin.succ_lt_succ_iff.mp h)

private noncomputable def capEval {s : ℕ} (F : Polynomial (PartPoly s))
    (p : Parts s) (m : ℕ) : ℚ :=
  F.eval₂ (MvPolynomial.eval (coords p)) m

private noncomputable def partialCoeff {s : ℕ} (F : Polynomial (PartPoly s))
    (M N : ℕ) : ℚ :=
  ∑ p ∈ bounded s M N, capEval F p M

private noncomputable def partCoeff {s : ℕ} (F : PartPoly s) (M N : ℕ) : ℚ :=
  ∑ p ∈ bounded s M N, MvPolynomial.eval (coords p) F

private noncomputable def raise {s : ℕ} (P : Polynomial ℚ) (F : Polynomial (PartPoly s)) :
    PartPoly (s + 1) :=
  P.eval₂ MvPolynomial.C (MvPolynomial.X (Sum.inr 0)) *
    F.eval₂ (MvPolynomial.rename (Sum.map Fin.succ Fin.succ)).toRingHom
      (MvPolynomial.X (Sum.inl 0))

private theorem eval_raise {s : ℕ} (P : Polynomial ℚ) (F : Polynomial (PartPoly s))
    (m n : ℕ) (p : Parts s) :
    MvPolynomial.eval (coords (prepend m n p)) (raise P F) = P.eval (n : ℚ) * capEval F p m := by
  have hv : coords (prepend m n p) ∘ Sum.map Fin.succ Fin.succ = coords p := by
    funext i
    cases i <;> rfl
  simp only [raise, capEval, map_mul, Polynomial.hom_eval₂, MvPolynomial.eval_X]
  have hc : (MvPolynomial.eval (coords (prepend m n p))).comp MvPolynomial.C =
      RingHom.id ℚ := by ext x; simp
  have hr : (MvPolynomial.eval (coords (prepend m n p))).comp
      (MvPolynomial.rename (Sum.map Fin.succ Fin.succ)).toRingHom =
      MvPolynomial.eval (coords p) := by
    ext x
    · simp
    · change (MvPolynomial.eval (coords (prepend m n p)))
          (MvPolynomial.rename (Sum.map Fin.succ Fin.succ) (MvPolynomial.X x)) = _
      rw [MvPolynomial.eval_rename, hv]
  rw [hc, hr]
  rfl

-- A positive exponent contributes a new largest part and its multiplicity.
private theorem sum_positive {s : ℕ} (P : Polynomial ℚ) (F : Polynomial (PartPoly s))
    (M N : ℕ) :
    (∑ m ∈ Ioo 0 M, coeff N (positivePart P m * mk (partialCoeff F m))) =
      partCoeff (raise P F) M N := by
  classical
  simp only [coeff_mul, positivePart, coeff_mk, ite_mul, zero_mul, ← sum_filter]
  simp only [partialCoeff, mul_sum, sum_sigma', partCoeff]
  let source := (Ioo 0 M).sigma fun m =>
    ((antidiagonal N).filter fun a => 0 < a.1 ∧ m ∣ a.1).sigma
      fun a => bounded s m a.2
  change (∑ x ∈ source, P.eval ((x.2.1.1 / x.1 : ℕ) : ℚ) * capEval F x.2.2 x.1) = _
  let forward (x : Σ _ : ℕ, Σ _ : ℕ × ℕ, Parts s) :=
    prepend x.1 (x.2.1.1 / x.1) x.2.2
  let backward (p : Parts (s + 1)) : Σ _ : ℕ, Σ _ : ℕ × ℕ, Parts s :=
    ⟨p.1 0, ⟨(p.1 0 * p.2 0, N - p.1 0 * p.2 0), remove p⟩⟩
  have recovery (p : Parts (s + 1)) : prepend (p.1 0) (p.2 0) (remove p) = p :=
    Prod.ext (Fin.cons_self_tail _) (Fin.cons_self_tail _)
  have data {x} (hx : x ∈ source) :
      x.1 ∈ Ioo 0 M ∧ 0 < x.2.1.1 / x.1 ∧
        x.1 * (x.2.1.1 / x.1) = x.2.1.1 ∧ x.2.1.1 + x.2.1.2 = N ∧
        x.2.2 ∈ bounded s x.1 x.2.1.2 := by
    obtain ⟨hm, hrest⟩ := mem_sigma.mp hx
    obtain ⟨ha, hp⟩ := mem_sigma.mp hrest
    obtain ⟨hw, hpos, hdvd⟩ := mem_filter.mp ha
    have he := Nat.mul_div_cancel' hdvd
    refine ⟨hm, Nat.pos_of_ne_zero ?_, he, mem_antidiagonal.mp hw, hp⟩
    intro h
    rw [h, mul_zero] at he
    omega
  refine sum_nbij' forward backward ?_ ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hm, hn, he, ha, hp⟩ := data hx
    exact mem_bounded_prepend.mpr ⟨(mem_Ioo.mp hm).2, hn, by omega,
      by simpa [he, show N - x.2.1.1 = x.2.1.2 by omega] using hp⟩
  · intro p hp
    have ⟨hm, hn, he, ht⟩ := mem_bounded_prepend.mp (recovery p ▸ hp)
    have hm₀ := (mem_stanleyPartitions.mp (mem_filter.mp hp).1).2.1 0
    exact mem_sigma.mpr ⟨mem_Ioo.mpr ⟨hm₀, hm⟩, mem_sigma.mpr
      ⟨mem_filter.mpr ⟨mem_antidiagonal.mpr (by dsimp [backward]; omega),
        Nat.mul_pos hm₀ hn, dvd_mul_right _ _⟩, ht⟩⟩
  · intro x hx
    obtain ⟨_, _, he, ha, _⟩ := data hx
    simp [forward, backward, prepend, remove, he, show N - x.2.1.1 = x.2.1.2 by omega]
  · intro p hp
    have hm₀ := (mem_stanleyPartitions.mp (mem_filter.mp hp).1).2.1 0
    simpa [forward, backward, hm₀] using recovery p
  · intro x _
    exact (eval_raise P F _ _ _).symm

-- A Bernoulli polynomial gives a discrete antiderivative of each monomial in the cutoff.
private noncomputable def discretePrimitive {s : ℕ} (F : Polynomial (PartPoly s)) :
    Polynomial (PartPoly s) :=
  ∑ i ∈ F.support,
    Polynomial.C (F.coeff i * MvPolynomial.C ((i + 1 : ℚ)⁻¹)) *
      (Polynomial.bernoulli (i + 1)).map MvPolynomial.C

private theorem capEval_discretePrimitive {s : ℕ} (F : Polynomial (PartPoly s))
    (p : Parts s) (m : ℕ) :
    capEval (discretePrimitive F) p (m + 1) - capEval (discretePrimitive F) p m =
      capEval F p m := by
  classical
  simp only [capEval, discretePrimitive, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul,
    Polynomial.eval₂_C, Polynomial.eval₂_map, map_mul, MvPolynomial.eval_C, Nat.cast_succ,
    ← Finset.sum_sub_distrib]
  have hF := congrArg (Polynomial.eval₂ (MvPolynomial.eval (coords p)) (m : ℚ))
    (Polynomial.sum_monomial_eq F)
  rw [← hF]
  simp only [Polynomial.sum, Polynomial.eval₂_finsetSum, Polynomial.eval₂_monomial]
  refine sum_congr rfl fun i _ => ?_
  have hb := Polynomial.bernoulli_eval_one_add (i + 1) (m : ℚ)
  rw [add_comm (m : ℚ) 1]
  have hc : (MvPolynomial.eval (coords p)).comp MvPolynomial.C = RingHom.id ℚ := by
    ext x
    simp
  simp only [hc, Polynomial.eval₂_id]
  rw [← mul_sub, hb, add_sub_cancel_left, Nat.cast_succ, Nat.add_sub_cancel]
  have hi : (i + 1 : ℚ) ≠ 0 := by positivity
  field_simp

private theorem sum_capEval {s : ℕ} (F : Polynomial (PartPoly s)) (p : Parts s)
    {L M : ℕ} (h : L ≤ M) :
    ∑ m ∈ Ico L M, capEval F p m =
      capEval (discretePrimitive F) p M - capEval (discretePrimitive F) p L := by
  induction M, h using Nat.le_induction with
  | base => simp
  | succ M hM ih =>
    rw [sum_Ico_succ_top hM, ih, ← capEval_discretePrimitive F p M]
    ring

private noncomputable def topVariable (s : ℕ) : PartPoly s :=
  if h : 0 < s then MvPolynomial.X (Sum.inl ⟨0, h⟩) else 0

private noncomputable def skip {s : ℕ} (c : ℚ) (F : Polynomial (PartPoly s)) :
    Polynomial (PartPoly s) :=
  Polynomial.C (MvPolynomial.C c) *
    (discretePrimitive F - Polynomial.C ((discretePrimitive F).eval (topVariable s + 1)))

private theorem eval_topVariable {s : ℕ} (p : Parts s) :
    MvPolynomial.eval (coords p) (topVariable s) = top p := by
  by_cases h : 0 < s <;> simp [topVariable, top, h, coords]

private theorem capEval_skip {s : ℕ} (c : ℚ) (F : Polynomial (PartPoly s))
    (p : Parts s) (M : ℕ) :
    capEval (skip c F) p M =
      c * (capEval (discretePrimitive F) p M - capEval (discretePrimitive F) p (top p + 1)) := by
  have htop :
      MvPolynomial.eval (coords p) ((discretePrimitive F).eval (topVariable s + 1)) =
        capEval (discretePrimitive F) p (top p + 1) := by
    rw [← Polynomial.eval₂_id, Polynomial.hom_eval₂, RingHom.comp_id, map_add, map_one,
      eval_topVariable]
    simp only [capEval, Nat.cast_succ]
  change (skip c F).eval₂ (MvPolynomial.eval (coords p)) (M : ℚ) = _
  unfold skip
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_C, Polynomial.eval₂_C,
    MvPolynomial.eval_C, htop]
  rfl

-- A zero exponent leaves the partition intact and sums over the available indices above it.
private theorem sum_constant {s : ℕ} (c : ℚ) (F : Polynomial (PartPoly s)) (M N : ℕ) :
    (∑ m ∈ Ioo 0 M, c * partialCoeff F m N) = partialCoeff (skip c F) M N := by
  simp only [partialCoeff, bounded, mul_sum, sum_filter, capEval_skip]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun p _ => ?_
  simp only [mul_ite, mul_zero, ← sum_filter]
  have he : (Ioo 0 M).filter (fun m => top p < m) = Ico (top p + 1) M := by
    ext m
    simp only [mem_filter, mem_Ioo, mem_Ico]
    omega
  rw [he]
  by_cases h : top p < M
  · rw [ite_eq_left h, ← mul_sum, sum_capEval F p (by omega)]
  · rw [ite_eq_right h, Ico_eq_empty_of_le (by omega : M ≤ top p + 1), sum_empty]

private theorem bounded_zero (M N : ℕ) (hM : 0 < M) :
    bounded 0 M N = if N = 0 then {((Fin.elim0 : Fin 0 → ℕ), Fin.elim0)} else ∅ := by
  classical
  ext p
  have hp : p = ((Fin.elim0 : Fin 0 → ℕ), Fin.elim0) := Subsingleton.elim _ _
  by_cases hN : N = 0 <;> simp [bounded, top, hM, mem_stanleyPartitions, hp, hN, eq_comm]

private theorem partialCoeff_add {s : ℕ} (F G : Polynomial (PartPoly s)) (M N : ℕ) :
    partialCoeff (F + G) M N = partialCoeff F M N + partialCoeff G M N := by
  simp only [partialCoeff, capEval, Polynomial.eval₂_add, sum_add_distrib]

private theorem partialCoeff_zero {s : ℕ} (M N : ℕ) :
    partialCoeff (0 : Polynomial (PartPoly s)) M N = 0 := by
  simp [partialCoeff, capEval]

private theorem partialCoeff_C {s : ℕ} (F : PartPoly s) (M N : ℕ) :
    partialCoeff (Polynomial.C F) M N = partCoeff F M N := by
  simp [partialCoeff, capEval, partCoeff]

private theorem coeff_cons {w : List (ℕ × Polynomial ℚ)}
    {F : (s : ℕ) → Polynomial (PartPoly s)}
    (hF : ∀ M N : ℕ, 0 < M → coeff N (qMZVPartial w M) =
      ∑ s ∈ range (w.length + 1), partialCoeff (F s) M N)
    (k : ℕ) (Q P : Polynomial ℚ)
    (hP : ∀ n : ℕ, 0 < n → coeff n (letter k Q 1) = P.eval (n : ℚ)) (M N : ℕ) :
    coeff N (qMZVPartial ((k, Q) :: w) M) =
      (∑ s ∈ range (w.length + 1), partialCoeff (skip (Q.coeff 0) (F s)) M N) +
      ∑ s ∈ range (w.length + 1), partCoeff (raise P (F s)) M N := by
  have htail (m : ℕ) (hm : 0 < m) :
      qMZVPartial w m = ∑ s ∈ range (w.length + 1), mk (partialCoeff (F s) m) := by
    ext i
    simpa only [map_sum, coeff_mk] using hF m i hm
  rw [qMZVPartial_cons, map_sum]
  calc
    _ = ∑ m ∈ Ioo 0 M, ∑ s ∈ range (w.length + 1),
        ((Q.coeff 0) * partialCoeff (F s) m N +
          coeff N (positivePart P m * mk (partialCoeff (F s) m))) := by
      refine sum_congr rfl fun m hm => ?_
      have hm₀ := (mem_Ioo.mp hm).1
      change coeff N (letter k Q m * qMZVPartial w m) = _
      rw [letter_eq k Q P hP hm₀, htail m hm₀, mul_sum, map_sum]
      simp only [add_mul, map_add, coeff_C_mul, coeff_mk]
    _ = _ := by rw [Finset.sum_comm]; simp only [sum_add_distrib, sum_constant, sum_positive]

private theorem exists_partial (w : List (ℕ × Polynomial ℚ))
    (hw : ∀ p ∈ w, p.2.natDegree ≤ p.1) :
    ∃ F : (s : ℕ) → Polynomial (PartPoly s), ∀ M N : ℕ, 0 < M →
      coeff N (qMZVPartial w M) = ∑ s ∈ range (w.length + 1), partialCoeff (F s) M N := by
  classical
  induction w with
  | nil =>
    refine ⟨fun _ => 1, fun M N hM => ?_⟩
    simp only [qMZVPartial_nil, coeff_one, List.length_nil, zero_add, sum_range_one,
      partialCoeff, bounded_zero M N hM, capEval, Polynomial.eval₂_one]
    by_cases hN : N = 0 <;> simp [hN]
  | cons a w ih =>
    obtain ⟨k, Q⟩ := a
    obtain ⟨F, hF⟩ := ih (fun p hp => hw p (List.mem_cons_of_mem _ hp))
    obtain ⟨P, hP⟩ := letter_polynomial k Q (hw (k, Q) (List.mem_cons_self ..))
    let G (s : ℕ) : Polynomial (PartPoly s) :=
      if s < w.length + 1 then skip (Q.coeff 0) (F s) else 0
    let H (s : ℕ) : Polynomial (PartPoly s) :=
      match s with
      | 0 => 0
      | t + 1 => Polynomial.C (raise P (F t))
    refine ⟨fun s => G s + H s, fun M N _ => ?_⟩
    rw [coeff_cons hF k Q P hP, List.length_cons]
    simp only [partialCoeff_add, sum_add_distrib]
    congr 1
    · rw [sum_range_succ (n := w.length + 1), show G (w.length + 1) = 0 by simp [G],
        partialCoeff_zero, add_zero]
      exact sum_congr rfl fun s hs => by simp only [G, ite_eq_left (mem_range.mp hs)]
    · rw [sum_range_succ' (n := w.length + 1), show H 0 = 0 by rfl, partialCoeff_zero, add_zero]
      exact sum_congr rfl fun s _ => (partialCoeff_C (raise P (F s)) M N).symm

private theorem bounded_all (s N : ℕ) : bounded s (N + 1) N = stanleyPartitions s N := by
  apply filter_true_of_mem
  intro p hp
  unfold top
  split
  · next hs =>
    have h := mem_stanleyPartitions.mp hp
    have hle : p.1 ⟨0, hs⟩ * p.2 ⟨0, hs⟩ ≤ N := by
      rw [← h.2.2.2]
      exact single_le_sum (fun j _ => Nat.zero_le (p.1 j * p.2 j)) (mem_univ (⟨0, hs⟩ : Fin s))
    exact Nat.lt_succ_of_le ((Nat.le_mul_of_pos_right _ (h.2.2.1 _)).trans hle)
  · omega

end Helpers

/-- **Coefficients of qMZVs as polynomial functions on partitions.** Let $r \ge 1$ and let
$(k_1, Q_1), \dots, (k_r, Q_r)$ be pairs of a natural number $k_j$ and a polynomial
$Q_j \in \mathbb{Q}[X]$ with $\deg Q_j \le k_j$ for every $j$ and $Q_1(0) = 0$. For $s, N \ge 0$
let $\mathcal{P}_s(N)$ be the set of pairs $(\mathbf{m}, \mathbf{n})$ of tuples
$\mathbf{m} = (m_1, \dots, m_s)$ and $\mathbf{n} = (n_1, \dots, n_s)$ of positive integers with
$m_1 > \cdots > m_s$ and $m_1 n_1 + \cdots + m_s n_s = N$ (the partitions of $N$ with $s$
distinct parts $m_i$, of multiplicities $n_i$). Then there are polynomials
$f_s \in \mathbb{Q}[X_1, \dots, X_s, Y_1, \dots, Y_s]$, one for each $s \ge 0$, such that for
every $N \ge 0$ the coefficient of $q^N$ in the general qMZV
$\zeta_q(k_1, \dots, k_r; Q_1, \dots, Q_r)$ equals

$$\sum_{s=1}^{r} \sum_{(\mathbf{m}, \mathbf{n}) \in \mathcal{P}_s(N)} f_s(\mathbf{m}, \mathbf{n}),$$

where $f_s(\mathbf{m}, \mathbf{n})$ is the value of $f_s$ at $X_i = m_i$, $Y_i = n_i$.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024),
Article A6, Theorem 18 (`integers-2024-A6-thm-18`). -/
public theorem exists_mvPolynomial_coeff_qMZV_eq_sum_stanleyPartitions
    (kQ : List (ℕ × Polynomial ℚ)) (hr : kQ ≠ [])
    (hdeg : ∀ p ∈ kQ, p.2.natDegree ≤ p.1) (h0 : ∀ p ∈ kQ.head?, p.2.coeff 0 = 0) :
    ∃ f : (s : ℕ) → MvPolynomial (Fin s ⊕ Fin s) ℚ, ∀ N,
      coeff N (qMZV kQ) = ∑ s ∈ Finset.Icc 1 kQ.length, ∑ p ∈ stanleyPartitions s N,
        MvPolynomial.eval (Sum.elim (fun j => (p.1 j : ℚ)) fun j => (p.2 j : ℚ)) (f s)
    := by
  cases kQ with
  | nil => exact (hr rfl).elim
  | cons a w =>
    obtain ⟨k, Q⟩ := a
    obtain ⟨F, hF⟩ := exists_partial w (fun p hp => hdeg p (List.mem_cons_of_mem _ hp))
    obtain ⟨P, hP⟩ := letter_polynomial k Q (hdeg (k, Q) (List.mem_cons_self ..))
    let f (s : ℕ) : PartPoly s :=
      match s with
      | 0 => 0
      | t + 1 => raise P (F t)
    refine ⟨f, fun N => ?_⟩
    have hz : Q.coeff 0 = 0 := h0 (k, Q) (by simp)
    rw [coeff_qMZV_eq_coeff_partial _ h0 (M := N + 1) (Nat.lt_succ_self N),
      coeff_cons hF k Q P hP, hz]
    simp only [skip, map_zero, zero_mul, partialCoeff_zero, sum_const_zero, zero_add,
      partCoeff, bounded_all, List.length_cons]
    rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel, coords]
    exact sum_congr rfl fun s _ => by rw [Nat.add_comm 1 s]

end

end MetaMathlibExt
