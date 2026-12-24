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

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Topology.Algebra.Polynomial
import MathlibExt.NumberTheory.MultipleZeta.Convergence

/-!
# Analytic properties of general qMZVs

The theorem `qMZV_summable_differentiableOn_tendsto` gives convergence on the unit disk,
holomorphy on the upper half-plane, and the normalized limit to a multiple zeta value.
-/

open PowerSeries
open Filter Finset Finset.HasAntidiagonal Topology

namespace MetaMathlibExt

@[expose] public section

section Helpers

variable {𝕜 : Type*} [RCLike 𝕜]

private noncomputable def term (q : 𝕜) (f : ℚ⟦X⟧) (n : ℕ) : 𝕜 :=
  ((coeff n f : ℚ) : 𝕜) * q ^ n

-- Keep an absolute bound alongside evaluation so that products and exchanges of sums
-- can be justified on the whole open disk.
private structure Evaluation (q : 𝕜) (f : ℚ⟦X⟧) (v : 𝕜) (B : ℝ) : Prop where
  summable : Summable fun n => ‖term q f n‖
  bound : ∑' n, ‖term q f n‖ ≤ B
  hasSum : HasSum (term q f) v

private lemma Evaluation.nonneg {q : 𝕜} {f : ℚ⟦X⟧} {v : 𝕜} {B : ℝ}
    (h : Evaluation q f v B) : 0 ≤ B :=
  (tsum_nonneg fun _ => norm_nonneg _).trans h.bound

private lemma Evaluation.mono {q : 𝕜} {f : ℚ⟦X⟧} {v : 𝕜} {B C : ℝ}
    (h : Evaluation q f v B) (hBC : B ≤ C) : Evaluation q f v C :=
  ⟨h.summable, h.bound.trans hBC, h.hasSum⟩

private lemma evaluation_zero (q : 𝕜) : Evaluation q 0 0 0 := by
  refine ⟨by simp [term], by simp [term], ?_⟩
  exact (hasSum_zero : HasSum (fun _ : ℕ => (0 : 𝕜)) 0).congr_fun
    (fun n => by simp [term])

private lemma evaluation_monomial (q : 𝕜) (n : ℕ) (a : ℚ) :
    Evaluation q (monomial n a) ((a : 𝕜) * q ^ n) (‖(a : 𝕜)‖ * ‖q‖ ^ n) := by
  classical
  have h : term q (monomial n a) = fun m => if m = n then (a : 𝕜) * q ^ n else 0 := by
    funext m
    by_cases hm : m = n <;> simp [term, coeff_monomial, hm]
  have hn : (fun m => ‖term q (monomial n a) m‖) =
      fun m => if m = n then ‖(a : 𝕜)‖ * ‖q‖ ^ n else 0 := by
    simp only [h, apply_ite norm, norm_zero, norm_mul, norm_pow]
  refine ⟨?_, ?_, ?_⟩
  · rw [hn]
    exact (hasSum_ite_eq _ _).summable
  · rw [hn, tsum_ite_eq]
  · rw [h]
    exact hasSum_ite_eq _ _

private lemma evaluation_one (q : 𝕜) : Evaluation q 1 1 1 := by
  simpa [monomial_zero_eq_C_apply] using evaluation_monomial q 0 1

private lemma evaluation_X_pow (q : 𝕜) (n : ℕ) : Evaluation q (X ^ n) (q ^ n) (‖q‖ ^ n) := by
  simpa [← X_pow_eq] using evaluation_monomial q n 1

private lemma Evaluation.add {q : 𝕜} {f g : ℚ⟦X⟧} {v w : 𝕜} {B C : ℝ}
    (hf : Evaluation q f v B) (hg : Evaluation q g w C) :
    Evaluation q (f + g) (v + w) (B + C) := by
  have h (n : ℕ) : term q (f + g) n = term q f n + term q g n := by
    simp [term, add_mul]
  have hs := hf.summable.add hg.summable
  have hb (n : ℕ) : ‖term q (f + g) n‖ ≤ ‖term q f n‖ + ‖term q g n‖ := by
    rw [h]
    exact norm_add_le _ _
  have hfg := hs.of_nonneg_of_le (fun _ => norm_nonneg _) hb
  refine ⟨hfg, (hfg.tsum_le_tsum hb hs).trans ?_, ?_⟩
  · rw [hf.summable.tsum_add hg.summable]
    exact add_le_add hf.bound hg.bound
  · exact (hf.hasSum.add hg.hasSum).congr_fun h

set_option maxHeartbeats 800000 in
-- Elaborating the two Cauchy products requires additional typeclass search.
private lemma Evaluation.mul {q : 𝕜} {f g : ℚ⟦X⟧} {v w : 𝕜} {B C : ℝ}
    (hf : Evaluation q f v B) (hg : Evaluation q g w C) :
    Evaluation q (f * g) (v * w) (B * C) := by
  have h (n : ℕ) : term q (f * g) n =
      ∑ ij ∈ antidiagonal n, term q f ij.1 * term q g ij.2 := by
    simp only [term, coeff_mul, Rat.cast_sum, Rat.cast_mul, sum_mul]
    apply sum_congr rfl
    intro ij hij
    rw [← mem_antidiagonal.mp hij, pow_add]
    ac_rfl
  have hprod := Summable.mul_of_nonneg hf.summable hg.summable
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hs := summable_sum_mul_antidiagonal_of_summable_mul
    (f := fun n : ℕ => ‖term q f n‖) (g := fun n : ℕ => ‖term q g n‖) hprod
  have hb (n : ℕ) : ‖term q (f * g) n‖ ≤
      ∑ ij ∈ antidiagonal n, ‖term q f ij.1‖ * ‖term q g ij.2‖ := by
    rw [h]
    exact (norm_sum_le _ _).trans_eq (by simp only [norm_mul])
  have hfg := hs.of_nonneg_of_le (fun _ => norm_nonneg _) hb
  refine ⟨hfg, (hfg.tsum_le_tsum hb hs).trans ?_, ?_⟩
  · rw [← hf.summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal hg.summable hprod]
    exact mul_le_mul hf.bound hg.bound (tsum_nonneg fun _ => norm_nonneg _) hf.nonneg
  · have he : (∑' n, term q (f * g) n) = v * w := by
      have ht := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
        hf.summable hg.summable
      rw [hf.hasSum.tsum_eq, hg.hasSum.tsum_eq] at ht
      exact (tsum_congr h).trans ht.symm
    exact he ▸ hfg.of_norm.hasSum

private lemma Evaluation.pow {q : 𝕜} {f : ℚ⟦X⟧} {v : 𝕜} {B : ℝ}
    (h : Evaluation q f v B) (k : ℕ) : Evaluation q (f ^ k) (v ^ k) (B ^ k) := by
  induction k with
  | zero => simpa using evaluation_one q
  | succ k ih => simpa only [pow_succ] using ih.mul h

private lemma evaluation_sum {ι : Type*} (q : 𝕜) (s : Finset ι)
    (f : ι → ℚ⟦X⟧) (v : ι → 𝕜) (B : ι → ℝ)
    (h : ∀ i ∈ s, Evaluation q (f i) (v i) (B i)) :
    Evaluation q (∑ i ∈ s, f i) (∑ i ∈ s, v i) (∑ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact evaluation_zero q
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

private lemma evaluation_prod {ι : Type*} (q : 𝕜) (s : Finset ι)
    (f : ι → ℚ⟦X⟧) (v : ι → 𝕜) (B : ι → ℝ)
    (h : ∀ i ∈ s, Evaluation q (f i) (v i) (B i)) :
    Evaluation q (∏ i ∈ s, f i) (∏ i ∈ s, v i) (∏ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using evaluation_one q
  | insert i s hi ih =>
    simp only [prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

private lemma evaluation_geometric (q : 𝕜) (hq : ‖q‖ < 1) {m : ℕ} (hm : 0 < m) :
    Evaluation q ((1 - X ^ m)⁻¹) ((1 - q ^ m)⁻¹) ((1 - ‖q‖ ^ m)⁻¹) := by
  let F : ℚ⟦X⟧ := expand m hm.ne' (mk 1)
  have hF : F = (1 - X ^ m)⁻¹ := by
    symm
    apply (PowerSeries.inv_eq_iff_mul_eq_one (by simp [hm.ne'])).2
    simpa [F, map_mul, map_sub] using
      congrArg (expand m hm.ne' (R := ℚ)) (mk_one_mul_one_sub_eq_one ℚ)
  rw [← hF]
  have hinj : Function.Injective (m * ·) := fun _ _ h => Nat.eq_of_mul_eq_mul_left hm h
  have hz (n : ℕ) (hn : n ∉ Set.range (m * ·)) : term q F n = 0 := by
    have hnd : ¬ m ∣ n := fun ⟨j, hj⟩ => hn ⟨j, hj.symm⟩
    simp [term, F, coeff_expand_of_not_dvd _ _ _ hnd]
  have hcomp (n : ℕ) : term q F (m * n) = (q ^ m) ^ n := by
    simp [term, F, pow_mul]
  have h1 := hasSum_geometric_of_norm_lt_one (ξ := q ^ m) (by
    simpa only [norm_pow] using pow_lt_one₀ (norm_nonneg q) hq hm.ne')
  have h2 := hasSum_geometric_of_lt_one (pow_nonneg (norm_nonneg q) m)
    (pow_lt_one₀ (norm_nonneg q) hq hm.ne')
  have hs : HasSum (term q F) (1 - q ^ m)⁻¹ :=
    (hinj.hasSum_iff hz).mp (by simpa only [Function.comp_def, hcomp] using h1)
  have hnorm : HasSum (fun n => ‖term q F n‖) (1 - ‖q‖ ^ m)⁻¹ :=
    (hinj.hasSum_iff (fun n hn => by simp [hz n hn])).mp
      (by simpa only [Function.comp_def, hcomp, norm_pow] using h2)
  exact ⟨hnorm.summable, hnorm.tsum_eq.le, hs⟩

private noncomputable def polyBound (P : Polynomial ℚ) : ℝ :=
  ∑ j ∈ P.support, ‖P.coeff j‖

private lemma polynomial_aeval_sum {A : Type*} [CommRing A] [Algebra ℚ A]
    (P : Polynomial ℚ) (x : A) :
    Polynomial.aeval x P = ∑ j ∈ P.support, algebraMap ℚ A (P.coeff j) * x ^ j := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]

private lemma evaluation_polynomial (q : 𝕜) (hq : ‖q‖ ≤ 1) (P : Polynomial ℚ) (m : ℕ) :
    Evaluation q (Polynomial.aeval (X ^ m : ℚ⟦X⟧) P) (Polynomial.aeval (q ^ m) P)
      (polyBound P) := by
  rw [polynomial_aeval_sum, polynomial_aeval_sum, polyBound]
  refine evaluation_sum _ _ _ _ _ (fun j _ => ?_)
  have hj := evaluation_monomial q (m * j) (P.coeff j)
  have hf : monomial (m * j) (P.coeff j) =
      algebraMap ℚ ℚ⟦X⟧ (P.coeff j) * (X ^ m) ^ j := by
    ext n
    rw [← pow_mul, PowerSeries.algebraMap_apply, coeff_C_mul_X_pow, coeff_monomial]
    simp
  rw [hf, pow_mul] at hj
  change Evaluation q _ (((P.coeff j : ℚ) : 𝕜) * (q ^ m) ^ j) _
  apply hj.mono
  rw [← RCLike.ofReal_ratCast, RCLike.norm_ofReal, ← Real.norm_eq_abs, Rat.norm_cast_real]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg q) hq)

private def Valid {d : ℕ} (n : Fin d → ℕ) : Prop :=
  StrictAnti n ∧ ∀ i, 0 < n i

private noncomputable def cutoff (d M : ℕ) : Finset (Fin d → ℕ) := by
  classical
  exact (Fintype.piFinset fun _ : Fin d => Finset.range M).filter Valid

private lemma mem_cutoff {d M : ℕ} {n : Fin d → ℕ} :
    n ∈ cutoff d M ↔ Valid n ∧ ∀ i, n i < M := by
  classical
  simp [cutoff, Fintype.mem_piFinset, and_comm]

private lemma valid_cons {d m : ℕ} {n : Fin d → ℕ} :
    Valid (Fin.cons m n) ↔ 0 < m ∧ Valid n ∧ ∀ i, n i < m := by
  unfold Valid
  simp only [StrictAnti, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.not_lt_zero, Fin.succ_pos, Fin.succ_lt_succ_iff, false_implies, true_implies, true_and]
  tauto

private lemma sum_cutoff_cons {R : Type*} [AddCommMonoid R] {d M : ℕ}
    (f : (Fin (d + 1) → ℕ) → R) :
    ∑ n ∈ cutoff (d + 1) M, f n =
      ∑ m ∈ Ioo 0 M, ∑ n ∈ cutoff d m, f (Fin.cons m n) := by
  classical
  have hcut : cutoff (d + 1) M =
      (Ioo 0 M).biUnion (fun m => (cutoff d m).image (Fin.cons m)) := by
    ext n
    rw [mem_cutoff, mem_biUnion]
    constructor
    · intro ⟨hn, hnM⟩
      have hc := valid_cons.mp (Fin.cons_self_tail n ▸ hn)
      exact ⟨n 0, mem_Ioo.mpr ⟨hc.1, hnM 0⟩, mem_image.mpr
        ⟨Fin.tail n, mem_cutoff.mpr hc.2, Fin.cons_self_tail n⟩⟩
    · rintro ⟨m, hm, hn⟩
      obtain ⟨n, hn', rfl⟩ := mem_image.mp hn
      obtain ⟨hm0, hmM⟩ := mem_Ioo.mp hm
      obtain ⟨hn, hnlt⟩ := mem_cutoff.mp hn'
      exact ⟨valid_cons.mpr ⟨hm0, hn, hnlt⟩, Fin.forall_fin_succ.mpr
        ⟨by simpa using hmM, fun j => by simpa using (hnlt j).trans hmM⟩⟩
  rw [hcut, sum_biUnion]
  · exact sum_congr rfl fun m _ => sum_image (fun _ _ _ _ h => by
      simpa only [Fin.tail_cons] using congrArg Fin.tail h)
  · intro m _ j _ hmj
    refine disjoint_left.mpr fun n hn hj => hmj ?_
    obtain ⟨a, _, rfl⟩ := mem_image.mp hn
    obtain ⟨b, _, hb⟩ := mem_image.mp hj
    simpa only [Fin.cons_zero] using (congrFun hb 0).symm

private noncomputable def formalWeight (p : ℕ × Polynomial ℚ) (m : ℕ) : ℚ⟦X⟧ :=
  Polynomial.aeval (X ^ m : ℚ⟦X⟧) p.2 * ((1 - X ^ m)⁻¹) ^ p.1

private noncomputable def weight (q : 𝕜) (p : ℕ × Polynomial ℚ) (m : ℕ) : 𝕜 :=
  Polynomial.aeval (q ^ m) p.2 * ((1 - q ^ m)⁻¹) ^ p.1

private noncomputable def weightBound (r : ℝ) (p : ℕ × Polynomial ℚ) : ℝ :=
  polyBound p.2 * (1 - r)⁻¹ ^ p.1

private lemma polyBound_nonneg (P : Polynomial ℚ) : 0 ≤ polyBound P :=
  sum_nonneg fun _ _ => norm_nonneg _

private lemma evaluation_weight (q : 𝕜) (hq : ‖q‖ < 1) (p : ℕ × Polynomial ℚ)
    {m : ℕ} (hm : 0 < m) :
    Evaluation q (formalWeight p m) (weight q p m) (weightBound ‖q‖ p) := by
  refine ((evaluation_polynomial q hq.le p.2 m).mul
    ((evaluation_geometric q hq hm).pow p.1)).mono ?_
  unfold weightBound
  have hm' := pow_lt_one₀ (norm_nonneg q) hq hm.ne'
  have hm₀ : 0 ≤ (1 - ‖q‖ ^ m)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hm'.le)
  have hp := pow_le_of_le_one (norm_nonneg q) hq.le hm.ne'
  gcongr
  exact polyBound_nonneg _

private lemma partial_eq_sum (w : List (ℕ × Polynomial ℚ)) (M : ℕ) :
    qMZVPartial w M = ∑ n ∈ cutoff w.length M,
      ∏ i : Fin w.length, formalWeight w[i] (n i) := by
  induction w generalizing M with
  | nil =>
    have h : cutoff 0 M = {Fin.elim0} := by
      ext n
      have hn : n = Fin.elim0 := Subsingleton.elim _ _
      simp [mem_cutoff, Valid, StrictAnti, hn]
    simp [h, qMZVPartial_nil]
  | cons p w ih =>
    rcases p with ⟨k, Q⟩
    simp only [qMZVPartial_cons, List.length_cons, sum_cutoff_cons]
    apply sum_congr rfl
    intro m _
    rw [ih, mul_sum]
    refine sum_congr rfl fun n _ => ?_
    simp [Fin.prod_univ_succ, formalWeight]

private noncomputable def tupleSeries (w : List (ℕ × Polynomial ℚ))
    (n : Fin w.length → ℕ) : ℚ⟦X⟧ := by
  classical
  exact if Valid n then ∏ i : Fin w.length, formalWeight w[i] (n i) else 0

private noncomputable def tupleValue (q : 𝕜) (w : List (ℕ × Polynomial ℚ))
    (n : Fin w.length → ℕ) : 𝕜 := by
  classical
  exact if Valid n then ∏ i : Fin w.length, weight q w[i] (n i) else 0

private lemma evaluation_tuple {k : ℕ} {P R : Polynomial ℚ} {w : List (ℕ × Polynomial ℚ)}
    (hP : P = Polynomial.X * R) (q : 𝕜) (hq : ‖q‖ < 1)
    (n : Fin (w.length + 1) → ℕ) :
    Evaluation q (tupleSeries ((k, P) :: w) n) (tupleValue q ((k, P) :: w) n)
      (‖q‖ ^ n 0 * (weightBound ‖q‖ (k, R) *
        ∏ i : Fin w.length, weightBound ‖q‖ w[i])) := by
  classical
  by_cases hn : Valid n
  · simp only [tupleSeries, tupleValue, ite_eq_left hn, List.length_cons, Fin.prod_univ_succ,
      Fin.getElem_fin, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ]
    have hf : formalWeight (k, P) (n 0) = X ^ n 0 * formalWeight (k, R) (n 0) := by
      simp [formalWeight, hP, mul_assoc]
    have hv : weight q (k, P) (n 0) = q ^ n 0 * weight q (k, R) (n 0) := by
      simp [weight, hP, mul_assoc]
    rw [hf, hv, mul_assoc, mul_assoc]
    exact (evaluation_X_pow q _).mul ((evaluation_weight q hq (k, R) (hn.2 0)).mul
      (evaluation_prod q univ _ _ _ fun i _ => evaluation_weight q hq w[i] (hn.2 i.succ)))
  · simp only [tupleSeries, tupleValue, ite_eq_right hn]
    refine (evaluation_zero q).mono ?_
    exact mul_nonneg (pow_nonneg (norm_nonneg _) _) (mul_nonneg
      (mul_nonneg (polyBound_nonneg _) (by positivity))
      (prod_nonneg fun i _ => mul_nonneg (polyBound_nonneg _) (by positivity)))

private lemma tuple_coeff_zero {k : ℕ} {P R : Polynomial ℚ} {w : List (ℕ × Polynomial ℚ)}
    (hP : P = Polynomial.X * R) (n : Fin (w.length + 1) → ℕ)
    {j : ℕ} (hj : j < n 0) : coeff j (tupleSeries ((k, P) :: w) n) = 0 := by
  classical
  by_cases hn : Valid n
  · simp only [tupleSeries, ite_eq_left hn, List.length_cons, Fin.prod_univ_succ,
      Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero]
    simp [formalWeight, hP, mul_assoc, coeff_X_pow_mul', not_le.mpr hj]
  · simp [tupleSeries, hn]

private lemma summable_tuple_bound {d : ℕ} (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    Summable (by
      classical
      exact fun n : Fin (d + 1) → ℕ => if Valid n then r ^ n 0 else 0) := by
  classical
  let a : ℝ := r ^ ((d + 1 : ℝ)⁻¹)
  have ha₀ : 0 ≤ a := Real.rpow_nonneg hr₀ _
  have ha₁ : a < 1 := Real.rpow_lt_one hr₀ hr₁ (by positivity)
  have ha : a ^ (d + 1) = r := by
    unfold a
    rw [← Real.rpow_mul_natCast hr₀, Nat.cast_add, Nat.cast_one,
      inv_mul_cancel₀ (by positivity : (d + 1 : ℝ) ≠ 0), Real.rpow_one]
  have hsum := MultipleZeta.summable_prod_fin _ (summable_geometric_of_lt_one ha₀ ha₁)
    (fun j => pow_nonneg ha₀ j) (d + 1)
  refine hsum.of_nonneg_of_le (fun n => by split_ifs <;> positivity) fun n => ?_
  split_ifs with hn
  · rw [← ha, ← pow_mul, mul_comm, pow_mul]
    rw [← show (∏ _ : Fin (d + 1), a ^ n 0) = (a ^ n 0) ^ (d + 1) by simp]
    refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
    exact pow_le_pow_of_le_one ha₀ ha₁.le (hn.1.antitone (Fin.zero_le i))
  · exact Finset.prod_nonneg fun _ _ => by positivity

-- At degree j the tuple expansion has support in the cutoff j + 1.
private lemma evaluation_qMZV_cons {k : ℕ} {P : Polynomial ℚ}
    (w : List (ℕ × Polynomial ℚ)) (hP : P.eval 0 = 0) (q : 𝕜) (hq : ‖q‖ < 1) :
    Summable (fun j => ‖term q (qMZV ((k, P) :: w)) j‖) ∧
      HasSum (term q (qMZV ((k, P) :: w))) (∑' n, tupleValue q ((k, P) :: w) n) := by
  classical
  obtain ⟨R, hR⟩ := (Polynomial.X_dvd_iff (f := P)).mpr
    (P.coeff_zero_eq_eval_zero.trans hP)
  let F : (Fin (w.length + 1) → ℕ) → ℚ⟦X⟧ := tupleSeries ((k, P) :: w)
  let B := weightBound ‖q‖ (k, R) * ∏ i : Fin w.length, weightBound ‖q‖ w[i]
  have hrow (n : Fin (w.length + 1) → ℕ) :=
    evaluation_tuple (w := w) (k := k) hR q hq n
  have hsum : Summable fun n => ∑' j, ‖term q (F n) j‖ := by
    refine ((summable_tuple_bound ‖q‖ (norm_nonneg _) hq).mul_right B).of_nonneg_of_le
      (fun _ => tsum_nonneg fun _ => norm_nonneg _) fun n => ?_
    by_cases hn : Valid n
    · simpa only [ite_eq_left hn] using (hrow n).bound
    · simp [F, tupleSeries, hn, term]
  have habs : Summable fun p : (Fin (w.length + 1) → ℕ) × ℕ => ‖term q (F p.1) p.2‖ :=
    (summable_prod_of_nonneg fun _ => norm_nonneg _).2 ⟨fun n => (hrow n).summable, hsum⟩
  have hcol (j : ℕ) : term q (qMZV ((k, P) :: w)) j =
      ∑' n : Fin (w.length + 1) → ℕ, term q (F n) j := by
    have hout (n : Fin (w.length + 1) → ℕ) (hn : n ∉ cutoff (w.length + 1) (j + 1)) :
        term q (F n) j = 0 := by
      by_cases hv : Valid n
      · have hj : j < n 0 := by
          by_contra! hj
          exact hn (mem_cutoff.mpr ⟨hv, fun i =>
            Nat.lt_succ_of_le ((hv.1.antitone (Fin.zero_le i)).trans hj)⟩)
        simp [term, F, tuple_coeff_zero hR n hj]
      · simp [F, tupleSeries, hv, term]
    rw [tsum_eq_sum hout]
    have hc : coeff j (qMZV ((k, P) :: w)) = coeff j (qMZVPartial ((k, P) :: w) (j + 1)) :=
      coeff_qMZV_eq_coeff_partial _
        (by simpa [Polynomial.coeff_zero_eq_eval_zero] using hP) (Nat.lt_succ_self j)
    simp only [term, hc, partial_eq_sum, map_sum, Rat.cast_sum, sum_mul, List.length_cons]
    exact sum_congr rfl fun n hn => by simp [F, tupleSeries, (mem_cutoff.mp hn).1]
  have hswap : Summable fun p : ℕ × (Fin (w.length + 1) → ℕ) => ‖term q (F p.2) p.1‖ :=
    habs.prod_symm
  have hcols := (summable_prod_of_nonneg (fun _ => norm_nonneg _)).1 hswap
  have hs : Summable (fun j => ‖term q (qMZV ((k, P) :: w)) j‖) :=
    hcols.2.of_nonneg_of_le (fun _ => norm_nonneg _) fun j => by
      rw [hcol]
      exact norm_tsum_le_tsum_norm (hcols.1 j)
  refine ⟨hs, ?_⟩
  have he : (∑' j, term q (qMZV ((k, P) :: w)) j) = ∑' n, tupleValue q ((k, P) :: w) n := by
    simp only [hcol]
    rw [← hswap.of_norm.tsum_prod]
    rw [← (Equiv.prodComm (Fin (w.length + 1) → ℕ) ℕ).tsum_eq
      (fun p : ℕ × (Fin (w.length + 1) → ℕ) => term q (F p.2) p.1)]
    change (∑' p : (Fin (w.length + 1) → ℕ) × ℕ, term q (F p.1) p.2) = _
    rw [habs.of_norm.tsum_prod]
    exact tsum_congr fun n => (hrow n).hasSum.tsum_eq
  exact he ▸ hs.of_norm.hasSum

private lemma qMZV_norm_summable (w : List (ℕ × Polynomial ℚ))
    (h : ∀ p ∈ w.head?, p.2.eval 0 = 0) (q : 𝕜) (hq : ‖q‖ < 1) :
    Summable fun j => ‖term q (qMZV w) j‖ := by
  cases w with
  | nil => exact (evaluation_one q).summable
  | cons p w =>
    rcases p with ⟨k, P⟩
    exact (evaluation_qMZV_cons w (h (k, P) (by simp)) q hq).1

private noncomputable def geom (q : ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ range m, q ^ j

private noncomputable def normalizedWeight (q : ℝ) (p : ℕ × Polynomial ℚ) (m : ℕ) : ℝ :=
  Polynomial.aeval (q ^ m) p.2 * (geom q m)⁻¹ ^ p.1

private noncomputable def normalizedTuple (q : ℝ) (w : List (ℕ × Polynomial ℚ))
    (n : Fin w.length → ℕ) : ℝ := by
  classical
  exact if Valid n then ∏ i : Fin w.length, normalizedWeight q w[i] (n i) else 0

private noncomputable def classicalTuple (w : List (ℕ × Polynomial ℚ))
    (n : Fin w.length → ℕ) : ℝ := by
  classical
  exact if Valid n then ∏ i : Fin w.length, ((n i : ℝ) ^ w[i].1)⁻¹ else 0

-- The first min(m, ⌊M/K⌋ + 1) powers yield an inverse bound after absorbing q^(⌊M/K⌋).
private lemma geom_absorb {q : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1)
    {m M K : ℕ} (hm : 0 < m) (hmM : m ≤ M) (hK : 0 < K) :
    q ^ (M / K) * (geom q m)⁻¹ ≤ K * (m : ℝ)⁻¹ := by
  have hG : 0 < geom q m := geom_sum_pos hq hm.ne'
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ hG hmR]
  let L := min m (M / K + 1)
  have hLK : m ≤ K * L := by
    rcases le_total m (M / K + 1) with h | h
    · rw [show L = m from min_eq_left h]
      exact Nat.le_mul_of_pos_left _ hK
    · rw [show L = M / K + 1 from min_eq_right h, Nat.mul_add, mul_one]
      have hmod := Nat.mod_lt M hK
      have hd := Nat.mod_add_div M K
      omega
  have hsum : (L : ℝ) * q ^ (M / K) ≤ geom q m := by
    calc
      _ = ∑ j ∈ range L, q ^ (M / K) := by simp
      _ ≤ ∑ j ∈ range L, q ^ j := by
        refine sum_le_sum fun j hj => pow_le_pow_of_le_one hq hq₁ ?_
        have h := mem_range.mp hj
        have hL : L ≤ M / K + 1 := min_le_right _ _
        omega
      _ ≤ geom q m := sum_le_sum_of_subset_of_nonneg
        (range_subset_range.mpr (min_le_left _ _)) fun i _ _ => pow_nonneg hq _
  calc
    q ^ (M / K) * (m : ℝ) ≤ q ^ (M / K) * ((K : ℝ) * L) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hLK) (pow_nonneg hq _)
    _ = K * ((L : ℝ) * q ^ (M / K)) := by ring
    _ ≤ K * geom q m := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)

private lemma norm_aeval_pow_le (P : Polynomial ℚ) {q : ℝ} (hq : 0 ≤ q) (hq₁ : q ≤ 1)
    (m : ℕ) : ‖Polynomial.aeval (q ^ m) P‖ ≤ polyBound P := by
  have h := evaluation_polynomial q (by simpa [Real.norm_eq_abs, abs_of_nonneg hq] using hq₁) P m
  rw [← h.hasSum.tsum_eq]
  exact (norm_tsum_le_tsum_norm h.summable).trans h.bound

private lemma list_weight_sum (w : List (ℕ × Polynomial ℚ)) :
    (w.map Prod.fst).sum = ∑ i : Fin w.length, w[i].1 := by
  rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]
  rfl

private lemma norm_normalizedTuple_le {k : ℕ} {P R : Polynomial ℚ}
    (w : List (ℕ × Polynomial ℚ)) (hP : P = Polynomial.X * R) (hk : 0 < k)
    {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) (n : Fin (w.length + 1) → ℕ) :
    ‖normalizedTuple q ((k, P) :: w) n‖ ≤
      ((∏ i : Fin (w.length + 1), polyBound (((k, R) :: w)[i]).2) *
        ((k + (w.map Prod.fst).sum : ℕ) : ℝ) ^ (k + (w.map Prod.fst).sum)) *
          classicalTuple ((k, P) :: w) n := by
  classical
  let u := (k, P) :: w
  let v := (k, R) :: w
  let K := k + (w.map Prod.fst).sum
  have hK : 0 < K := by dsimp [K]; omega
  change ‖normalizedTuple q u n‖ ≤
    ((∏ i : Fin v.length, polyBound v[i].2) * (K : ℝ) ^ K) * classicalTuple u n
  by_cases hn : Valid n
  · let t := q ^ (n 0 / K)
    have ht : 0 ≤ t := pow_nonneg hq.le _
    have hgeom (i : Fin (w.length + 1)) : 0 ≤ (geom q (n i))⁻¹ :=
      inv_nonneg.mpr (geom_sum_pos hq.le (hn.2 i).ne').le
    have hexp : (∑ i : Fin v.length, v[i].1) = K := by
      rw [← list_weight_sum]
      rfl
    have hfst (i : Fin (w.length + 1)) : v[i].1 = u[i].1 := by
      refine Fin.cases ?_ (fun j => ?_) i <;> rfl
    have hfactor : normalizedTuple q u n =
        q ^ n 0 * ∏ i : Fin v.length, normalizedWeight q v[i] (n i) := by
      simp only [normalizedTuple, ite_eq_left hn, u, v]
      change (∏ i : Fin (w.length + 1), normalizedWeight q ((k, P) :: w)[i] (n i)) =
        q ^ n 0 * ∏ i : Fin (w.length + 1), normalizedWeight q ((k, R) :: w)[i] (n i)
      simp only [Fin.prod_univ_succ, Fin.getElem_fin, Fin.val_zero, Fin.val_succ,
        List.getElem_cons_zero, List.getElem_cons_succ, normalizedWeight, hP, map_mul,
        Polynomial.aeval_X]
      ring
    have htK : q ^ n 0 ≤ t ^ K := by
      rw [show t ^ K = q ^ (n 0 / K * K) by rw [pow_mul]]
      exact pow_le_pow_of_le_one hq.le hq₁.le (Nat.div_mul_le_self _ _)
    have hstep (i : Fin v.length) :
        t ^ v[i].1 * ‖normalizedWeight q v[i] (n i)‖ ≤
          polyBound v[i].2 * ((K : ℝ) * (n i : ℝ)⁻¹) ^ v[i].1 := by
      rw [normalizedWeight, norm_mul, norm_pow, Real.norm_of_nonneg (hgeom i),
        mul_left_comm, ← mul_pow]
      exact mul_le_mul (norm_aeval_pow_le _ hq.le hq₁.le _)
        (pow_le_pow_left₀ (mul_nonneg ht (hgeom i))
          (geom_absorb hq.le hq₁.le (hn.2 i) (hn.1.antitone (Fin.zero_le i)) hK) _)
        (pow_nonneg (mul_nonneg ht (hgeom i)) _) (polyBound_nonneg _)
    rw [hfactor, norm_mul, norm_prod, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hq.le _),
      classicalTuple, ite_eq_left hn]
    calc
      _ ≤ t ^ K * ∏ i : Fin v.length, ‖normalizedWeight q v[i] (n i)‖ :=
        mul_le_mul_of_nonneg_right htK (prod_nonneg fun _ _ => norm_nonneg _)
      _ = ∏ i : Fin v.length, t ^ v[i].1 * ‖normalizedWeight q v[i] (n i)‖ := by
        rw [prod_mul_distrib, prod_pow_eq_pow_sum, hexp]
      _ ≤ ∏ i : Fin v.length, polyBound v[i].2 * ((K : ℝ) * (n i : ℝ)⁻¹) ^ v[i].1 :=
        prod_le_prod₀ (fun _ _ => by positivity) fun i _ => hstep i
      _ = _ := by
        simp only [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, hexp]
        have hinv : (∏ i : Fin v.length, (n i : ℝ)⁻¹ ^ v[i].1) =
            ∏ i : Fin u.length, ((n i : ℝ) ^ u[i].1)⁻¹ := by
          refine prod_congr rfl fun i _ => ?_
          rw [hfst, inv_pow]
        rw [hinv, mul_assoc]
  · simp [normalizedTuple, classicalTuple, hn]

private lemma normalizedTuple_eq {q : ℝ} (hq₁ : q < 1)
    (w : List (ℕ × Polynomial ℚ)) (n : Fin w.length → ℕ) :
    normalizedTuple q w n = (1 - q) ^ (w.map Prod.fst).sum * tupleValue q w n := by
  classical
  by_cases hn : Valid n
  · simp only [normalizedTuple, tupleValue, ite_eq_left hn, list_weight_sum, ← prod_pow_eq_pow_sum,
      ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    have hg : geom q (n i) * (1 - q) = 1 - q ^ n i := geom_sum_mul_neg q (n i)
    unfold normalizedWeight weight
    rw [← hg, mul_inv, mul_pow]
    have hqne : 1 - q ≠ 0 := sub_ne_zero.mpr hq₁.ne'
    have hpow := pow_ne_zero w[i].1 hqne
    simp only [inv_pow]
    calc
      _ = (Polynomial.aeval (q ^ n i) w[i].2 * ((geom q (n i)) ^ w[i].1)⁻¹) *
          ((1 - q) ^ w[i].1 * ((1 - q) ^ w[i].1)⁻¹) := by
        rw [mul_inv_cancel₀ hpow, mul_one]
      _ = _ := by ring
  · simp [normalizedTuple, tupleValue, hn]

private lemma classicalTuple_properties (w : List (ℕ × Polynomial ℚ))
    (hk : ∀ p ∈ w, 0 < p.1) (ha : MultipleZeta.IsAdmissible (w.map Prod.fst)) :
    Summable (classicalTuple w) ∧
      (∑' n, classicalTuple w n) = multipleZetaValue (w.map Prod.fst) := by
  classical
  let l := w.map Prod.fst
  have hl (j : ℕ) (hj : j ∈ l) : 0 < j := by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hj
    exact hk p hp
  let index := CyclicSumFormula.toIndex l hl
  have hd : index.depth = w.length := List.length_map ..
  let e : Fin index.depth ≃o Fin w.length := Fin.castOrderIso hd
  have hentry (i : Fin w.length) : l.get (e.symm i) = w[i].1 := by
    change (w.map Prod.fst)[i.val]'(by simp) = w[i.val].1
    exact List.getElem_map Prod.fst
  let g (m : MultipleZeta.StrictDecreasingTuple index.depth) (i : Fin w.length) : ℕ :=
    m.1 (e.symm i)
  have hge (m : MultipleZeta.StrictDecreasingTuple index.depth) : Valid (g m) :=
    ⟨fun _ _ h => m.2 (e.symm.strictMono h), fun _ => PNat.pos _⟩
  have hg : Function.Injective g := by
    intro a b hab
    apply Subtype.ext
    funext i
    apply PNat.eq
    simpa [g] using congrFun hab (e i)
  have hz (n : Fin w.length → ℕ) (hn : n ∉ Set.range g) : classicalTuple w n = 0 := by
    have hv : ¬ Valid n := by
      intro h
      apply hn
      refine ⟨⟨fun i => ⟨n (e i), h.2 _⟩, fun _ _ hij => h.1 (e.strictMono hij)⟩, ?_⟩
      funext i
      simp [g]
    simp [classicalTuple, hv]
  have hcomp : classicalTuple w ∘ g = MultipleZeta.strictSummand index := by
    funext m
    simp only [Function.comp_apply, classicalTuple, ite_eq_left (hge m),
      MultipleZeta.strictSummand, prod_inv_distrib]
    apply congrArg (fun x : ℝ => x⁻¹)
    refine Fintype.prod_equiv e.symm.toEquiv _ _ (fun i => ?_)
    simp only [g]
    congr 2
    change (w[i]).1 = l.get (e.symm i)
    exact (hentry i).symm
  have hs := MultipleZeta.summable_strictSummand index
    ((MultipleZeta.Index.isAdmissible_iff index).mpr ha)
  refine ⟨(hg.hasSum_iff hz).mp (hcomp.symm ▸ hs.hasSum) |>.summable, ?_⟩
  unfold multipleZetaValue
  let E := e.toEquiv.arrowCongr (Equiv.refl ℕ)
  rw [← E.tsum_eq]
  refine tsum_congr fun n => ?_
  have hv : Valid (E n) ↔ Valid n := by
    constructor
    · intro h
      exact ⟨fun _ _ hij => by simpa [E, Equiv.arrowCongr] using h.1 (e.strictMono hij),
        fun i => by simpa [E, Equiv.arrowCongr] using h.2 (e i)⟩
    · intro h
      exact ⟨fun _ _ hij => h.1 (e.symm.strictMono hij), fun _ => h.2 _⟩
  have hvalid :
      ((∀ a b : Fin (w.map Prod.fst).length, a < b → n b < n a) ∧
        (∀ a : Fin (w.map Prod.fst).length, 0 < n a)) ↔ Valid n := Iff.rfl
  by_cases hn : Valid n
  · rw [ite_eq_left (hvalid.mpr hn)]
    simp only [classicalTuple, ite_eq_left (hv.mpr hn)]
    refine Fintype.prod_equiv e.symm.toEquiv _ _ (fun i => ?_)
    change ((n (e.symm i) : ℝ) ^ w[i].1)⁻¹ = ((n (e.symm i) : ℝ) ^ l.get (e.symm i))⁻¹
    rw [hentry]
  · rw [ite_eq_right (mt hvalid.mp hn)]
    simp [classicalTuple, mt hv.mp hn]

private lemma normalizedTuple_tendsto (w : List (ℕ × Polynomial ℚ))
    (n : Fin w.length → ℕ) :
    Tendsto (fun q => normalizedTuple q w n) (𝓝[<] 1)
      (𝓝 (classicalTuple w n * (w.map fun p => ((p.2.eval 1 : ℚ) : ℝ)).prod)) := by
  classical
  by_cases hn : Valid n
  · simp only [normalizedTuple, classicalTuple, ite_eq_left hn,
      ← List.ofFn_getElem_eq_map, List.prod_ofFn, ← prod_mul_distrib]
    refine tendsto_finsetProd _ fun i _ => ?_
    have hG : ContinuousAt (fun q : ℝ => geom q (n i)) 1 := by
      unfold geom
      fun_prop
    have hG1 : geom 1 (n i) = n i := by simp [geom]
    have h := (hG.tendsto.inv₀ (by rw [hG1]; exact_mod_cast (hn.2 i).ne')).pow w[i].1
    have hP : ContinuousAt (fun q : ℝ => Polynomial.aeval (q ^ n i) w[i].2) 1 := by
      exact w[i].2.continuous_aeval.continuousAt.comp (continuous_pow _).continuousAt
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    simpa [normalizedWeight, hG1, Polynomial.aeval_def, Polynomial.eval₂_at_apply,
      mul_comm, inv_pow] using hP.tendsto.mul h
  · simp [normalizedTuple, classicalTuple, hn]

private lemma tendsto_qMZV_cons {k : ℕ} {P : Polynomial ℚ}
    (w : List (ℕ × Polynomial ℚ)) (hk : ∀ p ∈ w, 1 ≤ p.1)
    (hdeg : ∀ p ∈ (k, P) :: w, p.2.natDegree ≤ p.1) (hP : P.eval 0 = 0) (hk₂ : 2 ≤ k) :
    Tendsto (fun q : ℝ => (1 - q) ^ (((k, P) :: w).map Prod.fst).sum *
      ∑' j, term q (qMZV ((k, P) :: w)) j) (𝓝[<] 1)
      (𝓝 (multipleZetaValue (((k, P) :: w).map Prod.fst) *
        (((k, P) :: w).map fun p => ((p.2.eval 1 : ℚ) : ℝ)).prod)) := by
  classical
  obtain ⟨R, hR⟩ := (Polynomial.X_dvd_iff (f := P)).mpr
    (P.coeff_zero_eq_eval_zero.trans hP)
  let u := (k, P) :: w
  let v := (k, R) :: w
  let K := (u.map Prod.fst).sum
  let C := (u.map fun p => ((p.2.eval 1 : ℚ) : ℝ)).prod
  have hpos : ∀ p ∈ u, 0 < p.1 := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact by omega
    · exact hk p hp
  have hadm : MultipleZeta.IsAdmissible (u.map Prod.fst) := by
    refine (MultipleZeta.isAdmissible_cons_iff k _).mpr ⟨hk₂, ?_⟩
    intro j hj
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hj
    exact hk p hp
  obtain ⟨hs, hsum⟩ := classicalTuple_properties u hpos hadm
  have hq : ∀ᶠ q : ℝ in 𝓝[<] 1, 0 < q ∧ q < 1 :=
    (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num))
  let B (i : Fin v.length) := ∑ j ∈ range (v[i].1 + 1), ‖v[i].2.coeff j‖
  have hdegR : R.natDegree ≤ k := by
    by_cases hzero : P = 0
    · have hr : R = 0 := (mul_eq_zero.mp (hR.symm.trans hzero)).resolve_left
        Polynomial.X_ne_zero
      simp [hr]
    · exact (Polynomial.natDegree_le_of_dvd ⟨Polynomial.X, by rw [hR, mul_comm]⟩ hzero).trans
        (hdeg (k, P) (by simp))
  have hdegV (i : Fin v.length) : v[i].2.natDegree ≤ v[i].1 := by
    refine Fin.cases (motive := fun j : Fin (w.length + 1) => v[j].2.natDegree ≤ v[j].1)
      hdegR (fun j => ?_) i
    exact hdeg w[j] (List.mem_cons_of_mem _ (List.get_mem _ _))
  have hB : (∏ i : Fin v.length, polyBound v[i].2) ≤ ∏ i, B i := by
    refine prod_le_prod₀ (fun _ _ => polyBound_nonneg _) fun i _ => ?_
    refine sum_le_sum_of_subset_of_nonneg (fun j hj => mem_range.mpr ?_) fun _ _ _ =>
      norm_nonneg _
    exact Nat.lt_succ_of_le ((Polynomial.le_natDegree_of_ne_zero
      (Polynomial.mem_support_iff.mp hj)).trans (hdegV i))
  have hlim := tendsto_tsum_of_dominated_convergence (hs.mul_left ((∏ i, B i) * (K : ℝ) ^ K))
    (normalizedTuple_tendsto u) (hq.mono fun q hq n => by
      refine (norm_normalizedTuple_le w hR (by omega) hq.1 hq.2 n).trans ?_
      have hn : 0 ≤ classicalTuple u n := by
        unfold classicalTuple
        split_ifs
        · exact prod_nonneg fun _ _ => by positivity
        · exact le_rfl
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hB (pow_nonneg (Nat.cast_nonneg _) _)) hn)
  change Tendsto (fun q => ∑' n, normalizedTuple q u n) (𝓝[<] 1)
    (𝓝 (∑' n, classicalTuple u n * C)) at hlim
  rw [tsum_mul_right, hsum] at hlim
  refine hlim.congr' (hq.mono fun q hq => ?_)
  have hqn : ‖q‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_pos hq.1] using hq.2
  simp_rw [normalizedTuple_eq hq.2 u, tsum_mul_left,
    (evaluation_qMZV_cons w hP q hqn).2.tsum_eq]
  rfl

private lemma differentiable_qMZV (w : List (ℕ × Polynomial ℚ))
    (h : ∀ p ∈ w.head?, p.2.eval 0 = 0) :
    DifferentiableOn ℂ (fun q : ℂ => ∑' n, term q (qMZV w) n) {q | ‖q‖ < 1} := by
  intro q hq
  obtain ⟨r, hqr, hr⟩ := exists_between (show ‖q‖ < 1 from hq)
  have hr₀ : 0 ≤ r := (norm_nonneg q).trans hqr.le
  have hs := qMZV_norm_summable w h (r : ℂ) (by simpa [abs_of_nonneg hr₀] using hr)
  let U : Set ℂ := {z | ‖z‖ < r}
  have hU : IsOpen U := isOpen_lt continuous_norm continuous_const
  have hd := Complex.differentiableOn_tsum_of_summable_norm (U := U)
    (F := fun n z => term z (qMZV w) n) hs
    (fun n => Differentiable.differentiableOn (by unfold term; fun_prop)) hU (by
        intro n z hz
        simp only [term, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hr₀]
        gcongr
        exact le_of_lt hz)
  exact (hd.differentiableAt (hU.mem_nhds hqr)).differentiableWithinAt

end Helpers

/-- **Analytic properties of general qMZVs.** Let $(k_1, Q_1), \dots, (k_r, Q_r)$ be pairs of an
integer $k_j \ge 1$ and a polynomial $Q_j \in \mathbb{Q}[X]$ with $\deg Q_j \le k_j$ for every
$j$ and $Q_1(0) = 0$, and write the general qMZV as
$\zeta_q(k_1, \dots, k_r; Q_1, \dots, Q_r) = \sum_{n \ge 0} c_n q^n$. Then (i) for every complex
$q$ with $|q| < 1$ the series $\sum_{n \ge 0} c_n q^n$ converges absolutely; (ii) the function
$\tau \mapsto \sum_{n \ge 0} c_n e^{2 \pi i n \tau}$ is holomorphic on the upper half-plane
$\{\tau \in \mathbb{C} : \operatorname{Im} \tau > 0\}$; (iii) if $r \ge 1$ and $k_1 \ge 2$, then
$(1 - q)^{k_1 + \cdots + k_r} \sum_{n \ge 0} c_n q^n$ tends to
$\zeta(k_1, \dots, k_r) \prod_{j=1}^{r} Q_j(1)$ as the real number $q$ tends to $1$ from below,
where $\zeta(k_1, \dots, k_r) = \sum_{n_1 > \cdots > n_r > 0} n_1^{-k_1} \cdots n_r^{-k_r}$ is the
multiple zeta value.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024), Article A6,
Proposition 1 (`integers-2024-A6-prop-1`). -/
public theorem qMZV_summable_differentiableOn_tendsto (kQ : List (ℕ × Polynomial ℚ))
    (hk : ∀ p ∈ kQ, 1 ≤ p.1) (hQ : ∀ p ∈ kQ, p.2.natDegree ≤ p.1)
    (hQ₁ : ∀ p ∈ kQ.head?, p.2.eval 0 = 0) :
    (∀ q : ℂ, ‖q‖ < 1 → Summable fun n : ℕ => ((coeff n (qMZV kQ) : ℚ) : ℂ) * q ^ n) ∧
    DifferentiableOn ℂ
      (fun τ : ℂ => ∑' n : ℕ, ((coeff n (qMZV kQ) : ℚ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * τ) ^ n) {τ : ℂ | 0 < τ.im} ∧
    (∀ p ∈ kQ.head?, 2 ≤ p.1 →
      Filter.Tendsto (fun q : ℝ => (1 - q) ^ (kQ.map Prod.fst).sum *
          ∑' n : ℕ, ((coeff n (qMZV kQ) : ℚ) : ℝ) * q ^ n)
        (nhdsWithin 1 (Set.Iio 1))
        (nhds (multipleZetaValue (kQ.map Prod.fst) *
          ((kQ.map fun p => ((p.2.eval 1 : ℚ) : ℝ)).prod))))
    := by
  classical
  constructor
  · intro q hq
    exact (qMZV_norm_summable kQ hQ₁ q hq).of_norm
  · constructor
    · have he : Differentiable ℂ (fun τ : ℂ => Complex.exp (2 * Real.pi * Complex.I * τ)) := by
        fun_prop
      refine (differentiable_qMZV kQ hQ₁).fun_comp he.differentiableOn ?_
      intro τ hτ
      change ‖Complex.exp (2 * Real.pi * Complex.I * τ)‖ < 1
      rw [show (2 * Real.pi * Complex.I * τ : ℂ) =
        ((2 * Real.pi : ℝ) * τ) * Complex.I by push_cast; ring,
        Complex.norm_exp_mul_I, Real.exp_lt_one_iff]
      change 0 < τ.im at hτ
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      exact neg_neg_of_pos (mul_pos (by positivity) hτ)
    · cases kQ with
      | nil => simp
      | cons p w =>
        rcases p with ⟨k, P⟩
        intro p hp hk₂
        have hp' : (k, P) = p := by simpa using hp
        subst p
        exact tendsto_qMZV_cons w (fun a ha => hk a (by simp [ha])) hQ
          (hQ₁ (k, P) (by simp)) hk₂

end

end MetaMathlibExt
