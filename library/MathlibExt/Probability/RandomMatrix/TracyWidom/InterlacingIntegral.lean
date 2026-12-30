/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Lagrange
public import MathlibExt.Probability.RandomMatrix.TracyWidom.SignedVandermonde

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Tactic
import Mathlib.Topology.Algebra.Order.Polynomial
import Mathlib.Topology.Algebra.Polynomial

/-!
# Integrals over interlacing configurations

A change of variables from the roots of a monic polynomial to its values at given points, and the
Dixon–Anderson integral with all exponents equal to one half.

## Main definitions

* `secularMap` : the normalised values at given points of the monic polynomial with given roots.
* `interlaceAbove`, `interlaceBelow` : the configurations that interlace a given one.

## Main results

* `lintegral_image_secularMap` : the change of variables.
* `image_interlaceAbove` : the image of an interlacing region is the positive orthant.
* `lintegral_interlaceBelow` : the Dixon–Anderson integral.
-/

@[expose] public section

open Lagrange (nodal)
open Polynomial MeasureTheory Set Filter Topology
open scoped ENNReal

namespace MathlibExt.Probability.TracyWidom

noncomputable section

variable {d : ℕ}

/-- The Vandermonde determinant of a tuple of distinct real numbers is nonzero. -/
lemma vdm_ne_zero_of_injective {z : Fin d → ℝ} (h : Function.Injective z) : vdm z ≠ 0 :=
  Matrix.det_vandermonde_ne_zero_iff.2 h

private lemma abs_vdm_eq (z : Fin d → ℝ) : |vdm z| = ∏ i, ∏ j ∈ Finset.Ioi i, |z j - z i| := by
  rw [vdm, Matrix.det_vandermonde, Finset.abs_prod]
  exact Finset.prod_congr rfl fun i _ => Finset.abs_prod _ _

/-- The product of `|z_j - z_k|` over the ordered pairs `j ≠ k` is the square of the Vandermonde
determinant of `z`. -/
lemma prod_offdiag (z : Fin d → ℝ) :
    ∏ j, ∏ k ∈ Finset.univ.erase j, |z j - z k| = vdm z ^ 2 := by
  have h1 : ∀ j : Fin d, ∏ k ∈ Finset.univ.erase j, |z j - z k|
      = (∏ k ∈ Finset.Iio j, |z j - z k|) * ∏ k ∈ Finset.Ioi j, |z j - z k| := by
    intro j
    rw [← Finset.prod_union]
    · refine Finset.prod_congr ?_ fun _ _ => rfl
      ext k; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_Iio, Finset.mem_Ioi]
      exact lt_or_lt_iff_ne.symm
    · rw [Finset.disjoint_left]
      intro k hk hk'
      exact absurd (Finset.mem_Iio.1 hk) (not_lt.2 (Finset.mem_Ioi.1 hk').le)
  have h2 : ∏ j, ∏ k ∈ Finset.Iio j, |z j - z k| = ∏ k, ∏ j ∈ Finset.Ioi k, |z j - z k| :=
    Finset.prod_comm' (by simp)
  have h3 : ∏ j, ∏ k ∈ Finset.Ioi j, |z j - z k| = |vdm z| := by
    rw [abs_vdm_eq]
    exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => abs_sub_comm _ _
  simp only [h1, Finset.prod_mul_distrib, h2, h3, ← abs_vdm_eq]
  rw [← sq, sq_abs]

-- Determinant of the evaluations of the punctured products.
private lemma abs_det_punctured (y : Fin d → ℝ) {z : Fin d → ℝ} (hz : Function.Injective z) :
    |(Matrix.of fun i j => ∏ k ∈ Finset.univ.erase j, (y i - z k)).det| = |vdm y| * |vdm z| := by
  set p : Fin d → ℝ[X] := fun j => ∏ k ∈ Finset.univ.erase j, (X - C (z k)) with hp
  have hpd : ∀ j, (p j).degree < (d : WithBot ℕ) := by
    intro j
    rw [hp, degree_prod]
    simp only [degree_X_sub_C, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    have := j.pos
    exact_mod_cast Nat.sub_lt this one_pos
  set K : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun k j => (p j).coeff k with hK
  have hE : ∀ x : Fin d → ℝ, (Matrix.of fun i j => ∏ k ∈ Finset.univ.erase j, (x i - z k))
      = Matrix.vandermonde x * K := by
    intro x
    ext i j
    rw [Matrix.mul_apply]
    have h1 : ∏ k ∈ Finset.univ.erase j, (x i - z k) = (p j).eval (x i) := by
      simp [hp, eval_prod]
    rw [Matrix.of_apply, h1]
    conv_lhs => rw [as_sum_of_degree_lt (hpd j)]
    rw [eval_finsetSum, Finset.sum_range]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [eval_mul, eval_C, eval_pow, eval_X, Matrix.vandermonde_apply, hK, Matrix.of_apply, mul_comm]
  have hdiag : (Matrix.of fun i j => ∏ k ∈ Finset.univ.erase j, (z i - z k))
      = Matrix.diagonal fun j => ∏ k ∈ Finset.univ.erase j, (z j - z k) := by
    ext i j
    rw [Matrix.of_apply, Matrix.diagonal_apply]
    split_ifs with h
    · rw [h]
    · exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨h, Finset.mem_univ i⟩) (sub_self _)
  have hdz : |vdm z| * |K.det| = vdm z ^ 2 := by
    have h1 := congrArg Matrix.det (hE z)
    rw [hdiag, Matrix.det_diagonal, Matrix.det_mul] at h1
    have h2 := congrArg abs h1
    rw [abs_mul, Finset.abs_prod] at h2
    simp only [Finset.abs_prod] at h2
    rw [prod_offdiag] at h2
    exact h2.symm
  have hKd : |K.det| = |vdm z| := by
    have h0 : |vdm z| ≠ 0 := abs_ne_zero.2 (vdm_ne_zero_of_injective hz)
    rw [← sq_abs, sq] at hdz
    exact mul_left_cancel₀ h0 hdz
  rw [hE y, Matrix.det_mul, abs_mul, hKd]
  rfl

/-- The map that sends `z` to the tuple with entries `∏ⱼ (yᵢ - zⱼ) / sᵢ`: the values at the points
`yᵢ` of the monic polynomial with roots `zⱼ`, divided by `sᵢ`. -/
def secularMap (y s : Fin d → ℝ) (z : Fin d → ℝ) : Fin d → ℝ := fun i => (∏ j, (y i - z j)) / s i

private lemma secularMap_injOn {y s : Fin d → ℝ} (hy : Function.Injective y) (hs : ∀ i, s i ≠ 0) :
    InjOn (secularMap y s) {z | StrictAnti z} := by
  intro z hz z' hz' h
  simp only [mem_ofPred_eq] at hz hz'
  have h1 : ∀ i, ∏ j, (y i - z j) = ∏ j, (y i - z' j) := fun i => by
    have := congrFun h i
    simp only [secularMap] at this
    exact (div_left_inj₀ (hs i)).1 this
  set P : ℝ[X] := ∏ j, (X - C (z j)) with hP
  set P' : ℝ[X] := ∏ j, (X - C (z' j)) with hP'
  have hm : P.Monic := monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _
  have hm' : P'.Monic := monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _
  have hdeg : P.degree = d := by simp [hP, degree_prod]
  have hdeg' : P'.degree = d := by simp [hP', degree_prod]
  have hPP : P = P' := by
    refine eq_of_degree_sub_lt_of_eval_index_eq (s := Finset.univ) (v := y) hy.injOn ?_ ?_
    · rw [Finset.card_univ, Fintype.card_fin]
      have := degree_sub_lt_left (hdeg.trans hdeg'.symm) hm.ne_zero (by rw [hm, hm'])
      rwa [hdeg] at this
    · intro i _
      simp only [hP, hP', eval_prod, eval_sub, eval_X, eval_C]
      exact h1 i
  have hr : Set.range z = Set.range z' := by
    ext x
    have h2 : ∀ w : Fin d → ℝ, (x ∈ Set.range w ↔ (∏ j, (X - C (w j)) : ℝ[X]).eval x = 0) := by
      intro w
      simp only [eval_prod, eval_sub, eval_X, eval_C, Finset.prod_eq_zero_iff, Finset.mem_univ,
        true_and, mem_range, sub_eq_zero]
      exact exists_congr fun _ => eq_comm
    rw [h2, h2, ← hP, ← hP', hPP]
  exact Set.range_injOn_strictAnti_of_wellFoundedGT hz hz' hr

/-- The matrix with entries `-∏_{k ≠ j} (yᵢ - z_k) / sᵢ`: the Jacobian matrix of `secularMap y s` at
`z`. -/
private def secularJac (y s : Fin d → ℝ) (z : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => -(∏ k ∈ Finset.univ.erase j, (y i - z k)) / s i

private lemma hasFDerivAt_secularMap (y s z : Fin d → ℝ) :
    HasFDerivAt (secularMap y s) (LinearMap.toContinuousLinearMap
        (Matrix.toLin' (secularJac y s z))) z := by
  rw [hasFDerivAt_pi']
  intro i
  have h1 : ∀ j ∈ (Finset.univ : Finset (Fin d)), HasFDerivAt (fun z : Fin d → ℝ => y i - z j)
      (-(ContinuousLinearMap.proj j : (Fin d → ℝ) →L[ℝ] ℝ)) z := fun j _ =>
    ((ContinuousLinearMap.proj j : (Fin d → ℝ) →L[ℝ] ℝ).hasFDerivAt).const_sub (y i)
  have h2 := (HasFDerivAt.finsetProd h1).mul_const (s i)⁻¹
  have h3 : (fun z : Fin d → ℝ => secularMap y s z i) = fun z => (∏ j, (y i - z j)) * (s i)⁻¹ := by
    funext z; simp [secularMap, div_eq_mul_inv]
  rw [h3]
  refine h2.congr_fderiv ?_
  ext v
  simp only [_root_.smul_apply, _root_.sum_apply,
    _root_.neg_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply,
    Matrix.mulVec, dotProduct, secularJac, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma abs_det_secularJac {y s z : Fin d → ℝ} (hz : Function.Injective z) :
    |(secularJac y s z).det| = |vdm y| * |vdm z| / ∏ i, |s i| := by
  have h1 : secularJac y s z = Matrix.diagonal (fun i => -(s i)⁻¹)
      * Matrix.of fun i j => ∏ k ∈ Finset.univ.erase j, (y i - z k) := by
    ext i j
    rw [Matrix.diagonal_mul, secularJac, Matrix.of_apply, Matrix.of_apply]
    ring
  rw [h1, Matrix.det_mul, abs_mul, abs_det_punctured y hz, Matrix.det_diagonal, Finset.abs_prod]
  simp only [abs_neg, abs_inv, Finset.prod_inv_distrib]
  ring

/-- Let the `yᵢ` be distinct, the `sᵢ` nonzero, and `U` a measurable set of strictly decreasing
tuples. Then for every `g ≥ 0`, the integral of `g` over the image of `U` under `secularMap y s` is
the integral over `z ∈ U` of `(|Δ(y)| |Δ(z)| / ∏ᵢ |sᵢ|) g(secularMap y s z)`, where `Δ = vdm` is the
Vandermonde determinant. -/
lemma lintegral_image_secularMap {y s : Fin d → ℝ} (hy : Function.Injective y) (hs : ∀ i, s i ≠ 0)
    {U : Set (Fin d → ℝ)} (hU : MeasurableSet U) (hUs : U ⊆ {z | StrictAnti z})
    (g : (Fin d → ℝ) → ℝ≥0∞) :
    ∫⁻ r in secularMap y s '' U, g r = ∫⁻ z in U,
      ENNReal.ofReal (|vdm y| * |vdm z| / ∏ i, |s i|) * g (secularMap y s z) := by
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hU
    (fun z _ => (hasFDerivAt_secularMap y s z).hasFDerivWithinAt)
        ((secularMap_injOn hy hs).mono hUs) g]
  refine setLIntegral_congr_fun hU fun z hz => ?_
  have h1 : (LinearMap.toContinuousLinearMap (Matrix.toLin' (secularJac y s z))).det
      = (secularJac y s z).det := by
    rw [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin']
  simp only [h1, abs_det_secularJac (hUs hz).injective]

-- Monic polynomials agreeing at `d` points coincide.
private lemma monic_eq_of_eval_eq {P P' : ℝ[X]} (hm : P.Monic) (hm' : P'.Monic)
    (hdeg : P.degree = d) (hdeg' : P'.degree = d) {y : Fin d → ℝ} (hy : Function.Injective y)
    (h : ∀ i, P.eval (y i) = P'.eval (y i)) : P = P' := by
  refine eq_of_degree_sub_lt_of_eval_index_eq (s := Finset.univ) (v := y) hy.injOn ?_
    fun i _ => h i
  rw [Finset.card_univ, Fintype.card_fin]
  have := degree_sub_lt_left (hdeg.trans hdeg'.symm) hm.ne_zero (by rw [hm, hm'])
  rwa [hdeg] at this

private lemma degree_nodal_univ (z : Fin d → ℝ) : (nodal Finset.univ z).degree = d := by
  simp [Lagrange.degree_nodal]

/-- The polynomial `∏ⱼ (X - yⱼ) + ∑ᵢ aᵢ ∏_{j ≠ i} (X - yⱼ)`. -/
def interpPoly (y a : Fin d → ℝ) : ℝ[X] :=
  nodal Finset.univ y + ∑ i, C (a i) * ∏ j ∈ Finset.univ.erase i, (X - C (y j))

private lemma interpPoly_rem_degree (y a : Fin d → ℝ) :
    (∑ i, C (a i) * ∏ j ∈ Finset.univ.erase i, (X - C (y j))).degree < (d : WithBot ℕ) := by
  refine mem_degreeLT.1 (Submodule.sum_mem _ fun i _ => mem_degreeLT.2 ?_)
  refine (degree_C_mul_le' _ _).trans_lt ?_
  rw [degree_prod]
  simp only [degree_X_sub_C, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  exact_mod_cast Nat.sub_lt i.pos one_pos

private lemma interpPoly_monic (y a : Fin d → ℝ) : (interpPoly y a).Monic :=
  (Lagrange.nodal_monic (s := Finset.univ) (v := y)).add_of_left
      (by rw [degree_nodal_univ]; exact interpPoly_rem_degree y a)

private lemma interpPoly_degree (y a : Fin d → ℝ) : (interpPoly y a).degree = d := by
  rw [interpPoly, degree_add_eq_left_of_degree_lt
      (by rw [degree_nodal_univ]; exact interpPoly_rem_degree y a),
    degree_nodal_univ]

private lemma interpPoly_eval (y a : Fin d → ℝ) (t : ℝ) : (interpPoly y a).eval t
    = ∏ j, (t - y j) + ∑ i, a i * ∏ j ∈ Finset.univ.erase i, (t - y j) := by
  simp [interpPoly, Lagrange.eval_nodal, eval_finsetSum, eval_prod]

private lemma interpPoly_eval_node (y a : Fin d → ℝ) (i : Fin d) : (interpPoly y a).eval (y i)
    = a i * ∏ j ∈ Finset.univ.erase i, (y i - y j) := by
  rw [interpPoly_eval, Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _), zero_add,
    Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  intro k _ hk
  rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hk.symm, Finset.mem_univ i⟩) (sub_self _), mul_zero]

private lemma nodeProd_ne_zero {y : Fin d → ℝ} (hy : Function.Injective y) (i : Fin d) :
    ∏ j ∈ Finset.univ.erase i, (y i - y j) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ hj => sub_ne_zero.2 fun h => (Finset.mem_erase.1 hj).1 (hy h).symm

-- Sign of the node products of a decreasing sequence.
private lemma nodeProd_sign {y : Fin d → ℝ} (hy : StrictAnti y) (i : Fin d) :
    0 < (-1) ^ (i : ℕ) * ∏ j ∈ Finset.univ.erase i, (y i - y j) := by
  have h1 : Finset.univ.erase i = Finset.Iio i ∪ Finset.Ioi i := by
    ext k; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_Iio, Finset.mem_Ioi]
    exact lt_or_lt_iff_ne.symm
  have h2 : Disjoint (Finset.Iio i) (Finset.Ioi i) := by
    rw [Finset.disjoint_left]
    intro k hk hk'
    exact absurd (Finset.mem_Iio.1 hk) (not_lt.2 (Finset.mem_Ioi.1 hk').le)
  rw [h1, Finset.prod_union h2, ← mul_assoc]
  refine mul_pos ?_ (Finset.prod_pos fun k hk => sub_pos.2 (hy (Finset.mem_Ioi.1 hk)))
  have h3 : ∏ j ∈ Finset.Iio i, (y i - y j) = (-1) ^ (i : ℕ) * ∏ j ∈ Finset.Iio i, (y j - y i) := by
    have : ∀ j, y i - y j = (-1) * (y j - y i) := fun j => by ring
    simp only [this, Finset.prod_mul_distrib, Finset.prod_const, Fin.card_Iio]
  rw [h3, ← mul_assoc, ← mul_pow]
  norm_num
  exact Finset.prod_pos fun k hk => sub_pos.2 (hy (Finset.mem_Iio.1 hk))

-- A monic polynomial changing sign on `d` separated intervals splits with one root in each.
private lemma exists_roots_of_sign_changes {Q : ℝ[X]} (hm : Q.Monic) (hdeg : Q.degree = d)
    {l u : Fin d → ℝ} (hlu : ∀ i, l i < u i) (hsep : ∀ i j, i < j → u j ≤ l i)
    (hsgn : ∀ i, Q.eval (l i) * Q.eval (u i) < 0) :
    ∃ z : Fin d → ℝ, (∀ i, z i ∈ Ioo (l i) (u i)) ∧ StrictAnti z ∧ Q = nodal Finset.univ z := by
  have h1 : ∀ i, ∃ x ∈ Ioo (l i) (u i), Q.eval x = 0 := by
    intro i
    rcases mul_neg_iff.1 (hsgn i) with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · exact intermediate_value_Ioo' (hlu i).le Q.continuous.continuousOn ⟨h3, h2⟩
    · exact intermediate_value_Ioo (hlu i).le Q.continuous.continuousOn ⟨h2, h3⟩
  choose z hz hz0 using h1
  have hanti : StrictAnti z := fun i j hij =>
    (hz j).2.trans_le ((hsep i j hij).trans (hz i).1.le)
  refine ⟨z, hz, hanti, monic_eq_of_eval_eq hm
    (Lagrange.nodal_monic (s := Finset.univ) (v := z)) hdeg (degree_nodal_univ z)
    hanti.injective fun i => ?_⟩
  rw [hz0, Lagrange.eval_nodal, Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)]

-- A monic polynomial is determined by its values at the nodes.
private lemma nodal_eq_interpPoly {y : Fin d → ℝ} (hy : Function.Injective y) (z : Fin d → ℝ) :
    nodal Finset.univ z = interpPoly y fun i =>
      (∏ j, (y i - z j)) / ∏ j ∈ Finset.univ.erase i, (y i - y j) := by
  refine monic_eq_of_eval_eq (Lagrange.nodal_monic (s := Finset.univ) (v := z))
      (interpPoly_monic y _) (degree_nodal_univ z)
    (interpPoly_degree y _) hy fun i => ?_
  rw [interpPoly_eval_node, Lagrange.eval_nodal, div_mul_cancel₀ _ (nodeProd_ne_zero hy i)]

section Secular

variable {e : ℕ}

private lemma exists_succ_of_lt {i j : Fin (e + 1)} (h : i < j) : ∃ k : Fin e, j = k.succ :=
  ⟨j.pred (by rintro rfl; exact absurd h (Fin.not_lt_zero i)), (Fin.succ_pred _ _).symm⟩

/-- The tuples `z` with `yᵢ < zᵢ` for every `i` and `zⱼ < yᵢ` for all `i < j`: for a decreasing `y`,
the tuples interlacing `y` from above. -/
def interlaceAbove (y : Fin (e + 1) → ℝ) : Set (Fin (e + 1) → ℝ) :=
  {z | (∀ i, y i < z i) ∧ ∀ i j, i < j → z j < y i}

/-- For every real tuple `y`, the tuples in `interlaceAbove y` are strictly decreasing. -/
lemma interlaceAbove_strictAnti (y : Fin (e + 1) → ℝ) : interlaceAbove y ⊆ {z | StrictAnti z} :=
  fun _ hz i j hij => (hz.2 i j hij).trans (hz.1 i)

/-- The numbers `-∏_{j ≠ i} (yᵢ - yⱼ)`. -/
def aboveNorm (y : Fin (e + 1) → ℝ) (i : Fin (e + 1)) : ℝ := -∏ j ∈ Finset.univ.erase i, (y i - y j)

/-- For a strictly decreasing tuple `y` of real numbers, the numbers
`aboveNorm y i = -∏_{j ≠ i} (yᵢ - yⱼ)` are nonzero. -/
lemma aboveNorm_ne_zero {y : Fin (e + 1) → ℝ} (hy : StrictAnti y) (i : Fin (e + 1)) : aboveNorm y i
    ≠ 0 :=
  neg_ne_zero.2 (nodeProd_ne_zero hy.injective i)

/-- Let `y` be a strictly decreasing tuple of `e + 1` real numbers, let `z` be any tuple of `e + 1`
real numbers, and put `r = secularMap y (aboveNorm y) z`. Then
`∏ⱼ (X - zⱼ) = ∏ⱼ (X - yⱼ) - ∑ᵢ rᵢ ∏_{j ≠ i} (X - yⱼ)`. -/
lemma nodal_eq_of_mem_interlaceAbove {y : Fin (e + 1) → ℝ} (hy : StrictAnti y) (z : Fin (e + 1) → ℝ)
    :
    nodal Finset.univ z = interpPoly y fun i => -secularMap y (aboveNorm y) z i := by
  rw [nodal_eq_interpPoly hy.injective z]
  congr 1
  funext i
  rw [secularMap, aboveNorm, div_neg, neg_neg]

/-- For a strictly decreasing tuple `y` of real numbers, the image of `interlaceAbove y` under the
map `secularMap y (aboveNorm y)` is the set of the tuples with positive entries. -/
lemma image_interlaceAbove {y : Fin (e + 1) → ℝ} (hy : StrictAnti y) :
    secularMap y (aboveNorm y) '' interlaceAbove y = {r | ∀ i, 0 < r i} := by
  ext r
  constructor
  · rintro ⟨z, hz, rfl⟩ i
    have h1 : secularMap y (aboveNorm y) z i = (z i - y i) *
        ∏ j ∈ Finset.univ.erase i, ((y i - z j) / (y i - y j)) := by
      rw [secularMap, aboveNorm, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          Finset.prod_div_distrib,
        div_neg]
      ring
    rw [h1]
    refine mul_pos (sub_pos.2 (hz.1 i)) (Finset.prod_pos fun j hj => ?_)
    rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hj) with h | h
    · exact div_pos_of_neg_of_neg (by linarith [hz.1 j, hy h]) (by linarith [hy h])
    · exact div_pos (by linarith [hz.2 i j h]) (by linarith [hy h])
  · intro hr
    set Q := interpPoly y fun i => -r i with hQ
    have hQy : ∀ i, Q.eval (y i) = -(r i * ∏ j ∈ Finset.univ.erase i, (y i - y j)) := fun i => by
      rw [hQ, interpPoly_eval_node, neg_mul]
    have hdeg : Q.degree = ((e + 1 : ℕ) : WithBot ℕ) := interpPoly_degree y _
    have htop : Tendsto (fun x => Q.eval x) atTop atTop :=
      Q.tendsto_atTop_of_leadingCoeff_nonneg (by rw [hdeg]; exact_mod_cast Nat.succ_pos e)
        (by rw [(interpPoly_monic y _).leadingCoeff]; norm_num)
    obtain ⟨R, hR0, hRy⟩ := ((htop.eventually_gt_atTop 0).and (eventually_gt_atTop (y 0))).exists
    obtain ⟨z, hz, hanti, hQz⟩ := exists_roots_of_sign_changes (Q := Q) (interpPoly_monic y _) hdeg
      (l := y) (u := Fin.cons R fun i : Fin e => y i.castSucc) (fun i => by
        refine Fin.cases ?_ (fun i => ?_) i
        · simpa using hRy
        · simpa using hy (Fin.castSucc_lt_succ)) (fun i j hij => by
        obtain ⟨k, rfl⟩ := exists_succ_of_lt hij
        simp only [Fin.cons_succ]
        exact hy.antitone (Fin.le_castSucc_iff.2 hij)) (fun i => by
        refine Fin.cases ?_ (fun i => ?_) i
        · simp only [Fin.cons_zero]
          refine mul_neg_of_neg_of_pos ?_ hR0
          have h2 := nodeProd_sign hy 0
          simp only [Fin.val_zero, pow_zero, one_mul] at h2
          rw [hQy]
          exact neg_neg_of_pos (mul_pos (hr 0) h2)
        · simp only [Fin.cons_succ]
          rw [hQy, hQy]
          have h2 := nodeProd_sign hy i.succ
          have h3 := nodeProd_sign hy i.castSucc
          simp only [Fin.val_succ, Fin.val_castSucc, pow_succ] at h2 h3
          have h4 : ((-1 : ℝ) ^ (i : ℕ)) * (-1) ^ (i : ℕ) = 1 := by rw [← mul_pow]; norm_num
          have h5 := mul_pos h2 h3
          have h6 := mul_pos (hr i.succ) (hr i.castSucc)
          have h7 := mul_pos h6 h5
          nlinarith [h7, h4])
    refine ⟨z, ⟨fun i => (hz i).1, fun i j hij => ?_⟩, ?_⟩
    · obtain ⟨k, rfl⟩ := exists_succ_of_lt hij
      have h1 := (hz k.succ).2
      simp only [Fin.cons_succ] at h1
      exact h1.trans_le (hy.antitone (Fin.le_castSucc_iff.2 hij))
    · funext i
      have h1 := hQy i
      rw [hQz, Lagrange.eval_nodal] at h1
      rw [secularMap, h1, aboveNorm, neg_div_neg_eq,
          mul_div_cancel_right₀ _ (nodeProd_ne_zero hy.injective i)]

end Secular

section DixonAnderson

variable {p : ℕ}

/-- The tuples `x` of length `p` with `l_{i+1} < xᵢ < l_i` for every `i < p`, where `l` has length
`p + 1`. -/
def interlaceBelow (l : Fin (p + 1) → ℝ) : Set (Fin p → ℝ) :=
  {x | ∀ i : Fin p, l i.succ < x i ∧ x i < l i.castSucc}

/-- For a strictly decreasing tuple `l` of real numbers, the tuples in `interlaceBelow l` are
strictly decreasing. -/
lemma interlaceBelow_strictAnti {l : Fin (p + 1) → ℝ} (hl : StrictAnti l) :
    interlaceBelow l ⊆ {z | StrictAnti z} := fun _ hx i j hij =>
  ((hx j).2.trans_le (hl.antitone (Fin.succ_le_castSucc_iff.2 hij))).trans (hx i).1

/-- For every tuple `l` of real numbers, the set `interlaceBelow l` is measurable. -/
lemma measurableSet_interlaceBelow (l : Fin (p + 1) → ℝ) : MeasurableSet (interlaceBelow l) := by
  have : interlaceBelow l = ⋂ i : Fin p, {x | l i.succ < x i ∧ x i < l i.castSucc} := by
    ext; simp [interlaceBelow]
  rw [this]
  exact MeasurableSet.iInter fun i =>
      (measurableSet_lt measurable_const (measurable_pi_apply i)).inter
    (measurableSet_lt (measurable_pi_apply i) measurable_const)

/-- The numbers `∏_{j ≠ i} (l_i - l_j)`, for `i < p`, where `j` runs over the `p + 1` indices of
`l`. -/
private def belowNorm (l : Fin (p + 1) → ℝ) (i : Fin p) : ℝ :=
  (∏ j ∈ Finset.univ.erase i, (l i.castSucc - l j.castSucc)) * (l i.castSucc - l (Fin.last p))

private lemma castSucc_strictAnti {l : Fin (p + 1) → ℝ} (hl : StrictAnti l) :
    StrictAnti fun i : Fin p => l i.castSucc := fun _ _ h => hl (Fin.castSucc_lt_castSucc_iff.2 h)

private lemma belowNorm_ne_zero {l : Fin (p + 1) → ℝ} (hl : StrictAnti l) (i : Fin p) :
    belowNorm l i ≠ 0 :=
  mul_ne_zero (nodeProd_ne_zero (castSucc_strictAnti hl).injective i)
    (sub_ne_zero.2 (hl (Fin.castSucc_lt_last i)).ne')

private lemma interpPoly_eval_last (l : Fin (p + 1) → ℝ) (r : Fin p → ℝ) :
    (interpPoly (fun i : Fin p => l i.castSucc) fun i => r i * (l i.castSucc - l (Fin.last p))).eval
      (l (Fin.last p)) = (∏ j : Fin p, (l (Fin.last p) - l j.castSucc)) * (1 - ∑ i, r i) := by
  rw [interpPoly_eval, mul_sub, mul_one, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  ring

private lemma nodal_eq_of_mem_interlaceBelow {l : Fin (p + 1) → ℝ} (hl : StrictAnti l)
    (x : Fin p → ℝ) :
    nodal Finset.univ x = interpPoly (fun i : Fin p => l i.castSucc)
      fun i => secularMap (fun i : Fin p => l i.castSucc) (belowNorm l) x i
        * (l i.castSucc - l (Fin.last p)) := by
  rw [nodal_eq_interpPoly (castSucc_strictAnti hl).injective x]
  congr 1
  funext i
  have h1 : l i.castSucc - l (Fin.last p) ≠ 0 := sub_ne_zero.2 (hl (Fin.castSucc_lt_last i)).ne'
  rw [secularMap, belowNorm]
  field_simp

private lemma one_sub_sum_secularMap {l : Fin (p + 1) → ℝ} (hl : StrictAnti l) (x : Fin p → ℝ) :
    ∏ j, (l (Fin.last p) - x j) = (∏ j : Fin p, (l (Fin.last p) - l j.castSucc))
      * (1 - ∑ i, secularMap (fun i : Fin p => l i.castSucc) (belowNorm l) x i) := by
  rw [← Lagrange.eval_nodal, nodal_eq_of_mem_interlaceBelow hl, interpPoly_eval_last]

private lemma image_interlaceBelow {l : Fin (p + 1) → ℝ} (hl : StrictAnti l) :
    secularMap (fun i : Fin p => l i.castSucc) (belowNorm l) '' interlaceBelow l
      = {r | (∀ i, 0 < r i) ∧ ∑ i, r i < 1} := by
  have hy := castSucc_strictAnti hl
  ext r
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨fun i => ?_, ?_⟩
    · have h1 : secularMap (fun i : Fin p => l i.castSucc) (belowNorm l) x i
          = (l i.castSucc - x i) / (l i.castSucc - l (Fin.last p)) *
          ∏ j ∈ Finset.univ.erase i, ((l i.castSucc - x j) / (l i.castSucc - l j.castSucc)) := by
        rw [secularMap, belowNorm, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
            Finset.prod_div_distrib,
          mul_comm (∏ j ∈ Finset.univ.erase i, (l i.castSucc - l j.castSucc)), mul_div_mul_comm]
      rw [h1]
      refine mul_pos (div_pos (by linarith [(hx i).2]) (by linarith [hl (Fin.castSucc_lt_last i)]))
        (Finset.prod_pos fun j hj => ?_)
      rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hj) with h | h
      · have h2 : l i.castSucc ≤ l j.succ := hl.antitone (Fin.succ_le_castSucc_iff.2 h)
        exact div_pos_of_neg_of_neg (by linarith [(hx j).1]) (by linarith [hy h])
      · have h2 : l j.castSucc < l i.castSucc := hy h
        exact div_pos (by linarith [(hx j).2]) (by linarith)
    · have h1 := one_sub_sum_secularMap hl x
      have h2 : 0 < ∏ j : Fin p, ((l (Fin.last p) - x j) / (l (Fin.last p) - l j.castSucc)) := by
        refine Finset.prod_pos fun j _ => div_pos_of_neg_of_neg ?_
          (by linarith [hl (Fin.castSucc_lt_last j)])
        have h3 : l (Fin.last p) ≤ l j.succ := hl.antitone (Fin.le_last _)
        linarith [(hx j).1]
      have h3 : ∏ j : Fin p, (l (Fin.last p) - l j.castSucc) ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun j _ => sub_ne_zero.2 (hl (Fin.castSucc_lt_last j)).ne
      rw [Finset.prod_div_distrib, h1, mul_div_cancel_left₀ _ h3] at h2
      linarith
  · rintro ⟨hr, hr1⟩
    set Q := interpPoly (fun i : Fin p => l i.castSucc)
      fun i => r i * (l i.castSucc - l (Fin.last p)) with hQ
    have hsg : ∀ k : Fin (p + 1), 0 < (-1) ^ (k : ℕ) * Q.eval (l k) := by
      intro k
      refine Fin.lastCases ?_ (fun i => ?_) k
      · rw [hQ, interpPoly_eval_last, Fin.val_last, ← mul_assoc]
        refine mul_pos ?_ (by linarith)
        have : ∀ j : Fin p, l (Fin.last p) - l j.castSucc
            = (-1) * (l j.castSucc - l (Fin.last p)) := fun j => by ring
        simp only [this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
        rw [← mul_assoc, ← mul_pow]
        norm_num
        exact Finset.prod_pos fun j _ => by linarith [hl (Fin.castSucc_lt_last j)]
      · have h1 := interpPoly_eval_node (fun i : Fin p => l i.castSucc)
          (fun i => r i * (l i.castSucc - l (Fin.last p))) i
        have h2 := nodeProd_sign hy i
        rw [hQ, h1, Fin.val_castSucc]
        have h3 : 0 < l i.castSucc - l (Fin.last p) := by linarith [hl (Fin.castSucc_lt_last i)]
        have h4 := mul_pos (mul_pos (hr i) h3) h2
        linarith
    have hdeg : Q.degree = (p : WithBot ℕ) := interpPoly_degree _ _
    obtain ⟨x, hx, -, hQx⟩ := exists_roots_of_sign_changes (Q := Q) (interpPoly_monic _ _) hdeg
      (l := fun i : Fin p => l i.succ) (u := fun i : Fin p => l i.castSucc)
      (fun i => hl Fin.castSucc_lt_succ)
      (fun i j hij => hl.antitone (Fin.succ_le_castSucc_iff.2 hij)) (fun i => by
        have h2 := hsg i.succ
        have h3 := hsg i.castSucc
        simp only [Fin.val_succ, Fin.val_castSucc, pow_succ] at h2 h3
        have h4 : ((-1 : ℝ) ^ (i : ℕ)) * (-1) ^ (i : ℕ) = 1 := by rw [← mul_pow]; norm_num
        have h5 := mul_pos h2 h3
        nlinarith [h5, h4])
    refine ⟨x, hx, ?_⟩
    funext i
    have h1 := interpPoly_eval_node (fun i : Fin p => l i.castSucc)
      (fun i => r i * (l i.castSucc - l (Fin.last p))) i
    rw [← hQ, hQx, Lagrange.eval_nodal] at h1
    rw [secularMap, h1]
    have h2 := belowNorm_ne_zero hl i
    rw [div_eq_iff h2, belowNorm]; ring

/-- The integral of `(r₀ ⋯ r_{p-1} (1 - ∑ᵢ rᵢ))^{-1/2}` over the `r` with `rᵢ > 0` for every `i` and
`∑ᵢ rᵢ < 1`. -/
def dixonConst (p : ℕ) : ℝ≥0∞ := ∫⁻ r in {r : Fin p → ℝ | (∀ i, 0 < r i) ∧ ∑ i, r i < 1},
  ENNReal.ofReal (1 / √((∏ i, r i) * (1 - ∑ i, r i)))

/-- **Dixon–Anderson integral with exponents one half.** Let `l₀ > l₁ > ⋯ > l_p` be real numbers.
The integral of `|Δ(x)| ∏ᵢ ∏ⱼ |lⱼ - xᵢ|^{-1/2}` over the `x` with `l_{i+1} < xᵢ < l_i` for every
`i < p`, where `Δ = vdm` is the Vandermonde determinant, is `dixonConst p`; in particular it does
not depend on `l`. -/
lemma lintegral_interlaceBelow {l : Fin (p + 1) → ℝ} (hl : StrictAnti l) :
    ∫⁻ x in interlaceBelow l, ENNReal.ofReal (|vdm x| / √(∏ i, ∏ j, |l j - x i|))
        = dixonConst p := by
  have hy := castSucc_strictAnti hl
  rw [dixonConst, ← image_interlaceBelow hl,
      lintegral_image_secularMap hy.injective (belowNorm_ne_zero hl)
    (measurableSet_interlaceBelow l) (interlaceBelow_strictAnti hl)]
  refine setLIntegral_congr_fun (measurableSet_interlaceBelow l) fun x hx => ?_
  have hmem : secularMap (fun i : Fin p => l i.castSucc) (belowNorm l) x
      ∈ {r | (∀ i, 0 < r i) ∧ ∑ i, r i < 1} := by
    rw [← image_interlaceBelow hl]; exact mem_image_of_mem _ hx
  set V := vdm fun i : Fin p => l i.castSucc with hV
  have hV0 : V ≠ 0 := vdm_ne_zero_of_injective hy.injective
  set Y := ∏ i : Fin p, (l i.castSucc - l (Fin.last p)) with hY
  have hY0 : 0 < Y := Finset.prod_pos fun i _ => by linarith [hl (Fin.castSucc_lt_last i)]
  have hS : ∏ i, |belowNorm l i| = V ^ 2 * Y := by
    simp only [belowNorm, abs_mul, Finset.prod_mul_distrib, Finset.abs_prod]
    rw [prod_offdiag]
    congr 1
    exact Finset.prod_congr rfl fun i _ => abs_of_pos (by linarith [hl (Fin.castSucc_lt_last i)])
  set D1 := ∏ i : Fin p, ∏ j : Fin p, |l i.castSucc - x j| with hD1
  set D2 := ∏ j : Fin p, |l (Fin.last p) - x j| with hD2
  have hD : ∏ i, ∏ j, |l j - x i| = D1 * D2 := by
    have hD1' : D1 = ∏ j : Fin p, ∏ i : Fin p, |l i.castSucc - x j| := by
      rw [hD1]; exact Finset.prod_comm
    rw [hD1', hD2, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => Fin.prod_univ_castSucc fun j => |l j - x i|
  have h1 : ∏ i, secularMap (fun i : Fin p => l i.castSucc) (belowNorm l) x i
      = D1 / (V ^ 2 * Y) := by
    rw [← hS, hD1, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.abs_prod, ← abs_div]
    exact (abs_of_pos (hmem.1 i)).symm
  have h2 : 1 - ∑ i, secularMap (fun i : Fin p => l i.castSucc) (belowNorm l) x i = D2 / Y := by
    have h3 := congrArg abs (one_sub_sum_secularMap hl x)
    rw [abs_mul, Finset.abs_prod, Finset.abs_prod, abs_of_pos (by linarith [hmem.2] :
      0 < 1 - ∑ i, secularMap (fun i : Fin p => l i.castSucc) (belowNorm l) x i)] at h3
    have h4 : ∏ j : Fin p, |l (Fin.last p) - l j.castSucc| = Y :=
      Finset.prod_congr rfl fun i _ => by
        rw [abs_sub_comm]; exact abs_of_pos (by linarith [hl (Fin.castSucc_lt_last i)])
    rw [h4] at h3
    rw [hD2, h3]; field_simp
  have hD10 : 0 < D1 := by
    have := Finset.prod_pos fun i (_ : i ∈ Finset.univ) => hmem.1 i
    rw [h1] at this
    have h5 : 0 < V ^ 2 * Y := by positivity
    exact (div_pos_iff_of_pos_right h5).1 this
  have hD20 : 0 < D2 := by
    have := hmem.2
    have h6 : 0 < D2 / Y := by rw [← h2]; linarith
    exact (div_pos_iff_of_pos_right hY0).1 h6
  rw [h1, h2, hS, hD, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have h7 : D1 / (V ^ 2 * Y) * (D2 / Y) = (D1 * D2) / (|V| * Y) ^ 2 := by
    rw [mul_pow, sq_abs]; field_simp
  have hV' : 0 < |V| := abs_pos.2 hV0
  rw [h7, Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
  have h8 : 0 < √(D1 * D2) := Real.sqrt_pos.2 (by positivity)
  have h9 : V ^ 2 = |V| ^ 2 := (sq_abs V).symm
  rw [h9]
  field_simp

end DixonAnderson

end

end MathlibExt.Probability.TracyWidom
