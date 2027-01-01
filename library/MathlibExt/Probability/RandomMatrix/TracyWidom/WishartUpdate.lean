/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import MathlibExt.Probability.RandomMatrix.TracyWidom.InterlacingIntegral

import Mathlib.Tactic
import MathlibExt.LinearAlgebra.Matrix.DeterminantLemma
import MathlibExt.MeasureTheory.Measure.PiWithDensity
import MathlibExt.Probability.Distributions.CochranTheorem
import MathlibExt.Probability.Independence.SequenceConsequences

/-!
# Rank-one updates of Wishart matrices

The characteristic polynomial of `diag(x, 0) + v vᵀ`, and the law of the squared entries of a
standard Gaussian vector `v` with the last ones summed.

## Main definitions

* `blockMass` : the squared entries of a vector, the last ones summed.
* `OrthoInvariant` : invariance of a function of matrices under orthogonal conjugation.
* `gaussianVec` : the standard Gaussian law on `ℝⁿ`.
* `eigDensity` : the unnormalised eigenvalue density.

## Main results

* `charpoly_zeroExt_add` : the characteristic polynomial of the update.
* `OrthoInvariant.eq_of_charpoly` : an invariant function of a symmetric matrix depends only on
  its characteristic polynomial.
* `lintegral_blockMass` : the law of `blockMass v`.
-/

@[expose] public section

open Lagrange (nodal)
open Polynomial MeasureTheory Set Filter Topology ProbabilityTheory Matrix
open scoped ENNReal

namespace MathlibExt.Probability.TracyWidom

noncomputable section

/-- The tuple of length `n` that agrees with `x` on the indices less than `p` and vanishes on the
others. -/
def zeroExt (n : ℕ) {p : ℕ} (x : Fin p → ℝ) : Fin n → ℝ :=
  fun i => if h : (i : ℕ) < p then x ⟨i, h⟩ else 0

/-- For a tuple `x` of length `p`, the first `p` entries of `zeroExt (p + q) x` are the entries of
`x`. -/
lemma zeroExt_castAdd {p q : ℕ} (x : Fin p → ℝ) (i : Fin p) : zeroExt (p + q) x (Fin.castAdd q i) =
    x i := by
  simp [zeroExt]

/-- For a tuple `x` of length `p`, the last `q` entries of `zeroExt (p + q) x` are `0`. -/
lemma zeroExt_natAdd {p q : ℕ} (x : Fin p → ℝ) (i : Fin q) :
    zeroExt (p + q) x (Fin.natAdd p i) = 0 := by
  simp [zeroExt]

private lemma zeroExt_snoc (n : ℕ) {p : ℕ} (x : Fin p → ℝ) :
    zeroExt n (Fin.snoc x 0 : Fin (p + 1) → ℝ) = zeroExt n x := by
  funext i
  simp only [zeroExt, Fin.snoc]
  by_cases h : (i : ℕ) < p
  · simp [h, h.trans (Nat.lt_succ_self p)]
  · by_cases h' : (i : ℕ) < p + 1
    · simp [h]
    · simp [h, h']

/-- The map `x ↦ zeroExt n x` from `ℝᵖ` to `ℝⁿ` is measurable. -/
lemma measurable_zeroExt (n p : ℕ) : Measurable (zeroExt n : (Fin p → ℝ) → Fin n → ℝ) := by
  refine measurable_pi_iff.2 fun i => ?_
  unfold zeroExt
  split_ifs
  · exact measurable_pi_apply _
  · exact measurable_const

-- Characteristic polynomial of a rank-one update of a diagonal matrix.
private lemma charpoly_diagonal_add {n : ℕ} (d v : Fin n → ℝ) :
    (diagonal d + vecMulVec v v).charpoly
      = ∏ i, (X - C (d i)) - ∑ i, C (v i ^ 2) * ∏ j ∈ Finset.univ.erase i, (X - C (d j)) := by
  have h1 : charmatrix (diagonal d + vecMulVec v v)
      = diagonal (fun i => X - C (d i)) + vecMulVec (fun i => -C (v i)) (fun i => C (v i)) := by
    ext i j : 2
    simp only [charmatrix_apply, Matrix.add_apply, vecMulVec_apply, diagonal_apply]
    split_ifs with h
    · subst h; simp only [map_add, map_mul]; ring_nf
    · simp only [map_add, map_mul, map_zero]; ring_nf
  rw [Matrix.charpoly, h1, det_add_vecMulVec, det_diagonal, adjugate_diagonal, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  simp only [dotProduct, mulVec_diagonal, map_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- The characteristic polynomial of the `(p + q) × (p + q)` diagonal matrix with the diagonal
entries `z₀, …, z_{p-1}, 0, …, 0` is `X^q ∏ⱼ (X - zⱼ)`. -/
lemma charpoly_diagonal_zeroExt {p q : ℕ} (z : Fin p → ℝ) :
    (diagonal (zeroExt (p + q) z)).charpoly = X ^ q * nodal Finset.univ z := by
  rw [charpoly_diagonal, Fin.prod_univ_add, Lagrange.nodal_eq, mul_comm]
  simp [zeroExt_castAdd, zeroExt_natAdd]

/-- The tuple `(v₀², …, v_{p-1}², v_p² + ⋯ + v_{p+q}²)` attached to `v ∈ ℝ^{p+1+q}`. -/
def blockMass {p q : ℕ} (v : Fin (p + 1 + q) → ℝ) : Fin (p + 1) → ℝ :=
  Fin.snoc (fun i : Fin p => v (Fin.castAdd q i.castSucc) ^ 2)
    (v (Fin.castAdd q (Fin.last p)) ^ 2 + ∑ i : Fin q, v (Fin.natAdd (p + 1) i) ^ 2)

private lemma prod_erase_eq {ι M : Type*} [Fintype ι] [DecidableEq ι] [CommMonoid M] (f : ι → M)
    (i : ι) :
    ∏ j ∈ Finset.univ.erase i, f j = ∏ j, if j = i then 1 else f j := by
  rw [← Finset.mul_prod_erase Finset.univ (fun j => if j = i then 1 else f j) (Finset.mem_univ i)]
  rw [ite_eq_left rfl, one_mul]
  exact Finset.prod_congr rfl fun j hj => by rw [ite_eq_right (Finset.ne_of_mem_erase hj)]

private lemma prod_erase_castAdd {p q : ℕ} {M : Type*} [CommMonoid M] (f : Fin (p + q) → M)
    (i : Fin p) :
    ∏ j ∈ Finset.univ.erase (Fin.castAdd q i), f j
      = (∏ j ∈ Finset.univ.erase i, f (Fin.castAdd q j)) * ∏ j : Fin q, f (Fin.natAdd p j) := by
  rw [prod_erase_eq, prod_erase_eq, Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun j _ => ?_
    simp only [Fin.castAdd_inj]
  · refine Finset.prod_congr rfl fun j _ => ite_eq_right fun h => ?_
    have := congrArg Fin.val h
    simp at this
    omega

private lemma prod_erase_natAdd {p q : ℕ} {M : Type*} [CommMonoid M] (f : Fin (p + q) → M)
    (i : Fin q) :
    ∏ j ∈ Finset.univ.erase (Fin.natAdd p i), f j
      = (∏ j, f (Fin.castAdd q j)) * ∏ j ∈ Finset.univ.erase i, f (Fin.natAdd p j) := by
  rw [prod_erase_eq, prod_erase_eq, Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun j _ => ite_eq_right fun h => ?_
    have := congrArg Fin.val h
    simp at this
    omega
  · refine Finset.prod_congr rfl fun j _ => ?_
    simp only [Fin.natAdd_inj]

private lemma prod_erase_castSucc {p : ℕ} {M : Type*} [CommMonoid M] (f : Fin (p + 1) → M)
    (i : Fin p) :
    ∏ j ∈ Finset.univ.erase i.castSucc, f j
      = (∏ j ∈ Finset.univ.erase i, f j.castSucc) * f (Fin.last p) := by
  rw [prod_erase_eq, prod_erase_eq, Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun j _ => ?_
    simp only [Fin.castSucc_inj]
  · exact ite_eq_right (Fin.castSucc_ne_last i).symm

private lemma prod_erase_last {p : ℕ} {M : Type*} [CommMonoid M] (f : Fin (p + 1) → M) :
    ∏ j ∈ Finset.univ.erase (Fin.last p), f j = ∏ j : Fin p, f j.castSucc := by
  rw [prod_erase_eq, Fin.prod_univ_castSucc, ite_eq_left rfl, mul_one]
  exact Finset.prod_congr rfl fun j _ => ite_eq_right (Fin.castSucc_ne_last j)

/-- The characteristic polynomial of `diag(x₀, …, x_{p-1}, 0, …, 0) + v vᵀ`, for `v ∈ ℝ^{p+1+q}`, is
`X^q (∏ⱼ (X - yⱼ) - ∑ᵢ mᵢ ∏_{j ≠ i} (X - yⱼ))`, where `y = (x₀, …, x_{p-1}, 0)` and
`m = blockMass v`. -/
lemma charpoly_zeroExt_add {p q : ℕ} (x : Fin p → ℝ) (v : Fin (p + 1 + q) → ℝ) :
    (diagonal (zeroExt (p + 1 + q) x) + vecMulVec v v).charpoly
      = X ^ q * interpPoly (Fin.snoc x 0 : Fin (p + 1) → ℝ) (fun i => -blockMass v i) := by
  rw [← zeroExt_snoc, charpoly_diagonal_add]
  set y : Fin (p + 1) → ℝ := Fin.snoc x 0 with hy
  have hlast : y (Fin.last p) = 0 := by rw [hy, Fin.snoc_last]
  have h1 : ∏ i, (X - C (zeroExt (p + 1 + q) y i)) = X ^ q * nodal Finset.univ y := by
    rw [Fin.prod_univ_add, Lagrange.nodal_eq, mul_comm]
    simp [zeroExt_castAdd, zeroExt_natAdd]
  have h2 : ∀ i : Fin (p + 1), ∏ j ∈ Finset.univ.erase (Fin.castAdd q i),
      (X - C (zeroExt (p + 1 + q) y j)) = X ^ q * ∏ j ∈ Finset.univ.erase i, (X - C (y j)) := by
    intro i
    rw [prod_erase_castAdd, mul_comm]
    simp [zeroExt_castAdd, zeroExt_natAdd]
  have h3 : ∀ i : Fin q, ∏ j ∈ Finset.univ.erase (Fin.natAdd (p + 1) i),
      (X - C (zeroExt (p + 1 + q) y j))
      = X ^ q * ∏ j ∈ Finset.univ.erase (Fin.last p), (X - C (y j)) := by
    intro i
    rw [prod_erase_natAdd, prod_erase_last]
    simp only [zeroExt_castAdd, zeroExt_natAdd, map_zero, sub_zero, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    rw [Fin.prod_univ_castSucc, hlast, map_zero, sub_zero]
    have hq : X ^ q = (X : ℝ[X]) * X ^ (q - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel i.pos]
    rw [hq]; ring
  rw [h1, Fin.sum_univ_add, interpPoly, mul_add, sub_eq_add_neg]
  congr 1
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp only [h2, h3, blockMass, Fin.snoc_castSucc, Fin.snoc_last, map_neg, map_add, map_sum,
    ← Finset.sum_mul]
  rw [mul_add, Finset.mul_sum]
  have h4 : ∀ i : Fin p, X ^ q * (-C (v (Fin.castAdd q i.castSucc) ^ 2)
      * ∏ j ∈ Finset.univ.erase i.castSucc, (X - C (y j)))
      = -(C (v (Fin.castAdd q i.castSucc) ^ 2)
        * (X ^ q * ∏ j ∈ Finset.univ.erase i.castSucc, (X - C (y j)))) := fun i => by ring
  simp only [h4, Finset.sum_neg_distrib]
  ring

/-- Invariance under orthogonal conjugation: `F (U M Uᵀ) = F M` for every real orthogonal matrix `U`
and every real matrix `M`. -/
def OrthoInvariant {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ → ℝ≥0∞) : Prop :=
  ∀ U ∈ Matrix.orthogonalGroup (Fin n) ℝ, ∀ M, F (U * M * Uᵀ) = F M

/-- A function invariant under orthogonal conjugation takes the same value at two real symmetric
matrices with the same characteristic polynomial. -/
lemma OrthoInvariant.eq_of_charpoly {n : ℕ} {F : Matrix (Fin n) (Fin n) ℝ → ℝ≥0∞}
    (hF : OrthoInvariant F) {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (h : A.charpoly = B.charpoly) : F A = F B := by
  have key : ∀ {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian),
      F M = F (diagonal hM.eigenvalues) := by
    intro M hM
    have h1 := hM.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h1
    conv_lhs => rw [h1]
    have h2 : star (hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
        = (hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
      rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
    rw [h2, hF _ hM.eigenvectorUnitary.2]
    rfl
  rw [key hA, key hB, (hA.eigenvalues_eq_eigenvalues_iff hB).2 h]

/-- For `d, v ∈ ℝⁿ`, the matrix `diag(d) + v vᵀ` is symmetric. -/
lemma isHermitian_diag_add {n : ℕ} (d v : Fin n → ℝ) :
    (diagonal d + vecMulVec v v).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, Matrix.add_apply, vecMulVec_apply, diagonal_apply, star_trivial]
  rcases eq_or_ne i j with h | h
  · subst h; rfl
  · rw [ite_eq_right h, ite_eq_right h.symm, mul_comm]

/-- The law of a vector of `n` independent standard Gaussian variables. -/
abbrev gaussianVec (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ => gaussianReal 0 1

-- Sums of squares over the fibres of a map are independent.
private lemma iIndepFun_fiber_sums {n r : ℕ} (b : Fin n → Fin r) :
    iIndepFun (fun (i : Fin r) (v : Fin n → ℝ) =>
      ∑ l ∈ Finset.univ.filter (fun l => b l = i), v l ^ 2) (gaussianVec n) := by
  have hind : iIndepFun (fun (l : Fin n) (v : Fin n → ℝ) => v l) (gaussianVec n) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  rw [iIndepFun_iff_iIndep] at hind ⊢
  have hB : Pairwise (Function.onFun Disjoint fun i : Fin r => {l | b l = i}) := by
    intro i k h; exact Set.disjoint_left.mpr fun x hi hk => h (hi.symm.trans hk)
  have h := CDIS.iIndep_biSup_of_pairwise_disjoint
    (fun l => (measurable_pi_apply l).comap_le) hind hB
  refine iIndep_of_iIndep_of_le h fun i => ?_
  refine Measurable.comap_le ?_
  refine Finset.measurable_sum _ fun l hl => ?_
  have h1 : Measurable[⨆ l ∈ {l | b l = i}, MeasurableSpace.comap (fun v : Fin n → ℝ => v l)
      inferInstance] fun v : Fin n → ℝ => v l := by
    refine Measurable.mono (comap_measurable _) ?_ le_rfl
    exact le_iSup₂_of_le l (Finset.mem_filter.1 hl).2 le_rfl
  exact h1.pow_const 2

/-- The index `min l p` of the entry of `blockMass v` to which the coordinate `v_l` contributes. -/
def blockOf (p q : ℕ) (l : Fin (p + 1 + q)) : Fin (p + 1) := ⟨min l p, by omega⟩

/-- For `v ∈ ℝ^{p+1+q}` and `i ≤ p`, the entry of index `i` of `blockMass v` is the sum of `v_l²`
over the indices `l` with `blockOf p q l = i`. -/
lemma blockMass_eq {p q : ℕ} (v : Fin (p + 1 + q) → ℝ) (i : Fin (p + 1)) :
    blockMass v i = ∑ l ∈ Finset.univ.filter (fun l => blockOf p q l = i), v l ^ 2 := by
  have h1 : ∀ k : Fin (p + 1), blockOf p q (Fin.castAdd q k) = k := fun k => by
    ext; simp [blockOf]; omega
  have h2 : ∀ k : Fin q, blockOf p q (Fin.natAdd (p + 1) k) = Fin.last p := fun k => by
    ext; simp [blockOf]; omega
  rw [Finset.sum_filter, Fin.sum_univ_add]
  simp only [h1, h2]
  refine Fin.lastCases ?_ (fun k => ?_) i
  · simp [blockMass]
  · have h3 : (Fin.last p = k.castSucc) = False := by
      simp [(Fin.castSucc_ne_last k).symm]
    simp [blockMass, h3]

private lemma card_blockOf_castSucc (p q : ℕ) (k : Fin p) :
    (Finset.univ.filter (fun l => blockOf p q l = k.castSucc)).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨Fin.castAdd q k.castSucc, ?_⟩
  ext l
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, blockOf,
      Fin.ext_iff,
    Fin.val_castSucc, Fin.val_castAdd]
  omega

private lemma card_blockOf_last (p q : ℕ) :
    (Finset.univ.filter (fun l => blockOf p q l = Fin.last p)).card = q + 1 := by
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin (p + 1 + q))))
    (t := Finset.univ) (f := blockOf p q) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
  rw [Finset.card_univ, Fintype.card_fin, Fin.sum_univ_castSucc] at h
  simp only [card_blockOf_castSucc, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul,
    mul_one] at h
  omega

private lemma measurable_blockMass (p q : ℕ) :
    Measurable (blockMass : (Fin (p + 1 + q) → ℝ) → Fin (p + 1) → ℝ) := by
  refine measurable_pi_iff.2 fun i => ?_
  simp only [blockMass_eq]
  exact Finset.measurable_sum _ fun l _ => (measurable_pi_apply l).pow_const 2

-- Law of the masses.
private lemma map_blockMass (p q : ℕ) :
    (gaussianVec (p + 1 + q)).map blockMass = Measure.pi fun i : Fin (p + 1) =>
      chiSquareMeasure (Finset.univ.filter (fun l => blockOf p q l = i)).card := by
  have h1 := (iIndepFun_iff_map_fun_eq_pi_map (fun i =>
    (Finset.measurable_sum _ fun l _ =>
      (measurable_pi_apply l).pow_const 2).aemeasurable)).1 (iIndepFun_fiber_sums (blockOf p q))
  have h2 : (blockMass : (Fin (p + 1 + q) → ℝ) → Fin (p + 1) → ℝ)
      = fun v i => ∑ l ∈ Finset.univ.filter (fun l => blockOf p q l = i), v l ^ 2 := by
    funext v i; exact blockMass_eq v i
  rw [h2, h1]
  congr 1
  funext i
  refine pi_gaussianReal_map_sum_sq ?_
  rw [← Finset.card_pos]
  refine Fin.lastCases ?_ (fun k => ?_) i
  · rw [card_blockOf_last]; omega
  · rw [card_blockOf_castSucc]; omega

/-- The function `(∏_{i<p} rᵢ)^{-1/2} r_p^{(q+1)/2-1} e^{-(r₀+⋯+r_p)/2}`. -/
def massDensity (p q : ℕ) (r : Fin (p + 1) → ℝ) : ℝ :=
  (∏ i : Fin p, r i.castSucc) ^ (-(1 / 2) : ℝ) * r (Fin.last p) ^ (((q : ℝ) + 1) / 2 - 1)
    * Real.exp (-(∑ i, r i) / 2)

/-- For a standard Gaussian vector `v` in `ℝ^{p+1+q}`, the law of `blockMass v` is a finite constant
times the measure with density `massDensity p q` on the tuples with positive entries. -/
lemma lintegral_blockMass (p q : ℕ) : ∃ c : ℝ≥0∞, c ≠ ∞ ∧
    ∀ H : (Fin (p + 1) → ℝ) → ℝ≥0∞, Measurable H →
    ∫⁻ v, H (blockMass v) ∂(gaussianVec (p + 1 + q))
      = c * ∫⁻ r in {r : Fin (p + 1) → ℝ | ∀ i, 0 < r i}, ENNReal.ofReal (massDensity p q r)
          * H r := by
  set k : Fin (p + 1) → ℕ := fun i => (Finset.univ.filter (fun l => blockOf p q l = i)).card with hk
  have hk0 : ∀ i, 0 < k i := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [hk, card_blockOf_last]; omega
    · simp only [hk, card_blockOf_castSucc]; omega
  set c : ℝ := ∏ i, ((1 / 2 : ℝ) ^ ((k i : ℝ) / 2) / Real.Gamma ((k i : ℝ) / 2)) with hc
  refine ⟨ENNReal.ofReal c, ENNReal.ofReal_ne_top, fun H hH => ?_⟩
  have hprob : ∀ i, IsProbabilityMeasure ((volume : Measure ℝ).withDensity
      (gammaPDF ((k i : ℝ) / 2) (1 / 2))) := fun i =>
    isProbabilityMeasure_gammaMeasure (by have := hk0 i; positivity) (by norm_num)
  have h1 : (gaussianVec (p + 1 + q)).map blockMass =
      (volume : Measure (Fin (p + 1) → ℝ)).withDensity
      fun r => ∏ i, gammaPDF ((k i : ℝ) / 2) (1 / 2) (r i) := by
    rw [map_blockMass]
    exact Measure.pi_withDensity (μ := fun _ : Fin (p + 1) => (volume : Measure ℝ))
      (f := fun i => gammaPDF ((k i : ℝ) / 2) (1 / 2))
      fun i => (measurable_gammaPDFReal _ _).ennreal_ofReal
  have hmd : Measurable fun r : Fin (p + 1) → ℝ => ∏ i, gammaPDF ((k i : ℝ) / 2) (1 / 2) (r i) :=
    Finset.measurable_prod _ fun i _ =>
      ((measurable_gammaPDFReal _ _).ennreal_ofReal).comp (measurable_pi_apply i)
  rw [← lintegral_map hH (measurable_blockMass p q), h1,
      lintegral_withDensity_eq_lintegral_mul _ hmd hH,
    ← lintegral_const_mul]
  · have hS : MeasurableSet {r : Fin (p + 1) → ℝ | ∀ i, 0 < r i} := by
      have : {r : Fin (p + 1) → ℝ | ∀ i, 0 < r i} = ⋂ i, {r | 0 < r i} := by ext; simp
      rw [this]
      exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)
    rw [← lintegral_indicator hS]
    refine lintegral_congr_ae ?_
    have hne : ∀ᵐ r ∂(volume : Measure (Fin (p + 1) → ℝ)), ∀ i, r i ≠ 0 :=
      ae_all_iff.2 fun i => Measure.ae_eval_ne (μ := fun _ : Fin (p + 1) => (volume : Measure ℝ)) i
          0
    filter_upwards [hne] with r hr
    simp only [Pi.mul_apply, Set.indicator, mem_ofPred_eq]
    split_ifs with h
    · rw [← mul_assoc]
      congr 1
      simp only [gammaPDF]
      rw [← ENNReal.ofReal_prod_of_nonneg fun i _ =>
          (gammaPDFReal_pos (by have := hk0 i; positivity)
        (by norm_num) (h i)).le, ← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => by
          have := hk0 i
          exact div_nonneg (by positivity) (Real.Gamma_pos_of_pos (by positivity)).le)]
      congr 1
      have h2 : ∀ i, gammaPDFReal ((k i : ℝ) / 2) (1 / 2) (r i)
          = ((1 / 2 : ℝ) ^ ((k i : ℝ) / 2) / Real.Gamma ((k i : ℝ) / 2))
            * (r i ^ ((k i : ℝ) / 2 - 1) * Real.exp (-(r i / 2))) := by
        intro i
        rw [gammaPDFReal, ite_eq_left (h i).le, mul_assoc]
        congr 3; ring
      simp only [h2, Finset.prod_mul_distrib, ← hc]
      congr 1
      rw [massDensity, ← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.sum_div, neg_div]
      congr 1
      rw [Fin.prod_univ_castSucc]
      congr 1
      · simp only [hk, card_blockOf_castSucc]
        rw [← Real.finsetProd_rpow _ _ fun i _ => (h i.castSucc).le]
        refine Finset.prod_congr rfl fun i _ => ?_
        congr 1; norm_num
      · simp only [hk, card_blockOf_last]
        congr 1; push_cast; ring
    · push Not at h
      obtain ⟨i, hi⟩ := h
      rw [Finset.prod_eq_zero (Finset.mem_univ i), zero_mul]
      rw [gammaPDF, gammaPDFReal, ite_eq_right (not_le.2 (lt_of_le_of_ne hi (hr i))),
        ENNReal.ofReal_zero]
  · refine Measurable.mul ?_ hH
    refine Measurable.ennreal_ofReal ?_
    unfold massDensity
    fun_prop

/-- The strictly decreasing tuples of positive real numbers. -/
def decreasingPos (p : ℕ) : Set (Fin p → ℝ) := {x | StrictAnti x ∧ ∀ i, 0 < x i}

/-- The function `|Δ(x)| (∏ᵢ xᵢ)^e e^{-(∑ᵢ xᵢ)/2}`, where `Δ = vdm` is the Vandermonde determinant.
-/
def eigDensity (e : ℝ) {p : ℕ} (x : Fin p → ℝ) : ℝ :=
  |vdm x| * ((∏ i, x i) ^ e * Real.exp (-(∑ i, x i) / 2))

private lemma sum_secularMap_aboveNorm {p : ℕ} {y : Fin (p + 1) → ℝ} (hy : StrictAnti y)
    (z : Fin (p + 1) → ℝ) :
    ∑ i, secularMap y (aboveNorm y) z i = ∑ i, z i - ∑ i, y i := by
  have h1 := congrArg (fun P : ℝ[X] => P.coeff p) (nodal_eq_of_mem_interlaceAbove hy z)
  have h2 : ∀ w : Fin (p + 1) → ℝ, (nodal Finset.univ w).coeff p = -∑ i, w i := by
    intro w
    have := prod_X_sub_C_coeff_card_pred (Finset.univ : Finset (Fin (p + 1))) w (by simp)
    simpa [Lagrange.nodal_eq] using this
  have h3 : ∀ i : Fin (p + 1), (∏ j ∈ Finset.univ.erase i, (X - C (y j))).coeff p = 1 := by
    intro i
    have hm : (∏ j ∈ Finset.univ.erase i, (X - C (y j))).Monic :=
      monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
    have hd : (∏ j ∈ Finset.univ.erase i, (X - C (y j))).natDegree = p := by
      rw [natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
      simp
    have := hm.coeff_natDegree
    rwa [hd] at this
  simp only [interpPoly, coeff_add, h2, finsetSum_coeff, coeff_C_mul, h3, mul_one,
    Finset.sum_neg_distrib] at h1
  linarith

/-- If `x₀ > ⋯ > x_{p-1} > 0`, then the tuple `(x₀, …, x_{p-1}, 0)` is strictly decreasing. -/
lemma snoc_strictAnti {p : ℕ} {x : Fin p → ℝ} (hx : x ∈ decreasingPos p) :
    StrictAnti (Fin.snoc x 0 : Fin (p + 1) → ℝ) := by
  intro i j hij
  obtain ⟨i, rfl⟩ : ∃ k : Fin p, i = k.castSucc :=
    ⟨i.castPred (Fin.ne_last_of_lt hij), (Fin.castSucc_castPred _ _).symm⟩
  refine Fin.lastCases ?_ (fun j hij => ?_) j hij
  · intro _; simpa using hx.2 i
  · simpa using hx.1 (Fin.castSucc_lt_castSucc_iff.1 hij)

private lemma abs_vdm_snoc {p : ℕ} (x : Fin p → ℝ) (hx : ∀ i, 0 < x i) :
    |vdm (Fin.snoc x 0 : Fin (p + 1) → ℝ)| = |vdm x| * ∏ i, x i := by
  have h1 := prod_offdiag (Fin.snoc x 0 : Fin (p + 1) → ℝ)
  rw [Fin.prod_univ_castSucc, prod_erase_last] at h1
  simp only [prod_erase_castSucc, Fin.snoc_castSucc, Fin.snoc_last, sub_zero, zero_sub, abs_neg,
    Finset.prod_mul_distrib, prod_offdiag] at h1
  have h2 : ∏ i, |x i| = ∏ i, x i := Finset.prod_congr rfl fun i _ => abs_of_pos (hx i)
  rw [h2] at h1
  have h3 : 0 ≤ ∏ i, x i := Finset.prod_nonneg fun i _ => (hx i).le
  rw [← abs_of_nonneg h3, ← abs_mul, ← sq_eq_sq_iff_abs_eq_abs, ← h1]
  ring

/-- Let `x₀ > ⋯ > x_{p-1} > 0`, put `y = (x₀, …, x_{p-1}, 0)` and `s = aboveNorm y`, and let `z` be
a tuple of positive real numbers in `interlaceAbove y`. Then
`(|Δ(y)| |Δ(z)| / ∏ᵢ |sᵢ|) m(r) f(x) = |Δ(x)| (∏ᵢ ∏ⱼ |zⱼ - xᵢ|)^{-1/2} g(z)`, where `Δ = vdm` is the
Vandermonde determinant, `r = secularMap y s z`, `m = massDensity p q`, `f = eigDensity (q / 2)` and
`g = eigDensity ((q + 1) / 2 - 1)`. -/
lemma kernel_identity {p : ℕ} (q : ℕ) {x : Fin p → ℝ} (hx : x ∈ decreasingPos p)
    {z : Fin (p + 1) → ℝ}
    (hz : z ∈ interlaceAbove (Fin.snoc x 0 : Fin (p + 1) → ℝ)) (hzpos : ∀ i, 0 < z i) :
    |vdm (Fin.snoc x 0 : Fin (p + 1) → ℝ)| * |vdm z|
        / (∏ i, |aboveNorm (Fin.snoc x 0 : Fin (p + 1) → ℝ) i|)
      * massDensity p q (secularMap (Fin.snoc x 0) (aboveNorm (Fin.snoc x 0)) z)
          * eigDensity ((q : ℝ) / 2) x
    = |vdm x| / √(∏ i, ∏ j, |z j - x i|) * eigDensity (((q : ℝ) + 1) / 2 - 1) z := by
  have hy := snoc_strictAnti hx
  set y : Fin (p + 1) → ℝ := Fin.snoc x 0 with hydef
  have hyc : ∀ i : Fin p, y i.castSucc = x i := fun i => by rw [hydef, Fin.snoc_castSucc]
  have hyl : y (Fin.last p) = 0 := by rw [hydef, Fin.snoc_last]
  set r := secularMap y (aboveNorm y) z with hr
  have hrpos : ∀ i, 0 < r i := by
    have : r ∈ {r | ∀ i, 0 < r i} := by rw [← image_interlaceAbove hy]; exact mem_image_of_mem _ hz
    exact this
  set P := ∏ i, x i with hP
  have hP0 : 0 < P := Finset.prod_pos fun i _ => hx.2 i
  set V := |vdm x| with hV
  have hV0 : 0 < V := abs_pos.2 (vdm_ne_zero_of_injective hx.1.injective)
  have hW0 : 0 < |vdm z| := abs_pos.2 (vdm_ne_zero_of_injective
      (interlaceAbove_strictAnti y hz).injective)
  have hVy : |vdm y| = V * P := abs_vdm_snoc x hx.2
  have hS : ∏ i, |aboveNorm y i| = (V * P) ^ 2 := by
    simp only [aboveNorm, abs_neg, Finset.abs_prod]
    rw [prod_offdiag, ← sq_abs, hVy]
  set D := ∏ i, ∏ j, |z j - x i| with hD
  have hD0 : 0 < D := by
    refine Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => abs_pos.2 (sub_ne_zero.2 ?_)
    rcases le_or_gt j i.castSucc with h | h
    · have h1 := hz.1 j
      have h2 := hy.antitone h
      rw [hyc] at h2
      exact (h2.trans_lt h1).ne'
    · have h1 := hz.2 _ _ h
      rw [hyc] at h1
      exact h1.ne
  have hr1 : ∏ i : Fin p, r i.castSucc = D / (V ^ 2 * P) := by
    have h1 : ∀ i : Fin p, r i.castSucc = (∏ j, |z j - x i|)
        / ((∏ j ∈ Finset.univ.erase i, |x i - x j|) * x i) := by
      intro i
      rw [← abs_of_pos (hrpos i.castSucc), hr, secularMap, abs_div, Finset.abs_prod, aboveNorm,
          abs_neg,
        Finset.abs_prod, prod_erase_castSucc]
      simp only [hyc, hyl, sub_zero, abs_of_pos (hx.2 i)]
      congr 1
      exact Finset.prod_congr rfl fun j _ => abs_sub_comm _ _
    simp only [h1, Finset.prod_div_distrib, Finset.prod_mul_distrib, prod_offdiag]
    rw [hV, sq_abs]
  have hr2 : r (Fin.last p) = (∏ i, z i) / P := by
    rw [← abs_of_pos (hrpos (Fin.last p)), hr, secularMap, abs_div, Finset.abs_prod, aboveNorm,
        abs_neg,
      Finset.abs_prod, prod_erase_last]
    simp only [hyc, hyl, zero_sub, abs_neg]
    congr 1
    · exact Finset.prod_congr rfl fun j _ => abs_of_pos (hzpos j)
    · exact Finset.prod_congr rfl fun j _ => abs_of_pos (hx.2 j)
  have hr3 : ∑ i, r i = ∑ i, z i - ∑ i, x i := by
    rw [hr, sum_secularMap_aboveNorm hy, Fin.sum_univ_castSucc (f := y)]
    simp only [hyc, hyl, add_zero]
  have hz0 : 0 < ∏ i, z i := Finset.prod_pos fun i _ => hzpos i
  rw [hS, hVy, massDensity, hr1, hr2, hr3, eigDensity, eigDensity]
  set e := ((q : ℝ) + 1) / 2 - 1 with he
  have hq : (q : ℝ) / 2 = e + 1 / 2 := by rw [he]; ring
  have h1 : (D / (V ^ 2 * P)) ^ (-(1 / 2) : ℝ) = V * √P / √D := by
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_div hD0.le,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hV0.le, inv_div]
  have h2 : Real.exp (-(∑ i, z i) / 2)
      = Real.exp (-(∑ i, z i - ∑ i, x i) / 2) * Real.exp (-(∑ i, x i) / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h1, Real.div_rpow hz0.le hP0.le, hq, Real.rpow_add hP0, ← Real.sqrt_eq_rpow, h2]
  have h3 : √P * √P = P := Real.mul_self_sqrt hP0.le
  have h4 : 0 < √P := Real.sqrt_pos.2 hP0
  have h5 : 0 < √D := Real.sqrt_pos.2 hD0
  have h6 : 0 < P ^ e := Real.rpow_pos_of_pos hP0 e
  rw [← hV]
  field_simp
  rw [Real.sq_sqrt hP0.le]

end

end MathlibExt.Probability.TracyWidom
