/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import MathlibExt.Probability.Statistics.BasisPursuit
import MathlibExt.Analysis.InnerProductSpace.CoherenceNullSpace

/-! # Sparse identification with a column-normalized dictionary

Independence on supports gives uniqueness for the counting objective. The stronger uniform
coherence bound gives uniqueness for basis pursuit after column normalization. -/

@[expose] public section

open Finset Matrix NormedSpace
open scoped InnerProductSpace
open MathlibExt.Probability.Statistics.BasisPursuit

namespace SparseIdentification

private lemma sum_smul_col {m ι : Type*} [Fintype ι] (A : Matrix m ι ℝ) (q : ι → ℝ) :
    ∑ j, q j • A.col j = A *ᵥ q := by
  simp only [Matrix.mulVec_eq_sum, Matrix.col, IsCentralScalar.op_smul_eq_smul]

/-- For a finite real dictionary `A` with at least `2s` columns, suppose every set of exactly
`2s` columns is linearly independent. Two coefficient vectors with at most `s` nonzero entries
and the same measurements under `A` are equal. The column-count assumption prevents the
exact-cardinality independence condition from holding vacuously.

Sources: Y. H. Chang, J. W. Gray and C. J. Tomlin, *Exact reconstruction of gene regulatory
networks using compressive sensing*, BMC Bioinformatics 15 (2014), 400, Proposition 1 and (2),
https://doi.org/10.1186/s12859-014-0400-4. -/
theorem eq_of_independent_columns {m ι : Type*} [Fintype ι] (A : Matrix m ι ℝ) {s : ℕ}
    (hdim : 2 * s ≤ Fintype.card ι)
    (hind : ∀ J : Finset ι, J.card = 2 * s → LinearIndepOn ℝ A.col (J : Set ι))
    {q r : ι → ℝ} (hq : hammingNorm q ≤ s) (hr : hammingNorm r ≤ s)
    (heq : A *ᵥ q = A *ᵥ r) : q = r := by
  classical
  let Q := univ.filter fun j => q j ≠ 0
  let R := univ.filter fun j => r j ≠ 0
  have hcard : (Q ∪ R).card ≤ 2 * s := (card_union_le Q R).trans (by
    change Q.card ≤ s at hq
    change R.card ≤ s at hr
    omega)
  obtain ⟨J, hsub, hJ⟩ := exists_superset_card_eq hcard hdim
  have hq0 (j) (hj : j ∉ J) : q j = 0 := by
    by_contra h
    exact hj (hsub (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩)))
  have hr0 (j) (hj : j ∉ J) : r j = 0 := by
    by_contra h
    exact hj (hsub (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩)))
  have hsum (x : ι → ℝ) (hx : ∀ j ∉ J, x j = 0) : ∑ j ∈ J, x j • A.col j = A *ᵥ x :=
    (sum_subset J.subset_univ fun j _ hj => by rw [hx j hj, zero_smul]).trans (sum_smul_col A x)
  funext j
  by_cases hj : j ∈ J
  · exact (linearIndepOn_finset_iffₛ.mp (hind J hJ)) q r
      ((hsum q hq0).trans (heq.trans (hsum r hr0).symm)) j hj
  · rw [hq0 j hj, hr0 j hj]

/-- For a finite real measurement space, replace each column `aⱼ` of `A` by `aⱼ / ‖aⱼ‖₂`;
Mathlib's normalization leaves a zero column zero.

Sources: D. L. Donoho and M. Elad, *Optimally sparse representation in general (nonorthogonal)
dictionaries via ℓ¹ minimization*, PNAS 100 (2003), 2197–2202, dictionary normalization before
Theorem 3, https://doi.org/10.1073/pnas.0437847100. -/
noncomputable def normalizeColumns {m ι : Type*} [Fintype m] (A : Matrix m ι ℝ) : Matrix m ι ℝ :=
  of fun t j => normalize (WithLp.toLp 2 (A.col j)) t

/-- For a finite real matrix `A` and any coefficients `q`, multiplying the normalized dictionary
by `uⱼ = ‖aⱼ‖₂ qⱼ` gives `Aq`, including when some column `aⱼ` vanishes.

Sources: Derived here by the column normalization of D. L. Donoho and M. Elad, PNAS 100 (2003),
2197–2202, https://doi.org/10.1073/pnas.0437847100. -/
theorem normalizeColumns_mulVec_scaled {m ι : Type*} [Fintype m] [Fintype ι]
    (A : Matrix m ι ℝ) (q : ι → ℝ) :
    normalizeColumns A *ᵥ (fun j => ‖WithLp.toLp 2 (A.col j)‖ * q j) = A *ᵥ q := by
  funext t
  apply sum_congr rfl
  intro j _
  have h := congrArg (fun v : EuclideanSpace ℝ m => v t)
    (norm_smul_normalize (WithLp.toLp 2 (A.col j)))
  change ‖WithLp.toLp 2 (A.col j)‖ * normalizeColumns A t j = A t j at h
  change normalizeColumns A t j * (‖WithLp.toLp 2 (A.col j)‖ * q j) = A t j * q j
  rw [← h]
  ring

/-- Let `A` be a finite real matrix whose columns indexed by `S` are nonzero. If distinct
normalized columns have absolute inner products at most `μ` and `|S| < (1 + 1/μ)/2`, then the only
null vector of the normalized matrix with ℓ₁ mass off `S` at most its mass on `S` is zero. Here
`μ` may be any real upper bound, so orthogonal columns are included without division by zero; when
`μ ≤ 0`, the size condition forces `S = ∅`. Zero columns off `S` normalize to zero. Donoho and
Elad's statement, with all columns nonzero and `μ > 0`, is the special case.

Sources: D. L. Donoho and M. Elad, *Optimally sparse representation in general (nonorthogonal)
dictionaries via ℓ¹ minimization*, PNAS 100 (2003), 2197–2202, proof of Theorem 7, (14),
https://doi.org/10.1073/pnas.0437847100. -/
theorem restrictedNullspace_normalizeColumns {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix (Fin m) ι ℝ) (S : Finset ι) (hne : ∀ j ∈ S, WithLp.toLp 2 (A.col j) ≠ 0)
    {μ : ℝ} (hcoh : ∀ i j, i ≠ j →
      |⟪normalize (WithLp.toLp 2 (A.col i)), normalize (WithLp.toLp 2 (A.col j))⟫_ℝ| ≤ μ)
    (hs : (S.card : ℝ) < (1 + 1 / μ) / 2) :
    RestrictedNullspace (normalizeColumns A) S := by
  intro v hv hcone
  rcases le_or_gt μ 0 with hμ0 | hμ
  · have hS : S = ∅ := by
      have h1 : 1 / μ ≤ 0 := one_div_nonpos.mpr hμ0
      have h2 : (S.card : ℝ) < 1 := by linarith
      exact Finset.card_eq_zero.mp (by exact_mod_cast Nat.lt_one_iff.mp (by exact_mod_cast h2))
    subst hS
    have ht : ∑ j ∈ (∅ : Finset ι)ᶜ, |v j| ≤ ∑ j ∈ (∅ : Finset ι), |v j| := by
      simpa only [MathlibExt.Probability.Statistics.LassoRestrictedEigenvalue.cone,
        Set.mem_ofPred_eq, one_mul] using hcone
    rw [Finset.compl_empty, Finset.sum_empty] at ht
    have hL0 := le_antisymm ht (sum_nonneg fun j _ => abs_nonneg (v j))
    funext j
    simpa using (sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg (v i))).mp hL0 j (mem_univ j)
  let D (j : ι) := normalize (WithLp.toLp 2 (A.col j))
  let p : ι → Prop := fun j => WithLp.toLp 2 (A.col j) ≠ 0
  have hD0 : ∀ j, ¬ p j → D j = 0 := fun j hj => by
    simp only [p, not_not] at hj
    simp [D, hj]
  have hn : ∑ j, v j • D j = 0 := by
    apply (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).injective
    change (∑ j, v j • D j).ofLp = 0
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul]
    exact (sum_smul_col (normalizeColumns A) v).trans hv
  have hn' : ∑ j : {j // p j}, v j • D j = 0 := by
    have := Fintype.sum_subtype_add_sum_subtype p (fun j => v j • D j)
    rw [Fintype.sum_eq_zero (fun j : {j // ¬ p j} => v j • D j)
      (fun j => by rw [hD0 j j.2, smul_zero]), add_zero, hn] at this
    exact this
  have hb' := abs_mul_one_add_inv_le_sum_abs_of_sum_smul_eq_zero (fun j : {j // p j} => D j)
    (fun j => norm_normalize j.2) μ hμ
    (fun i j hij => hcoh i j (fun h => hij (Subtype.ext h))) (fun j => v j) hn'
  have hsub : ∑ j : {j // p j}, |v j| ≤ ∑ j, |v j| := by
    rw [← Fintype.sum_subtype_add_sum_subtype p (fun j => |v j|)]
    exact le_add_of_nonneg_right (sum_nonneg fun j _ => abs_nonneg _)
  have hb : ∀ j ∈ S, (1 + 1 / μ) * |v j| ≤ ∑ i, |v i| := fun j hj =>
    (hb' ⟨j, hne j hj⟩).trans hsub
  let L := ∑ j, |v j|
  let H := ∑ j ∈ S, |v j|
  let c := 1 + 1 / μ
  have hsum : c * H ≤ (S.card : ℝ) * L := calc
    c * H = ∑ j ∈ S, c * |v j| := mul_sum ..
    _ ≤ ∑ _j ∈ S, L := sum_le_sum fun j hj => hb j hj
    _ = _ := by simp
  have hL : L ≤ 2 * H := by
    have ht : ∑ j ∈ Sᶜ, |v j| ≤ H := by
      simpa only [MathlibExt.Probability.Statistics.LassoRestrictedEigenvalue.cone,
        Set.mem_ofPred_eq, one_mul] using hcone
    dsimp only [L, H] at *
    linarith only [sum_add_sum_compl S (fun j => |v j|), ht]
  have hL0 : L = 0 := by
    refine le_antisymm ?_ (sum_nonneg fun j _ => abs_nonneg (v j))
    by_contra! hp
    have hstrict : 2 * (S.card : ℝ) < c := by dsimp [c]; linarith
    have hc : 0 ≤ c := by dsimp [c]; positivity
    nlinarith only [hsum, mul_le_mul_of_nonneg_left hL hc, mul_lt_mul_of_pos_right hstrict hp]
  funext j
  simpa using (sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg (v i))).mp hL0 j (mem_univ j)

end SparseIdentification
