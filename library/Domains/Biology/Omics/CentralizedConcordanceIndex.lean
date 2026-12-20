/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.CentralizedConcordance
import MathlibExt.LinearAlgebra.Matrix.RankAddGeneral
import Mathlib.Tactic.FinCases

/-!
# Centralized concordance of a gene co-expression module

Select distinct genes from a common expression dataset. The raw two-singular-value ratio
and the centralized concordance index (CCI) use different matrices. Perfect absolute
correlation forces raw rank **at most two** but standardized rank **exactly one**.
The underlying Pearson, singular-value and principal-component results are those of
`MathlibExt.Probability.Statistics.CentralizedConcordance`.

Two reference experiments answer different questions: shuffle samples separately within each
selected gene, or compare with other selections of the same number of genes from the dataset.
The statistics below take realized draws as inputs; no distributional calibration is asserted.

Source: Z. Han et al., “A matrix rank based concordance index for evaluating and detecting
conditional specific co-expressed gene modules”, BMC Genomics (2016), Methods, Propositions 1–2
and “Estimate the significance of the CCI”, doi:10.1186/s12864-016-2912-y.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Domains.Biology.Omics.CentralizedConcordanceIndex

open Matrix Matrix.EckartYoungFrobenius
open MathlibExt.Probability.Statistics
open MathlibExt.Probability.Statistics.CentralizedConcordance

/-- A candidate co-expression module in expression dataset `X` is a selection of `n` distinct
 genes whose profiles across the same `N` samples are nonconstant, with $2 \le n$ and $3 \le N$.
 Source: Han et al., Methods, Propositions 1–2; an embedding records the selected gene identities
 without replacement. -/
abbrev GeneModule {Gene : Type*} {N : ℕ} (X : Matrix Gene (Fin N) ℝ) (n : ℕ) :=
  {g : Fin n ↪ Gene // Admissible (X.submatrix g id)}

namespace GeneModule

variable {Gene : Type*} {n N : ℕ} {X : Matrix Gene (Fin N) ℝ}

/-- The raw expression matrix of a candidate co-expression module: entry $(i, k)$ is the
 expression of the `i`th selected gene in sample `k` of `X` ($n \ge 2$, $N \ge 3$, no constant
 selected profile). Source: Han et al., Methods, Eq. (1). -/
def profiles (M : GeneModule X n) : Matrix (Fin n) (Fin N) ℝ := X.submatrix M.val id

private theorem valid (M : GeneModule X n) : Admissible M.profiles := M.property

private theorem perfect_pair {G : Matrix (Fin n) (Fin N) ℝ} (h : Admissible G)
    (i r : Fin n) (hp : |empiricalPearson G i r| = 1) :
    let P := G.submatrix ![i, r] id
    Admissible P ∧ ∀ u v, |empiricalPearson P u v| = 1 := by
  let P := G.submatrix ![i, r] id
  have hP : Admissible P := ⟨by decide, h.three_samples, fun j => h.nonconstant (![i, r] j)⟩
  have diag (u : Fin 2) : |empiricalPearson P u u| = 1 := by
    rw [← gram_eq_pearson hP, (gram_properties hP).2.1, abs_one]
  have cross : |empiricalPearson P 0 1| = 1 := hp
  have rev : empiricalPearson P 1 0 = empiricalPearson P 0 1 := by
    rw [← gram_eq_pearson hP, ← gram_eq_pearson hP]
    simp only [Matrix.mul_apply, transpose_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm (standardized P 1 k) (standardized P 0 k)
  refine ⟨hP, fun u v => ?_⟩
  fin_cases u <;> fin_cases v
  · exact diag 0
  · exact cross
  · exact (congrArg abs rev).trans cross
  · exact diag 1

/-- If two genes in a module ($n \ge 2$, $N \ge 3$, nonconstant selected profiles) have absolute
 Pearson correlation one, then the first raw profile is a nonzero multiple of the second plus a
 constant across samples. Source: Han et al., Methods, Eq. (3); the nonzero slope follows here
 from nonconstancy. No condition on the module's other correlations is required. -/
theorem affine_profile_of_perfect_pair (M : GeneModule X n) (i r : Fin n)
    (hp : |empiricalPearson M.profiles i r| = 1) :
    ∃ a b : ℝ, a ≠ 0 ∧ ∀ k, M.profiles i k = a * M.profiles r k + b := by
  obtain ⟨hP, hcorr⟩ := perfect_pair M.valid i r hp
  obtain ⟨a, b, ha, he⟩ := raw_affine_of_perfect hP hcorr 1
  exact ⟨a 0, b 0, ha 0, he 0⟩

/-- In a gene module with $n \ge 2$, $N \ge 3$ and nonconstant profiles, CCI is one iff every gene
 has absolute Pearson correlation one with the specified reference gene `r`. Derived here from
 the signed standardized-row characterization in Han et al., Methods, Proposition 2. -/
theorem cci_eq_one_iff_reference (M : GeneModule X n) (r : Fin n) :
    cci M.profiles = 1 ↔ ∀ i, |empiricalPearson M.profiles i r| = 1 := by
  refine ⟨fun h i => (cci_eq_one_iff_perfect M.valid).mp h i r, fun h => ?_⟩
  apply (cci_eq_one_iff_rank M.valid).mpr
  apply (signed_iff_rank M.valid r).mp
  have row (i : Fin n) : ∃ s : ℝ, |s| = 1 ∧
      ∀ k, standardized M.profiles i k = s * standardized M.profiles r k := by
    obtain ⟨hP, hcorr⟩ := perfect_pair M.valid i r (h i)
    obtain ⟨s, hs, he⟩ := (perfect_iff_signed hP 1).mp hcorr
    exact ⟨s 0, hs 0, fun k => congrFun (congrFun he 0) k⟩
  choose s hs he using row
  exact ⟨s, hs, Matrix.ext he⟩

/-- For $n \ge 2$ nonconstant gene profiles across $N \ge 3$ samples with all absolute pairwise
 Pearson correlations one, the raw matrix is the sum of two outer products with the reference
 profile and the all-ones row (all reference-profile coefficients are nonzero). Its rank is at
 most two and its top two squared singular values exhaust its Frobenius energy. Independent
 affine changes of the rows preserve the rank **bound**, even with a zero scale; for nonzero
 scales all absolute correlations remain one. Source: Han et al., Methods, Eqs. (3)–(6),
 Proposition 1; the bound allowing zero scales is derived here. -/
theorem perfect_raw_profiles (M : GeneModule X n) (r : Fin n)
    (hp : ∀ i j, |empiricalPearson M.profiles i j| = 1) :
    let G := M.profiles
    (∃ a b : Fin n → ℝ, (∀ i, a i ≠ 0) ∧ G = vecMulVec a (G r) + vecMulVec b (fun _ => 1)) ∧
    G.rank ≤ 2 ∧
    ((toEuclideanLin G).singularValues 0 ^ 2 + (toEuclideanLin G).singularValues 1 ^ 2) /
      frobSq G = 1 ∧
    ∀ a b : Fin n → ℝ, (affineRows G a b).rank ≤ 2 ∧
      ((∀ i, a i ≠ 0) → ∀ i j, |empiricalPearson (affineRows G a b) i j| = 1) := by
  obtain ⟨c, d, hc, he⟩ := raw_affine_of_perfect M.valid hp r
  refine ⟨⟨c, d, hc, Matrix.ext fun i k => by simpa [vecMulVec] using he i k⟩,
    raw_rank_le_two M.valid hp, raw_top_two_ratio M.valid hp, fun a b => ⟨?_, fun ha i j =>
      (abs_pearson_affine M.valid ha b i j).trans (hp i j)⟩⟩
  let A := vecMulVec (fun i => a i * c i) (M.profiles r)
  let B := vecMulVec (fun i => a i * d i + b i) (fun _ : Fin N => (1 : ℝ))
  have hab : affineRows M.profiles a b = A + B := by
    ext i k
    change a i * M.profiles i k + b i = a i * c i * M.profiles r k + (a i * d i + b i) * 1
    rw [he i k]
    ring
  rw [hab]
  exact (rank_add_le A B).trans (add_le_add (rank_vecMulVec_le _ _) (rank_vecMulVec_le _ _))

/-- For $n \ge 2$ nonconstant genes across $N \ge 3$ samples, subtracting each profile's mean and
 dividing by its centered Euclidean norm gives a matrix `U` with row Gram entries equal to the
 signed raw Pearson coefficients and squared Frobenius norm `n`. If all absolute correlations
 equal one, `U` has rank one and is an outer product of signs with any reference row `r`.
 Source: Han et al., Methods, Eqs. (7)–(11), Proposition 2. -/
theorem standardized_profiles (M : GeneModule X n) (r : Fin n) :
    let G := M.profiles
    let U := standardized G
    (∀ i j, (U * Uᵀ) i j = empiricalPearson G i j) ∧ frobSq U = n ∧
      ((∀ i j, |empiricalPearson G i j| = 1) → U.rank = 1 ∧ SignedRows U r) := by
  refine ⟨gram_eq_pearson M.valid, frobSq_standardized M.valid, fun h => ?_⟩
  have hs := (perfect_iff_signed M.valid r).mp h
  exact ⟨(signed_iff_rank M.valid r).mp hs, hs⟩

/-- For a selection of $n \ge 2$ nonconstant genes across $N \ge 3$ samples, CCI (the leading
 squared singular value of the row-standardized matrix `U` divided by `n`) is positive and at
 most one. It is one iff all absolute Pearson coefficients are one, and it equals the variance
 fraction of the first principal component of $U^{\mathsf T}$. The largest eigenvalue of the
 row correlation matrix is $n \cdot \mathrm{CCI}$, lies between $n / \operatorname{rank} U$
 and `n`, and is `n` iff the correlation matrix has rank one. Source: Han et al., Methods,
 definition following Eq. (11); the bounds, equivalences and principal-component
 interpretation are derived here. -/
theorem cci_spectral_characterization (M : GeneModule X n) :
    let G := M.profiles
    let U := standardized G
    let top := PCA.orderedEigenvalues (gram_properties (G := G) M.property).1.isHermitian
      ⟨0, by have := M.property.two_rows; omega⟩
    (0 < cci G ∧ cci G ≤ 1) ∧ (cci G = 1 ↔ ∀ i j, |empiricalPearson G i j| = 1) ∧
      cci G = PCA.varianceExplained Uᵀ 1 ∧ top = n * cci G ∧
      (n : ℝ) / U.rank ≤ top ∧ top ≤ n ∧ (top = n ↔ (U * Uᵀ).rank = 1) := by
  dsimp only
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by have := M.property.two_rows; omega)
  have htop := ((eq_div_iff hn.ne').mp (cci_eq_gram M.valid)).symm.trans (mul_comm _ _)
  obtain ⟨hpos, hub, hlb⟩ := cci_bounds M.valid
  refine ⟨⟨hpos, hub⟩, cci_eq_one_iff_perfect M.valid, cci_eq_varianceExplained M.valid,
    htop, ?_, ?_, ?_⟩
  · exact (div_eq_mul_inv ..).le.trans ((mul_le_mul_of_nonneg_left hlb hn.le).trans htop.ge)
  · exact htop.le.trans ((mul_le_mul_of_nonneg_left hub hn.le).trans_eq (mul_one _))
  · have hr := (centered_ranks M.valid).2
    constructor
    · intro h
      have hci : cci M.profiles = 1 := mul_left_cancel₀ hn.ne'
        (htop.symm.trans (h.trans (mul_one _).symm))
      exact hr.trans ((cci_eq_one_iff_rank M.valid).mp hci)
    · intro h
      have hci := (cci_eq_one_iff_rank M.valid).mpr (hr.symm.trans h)
      exact htop.trans (by rw [hci, mul_one])

private def shuffle (G : Matrix (Fin n) (Fin N) ℝ) (π : Fin n → Equiv.Perm (Fin N)) :
    Matrix (Fin n) (Fin N) ℝ := of fun i k => G i (π i k)

private theorem standardize_shuffle (G : Matrix (Fin n) (Fin N) ℝ)
    (π : Fin n → Equiv.Perm (Fin N)) : standardized (shuffle G π) = shuffle (standardized G) π := by
  have hm (i : Fin n) : PCA.colMean (shuffle G π)ᵀ i = PCA.colMean Gᵀ i :=
    congrArg (· / (N : ℝ)) (Equiv.sum_comp (π i) (G i))
  have hc (i k) : centered (shuffle G π) i k = centered G i (π i k) :=
    congrArg (G i (π i k) - ·) (hm i)
  have hl (i : Fin n) : length (shuffle G π) i = length G i := by
    simp only [length, hc]
    exact congrArg Real.sqrt (Equiv.sum_comp (π i) (fun k => centered G i k ^ 2))
  ext i k
  exact congrArg₂ (· / ·) (hc i k) (hl i)

/-- For a module of $n \ge 2$ distinct nonconstant genes across $N \ge 3$ samples and a realized
 permutation of the samples for each gene, the permutation-null score is the leading squared
 singular value of the **permuted standardized** profiles divided by `n`.
 Source: Han et al., Methods, “Estimate the significance of the CCI”, first experiment. -/
noncomputable def permutationScore (M : GeneModule X n) (π : Fin n → Equiv.Perm (Fin N)) : ℝ :=
  (toEuclideanLin (of fun i k => standardized M.profiles i (π i k))).singularValues 0 ^ 2 / n

/-- For $n \ge 2$ distinct nonconstant genes across $N \ge 3$ samples, the score for any specified
 within-gene sample permutations equals the CCI computed after permuting the raw entries of
 each selected profile. Derived here from the row standardization and permutation experiment
 of Han et al., Methods, Eqs. (7)–(8) and “Estimate the significance of the CCI”. -/
theorem permutationScore_eq_raw (M : GeneModule X n) (π : Fin n → Equiv.Perm (Fin N)) :
    M.permutationScore π = cci (of fun i k => M.profiles i (π i k)) := by
  change _ = cci (shuffle M.profiles π)
  rw [cci, standardize_shuffle]
  rfl

/-- For a module of $n \ge 2$ distinct nonconstant genes across $N \ge 3$ samples and $B > 0$
 realized rowwise shuffles, the permutation tail fraction counts shuffled CCI scores **at least**
 the observed CCI and divides by $B$, with no pseudocount. Source: Han et al., Methods,
 “Estimate the significance of the CCI”, definition of the permutation statistic. -/
noncomputable def permutationTailFraction (M : GeneModule X n) {b : ℕ}
    (draw : Fin (b + 1) → Fin n → Equiv.Perm (Fin N)) : ℝ :=
  ((Finset.univ.filter fun t => cci M.profiles ≤ M.permutationScore (draw t)).card : ℝ) / (b + 1)

/-- For an observed module and $B \ge 2$ reference modules, each selecting $n \ge 2$ distinct
 nonconstant genes from the same expression dataset across $N \ge 3$ samples, subtract the mean
 of the $B$ reference CCIs from the observed CCI and divide by their standard deviation.
 Han et al., Methods, “Estimate the significance of the CCI”, give this random-gene-set z-score;
 the sample-SD divisor $B - 1$ and `none` for zero reference dispersion are explicit conventions
 here. The inputs are realized selections, not an assumption of a Gaussian null distribution. -/
noncomputable def geneSetZScore (M : GeneModule X n) {b : ℕ}
    (draw : Fin (b + 2) → GeneModule X n) : Option ℝ :=
  let s t := cci (draw t).profiles
  let mean := (∑ t, s t) / (b + 2)
  let sd := Real.sqrt ((∑ t, (s t - mean) ^ 2) / (b + 1))
  if sd = 0 then none else some ((cci M.profiles - mean) / sd)

end GeneModule
end Domains.Biology.Omics.CentralizedConcordanceIndex
