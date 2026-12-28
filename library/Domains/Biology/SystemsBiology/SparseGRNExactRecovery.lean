/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Approximation.SparseIdentification
public import Mathlib.Data.Matrix.Block

/-! # Exact identification of a sparse regulatory network from derivative samples

A coefficient `(k, g)` is the influence of candidate feature `k` on gene `g`. Its value is
shared across all sample times. Theorems below use exact derivatives after known inputs have
been subtracted; sample counts alone do not imply identifiability. -/

@[expose] public section

open Finset Matrix NormedSpace SparseIdentification
open scoped InnerProductSpace
open MathlibExt.Probability.Statistics.BasisPursuit

namespace SparseRegulatoryNetwork

/-- The common sampled feature matrix is `Φₜₖ = fₖ(xₜ)`, with concentration vector `xₜ` at
sample time `t` and candidate regulatory function `fₖ`. No regularity of the functions is needed
for this finite evaluation.

Sources: Y. H. Chang, J. W. Gray and C. J. Tomlin, *Exact reconstruction of gene regulatory
networks using compressive sensing*, BMC Bioinformatics 15 (2014), 400, (7), (9)–(11),
https://doi.org/10.1186/s12859-014-0400-4. -/
def sampledLibrary {T G K : Type*} (x : T → G → ℝ) (f : K → (G → ℝ) → ℝ) : Matrix T K ℝ :=
  of fun t k => f k (x t)

/-- For finite sample and gene sets, form `P diag(Φ,…,Φ)`, where `Φₜₖ = fₖ(xₜ)` is the
common sampled library and `P` is a real row transformation. Before applying `P`, rows are
indexed by (time, gene) and columns by (feature, gene); off-gene blocks vanish.

Sources: Y. H. Chang, J. W. Gray and C. J. Tomlin, BMC Bioinformatics 15 (2014), 400,
(10)–(13), (17), (19)–(22), https://doi.org/10.1186/s12859-014-0400-4. -/
noncomputable def sensingMatrix {T G K R : Type*} [Fintype T] [Fintype G] [DecidableEq G]
    (x : T → G → ℝ) (f : K → (G → ℝ) → ℝ) (P : Matrix R (T × G) ℝ) : Matrix R (K × G) ℝ :=
  P * blockDiagonal (fun _ : G => sampledLibrary x f)

private lemma block_apply {T G K : Type*} [Fintype G] [DecidableEq G] [Fintype K]
    (Φ : Matrix T K ℝ) (q : K × G → ℝ) (t : T) (g : G) :
    (blockDiagonal (fun _ : G => Φ) *ᵥ q) (t, g) = (Φ *ᵥ (fun k => q (k, g))) t := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply, ite_mul]

private lemma block_eq_iff {T G K : Type*} [Fintype G] [DecidableEq G] [Fintype K]
    (Φ : Matrix T K ℝ) (q : K × G → ℝ) (y : T × G → ℝ) :
    blockDiagonal (fun _ : G => Φ) *ᵥ q = y ↔
      ∀ g, Φ *ᵥ (fun k => q (k, g)) = fun t => y (t, g) := by
  constructor
  · intro h g
    funext t
    exact (block_apply Φ q t g).symm.trans (congrFun h (t, g))
  · intro h
    funext ⟨t, g⟩
    exact (block_apply Φ q t g).trans (congrFun (h g) t)

/-- For finite sample, feature and gene sets, let `Φₜₖ = fₖ(xₜ)` and suppose the row map `P`
is injective (in particular, it may be an invertible change of measurement coordinates).
Then the transformed stacked observations of `q` equal `P y` exactly when `Φ q_g = y_g` for
every gene `g`. Thus stacking and such transformations do not remove per-gene ambiguities.

Sources: Derived here from Y. H. Chang, J. W. Gray and C. J. Tomlin, BMC Bioinformatics 15
(2014), 400, (11)–(13), (17), https://doi.org/10.1186/s12859-014-0400-4. -/
theorem feasible_iff_per_gene {T G K R : Type*} [Fintype T] [Fintype G] [DecidableEq G]
    [Fintype K] (x : T → G → ℝ) (f : K → (G → ℝ) → ℝ) (P : Matrix R (T × G) ℝ)
    (hP : Function.Injective P.mulVec) (q : K × G → ℝ) (y : T × G → ℝ) :
    sensingMatrix x f P *ᵥ q = P *ᵥ y ↔
      ∀ g, sampledLibrary x f *ᵥ (fun k => q (k, g)) = fun t => y (t, g) := by
  rw [sensingMatrix, ← mulVec_mulVec, hP.eq_iff]
  exact block_eq_iff _ _ _

private lemma transformed_feasible {T G K R : Type*} [Fintype T] [Fintype G] [DecidableEq G]
    [Fintype K] (x : T → G → ℝ) (f : K → (G → ℝ) → ℝ) (P : Matrix R (T × G) ℝ)
    {q : K × G → ℝ} {y : T × G → ℝ}
    (hy : ∀ g, sampledLibrary x f *ᵥ (fun k => q (k, g)) = fun t => y (t, g)) :
    sensingMatrix x f P *ᵥ q = P *ᵥ y := by
  rw [sensingMatrix, ← mulVec_mulVec, (block_eq_iff _ _ _).mpr hy]

/-- In the finite, noise-free and fully observed sampled network, suppose `q` has at most `s`
nonzero coefficients, gives the observed derivatives gene by gene, and the transformed sensing
matrix has at least `2s` columns, every `2s` of them independent. Every network `r` with at most
`s` nonzeros giving the transformed data equals `q`; in particular `q` is the unique sparsest
solution. This does not assert recovery by the unweighted ℓ₁ objective.

Sources: Y. H. Chang, J. W. Gray and C. J. Tomlin, *Exact reconstruction of gene regulatory
networks using compressive sensing*, BMC Bioinformatics 15 (2014), 400, Propositions 1–2, (2),
(10)–(13) and (17), https://doi.org/10.1186/s12859-014-0400-4. -/
theorem unique_sparse_network {T G K R : Type*} [Fintype T] [Fintype G] [DecidableEq G]
    [Fintype K] (x : T → G → ℝ) (f : K → (G → ℝ) → ℝ) (P : Matrix R (T × G) ℝ)
    (q : K × G → ℝ) (y : T × G → ℝ) {s : ℕ} (hq : hammingNorm q ≤ s)
    (hy : ∀ g, sampledLibrary x f *ᵥ (fun k => q (k, g)) = fun t => y (t, g))
    (hdim : 2 * s ≤ Fintype.card (K × G)) (hind : ∀ J : Finset (K × G), J.card = 2 * s →
      LinearIndepOn ℝ (sensingMatrix x f P).col (J : Set (K × G)))
    (r : K × G → ℝ) (hr : hammingNorm r ≤ s) (hfit : sensingMatrix x f P *ᵥ r = P *ᵥ y) :
    r = q :=
  eq_of_independent_columns _ hdim hind hr hq (hfit.trans (transformed_feasible x f P hy).symm)

/-- **Exact regulatory network recovery by normalized basis pursuit.** Let the finite per-gene
systems `Φ q_g = y_g` hold exactly, `Φₜₖ = fₖ(xₜ)`, and `q` vanish outside `S`. Write `A` for
the transformed stacked matrix and `dⱼ` for its Euclidean columns. Suppose all columns are
nonzero, their normalized pairwise absolute inner products are bounded by `μ > 0`, and
`|S| < (1 + 1/μ)/2`. Then `u₀ⱼ = ‖dⱼ‖₂ qⱼ` is feasible for the column-normalized system with
data `P y`; every feasible `u` with ℓ₁ cost at most that of `u₀` equals `u₀`, and dividing its
coordinates by the column lengths gives back `q`. The proof does not use `μ > 0` (the hypothesis
`_hμ`), since `SparseIdentification.restrictedNullspace_normalizeColumns` holds for every real
`μ`; it is retained here only to leave this theorem's signature unchanged.

Sources: Y. H. Chang, J. W. Gray and C. J. Tomlin, BMC Bioinformatics 15 (2014), 400, (10)–(13)
and (17), https://doi.org/10.1186/s12859-014-0400-4; D. L. Donoho and M. Elad, PNAS 100
(2003), 2197–2202, Theorem 7, https://doi.org/10.1073/pnas.0437847100. Column scaling and
unscaling for the sampled system are derived here. -/
theorem exactRecovery {T G K : Type*} [Fintype T] [Fintype G] [DecidableEq G] [Fintype K]
    {m : ℕ} (x : T → G → ℝ) (f : K → (G → ℝ) → ℝ) (P : Matrix (Fin m) (T × G) ℝ)
    (q : K × G → ℝ) (y : T × G → ℝ)
    (hy : ∀ g, sampledLibrary x f *ᵥ (fun k => q (k, g)) = fun t => y (t, g))
    (S : Finset (K × G)) (hsupp : ∀ j ∉ S, q j = 0) {μ : ℝ} (_hμ : 0 < μ)
    (hs : (S.card : ℝ) < (1 + 1 / μ) / 2) :
    let A := sensingMatrix x f P
    let d := fun j => WithLp.toLp 2 (A.col j)
    let u₀ := fun j => ‖d j‖ * q j
    (∀ j, d j ≠ 0) → (∀ i j, i ≠ j → |⟪normalize (d i), normalize (d j)⟫_ℝ| ≤ μ) →
    normalizeColumns A *ᵥ u₀ = P *ᵥ y ∧ ∀ u, normalizeColumns A *ᵥ u = P *ᵥ y →
      ∑ j, |u j| ≤ ∑ j, |u₀ j| → u = u₀ ∧ (fun j => u j / ‖d j‖) = q := by
  intro A d u₀ hne hcoh
  classical
  have hfit : normalizeColumns A *ᵥ u₀ = P *ᵥ y :=
    (normalizeColumns_mulVec_scaled A q).trans (transformed_feasible x f P hy)
  refine ⟨hfit, fun u hu hcost => ?_⟩
  have hns := restrictedNullspace_normalizeColumns A S (fun j _ => hne j) hcoh hs
  have heq := (basisPursuit_unique_iff_restrictedNullspace _ S).mpr hns u₀
    (fun j hj => by simp [u₀, hsupp j hj]) u (hu.trans hfit.symm) hcost
  refine ⟨heq, ?_⟩
  funext j
  simp [heq, u₀, mul_comm, norm_ne_zero_iff.mpr (hne j)]

/-- Repeating exactly the same finite time-series experiment stacks two identical copies of
its transformed sensing matrix `A`. Each column inner product doubles, and each Euclidean
column length is multiplied by `√2`. Every absolute normalized column inner product is
therefore unchanged. In particular the maximum over distinct nonzero columns, when it exists,
is unchanged. The pairwise formula uses Lean's `0 / 0 = 0` for a pair with a zero column.

Sources: Y. H. Chang, J. W. Gray and C. J. Tomlin, *Exact reconstruction of gene regulatory
networks using compressive sensing*, BMC Bioinformatics 15 (2014), 400, observation after (16),
https://doi.org/10.1186/s12859-014-0400-4. The two scaling identities are derived here. -/
theorem repeated_experiment_coherence {T G K R : Type*} [Fintype T] [Fintype G] [DecidableEq G]
    [Fintype R] (x : T → G → ℝ) (f : K → (G → ℝ) → ℝ) (P : Matrix R (T × G) ℝ) :
    let A := sensingMatrix x f P
    let B := A.submatrix (Sum.elim id id : R ⊕ R → R) id
    let a := fun j => WithLp.toLp 2 (A.col j)
    let b := fun j => WithLp.toLp 2 (B.col j)
    (∀ i j, ⟪b i, b j⟫_ℝ = 2 * ⟪a i, a j⟫_ℝ) ∧ (∀ j, ‖b j‖ = √2 * ‖a j‖) ∧
      ∀ i j, |⟪b i, b j⟫_ℝ| / (‖b i‖ * ‖b j‖) = |⟪a i, a j⟫_ℝ| / (‖a i‖ * ‖a j‖) := by
  intro A B a b
  have hinner (i j) : ⟪b i, b j⟫_ℝ = 2 * ⟪a i, a j⟫_ℝ := by
    simp [a, b, B, EuclideanSpace.inner_toLp_toLp, dotProduct, two_mul]
  have hnorm (j) : ‖b j‖ = √2 * ‖a j‖ := by
    have h := congrArg Real.sqrt (hinner j j)
    simpa only [real_inner_self_eq_norm_sq, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.sqrt_sq (norm_nonneg _)] using h
  refine ⟨hinner, hnorm, fun i j => ?_⟩
  have hden : √2 * ‖a i‖ * (√2 * ‖a j‖) = 2 * (‖a i‖ * ‖a j‖) := calc
    _ = (√2 * √2) * (‖a i‖ * ‖a j‖) := by ring
    _ = _ := by rw [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hinner, hnorm, hnorm, hden, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)

/-- **Exact two-stage correction of sparse errors.** In a finite sampled network let `A` be
its transformed sensing matrix and let the data be `z = A q + B e`, where `e` encodes sparse
unknown influences or gross errors. Suppose `Q A = 0`, `q` and `e` vanish off `S` and `U`,
and the designs `A` and `Q B` have the restricted nullspace property on those respective sets.
If a first-stage fit `e'` satisfies `Q B e' = Q z` at no greater ℓ₁ cost than `e`, and a
second-stage fit `q'` satisfies `A q' = z - B e'` at no greater ℓ₁ cost than `q`, then both
fits are exact. There is no additional unrestricted noise term.

Sources: Y. H. Chang, J. W. Gray and C. J. Tomlin, BMC Bioinformatics 15 (2014), 400, (25)–(27),
https://doi.org/10.1186/s12859-014-0400-4. The formulation using the restricted nullspace
property is derived here from the two basis-pursuit problems. -/
theorem exactRecovery_with_sparse_errors {T G K E : Type*} [Fintype T] [Fintype G] [DecidableEq G]
    [Fintype K] [DecidableEq K] [Fintype E] [DecidableEq E] {m n : ℕ}
    (x : T → G → ℝ) (f : K → (G → ℝ) → ℝ) (P : Matrix (Fin m) (T × G) ℝ)
    (B : Matrix (Fin m) E ℝ) (Q : Matrix (Fin n) (Fin m) ℝ) (q : K × G → ℝ) (e : E → ℝ)
    (S : Finset (K × G)) (U : Finset E) (hs : ∀ j ∉ S, q j = 0) (hu : ∀ i ∉ U, e i = 0)
    (z : Fin m → ℝ) (q' : K × G → ℝ) (e' : E → ℝ) :
    let A := sensingMatrix x f P
    z = A *ᵥ q + B *ᵥ e → Q * A = 0 → RestrictedNullspace (Q * B) U → RestrictedNullspace A S →
    (Q * B) *ᵥ e' = Q *ᵥ z → (∑ i, |e' i|) ≤ ∑ i, |e i| →
    A *ᵥ q' = z - B *ᵥ e' → (∑ j, |q' j|) ≤ ∑ j, |q j| → e' = e ∧ q' = q := by
  intro A hz hQ heNS hqNS hefit hecost hqfit hqcost
  have hproj : Q *ᵥ z = (Q * B) *ᵥ e := by
    rw [hz, mulVec_add, mulVec_mulVec, hQ, zero_mulVec, zero_add, mulVec_mulVec]
  have he := (basisPursuit_unique_iff_restrictedNullspace _ U).mpr heNS e hu e'
    (hefit.trans hproj) hecost
  rw [he, hz, add_sub_cancel_right] at hqfit
  exact ⟨he, (basisPursuit_unique_iff_restrictedNullspace _ S).mpr hqNS q hs q' hqfit hqcost⟩

end SparseRegulatoryNetwork
