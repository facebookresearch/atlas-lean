/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.Leslie
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Similarity of Lefkovitch and pseudo-Leslie matrices

A stage-structured population with `n` stage classes is projected one time step ahead by a
Lefkovitch (or Usher) matrix: its first row holds the fertilities, its subdiagonal the transition
rates from one class to the next, and its diagonal below the first row the rates of staying in a
class. A pseudo-Leslie matrix has the shape of a Leslie matrix (first row and subdiagonal only),
with a first row that may have negative entries. An explicit upper unitriangular matrix `S`, built
from the signed elementary symmetric sums of the stasis rates and the products of the transition
rates, conjugates every Lefkovitch matrix whose transition rates are nonzero to a pseudo-Leslie
matrix with the same subdiagonal.

For a matrix `A`, a number `r` and a vector `u`, the Markov matrix `P^A` has entries
`a i j * u j / (r * u i)`. Similar matrices have similar Markov matrices, for any vectors with
nonzero entries, and when `u` is a right eigenvector of `A` for `r ≠ 0` with nonzero entries the
rows of `P^A` sum to `1`.

## Main definitions

* `lefkovitchMatrix f b c`: the Lefkovitch matrix with fertilities `f`, transition rates `b` and
  stasis rates `c`.
* `stasisSum`, `transitionProd`: the signed elementary symmetric sums of the stasis rates and the
  products of the transition rates.
* `simMatrix b c`, `pseudoLeslieRow f b c`: the conjugating matrix and the first row of the
  pseudo-Leslie matrix `leslieMatrix (pseudoLeslieRow f b c) b`.
* `markovMatrix A r u`: the Markov matrix of `A`.
* `IsStationary`, `populationEntropy`: stationary distributions and the population entropy of a
  Markov matrix.

## Main results

* `simMatrix_inv_mul_lefkovitchMatrix_mul_simMatrix`: `S⁻¹ 𝓛 S = L` when the transition rates are
  nonzero.
* `lefkovitchMatrix_pow_charpoly_spectrum`: when the transition rates are nonzero,
  `𝓛^t = S L^t S⁻¹`, and `𝓛` and `L` have the same characteristic polynomial and spectrum.
* `sum_markovMatrix`, `markovMatrix_similar`: the rows of a Markov matrix built from a right
  eigenvector sum to `1`, and Markov matrices of similar matrices are similar.
* `lefkovitch_markovMatrix`: for a Lefkovitch matrix with nonnegative fertilities and stasis rates,
  positive transition rates and a positive last fertility, and for positive right eigenvectors of
  `𝓛` and `L` for the same `r`, `P^𝓛` is stochastic, `P^L` has unit row sums and is stochastic
  exactly when the first row of `L` is nonnegative, and the two are similar.
* `exists_markovMatrix_pseudoLeslie_neg`: `P^L` need not be stochastic.
* `exists_stationary_ne_and_populationEntropy_ne`: when both Markov matrices are stochastic, their
  stationary distributions and their population entropies can differ.

## Indexing

Stage classes are `Fin n`, numbered from `0`. Class `j` has fertility `f j` (first row, column
`j`); `b j` is the rate of passing from class `j` to class `j + 1` (entry `(j + 1, j)`, as in
`leslieMatrix`) and `c j` the rate of staying in class `j` (entry `(j, j)`, for `j ≥ 1`). So the
source's `f_k`, `b_k` and `c_k` are `f (k - 1)`, `b (k - 1)` and `c k`; `c 0` (the entry `(0, 0)` is
`f 0`) and `b (n - 1)` are unused. The source's row `i` is row `i - 1` here, its `Γ_i^p` is
`stasisSum c (i - 1) p` and its `Λ_i^j` is `transitionProd b (i - 1) j`.

## References

* [J. F. Alves and H. M. Oliveira, *Similarity of general population matrices and pseudo-Leslie
  matrices* (arXiv:1503.06308v1, 2015)][alves2015similarity]
-/

public section

open Matrix Finset
open MathlibExt.Biology.Ecology.Leslie (leslieMatrix)

namespace Domains.Biology.Ecology.LefkovitchSimilarity

variable {n : ℕ}

/-- **Lefkovitch matrix.** For fertilities `f`, transition rates `b` and stasis rates `c`, the
matrix whose first row is `f`, whose entry `(j + 1, j)` is `b j`, whose entry `(j, j)` is `c j`
for `j ≥ 1`, and whose other entries are `0`.

Source: [J. F. Alves and H. M. Oliveira, *Similarity of general population matrices and
pseudo-Leslie matrices* (arXiv:1503.06308v1, 2015, Section 2, the matrix in equation
(1))][alves2015similarity], which also assumes that the transition rates and the last fertility
are positive; the theorems below state the conditions they use. -/
def lefkovitchMatrix (f b c : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    if i.val = 0 then f j else if i.val = j.val + 1 then b j else if i = j then c j else 0

/-- **Signed elementary symmetric sums of the stasis rates.** For a row `i` and `p ≥ 0`, the number
`(-1)^p` times the elementary symmetric polynomial of degree `p` (`Multiset.esymm`) in the stasis
rates `c k` of the classes `k` after `i`: the sum, over the sets of `p` such classes, of the
products of their stasis rates.

Source: [J. F. Alves and H. M. Oliveira, *Similarity of general population matrices and
pseudo-Leslie matrices* (arXiv:1503.06308v1, 2015, Section 2, the definition of
`Γ_i^p`)][alves2015similarity]. -/
def stasisSum (c : Fin n → ℝ) (i : Fin n) (p : ℕ) : ℝ :=
  (-1) ^ p * ((Ioi i).val.map c).esymm p

/-- **Products of the transition rates.** For classes `i` and `j`, the product of the transition
rates `b k` over the classes `k` with `i ≤ k < j`; it is `1` when `j ≤ i`.

Source: [J. F. Alves and H. M. Oliveira, *Similarity of general population matrices and
pseudo-Leslie matrices* (arXiv:1503.06308v1, 2015, Section 2, the definition of
`Λ_i^j`)][alves2015similarity]. -/
def transitionProd (b : Fin n → ℝ) (i j : Fin n) : ℝ :=
  ∏ k ∈ Ico i j, b k

/-- **Conjugating matrix.** The upper triangular matrix whose entry `(i, j)` for `i ≤ j` is
`stasisSum c i (j - i) / transitionProd b i j`.

Source: [J. F. Alves and H. M. Oliveira, *Similarity of general population matrices and
pseudo-Leslie matrices* (arXiv:1503.06308v1, 2015, Section 2, the matrix `S`)][alves2015similarity].
-/
noncomputable def simMatrix (b c : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    if i ≤ j then stasisSum c i (j.val - i.val) / transitionProd b i j else 0

/-- **First row of the pseudo-Leslie matrix.** For a class `j`, the number
`-stasisSum c 0 (j + 1) / transitionProd b 0 j` plus the sum over the classes `k ≤ j` of
`stasisSum c k (j - k) / transitionProd b k j * f k`. The pseudo-Leslie matrix is
`leslieMatrix (pseudoLeslieRow f b c) b`.

Source: [J. F. Alves and H. M. Oliveira, *Similarity of general population matrices and
pseudo-Leslie matrices* (arXiv:1503.06308v1, 2015, Section 2, the numbers
`φ_j`)][alves2015similarity]. -/
noncomputable def pseudoLeslieRow (f b c : Fin n → ℝ) (j : Fin n) : ℝ :=
  -(stasisSum c ⟨0, j.pos⟩ (j.val + 1) / transitionProd b ⟨0, j.pos⟩ j) +
    ∑ k ∈ Iic j, stasisSum c k (j.val - k.val) / transitionProd b k j * f k

/-- **Markov matrix.** For a matrix `A`, a number `r` and a vector `u`, the matrix with entries
`A i j * u j / (r * u i)`.

Source: [J. F. Alves and H. M. Oliveira, *Similarity of general population matrices and
pseudo-Leslie matrices* (arXiv:1503.06308v1, 2015, Section 3, Example 3)][alves2015similarity],
which takes `r` to be the dominant eigenvalue of `A` and `u` a positive right eigenvector. -/
noncomputable def markovMatrix (A : Matrix (Fin n) (Fin n) ℝ) (r : ℝ) (u : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => A i j * u j / (r * u i)

/-- **Stationary distribution.** A probability vector `π` (nonnegative entries summing to `1`)
with `π P = π`.

Source: [J. F. Alves and H. M. Oliveira, *Similarity of general population matrices and
pseudo-Leslie matrices* (arXiv:1503.06308v1, 2015, Section 3, Example 3)][alves2015similarity]. -/
def IsStationary (π : Fin n → ℝ) (P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i, 0 ≤ π i) ∧ ∑ i, π i = 1 ∧ vecMul π P = π

/-- **Population entropy.** For a vector `π` and a matrix `P`, the number
`-∑ i, ∑ j, π i * P i j * log (P i j)`, where `log 0 = 0`. It is meant for a row stochastic `P`:
for a negative entry, `Real.log` gives the logarithm of its absolute value.

Source: [J. F. Alves and H. M. Oliveira, *Similarity of general population matrices and
pseudo-Leslie matrices* (arXiv:1503.06308v1, 2015, Section 3, Example 3)][alves2015similarity],
which takes `π` to be the stationary distribution of the Markov matrix `P`. -/
noncomputable def populationEntropy (π : Fin n → ℝ) (P : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  -∑ i, ∑ j, π i * P i j * Real.log (P i j)

section API

/-- The entry of `lefkovitchMatrix f b c` in row `i` and column `j`: `f j` in the first row,
`b j` on the subdiagonal (`i = j + 1`), `c j` on the diagonal below the first row (`j ≥ 1`), and
`0` elsewhere. -/
theorem lefkovitchMatrix_apply (f b c : Fin n → ℝ) (i j : Fin n) :
    lefkovitchMatrix f b c i j =
      if i.val = 0 then f j else if i.val = j.val + 1 then b j else if i = j then c j else 0 := by
  unfold lefkovitchMatrix
  rfl

/-- `stasisSum c i p` is `(-1) ^ p` times the `p`-th elementary symmetric polynomial of the
values `c k` for `k > i`. -/
theorem stasisSum_def (c : Fin n → ℝ) (i : Fin n) (p : ℕ) :
    stasisSum c i p = (-1) ^ p * ((Ioi i).val.map c).esymm p := by
  unfold stasisSum
  rfl

/-- `transitionProd b i j` is the product of the values `b k` for `i ≤ k < j`. -/
theorem transitionProd_def (b : Fin n → ℝ) (i j : Fin n) :
    transitionProd b i j = ∏ k ∈ Ico i j, b k := by
  unfold transitionProd
  rfl

/-- The entry of `simMatrix b c` in row `i` and column `j` is
`stasisSum c i (j - i) / transitionProd b i j` when `i ≤ j`, and `0` otherwise. -/
theorem simMatrix_apply (b c : Fin n → ℝ) (i j : Fin n) :
    simMatrix b c i j =
      if i ≤ j then stasisSum c i (j.val - i.val) / transitionProd b i j else 0 := by
  unfold simMatrix
  rfl

/-- Entry `j` of `pseudoLeslieRow f b c` is `-(stasisSum c 0 (j + 1) / transitionProd b 0 j)`
plus the sum, over `k ≤ j`, of `stasisSum c k (j - k) / transitionProd b k j * f k`. -/
theorem pseudoLeslieRow_def (f b c : Fin n → ℝ) (j : Fin n) :
    pseudoLeslieRow f b c j =
      -(stasisSum c ⟨0, j.pos⟩ (j.val + 1) / transitionProd b ⟨0, j.pos⟩ j) +
        ∑ k ∈ Iic j, stasisSum c k (j.val - k.val) / transitionProd b k j * f k := by
  unfold pseudoLeslieRow
  rfl

/-- The entry of `markovMatrix A r u` in row `i` and column `j` is `A i j * u j / (r * u i)`. -/
theorem markovMatrix_apply (A : Matrix (Fin n) (Fin n) ℝ) (r : ℝ) (u : Fin n → ℝ) (i j : Fin n) :
    markovMatrix A r u i j = A i j * u j / (r * u i) := by
  unfold markovMatrix
  rfl

/-- `IsStationary π P` holds exactly when the entries of `π` are nonnegative and sum to `1` and
`vecMul π P = π`. -/
theorem isStationary_iff (π : Fin n → ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    IsStationary π P ↔ (∀ i, 0 ≤ π i) ∧ ∑ i, π i = 1 ∧ vecMul π P = π := by
  unfold IsStationary
  rfl

/-- `populationEntropy π P` is `-∑ i, ∑ j, π i * P i j * Real.log (P i j)`. -/
theorem populationEntropy_def (π : Fin n → ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    populationEntropy π P = -∑ i, ∑ j, π i * P i j * Real.log (P i j) := by
  unfold populationEntropy
  rfl

end API

section Proofs

variable {f b c : Fin n → ℝ}

private lemma stasisSum_eq_sum (c : Fin n → ℝ) (i : Fin n) (p : ℕ) :
    stasisSum c i p = (-1) ^ p * ∑ t ∈ (Ioi i).powersetCard p, ∏ k ∈ t, c k := by
  rw [stasisSum_def, Finset.esymm_map_val]

private lemma Ioi_eq_insert {i' i : Fin n} (h : i.val = i'.val + 1) :
    Ioi i' = insert i (Ioi i) := by
  ext k
  simp only [mem_Ioi, mem_insert, Fin.lt_def, Fin.ext_iff]
  omega

private lemma sum_powersetCard_insert (c : Fin n → ℝ) {i : Fin n} {s : Finset (Fin n)}
    (hi : i ∉ s) (p : ℕ) :
    ∑ t ∈ (insert i s).powersetCard (p + 1), ∏ k ∈ t, c k =
      ∑ t ∈ s.powersetCard (p + 1), ∏ k ∈ t, c k + c i * ∑ t ∈ s.powersetCard p, ∏ k ∈ t, c k := by
  rw [powersetCard_succ_insert hi, sum_union, sum_image, mul_sum]
  · congr 1
    refine sum_congr rfl fun t ht => ?_
    rw [prod_insert fun h => hi ((mem_powersetCard.1 ht).1 h)]
  · intro t ht t' ht' heq
    have h1 : i ∉ t := fun h => hi ((mem_powersetCard.1 (Finset.mem_coe.1 ht)).1 h)
    have h2 : i ∉ t' := fun h => hi ((mem_powersetCard.1 (Finset.mem_coe.1 ht')).1 h)
    rw [← erase_insert h1, ← erase_insert h2]
    exact congrArg (fun x => Finset.erase x i) heq
  · rw [Finset.disjoint_left]
    intro t h1 h2
    obtain ⟨t', -, rfl⟩ := mem_image.1 h2
    exact hi ((mem_powersetCard.1 h1).1 (mem_insert_self i t'))

/-- The recursion of the stasis sums along the rows. -/
private lemma stasisSum_succ {i' i : Fin n} (h : i.val = i'.val + 1) (p : ℕ) :
    stasisSum c i' (p + 1) = stasisSum c i (p + 1) - c i * stasisSum c i p := by
  have hi : i ∉ Ioi i := by simp
  rw [stasisSum_eq_sum, stasisSum_eq_sum, stasisSum_eq_sum, Ioi_eq_insert h,
    sum_powersetCard_insert c hi, pow_succ]
  ring

private lemma stasisSum_zero (c : Fin n → ℝ) (i : Fin n) : stasisSum c i 0 = 1 := by
  simp [stasisSum_eq_sum]

private lemma stasisSum_eq_zero (c : Fin n → ℝ) {i : Fin n} {p : ℕ} (hp : n - 1 - i.val < p) :
    stasisSum c i p = 0 := by
  rw [stasisSum_eq_sum, powersetCard_eq_empty.2 (by rwa [Fin.card_Ioi]), sum_empty, mul_zero]

private lemma transitionProd_self (b : Fin n → ℝ) (i : Fin n) : transitionProd b i i = 1 := by
  simp [transitionProd_def]

private lemma transitionProd_succ_right (b : Fin n → ℝ) {i j j' : Fin n} (hij : i ≤ j)
    (h : j'.val = j.val + 1) : transitionProd b i j' = transitionProd b i j * b j := by
  have hset : Ico i j' = insert j (Ico i j) := by
    ext k
    simp only [mem_Ico, mem_insert, Fin.le_iff_val_le_val, Fin.lt_def, Fin.ext_iff] at hij ⊢
    omega
  rw [transitionProd_def, transitionProd_def, hset, prod_insert (by simp), mul_comm]

private lemma transitionProd_succ_left (b : Fin n → ℝ) {i' i j : Fin n} (hij : i ≤ j)
    (h : i.val = i'.val + 1) : transitionProd b i' j = b i' * transitionProd b i j := by
  have hset : Ico i' j = insert i' (Ico i j) := by
    ext k
    simp only [mem_Ico, mem_insert, Fin.le_iff_val_le_val, Fin.lt_def, Fin.ext_iff] at hij ⊢
    omega
  rw [transitionProd_def, transitionProd_def, hset,
    prod_insert fun hmem => by rw [mem_Ico, Fin.le_iff_val_le_val] at hmem; omega]

private lemma transitionProd_ne_zero (hb : ∀ k : Fin n, k.val + 1 < n → b k ≠ 0) (i j : Fin n) :
    transitionProd b i j ≠ 0 := by
  rw [transitionProd_def, prod_ne_zero_iff]
  intro k hk
  have hk' := (mem_Ico.1 hk).2
  have := j.isLt
  rw [Fin.lt_def] at hk'
  exact hb k (by omega)

private lemma simMatrix_self (b c : Fin n → ℝ) (i : Fin n) : simMatrix b c i i = 1 := by
  simp [simMatrix_apply, stasisSum_zero, transitionProd_self]

private lemma simMatrix_of_lt (b c : Fin n → ℝ) {i j : Fin n} (h : j < i) :
    simMatrix b c i j = 0 := by
  simp [simMatrix_apply, not_le.2 h]

private lemma det_simMatrix (b c : Fin n → ℝ) : (simMatrix b c).det = 1 := by
  have h : (simMatrix b c).IsUpperTriangular := fun i j hij => simMatrix_of_lt b c hij
  rw [det_of_isUpperTriangular h]
  simp [simMatrix_self]

/-- Products with a Leslie matrix on the right. -/
private lemma mul_leslieMatrix_apply (M : Matrix (Fin n) (Fin n) ℝ) (φ s : Fin n → ℝ)
    (i j : Fin n) :
    (M * leslieMatrix φ s) i j =
      M i ⟨0, j.pos⟩ * φ j + if h : j.val + 1 < n then M i ⟨j.val + 1, h⟩ * s j else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with h
  · rw [Finset.sum_eq_add ⟨0, j.pos⟩ ⟨j.val + 1, h⟩ (by simp [Fin.ext_iff])]
    · simp [MathlibExt.Biology.Ecology.Leslie.leslieMatrix_apply]
    · intro k _ hk
      rw [MathlibExt.Biology.Ecology.Leslie.leslieMatrix_apply_of_ne _ _
        (fun h0 => hk.1 (Fin.ext h0)) (fun h1 => hk.2 (Fin.ext h1)), mul_zero]
    · simp
    · simp
  · rw [add_zero, Finset.sum_eq_single ⟨0, j.pos⟩]
    · simp [MathlibExt.Biology.Ecology.Leslie.leslieMatrix_apply]
    · intro k _ hk
      rw [MathlibExt.Biology.Ecology.Leslie.leslieMatrix_apply_of_ne _ _
        (fun h0 => hk (Fin.ext h0)) (fun h1 => h (by have := k.isLt; omega)), mul_zero]
    · simp

/-- Products with a Lefkovitch matrix on the left, below the first row. -/
private lemma lefkovitchMatrix_mul_apply_of_succ (M : Matrix (Fin n) (Fin n) ℝ) {i' i : Fin n}
    (h : i.val = i'.val + 1) (j : Fin n) :
    (lefkovitchMatrix f b c * M) i j = b i' * M i' j + c i * M i j := by
  rw [Matrix.mul_apply, Finset.sum_eq_add i' i (by simp [Fin.ext_iff]; omega)]
  · rw [lefkovitchMatrix_apply, lefkovitchMatrix_apply]
    simp [h]
  · intro k _ hk
    rw [lefkovitchMatrix_apply, ite_eq_right (by omega),
      ite_eq_right (fun h' => hk.1 (Fin.ext (by omega))),
      ite_eq_right (Ne.symm hk.2), zero_mul]
  · simp
  · simp

private lemma lefkovitchMatrix_mul_apply_of_zero (M : Matrix (Fin n) (Fin n) ℝ) {i : Fin n}
    (h : i.val = 0) (j : Fin n) :
    (lefkovitchMatrix f b c * M) i j = ∑ k, f k * M k j := by
  rw [Matrix.mul_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [lefkovitchMatrix_apply, ite_eq_left h]

/-- **The conjugation, without the inverse.** `𝓛 S = S L`. -/
private lemma lefkovitchMatrix_mul_simMatrix (hb : ∀ k : Fin n, k.val + 1 < n → b k ≠ 0) :
    lefkovitchMatrix f b c * simMatrix b c =
      simMatrix b c * leslieMatrix (pseudoLeslieRow f b c) b := by
  ext i j
  rw [mul_leslieMatrix_apply]
  rcases Nat.eq_zero_or_eq_succ_pred i.val with hi | hi
  · -- the first row
    have hi0 : i = ⟨0, j.pos⟩ := Fin.ext hi
    rw [lefkovitchMatrix_mul_apply_of_zero _ hi, hi0, simMatrix_self, one_mul,
      pseudoLeslieRow_def]
    have hsum : ∑ k, f k * simMatrix b c k j =
        ∑ k ∈ Iic j, stasisSum c k (j.val - k.val) / transitionProd b k j * f k := by
      rw [← sum_filter_add_sum_filter_not univ (fun k => k ≤ j)]
      rw [sum_eq_zero (s := filter (fun k => ¬k ≤ j) univ) (fun k hk => by
        rw [simMatrix_of_lt b c (not_le.1 (mem_filter.1 hk).2), mul_zero]), add_zero]
      have : filter (fun k => k ≤ j) univ = Iic j := by ext; simp
      rw [this]
      refine sum_congr rfl fun k hk => ?_
      rw [simMatrix_apply, ite_eq_left (mem_Iic.1 hk)]
      ring
    rw [hsum]
    split_ifs with h
    · have hj : (⟨0, j.pos⟩ : Fin n) ≤ ⟨j.val + 1, h⟩ := by
        rw [Fin.le_iff_val_le_val]; exact Nat.zero_le _
      rw [simMatrix_apply, ite_eq_left hj,
        transitionProd_succ_right b (j' := ⟨j.val + 1, h⟩)
          (show (⟨0, j.pos⟩ : Fin n) ≤ j by rw [Fin.le_iff_val_le_val]; exact Nat.zero_le _) rfl]
      have h1 := transitionProd_ne_zero hb ⟨0, j.pos⟩ j
      have h2 := hb j h
      simp only [Nat.sub_zero]
      field_simp
      ring
    · rw [stasisSum_eq_zero c (by simp; omega)]
      simp
  · -- the other rows
    set i' : Fin n := ⟨i.val - 1, by omega⟩ with hi'
    have hii' : i.val = i'.val + 1 := by simp [hi']; omega
    rw [lefkovitchMatrix_mul_apply_of_succ _ hii',
      simMatrix_of_lt b c (show (⟨0, j.pos⟩ : Fin n) < i by rw [Fin.lt_def]; simp; omega), zero_mul,
      zero_add]
    rcases lt_trichotomy (j.val + 1) i.val with hlt | heq | hgt
    · rw [simMatrix_of_lt b c (show j < i' by rw [Fin.lt_def]; simp; omega),
        simMatrix_of_lt b c (show j < i by rw [Fin.lt_def]; simp; omega), mul_zero, mul_zero,
        add_zero, dite_eq_left (by omega), simMatrix_of_lt b c (by rw [Fin.lt_def]; simp; omega),
        zero_mul]
    · have hj : j = i' := Fin.ext (by omega)
      subst hj
      rw [simMatrix_self, simMatrix_of_lt b c (show i' < i by rw [Fin.lt_def]; simp; omega),
        mul_zero, add_zero, mul_one, dite_eq_left (by omega)]
      have : (⟨i'.val + 1, by omega⟩ : Fin n) = i := Fin.ext (by omega)
      rw [this, simMatrix_self, one_mul]
    · have hij : i ≤ j := by rw [Fin.le_iff_val_le_val]; simp; omega
      have hi'j : i' ≤ j := by rw [Fin.le_iff_val_le_val]; simp; omega
      rw [simMatrix_apply, ite_eq_left hi'j, simMatrix_apply, ite_eq_left hij,
        transitionProd_succ_left b hij hii',
        show j.val - i'.val = (j.val - i.val) + 1 by omega, stasisSum_succ hii']
      have h1 := transitionProd_ne_zero hb i j
      have h2 := hb i' (by omega)
      have hsum : b i' * ((stasisSum c i (j.val - i.val + 1) - c i * stasisSum c i (j.val - i.val))
          / (b i' * transitionProd b i j)) + c i * (stasisSum c i (j.val - i.val) /
            transitionProd b i j) = stasisSum c i (j.val - i.val + 1) / transitionProd b i j := by
        field_simp
        ring
      rw [hsum]
      split_ifs with h
      · have hj' : i ≤ (⟨j.val + 1, h⟩ : Fin n) := by rw [Fin.le_iff_val_le_val]; simp; omega
        rw [simMatrix_apply, ite_eq_left hj',
          transitionProd_succ_right b hij (j' := ⟨j.val + 1, h⟩) rfl,
          show j.val + 1 - i.val = j.val - i.val + 1 by omega]
        have h3 := hb j h
        field_simp
      · rw [stasisSum_eq_zero c (by omega), zero_div]

end Proofs

/-- **Similarity of Lefkovitch and pseudo-Leslie matrices.** If every transition rate `b k` with
`k + 1 < n` is nonzero, then `S⁻¹ 𝓛 S = L`, where `𝓛 = lefkovitchMatrix f b c`,
`S = simMatrix b c` and `L = leslieMatrix (pseudoLeslieRow f b c) b`; the determinant of `S` is `1`.

Source: [J. F. Alves and H. M. Oliveira, *Similarity of general population matrices and
pseudo-Leslie matrices* (arXiv:1503.06308v1, 2015, Section 2, Theorem 1)][alves2015similarity],
which states it for positive transition rates and a positive last fertility. -/
theorem simMatrix_inv_mul_lefkovitchMatrix_mul_simMatrix {f b c : Fin n → ℝ}
    (hb : ∀ k : Fin n, k.val + 1 < n → b k ≠ 0) :
    (simMatrix b c).det = 1 ∧
      (simMatrix b c)⁻¹ * lefkovitchMatrix f b c * simMatrix b c =
        leslieMatrix (pseudoLeslieRow f b c) b := by
  refine ⟨det_simMatrix b c, ?_⟩
  have hu : IsUnit (simMatrix b c).det := by rw [det_simMatrix]; exact isUnit_one
  rw [Matrix.mul_assoc, lefkovitchMatrix_mul_simMatrix hb, ← Matrix.mul_assoc,
    nonsing_inv_mul _ hu, Matrix.one_mul]

/-- **Powers, characteristic polynomial and spectrum.** If every transition rate `b k` with
`k + 1 < n` is nonzero, then `𝓛^t = S L^t S⁻¹` for every `t ≥ 0`, and `𝓛` and `L` have the same
characteristic polynomial and the same spectrum, where `𝓛 = lefkovitchMatrix f b c`,
`S = simMatrix b c` and `L = leslieMatrix (pseudoLeslieRow f b c) b`.

Source: [J. F. Alves and H. M. Oliveira, *Similarity of general population matrices and
pseudo-Leslie matrices* (arXiv:1503.06308v1, 2015, Section 2, after the proof of
Theorem 1)][alves2015similarity], which notes that the two matrices have the same spectrum; the
ATLAS roadmap page *Similarity of Lefkovitch and pseudo-Leslie matrices* states the powers in this
form and the characteristic polynomial. -/
theorem lefkovitchMatrix_pow_charpoly_spectrum {f b c : Fin n → ℝ}
    (hb : ∀ k : Fin n, k.val + 1 < n → b k ≠ 0) :
    (∀ t : ℕ, lefkovitchMatrix f b c ^ t =
      simMatrix b c * leslieMatrix (pseudoLeslieRow f b c) b ^ t * (simMatrix b c)⁻¹) ∧
    (lefkovitchMatrix f b c).charpoly = (leslieMatrix (pseudoLeslieRow f b c) b).charpoly ∧
    spectrum ℝ (lefkovitchMatrix f b c) = spectrum ℝ (leslieMatrix (pseudoLeslieRow f b c) b) := by
  have hu : IsUnit (simMatrix b c).det := by rw [det_simMatrix]; exact isUnit_one
  set U := nonsingInvUnit (simMatrix b c) hu
  have hUv : (U : Matrix (Fin n) (Fin n) ℝ) = simMatrix b c := rfl
  have hUi : ((U⁻¹ : (Matrix (Fin n) (Fin n) ℝ)ˣ) : Matrix (Fin n) (Fin n) ℝ) =
      (simMatrix b c)⁻¹ := rfl
  have hL : lefkovitchMatrix f b c =
      (U : Matrix (Fin n) (Fin n) ℝ) * leslieMatrix (pseudoLeslieRow f b c) b * U⁻¹.val := by
    rw [hUv, hUi, ← lefkovitchMatrix_mul_simMatrix hb, Matrix.mul_assoc,
      mul_nonsing_inv _ hu, Matrix.mul_one]
  refine ⟨fun t => ?_, ?_, ?_⟩
  · induction t with
    | zero =>
      rw [pow_zero, pow_zero, Matrix.mul_one, mul_nonsing_inv _ hu]
    | succ t ih =>
      rw [pow_succ, ih, hL, hUv, hUi, pow_succ]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (simMatrix b c)⁻¹ (simMatrix b c), nonsing_inv_mul _ hu,
        Matrix.one_mul]
  · have h := charpoly_units_conj U (leslieMatrix (pseudoLeslieRow f b c) b)
    rw [hUv] at h
    rw [hL, hUv, hUi, h]
  · have h := spectrum.units_conjugate (R := ℝ) (a := leslieMatrix (pseudoLeslieRow f b c) b)
      (u := U)
    rw [hL, h]

/-- **Rows of a Markov matrix.** If `A u = r u` with `r ≠ 0` and every entry of `u` nonzero, then
every row of `markovMatrix A r u` sums to `1`.

Source: [J. F. Alves and H. M. Oliveira, *Similarity of general population matrices and
pseudo-Leslie matrices* (arXiv:1503.06308v1, 2015, Section 3)][alves2015similarity], which calls
these matrices Markov matrices; the row sums are stated on the ATLAS roadmap page *Similarity of
Lefkovitch and pseudo-Leslie matrices*. -/
theorem sum_markovMatrix {A : Matrix (Fin n) (Fin n) ℝ} {r : ℝ} {u : Fin n → ℝ}
    (hAu : A *ᵥ u = r • u) (hr : r ≠ 0) (hu : ∀ i, u i ≠ 0) (i : Fin n) :
    ∑ j, markovMatrix A r u i j = 1 := by
  simp_rw [markovMatrix_apply]
  rw [← Finset.sum_div]
  have h := congrFun hAu i
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
  rw [h, div_self (mul_ne_zero hr (hu i))]

/-- **Markov matrices of similar matrices are similar.** If `A S = S B` with `S` invertible and the
entries of `u` and `w` are nonzero, then `markovMatrix B r u = Z⁻¹ * markovMatrix A r w * Z` for
an invertible matrix `Z`.

Source: [J. F. Alves and H. M. Oliveira, *Similarity of general population matrices and
pseudo-Leslie matrices* (arXiv:1503.06308v1, 2015, Section 3, Proposition 4)][alves2015similarity],
which states it under its hypotheses 1–3. -/
theorem markovMatrix_similar {A B S : Matrix (Fin n) (Fin n) ℝ} {r : ℝ} {u w : Fin n → ℝ}
    (hS : IsUnit S.det) (hAS : A * S = S * B) (hu : ∀ i, u i ≠ 0) (hw : ∀ i, w i ≠ 0) :
    ∃ Z : Matrix (Fin n) (Fin n) ℝ, IsUnit Z.det ∧
      markovMatrix B r u = Z⁻¹ * markovMatrix A r w * Z := by
  have hP : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ),
      markovMatrix M r x = r⁻¹ • (diagonal (fun i => (x i)⁻¹) * M * diagonal x) := by
    intro M x
    ext i j
    rw [markovMatrix_apply, Matrix.smul_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
      smul_eq_mul, div_eq_mul_inv, mul_inv]
    ring
  have hD : ∀ x : Fin n → ℝ, (∀ i, x i ≠ 0) → ∀ X : Matrix (Fin n) (Fin n) ℝ,
      diagonal x * (diagonal (fun i => (x i)⁻¹) * X) = X := by
    intro x hx X
    rw [← Matrix.mul_assoc, diagonal_mul_diagonal]
    have : (fun i => x i * (x i)⁻¹) = fun _ => (1 : ℝ) := funext fun i => mul_inv_cancel₀ (hx i)
    rw [this, diagonal_one, Matrix.one_mul]
  set Z := diagonal (fun i => (w i)⁻¹) * S * diagonal u with hZ
  have hZdet : IsUnit Z.det := by
    rw [hZ, det_mul, det_mul, det_diagonal, det_diagonal]
    refine IsUnit.mul (IsUnit.mul ?_ hS) ?_
    · exact isUnit_iff_ne_zero.2 (prod_ne_zero_iff.2 fun i _ => inv_ne_zero (hw i))
    · exact isUnit_iff_ne_zero.2 (prod_ne_zero_iff.2 fun i _ => hu i)
  have hcomm : Z * markovMatrix B r u = markovMatrix A r w * Z := by
    rw [hP, hP, hZ, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    simp only [Matrix.mul_assoc]
    rw [hD u hu, hD w hw, ← Matrix.mul_assoc S B, ← hAS, Matrix.mul_assoc A S]
  refine ⟨Z, hZdet, ?_⟩
  rw [Matrix.mul_assoc, ← hcomm, ← Matrix.mul_assoc, nonsing_inv_mul _ hZdet, Matrix.one_mul]

section Proofs

private lemma lefkovitch_rate_pos {f b c w : Fin n → ℝ} {r : ℝ} (hf : ∀ j, 0 ≤ f j)
    (hfn : ∀ j : Fin n, j.val + 1 = n → 0 < f j) (hw : lefkovitchMatrix f b c *ᵥ w = r • w)
    (hw0 : ∀ i, 0 < w i) (hn : 0 < n) : 0 < r := by
  have h := congrFun hw ⟨0, hn⟩
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, lefkovitchMatrix_apply,
    ite_true] at h
  set l : Fin n := ⟨n - 1, by omega⟩
  have hsum : 0 < ∑ j, f j * w j :=
    lt_of_lt_of_le (mul_pos (hfn l (by simp [l]; omega)) (hw0 l))
      (single_le_sum (fun j _ => mul_nonneg (hf j) (hw0 j).le) (mem_univ l))
  rw [h] at hsum
  exact pos_of_mul_pos_left hsum (hw0 _).le

private lemma lefkovitchMatrix_nonneg {f b c : Fin n → ℝ} (hf : ∀ j, 0 ≤ f j)
    (hb : ∀ k : Fin n, k.val + 1 < n → 0 < b k) (hc : ∀ j, 0 ≤ c j) (i j : Fin n) :
    0 ≤ lefkovitchMatrix f b c i j := by
  rw [lefkovitchMatrix_apply]
  split_ifs with h0 h1
  · exact hf j
  · exact (hb j (by have := i.isLt; omega)).le
  · exact hc j
  · exact le_rfl

end Proofs

/-- **Markov matrices of a Lefkovitch matrix and its pseudo-Leslie matrix.** Let `f ≥ 0` with
positive last entry, let the transition rates `b k` with `k + 1 < n` be positive and the stasis
rates `c ≥ 0`, let `𝓛 = lefkovitchMatrix f b c` and `L = leslieMatrix (pseudoLeslieRow f b c) b`,
and let `w` and `u` be positive vectors with `𝓛 w = r w` and `L u = r u`. Then
`markovMatrix 𝓛 r w` is row stochastic (nonnegative entries, unit row sums), `markovMatrix L r u`
has unit row sums and is row stochastic exactly when `pseudoLeslieRow f b c` is nonnegative, and
`markovMatrix L r u = Z⁻¹ * markovMatrix 𝓛 r w * Z` for an invertible matrix `Z`.

Source: [J. F. Alves and H. M. Oliveira, *Similarity of general population matrices and
pseudo-Leslie matrices* (arXiv:1503.06308v1, 2015, Section 3, Proposition 4 and
Remark 7)][alves2015similarity], which also assumes that `L` has a positive left eigenvector for
`r`; the unit row sums and the condition for `markovMatrix L r u` to be row stochastic are stated on
the ATLAS roadmap page *Similarity of Lefkovitch and pseudo-Leslie matrices*. -/
theorem lefkovitch_markovMatrix {f b c u w : Fin n → ℝ} {r : ℝ} (hf : ∀ j, 0 ≤ f j)
    (hfn : ∀ j : Fin n, j.val + 1 = n → 0 < f j) (hb : ∀ k : Fin n, k.val + 1 < n → 0 < b k)
    (hc : ∀ j, 0 ≤ c j) (hw : lefkovitchMatrix f b c *ᵥ w = r • w) (hw0 : ∀ i, 0 < w i)
    (hu : leslieMatrix (pseudoLeslieRow f b c) b *ᵥ u = r • u) (hu0 : ∀ i, 0 < u i) :
    markovMatrix (lefkovitchMatrix f b c) r w ∈ rowStochastic ℝ (Fin n) ∧
      (∀ i, ∑ j, markovMatrix (leslieMatrix (pseudoLeslieRow f b c) b) r u i j = 1) ∧
      (markovMatrix (leslieMatrix (pseudoLeslieRow f b c) b) r u ∈ rowStochastic ℝ (Fin n) ↔
        ∀ j, 0 ≤ pseudoLeslieRow f b c j) ∧
      ∃ Z : Matrix (Fin n) (Fin n) ℝ, IsUnit Z.det ∧
        markovMatrix (leslieMatrix (pseudoLeslieRow f b c) b) r u =
          Z⁻¹ * markovMatrix (lefkovitchMatrix f b c) r w * Z := by
  have hr : ∀ i : Fin n, 0 < r := fun i => lefkovitch_rate_pos hf hfn hw hw0 i.pos
  have hsumL : ∀ i, ∑ j, markovMatrix (leslieMatrix (pseudoLeslieRow f b c) b) r u i j = 1 :=
    fun i => sum_markovMatrix hu (hr i).ne' (fun k => (hu0 k).ne') i
  refine ⟨mem_rowStochastic_iff_sum.2
      ⟨fun i j => ?_, fun i => sum_markovMatrix hw (hr i).ne' (fun k => (hw0 k).ne') i⟩,
    hsumL, ⟨fun h j => ?_, fun h => mem_rowStochastic_iff_sum.2 ⟨fun i j => ?_, hsumL⟩⟩,
    markovMatrix_similar (by rw [det_simMatrix]; exact isUnit_one)
      (lefkovitchMatrix_mul_simMatrix fun k hk => (hb k hk).ne') (fun k => (hu0 k).ne')
      (fun k => (hw0 k).ne')⟩
  · rw [markovMatrix_apply]
    exact div_nonneg (mul_nonneg (lefkovitchMatrix_nonneg hf hb hc i j) (hw0 j).le)
      (mul_pos (hr i) (hw0 i)).le
  · have h0 := (mem_rowStochastic_iff_sum.1 h).1 ⟨0, j.pos⟩ j
    rw [markovMatrix_apply, MathlibExt.Biology.Ecology.Leslie.leslieMatrix_apply_of_val_eq_zero _ _
      rfl] at h0
    have hpos : 0 < u j / (r * u ⟨0, j.pos⟩) := div_pos (hu0 j) (mul_pos (hr j) (hu0 _))
    rw [mul_div_assoc] at h0
    exact nonneg_of_mul_nonneg_left h0 hpos
  · rw [markovMatrix_apply]
    refine div_nonneg (mul_nonneg ?_ (hu0 j).le) (mul_pos (hr i) (hu0 i)).le
    rw [MathlibExt.Biology.Ecology.Leslie.leslieMatrix_apply]
    split_ifs with h0 h1
    · exact h j
    · exact (hb j (by have := i.isLt; omega)).le
    · exact le_rfl

section Examples

private lemma pseudoLeslieRow_three :
    pseudoLeslieRow (![0, 0, 18] : Fin 3 → ℝ) ![1 / 2, 1 / 2, 0] ![0, 1 / 2, 1 / 2] =
      ![1, -1 / 2, 18] := by
  have h0 : Ioi (0 : Fin 3) = {1, 2} := by decide
  have h2 : Ioi (2 : Fin 3) = ∅ := by decide
  have p1 : (({1, 2} : Finset (Fin 3)).powersetCard 1) = {{1}, {2}} := by decide
  have p2 : (({1, 2} : Finset (Fin 3)).powersetCard 2) = {{1, 2}} := by decide
  have p3 : (({1, 2} : Finset (Fin 3)).powersetCard 3) = ∅ := by decide
  have i0 : Iic (0 : Fin 3) = {0} := by decide
  have i1 : Iic (1 : Fin 3) = {0, 1} := by decide
  have i2 : Iic (2 : Fin 3) = {0, 1, 2} := by decide
  have c01 : Ico (0 : Fin 3) 1 = {0} := by decide
  have c02 : Ico (0 : Fin 3) 2 = {0, 1} := by decide
  funext j
  fin_cases j
  · simp only [pseudoLeslieRow_def, stasisSum_def, Finset.esymm_map_val]
    simp [transitionProd_def, h0, p1, i0]
    norm_num
  · simp only [pseudoLeslieRow_def, stasisSum_def, Finset.esymm_map_val]
    simp [transitionProd_def, h0, p2, i1, c01]
    norm_num
  · simp only [pseudoLeslieRow_def, stasisSum_def, Finset.esymm_map_val]
    simp [transitionProd_def, h0, h2, p3, i2, c02]

private lemma pseudoLeslieRow_two :
    pseudoLeslieRow (![1 / 4, 3 / 4] : Fin 2 → ℝ) ![3 / 4, 0] ![0, 1 / 4] = ![1 / 2, 2 / 3] := by
  have h0 : Ioi (0 : Fin 2) = {1} := by decide
  have h1 : Ioi (1 : Fin 2) = ∅ := by decide
  have p1 : (({1} : Finset (Fin 2)).powersetCard 1) = {{1}} := by decide
  have p2 : (({1} : Finset (Fin 2)).powersetCard 2) = ∅ := by decide
  have i0 : Iic (0 : Fin 2) = {0} := by decide
  have i1 : Iic (1 : Fin 2) = {0, 1} := by decide
  have c01 : Ico (0 : Fin 2) 1 = {0} := by decide
  funext j
  fin_cases j
  · simp only [pseudoLeslieRow_def, stasisSum_def, Finset.esymm_map_val]
    simp [transitionProd_def, h0, p1, i0]
    norm_num
  · simp only [pseudoLeslieRow_def, stasisSum_def, Finset.esymm_map_val]
    simp [transitionProd_def, h0, h1, p1, p2, i1, c01]
    norm_num

end Examples

/-- **The Markov matrix of the pseudo-Leslie matrix need not be stochastic.** There are a
Lefkovitch matrix `𝓛 = lefkovitchMatrix f b c` with `f ≥ 0`, positive last fertility, positive
transition rates and `c ≥ 0`, its pseudo-Leslie matrix `L = leslieMatrix (pseudoLeslieRow f b c) b`,
a number `r` and positive vectors `w`, `u` and `v` with `𝓛 w = r w`, `L u = r u` and `v L = r v`,
such that `markovMatrix L r u` is not row stochastic.

Source: derived here, with an example of its own; the ATLAS roadmap page *Similarity of Lefkovitch
and pseudo-Leslie matrices* states it, with a decimal example, as an addition to [J. F. Alves and
H. M. Oliveira, *Similarity of general population matrices and pseudo-Leslie matrices*
(arXiv:1503.06308v1, 2015, Section 3, hypothesis 3 and Proposition 4)][alves2015similarity]. -/
theorem exists_markovMatrix_pseudoLeslie_neg :
    ∃ (f b c : Fin 3 → ℝ) (r : ℝ) (u v w : Fin 3 → ℝ),
      (∀ j, 0 ≤ f j) ∧ (∀ j : Fin 3, j.val + 1 = 3 → 0 < f j) ∧
      (∀ k : Fin 3, k.val + 1 < 3 → 0 < b k) ∧ (∀ j, 0 ≤ c j) ∧
      lefkovitchMatrix f b c *ᵥ w = r • w ∧ (∀ i, 0 < w i) ∧
      leslieMatrix (pseudoLeslieRow f b c) b *ᵥ u = r • u ∧ (∀ i, 0 < u i) ∧
      vecMul v (leslieMatrix (pseudoLeslieRow f b c) b) = r • v ∧ (∀ i, 0 < v i) ∧
      markovMatrix (leslieMatrix (pseudoLeslieRow f b c) b) r u ∉ rowStochastic ℝ (Fin 3) := by
  refine ⟨![0, 0, 18], ![1 / 2, 1 / 2, 0], ![0, 1 / 2, 1 / 2], 2, ![1, 1 / 4, 1 / 16],
    ![1, 2, 9], ![9, 3, 1], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j; fin_cases j <;> norm_num
  · intro j hj; fin_cases j <;> simp at hj ⊢
  · intro k hk; fin_cases k <;> simp at hk ⊢
  · intro j; fin_cases j <;> norm_num
  · ext i; fin_cases i <;> simp [mulVec, dotProduct, lefkovitchMatrix_apply, Fin.sum_univ_three] <;>
      norm_num
  · intro i; fin_cases i <;> norm_num
  · rw [pseudoLeslieRow_three]
    ext i
    fin_cases i <;>
      simp [mulVec, dotProduct, MathlibExt.Biology.Ecology.Leslie.leslieMatrix_apply,
        Fin.sum_univ_three] <;> norm_num
  · intro i; fin_cases i <;> norm_num
  · rw [pseudoLeslieRow_three]
    ext j
    fin_cases j <;>
      simp [vecMul, dotProduct, MathlibExt.Biology.Ecology.Leslie.leslieMatrix_apply,
        Fin.sum_univ_three] <;> norm_num
  · intro i; fin_cases i <;> norm_num
  · intro h
    have h01 := (mem_rowStochastic.1 h).1 0 1
    rw [pseudoLeslieRow_three, markovMatrix_apply] at h01
    simp [MathlibExt.Biology.Ecology.Leslie.leslieMatrix_apply] at h01
    norm_num at h01

/-- **Different stationary distributions and entropies.** There are a Lefkovitch matrix
`𝓛 = lefkovitchMatrix f b c` with `f ≥ 0`, positive last fertility, positive transition rates and
`c ≥ 0`, its pseudo-Leslie matrix `L = leslieMatrix (pseudoLeslieRow f b c) b`, a number `r` and
positive vectors `w`, `u` and `v` with `𝓛 w = r w`, `L u = r u` and `v L = r v`, such that
`markovMatrix 𝓛 r w` and `markovMatrix L r u` are row stochastic, each has exactly one stationary
distribution, `π` and `π'`, these differ, and so do the population entropies of the two Markov
matrices with them.

Source: derived here, with an example of its own; [J. F. Alves and H. M. Oliveira, *Similarity of
general population matrices and pseudo-Leslie matrices* (arXiv:1503.06308v1, 2015, Section 3,
Example 3)][alves2015similarity] shows it with a decimal example. -/
theorem exists_stationary_ne_and_populationEntropy_ne :
    ∃ (f b c : Fin 2 → ℝ) (r : ℝ) (u v w π π' : Fin 2 → ℝ),
      (∀ j, 0 ≤ f j) ∧ (∀ j : Fin 2, j.val + 1 = 2 → 0 < f j) ∧
      (∀ k : Fin 2, k.val + 1 < 2 → 0 < b k) ∧ (∀ j, 0 ≤ c j) ∧
      lefkovitchMatrix f b c *ᵥ w = r • w ∧ (∀ i, 0 < w i) ∧
      leslieMatrix (pseudoLeslieRow f b c) b *ᵥ u = r • u ∧ (∀ i, 0 < u i) ∧
      vecMul v (leslieMatrix (pseudoLeslieRow f b c) b) = r • v ∧ (∀ i, 0 < v i) ∧
      markovMatrix (lefkovitchMatrix f b c) r w ∈ rowStochastic ℝ (Fin 2) ∧
      markovMatrix (leslieMatrix (pseudoLeslieRow f b c) b) r u ∈ rowStochastic ℝ (Fin 2) ∧
      (∀ ρ, IsStationary ρ (markovMatrix (lefkovitchMatrix f b c) r w) ↔ ρ = π) ∧
      (∀ ρ, IsStationary ρ (markovMatrix (leslieMatrix (pseudoLeslieRow f b c) b) r u) ↔
        ρ = π') ∧
      π ≠ π' ∧
      populationEntropy π (markovMatrix (lefkovitchMatrix f b c) r w) ≠
        populationEntropy π' (markovMatrix (leslieMatrix (pseudoLeslieRow f b c) b) r u) := by
  have hP : markovMatrix (lefkovitchMatrix (![1 / 4, 3 / 4] : Fin 2 → ℝ) ![3 / 4, 0] ![0, 1 / 4])
      1 ![1, 1] = !![1 / 4, 3 / 4; 3 / 4, 1 / 4] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [markovMatrix_apply, lefkovitchMatrix_apply]
  have hQ : markovMatrix (leslieMatrix (pseudoLeslieRow (![1 / 4, 3 / 4] : Fin 2 → ℝ)
      ![3 / 4, 0] ![0, 1 / 4]) ![3 / 4, 0]) 1 ![1, 3 / 4] = !![1 / 2, 1 / 2; 1, 0] := by
    rw [pseudoLeslieRow_two]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [markovMatrix_apply, MathlibExt.Biology.Ecology.Leslie.leslieMatrix_apply]
  refine ⟨![1 / 4, 3 / 4], ![3 / 4, 0], ![0, 1 / 4], 1, ![1, 3 / 4], ![1, 2 / 3], ![1, 1],
    ![1 / 2, 1 / 2], ![2 / 3, 1 / 3], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · intro j; fin_cases j <;> norm_num
  · intro j hj; fin_cases j <;> simp at hj ⊢
  · intro k hk; fin_cases k <;> simp at hk ⊢
  · intro j; fin_cases j <;> norm_num
  · ext i; fin_cases i <;> simp [mulVec, dotProduct, lefkovitchMatrix_apply] <;> norm_num
  · intro i; fin_cases i <;> norm_num
  · rw [pseudoLeslieRow_two]
    ext i
    fin_cases i <;>
      norm_num [mulVec, dotProduct, MathlibExt.Biology.Ecology.Leslie.leslieMatrix_apply]
  · intro i; fin_cases i <;> norm_num
  · rw [pseudoLeslieRow_two]
    ext j
    fin_cases j <;>
      norm_num [vecMul, dotProduct, MathlibExt.Biology.Ecology.Leslie.leslieMatrix_apply]
  · intro i; fin_cases i <;> norm_num
  · rw [hP, mem_rowStochastic_iff_sum]
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num
    · fin_cases i <;> norm_num [Fin.sum_univ_two]
  · rw [hQ, mem_rowStochastic_iff_sum]
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num
    · fin_cases i <;> norm_num [Fin.sum_univ_two]
  · rw [hP]
    intro ρ
    rw [isStationary_iff]
    constructor
    · rintro ⟨-, hsum, hfix⟩
      have h0 := congrFun hfix 0
      simp [vecMul, dotProduct] at h0 hsum
      funext i
      fin_cases i <;> simp <;> linarith
    · rintro rfl
      refine ⟨fun i => by fin_cases i <;> norm_num, by simp; norm_num, ?_⟩
      funext j
      fin_cases j <;> simp [vecMul, dotProduct] <;> norm_num
  · rw [hQ]
    intro ρ
    rw [isStationary_iff]
    constructor
    · rintro ⟨-, hsum, hfix⟩
      have h1 := congrFun hfix 1
      simp [vecMul, dotProduct] at h1 hsum
      funext i
      fin_cases i <;> simp <;> linarith
    · rintro rfl
      refine ⟨fun i => by fin_cases i <;> norm_num, by simp; norm_num, ?_⟩
      funext j
      fin_cases j <;> simp [vecMul, dotProduct] <;> norm_num
  · intro h
    have := congrFun h 0
    norm_num at this
  · rw [hP, hQ, populationEntropy_def, populationEntropy_def]
    simp only [Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one,
      empty_val', cons_val_fin_one, Real.log_one, Real.log_zero, mul_zero]
    intro h
    have l4 : Real.log (1 / 4) = -(2 * Real.log 2) := by
      rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast
      ring
    have l34 : Real.log (3 / 4) = Real.log 3 - 2 * Real.log 2 := by
      rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.log_pow]
      push_cast
      ring
    have l12 : Real.log (1 / 2) = -Real.log 2 := by
      rw [one_div, Real.log_inv]
    rw [l4, l34, l12] at h
    have h' : Real.log ((2 : ℝ) ^ 16) = Real.log ((3 : ℝ) ^ 9) := by
      rw [Real.log_pow, Real.log_pow]
      push_cast
      linarith
    have := Real.log_injOn_pos (Set.mem_Ioi.2 (by norm_num)) (Set.mem_Ioi.2 (by norm_num)) h'
    norm_num at this

end Domains.Biology.Ecology.LefkovitchSimilarity
