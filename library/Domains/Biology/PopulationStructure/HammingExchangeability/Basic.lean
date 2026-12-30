/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.InformationTheory.Hamming
public import MathlibExt.Probability.Statistics.UStatistic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Hamming-distance variance over unordered sample pairs -/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

@[expose] public section

namespace Domains.Biology.PopulationStructure.HammingExchangeability

/-- Binary data: `N` rows and `P` features, with a fixed coordinate index for each.

Source: Aw, Spence and Song, [arXiv:2109.15261v3, §2.1](https://arxiv.org/abs/2109.15261v3). -/
abbrev Array (N P : ℕ) := Fin N → Fin P → Bool

/-- One representative `i<j` for each unordered pair of distinct rows.

Source: Aw, Spence and Song, [arXiv:2109.15261v3, equations (4)–(5)](https://arxiv.org/abs/2109.15261v3). -/
abbrev Edge (N : ℕ) := {p : Fin N × Fin N // p.1 < p.2}

private def pairEmbedding {N : ℕ} (i j : Fin N) (h : i ≠ j) : Fin 2 ↪ Fin N :=
  ⟨![i, j], by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all⟩

private def orient {N : ℕ} (e : Edge N) (rev : Bool) : Fin 2 ↪ Fin N :=
  if rev then pairEmbedding e.1.2 e.1.1 e.2.ne' else pairEmbedding e.1.1 e.1.2 e.2.ne

private def splitOrientation {N : ℕ} (f : Fin 2 ↪ Fin N) : Edge N × Bool :=
  if h : f 0 < f 1 then (⟨(f 0, f 1), h⟩, false)
  else (⟨(f 1, f 0), lt_of_le_of_ne (le_of_not_gt h) (f.injective.ne (by decide))⟩, true)

private def orientationEquiv (N : ℕ) : (Edge N × Bool) ≃ (Fin 2 ↪ Fin N) where
  toFun p := orient p.1 p.2
  invFun := splitOrientation
  left_inv := by
    rintro ⟨⟨⟨i,j⟩, hij⟩, b⟩
    change i < j at hij
    have hzero (i j : Fin N) (h : i ≠ j) : pairEmbedding i j h 0 = i := rfl
    have hone (i j : Fin N) (h : i ≠ j) : pairEmbedding i j h 1 = j := rfl
    cases b <;> simp [orient, splitOrientation, hzero, hone, hij, hij.not_gt]
  right_inv f := by
    unfold splitOrientation
    split
    · apply Function.Embedding.ext
      intro i
      fin_cases i <;> rfl
    · apply Function.Embedding.ext
      intro i
      fin_cases i <;> rfl

/-- The number of unordered pairs is `N.choose 2`, including zero when `N<2`.

Source: Aw, Spence and Song, [arXiv:2109.15261v3, equations (4)–(5)](https://arxiv.org/abs/2109.15261v3).

Counting the two orientations of each pair gives the usual factorial identity. -/
theorem card_edge (N : ℕ) : Fintype.card (Edge N) = N.choose 2 := by
  have h := Fintype.card_congr (orientationEquiv N)
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_embedding_eq, Fintype.card_fin,
    Fintype.card_fin, Nat.descFactorial_eq_factorial_mul_choose] at h
  norm_num at h
  omega

/-- A symmetric two-row kernel has twice its unordered sum when summed over ordered
embeddings. Both sides are zero on a sample of fewer than two rows.

Source: Aw, Spence and Song, [arXiv:2109.15261v3, equations (3)–(5)](https://arxiv.org/abs/2109.15261v3).

The two orientations make identical contributions. -/
theorem sum_ordered_eq (N : ℕ) (h : Fin N → Fin N → ℝ) (hs : ∀ i j, h i j = h j i) :
    (∑ f : Fin 2 ↪ Fin N, h (f 0) (f 1)) = 2 * ∑ e : Edge N, h e.1.1 e.1.2 := by
  have he (p : Edge N × Bool) : h ((orientationEquiv N p) 0) ((orientationEquiv N p) 1) =
      h p.1.1.1 p.1.1.2 := by
    obtain ⟨e,b⟩ := p
    cases b
    · rfl
    · exact hs _ _
  calc
    _ = ∑ p : Edge N × Bool, h p.1.1.1 p.1.1.2 := by
      symm
      exact Fintype.sum_equiv (orientationEquiv N) _ _ fun p => (he p).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]

/-- Mean over the unordered pairs; with no pairs this is the formal value zero, not
an estimate from observations. A row-pair kernel may be reused for distances or squares.

Source: Aw, Spence and Song, [arXiv:2109.15261v3, equations (3)–(5)](https://arxiv.org/abs/2109.15261v3). -/
noncomputable def pairMean {N : ℕ} (h : Fin N → Fin N → ℝ) : ℝ :=
  (∑ e : Edge N, h e.1.1 e.1.2) / (N.choose 2)

/-- A symmetric pair average is exactly the existing degree-two U-statistic.
The ordered-embedding normalization cancels the two orientations, not `N-1`.

Source: Aw, Spence and Song, [arXiv:2109.15261v3, equations (3) and (5)](https://arxiv.org/abs/2109.15261v3).

This follows by reindexing ordered embeddings and cancelling their common factor. -/
theorem pairMean_eq_uStatistic {N : ℕ} {A : Type*} (x : Fin N → A) (h : A → A → ℝ)
    (hs : ∀ u v, h u v = h v u) :
    pairMean (fun i j => h (x i) (x j)) = uStatistic (fun y : Fin 2 → A => h (y 0) (y 1)) x := by
  unfold pairMean uStatistic
  simp only [Function.comp_apply]
  rw [sum_ordered_eq N _ (fun i j => hs (x i) (x j)), Nat.descFactorial_eq_factorial_mul_choose]
  norm_num
  exact (mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)).symm

/-- The base distance is the unnormalized Hamming count, not its ratio to `P`.

Source: Aw, Spence and Song, [arXiv:2109.15261v3, §2.1](https://arxiv.org/abs/2109.15261v3). -/
noncomputable def distance {N P : ℕ} (X : Array N P) (i j : Fin N) : ℝ := hammingDist (X i) (X j)

/-- The centering value is the mean distance over unordered pairs.

Source: Aw, Spence and Song, [arXiv:2109.15261v3, equation (5)](https://arxiv.org/abs/2109.15261v3). -/
noncomputable def center {N P : ℕ} (X : Array N P) : ℝ := pairMean (distance X)

/-- The `V`-test statistic: population variance of pairwise Hamming counts, divided
by feature count `P`. The finite statistic is meaningful for `N≥2` and `P>0`.

Source: Aw, Spence and Song, [arXiv:2109.15261v3, equation (4)](https://arxiv.org/abs/2109.15261v3). -/
noncomputable def statistic {N P : ℕ} (X : Array N P) : ℝ :=
  pairMean (fun i j => (distance X i j - center X) ^ 2) / P

/-- Fewer than two rows yield no pairs and therefore the formal zero value, not a
valid test on a sample of that size.

Source: Aw, Spence and Song, [arXiv:2109.15261v3, equations (4)–(5)](https://arxiv.org/abs/2109.15261v3).

This is the totalization of the empty pair sum. -/
theorem statistic_of_row_lt_two {N P : ℕ} (X : Array N P) (hN : N < 2) : statistic X = 0 := by
  have h : N.choose 2 = 0 := Nat.choose_eq_zero_of_lt hN
  simp [statistic, pairMean, h]

/-- The statistic is the second raw pair moment minus the square of the first, divided
by feature count. The two raw pair moments are degree-two U-statistics; their nonlinear
combination is not itself just the raw degree-two distance U-statistic.

Source: Aw, Spence and Song, [arXiv:2109.15261v3, equations (3)–(5)](https://arxiv.org/abs/2109.15261v3).

Expand the centered square and use the exact pair count. -/
theorem statistic_raw_moments {N P : ℕ} (X : Array N P) (hN : 2 ≤ N) :
    statistic X = (pairMean (fun i j => distance X i j ^ 2) - center X ^ 2) / P := by
  have hC : (N.choose 2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hN).ne'
  have h (e : Edge N) : (distance X e.1.1 e.1.2 - center X) ^ 2 =
      distance X e.1.1 e.1.2 ^ 2 - 2 * center X * distance X e.1.1 e.1.2 + center X ^ 2 := by ring
  unfold statistic pairMean
  simp_rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul, Finset.card_univ, card_edge]
  unfold center pairMean
  ring_nf
  field_simp
  ring

private def distinctPairEquiv (N : ℕ) : (Fin 2 ↪ Fin N) ≃
    {p : Fin N × Fin N // p.1 ≠ p.2} where
  toFun f := ⟨(f 0, f 1), f.injective.ne (by decide)⟩
  invFun p := pairEmbedding p.1.1 p.1.2 p.2
  left_inv f := by
    apply Function.Embedding.ext
    intro i
    fin_cases i <;> rfl
  right_inv p := Subtype.ext rfl

/-- A symmetric kernel vanishing on the diagonal contributes twice its unordered
sum to the full square of row indices. The diagonal makes no contribution.

Source: Aw, Spence and Song, [arXiv:2109.15261v3, equations (4)–(5)](https://arxiv.org/abs/2109.15261v3).

Separate diagonal indices and then count the two orientations of each pair. -/
theorem sum_all_pairs_eq (N : ℕ) (h : Fin N → Fin N → ℝ)
    (hs : ∀ i j, h i j = h j i) (hd : ∀ i, h i i = 0) :
    (∑ i, ∑ j, h i j) = 2 * ∑ e : Edge N, h e.1.1 e.1.2 := by
  rw [← sum_ordered_eq N h hs]
  have he : (∑ f : Fin 2 ↪ Fin N, h (f 0) (f 1)) =
      ∑ p : {p : Fin N × Fin N // p.1 ≠ p.2}, h p.1.1 p.1.2 :=
    Fintype.sum_equiv (distinctPairEquiv N) _ _ fun f => rfl
  have hfilter : (∑ p : {p : Fin N × Fin N // p.1 ≠ p.2}, h p.1.1 p.1.2) =
      ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 ≠ p.2), h p.1 p.2 := by
    rw [← Finset.sum_subtype_eq_sum_filter]
    simp
  rw [he, hfilter]
  calc
    _ = ∑ p : Fin N × Fin N, h p.1 p.2 := (Fintype.sum_prod_type _).symm
    _ = _ := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro p _ hp
      have hh : p.1 = p.2 := by simpa using hp
      simpa [hh] using hd p.2

/-- With exactly two rows there is one unordered distance. Its deviation from its
own mean is zero, even when the distance itself is positive.

Source: Aw, Spence and Song, [arXiv:2109.15261v3, equations (4)–(5)](https://arxiv.org/abs/2109.15261v3).

This finite degeneracy is derived from the single-pair average. -/
theorem statistic_two_rows {P : ℕ} (X : Array 2 P) : statistic X = 0 := by
  have : Subsingleton (Edge 2) :=
    Fintype.card_le_one_iff_subsingleton.mp (by norm_num [card_edge])
  let e : Edge 2 := ⟨(0, 1), by decide⟩
  have hU : (Finset.univ : Finset (Edge 2)) = {e} := by
    ext j
    simp [Subsingleton.elim j e]
  have hc : center X = distance X e.1.1 e.1.2 := by
    norm_num [center, pairMean, hU]
  simp [statistic, pairMean, hU, hc]

/-- Zero features give the formal value zero under division totalization. This is
not a valid calibration at feature count zero.

Source: Aw, Spence and Song, [arXiv:2109.15261v3, equation (4)](https://arxiv.org/abs/2109.15261v3).

This follows from the explicit feature-count denominator. -/
theorem statistic_no_features {N : ℕ} (X : Array N 0) : statistic X = 0 := by simp [statistic]

end Domains.Biology.PopulationStructure.HammingExchangeability
