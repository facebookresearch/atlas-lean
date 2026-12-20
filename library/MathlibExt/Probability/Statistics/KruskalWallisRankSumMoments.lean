/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.KruskalWallis
import Mathlib.Data.Bool.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Null moments of the Kruskal–Wallis rank sums

Under the uniform law on rankings, the rank `σ k + 1` at a position `k` is uniform on
`{1, …, N}`, so its centred value `D_k = σ k + 1 - (N + 1)/2` has mean `0` and variance
`(N² - 1)/12`. Right multiplication by a permutation reindexes the positions, so the covariance
`E[D_k D_l]` of two different positions does not depend on the pair. The centred ranks sum to `0`
for every ranking, which forces this common covariance to be `-(N + 1)/12`. The moments of the
rank sums follow by expanding the sums of the centred ranks over the samples.

## References

* W. H. Kruskal and W. A. Wallis, "Use of ranks in one-criterion variance analysis", J. Amer.
  Statist. Assoc. 47 (1952), 583–621, Section 3.
-/

@[expose] public section

namespace MathlibExt.Probability.Statistics.KruskalWallis

open WantedExt.Probability.Statistics.KruskalWallisWanted

variable {C N : ℕ}

/-- **Average over rankings.** The average of `f` over all `N!` rankings (the null
distribution). -/
noncomputable def permAverage (f : Equiv.Perm (Fin N) → ℝ) : ℝ :=
  (∑ σ, f σ) / (N.factorial : ℝ)

/-- The average of the pointwise sum of two functions is the sum of their averages. -/
theorem permAverage_add (f g : Equiv.Perm (Fin N) → ℝ) :
    permAverage (fun σ => f σ + g σ) = permAverage f + permAverage g := by
  simp only [permAverage, Finset.sum_add_distrib, add_div]

/-- The average of the pointwise difference of two functions is the difference of their averages. -/
theorem permAverage_sub (f g : Equiv.Perm (Fin N) → ℝ) :
    permAverage (fun σ => f σ - g σ) = permAverage f - permAverage g := by
  simp only [permAverage, Finset.sum_sub_distrib, sub_div]

/-- Averaging commutes with summing a family of functions over a finite set. -/
theorem permAverage_sum {ι : Type*} (s : Finset ι) (f : ι → Equiv.Perm (Fin N) → ℝ) :
    permAverage (fun σ => ∑ i ∈ s, f i σ) = ∑ i ∈ s, permAverage (f i) := by
  simp only [permAverage, div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_comm]

/-- The average of `a * f` is `a` times the average of `f`. -/
theorem permAverage_const_mul (a : ℝ) (f : Equiv.Perm (Fin N) → ℝ) :
    permAverage (fun σ => a * f σ) = a * permAverage f := by
  simp only [permAverage, ← Finset.mul_sum, mul_div_assoc]

/-- The average of `f / a` is the average of `f` divided by `a`. -/
theorem permAverage_div (f : Equiv.Perm (Fin N) → ℝ) (a : ℝ) :
    permAverage (fun σ => f σ / a) = permAverage f / a := by
  simpa only [div_eq_inv_mul] using permAverage_const_mul a⁻¹ f

/-- The average of the constant function with value `a` equals `a`. -/
theorem permAverage_const (a : ℝ) : permAverage (fun _ : Equiv.Perm (Fin N) => a) = a := by
  have h : (N.factorial : ℝ) ≠ 0 := by positivity
  simp only [permAverage, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- Reindexing the rankings by right multiplication by a fixed permutation preserves the average. -/
theorem permAverage_mul_right (f : Equiv.Perm (Fin N) → ℝ) (π : Equiv.Perm (Fin N)) :
    permAverage (fun σ => f (σ * π)) = permAverage f := by
  simp only [permAverage]
  rw [Fintype.sum_equiv (Equiv.mulRight π) (fun x => f (x * π)) f (fun x => rfl)]

/-- Summing the averages of `w σ * φ (σ l)` over positions `l` replaces `φ (σ l)` by `∑ a, φ a`. -/
private theorem sum_permAverage_mul_apply (w : Equiv.Perm (Fin N) → ℝ) (φ : Fin N → ℝ) :
    ∑ l, permAverage (fun σ => w σ * φ (σ l)) = permAverage (fun σ => w σ * ∑ a, φ a) := by
  simp only [← permAverage_sum, ← Finset.mul_sum, Equiv.sum_comp]

/-- The average of `φ (σ k)` over rankings is the uniform average of `φ` over the `N` ranks. -/
theorem permAverage_apply (φ : Fin N → ℝ) (k : Fin N) :
    permAverage (fun σ => φ (σ k)) = (∑ a, φ a) / N := by
  have hA (k' : Fin N) : permAverage (fun σ => φ (σ k')) = permAverage (fun σ => φ (σ k)) := by
    have := permAverage_mul_right (fun σ => φ (σ k)) (Equiv.swap k k')
    simpa using this
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (Fin.pos k))
  rw [eq_div_iff hN, mul_comm]
  simpa only [one_mul, permAverage_const, hA, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] using sum_permAverage_mul_apply (fun _ => 1) φ

/-- The average of `F (σ k) (σ l)` over rankings is the same for every ordered pair of distinct
positions. -/
theorem permAverage_pair {k l k' l' : Fin N} (h : k ≠ l) (h' : k' ≠ l') (F : Fin N → Fin N → ℝ) :
    permAverage (fun σ => F (σ k') (σ l')) = permAverage (fun σ => F (σ k) (σ l)) := by
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair
    (fun b => cond b l k) (fun b => cond b l' k')
    (Bool.injective_iff.mpr h) (Bool.injective_iff.mpr h')
  have hk : π k = k' := hπ false
  have hl : π l = l' := hπ true
  simpa only [Equiv.Perm.mul_apply, hk, hl] using
    permAverage_mul_right (fun σ => F (σ k) (σ l)) π

/-- The centred rank `a + 1 - (N + 1)/2` of the zero-based rank `a`. -/
private noncomputable def centred (N : ℕ) (a : Fin N) : ℝ := ((a : ℕ) : ℝ) + 1 - ((N : ℝ) + 1) / 2

private lemma sum_fin_succ' (n : ℕ) :
    ∑ j : Fin n, (((j : ℕ) : ℝ) + 1) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    push_cast
    ring

private lemma sum_fin_sq' (n : ℕ) :
    ∑ j : Fin n, (((j : ℕ) : ℝ) + 1) ^ 2 = (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    push_cast
    ring

private lemma sum_centred : ∑ a, centred N a = 0 := by
  simp only [centred, Finset.sum_sub_distrib, sum_fin_succ', Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma sum_centred_sq : ∑ a, centred N a * centred N a = N * ((N : ℝ) ^ 2 - 1) / 12 := by
  have h : ∀ a : Fin N, centred N a * centred N a =
      (((a : ℕ) : ℝ) + 1) ^ 2 - ((N : ℝ) + 1) * (((a : ℕ) : ℝ) + 1) + ((N : ℝ) + 1) ^ 2 / 4 := by
    intro a
    simp only [centred]
    ring
  rw [Finset.sum_congr rfl (fun a _ => h a), Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, sum_fin_sq', sum_fin_succ']
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The variance of the centred rank at one position. -/
private lemma permAverage_centred_sq (hN : 2 ≤ N) (k : Fin N) :
    permAverage (fun σ => centred N (σ k) * centred N (σ k)) = ((N : ℝ) ^ 2 - 1) / 12 := by
  rw [permAverage_apply (fun a => centred N a * centred N a) k, sum_centred_sq]
  have : (N : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  field_simp

/-- The covariance of the centred ranks at two different positions. -/
private lemma permAverage_centred_pair (hN : 2 ≤ N) {k l : Fin N} (h : k ≠ l) :
    permAverage (fun σ => centred N (σ k) * centred N (σ l)) = -((N : ℝ) + 1) / 12 := by
  classical
  set c := permAverage (fun σ => centred N (σ k) * centred N (σ l)) with hc
  have hzero : ∑ l', permAverage (fun σ => centred N (σ k) * centred N (σ l')) = 0 := by
    simpa only [sum_centred, mul_zero, permAverage_const] using
      sum_permAverage_mul_apply (fun σ => centred N (σ k)) (centred N)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hzero
  have hrest : ∑ l' ∈ Finset.univ.erase k,
      permAverage (fun σ => centred N (σ k) * centred N (σ l')) = ((N : ℝ) - 1) * c := by
    rw [Finset.sum_congr rfl (g := fun _ => c)]
    · rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega)]
      simp
    · intro l' hl'
      exact permAverage_pair h (Finset.ne_of_mem_erase hl').symm
        (fun a b => centred N a * centred N b)
  rw [hrest, permAverage_centred_sq hN k] at hzero
  have hN1 : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have h2 : ((N : ℝ) - 1) * (c + ((N : ℝ) + 1) / 12) = 0 := by linear_combination hzero
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd h3 hN1
  · linear_combination h3

private lemma rankSum_sub (g : Fin N → Fin C) (σ : Equiv.Perm (Fin N)) (i : Fin C) :
    (rankSum g σ i : ℝ) - sampleSize g i * ((N : ℝ) + 1) / 2 =
      ∑ k ∈ Finset.univ.filter (fun k => g k = i), centred N (σ k) := by
  simp only [rankSum, sampleSize, centred, Nat.cast_sum, Nat.cast_add, Nat.cast_one,
    Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  ring

/-- The covariance of two sums of centred ranks over sets of positions. -/
private lemma permAverage_sum_mul (hN : 2 ≤ N) (A B : Finset (Fin N)) :
    permAverage (fun σ => (∑ k ∈ A, centred N (σ k)) * ∑ l ∈ B, centred N (σ l)) =
      (A ∩ B).card * (((N : ℝ) ^ 2 - 1) / 12) +
        ((A.card : ℝ) * B.card - (A ∩ B).card) * (-((N : ℝ) + 1) / 12) := by
  classical
  have hterm : ∀ k l : Fin N, permAverage (fun σ => centred N (σ k) * centred N (σ l)) =
      (-((N : ℝ) + 1) / 12) +
        (if k = l then ((N : ℝ) ^ 2 - 1) / 12 + ((N : ℝ) + 1) / 12 else 0) := by
    intro k l
    split_ifs with h
    · subst h
      rw [permAverage_centred_sq hN]
      ring
    · rw [permAverage_centred_pair hN h, add_zero]
  simp only [Finset.sum_mul_sum]
  rw [permAverage_sum]
  simp only [permAverage_sum, hterm, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hinter : ∑ k ∈ A, ∑ l ∈ B,
      (if k = l then ((N : ℝ) ^ 2 - 1) / 12 + ((N : ℝ) + 1) / 12 else 0) =
        (A ∩ B).card * (((N : ℝ) ^ 2 - 1) / 12 + ((N : ℝ) + 1) / 12) := by
    simp only [Finset.sum_ite_eq]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 2
  rw [hinter]
  ring

set_option linter.unusedVariables false in
/-- **Null moments of the rank sums.**
For an assignment `g` of `N ≥ 2` positions to `C` samples of sizes `n_i ≥ 1`, under the uniform
law on rankings, `E R_i = n_i (N + 1)/2`, `Var R_i = n_i (N - n_i)(N + 1)/12`, and for `i ≠ j`,
`Cov(R_i, R_j) = -n_i n_j (N + 1)/12`.

Sources: W. H. Kruskal and W. A. Wallis, "Use of ranks in one-criterion variance analysis", J. Amer.
Statist. Assoc. 47 (1952) 583–621, Section 3; W. H. Kruskal, "A nonparametric test for the several
sample problem", Ann. Math. Statist. 23 (1952) 525–540, p. 527. -/
public theorem rankSum_moments (g : Fin N → Fin C) (hN : 2 ≤ N)
    (hn : ∀ i, 0 < sampleSize g i) :
    (∀ i, permAverage (fun σ => (rankSum g σ i : ℝ)) = sampleSize g i * (N + 1) / 2) ∧
      (∀ i, permAverage (fun σ => ((rankSum g σ i : ℝ) - sampleSize g i * (N + 1) / 2) ^ 2) =
        sampleSize g i * (N - sampleSize g i) * (N + 1) / 12) ∧
      ∀ i j, i ≠ j → permAverage (fun σ =>
          ((rankSum g σ i : ℝ) - sampleSize g i * (N + 1) / 2) *
            ((rankSum g σ j : ℝ) - sampleSize g j * (N + 1) / 2)) =
        -(sampleSize g i * sampleSize g j * (N + 1) / 12) := by
  classical
  refine ⟨fun i => ?_, fun i => ?_, fun i j hij => ?_⟩
  · have hfun : (fun σ => (rankSum g σ i : ℝ)) = fun σ =>
        (∑ k ∈ Finset.univ.filter (fun k => g k = i), centred N (σ k)) +
          sampleSize g i * ((N : ℝ) + 1) / 2 := by
      funext σ
      rw [← rankSum_sub]
      ring
    rw [hfun, permAverage_add, permAverage_sum, permAverage_const]
    have hmean : ∀ k : Fin N, permAverage (fun σ => centred N (σ k)) = 0 := by
      intro k
      rw [permAverage_apply (centred N) k, sum_centred, zero_div]
    simp [hmean]
  · have hfun : (fun σ => ((rankSum g σ i : ℝ) - sampleSize g i * (N + 1) / 2) ^ 2) = fun σ =>
        (∑ k ∈ Finset.univ.filter (fun k => g k = i), centred N (σ k)) *
          ∑ l ∈ Finset.univ.filter (fun k => g k = i), centred N (σ l) := by
      funext σ
      rw [rankSum_sub, sq]
    rw [hfun, permAverage_sum_mul hN, Finset.inter_self]
    have hcard : ((Finset.univ.filter (fun k => g k = i)).card : ℝ) = sampleSize g i := rfl
    rw [hcard]
    ring
  · have hfun : (fun σ => ((rankSum g σ i : ℝ) - sampleSize g i * (N + 1) / 2) *
          ((rankSum g σ j : ℝ) - sampleSize g j * (N + 1) / 2)) = fun σ =>
        (∑ k ∈ Finset.univ.filter (fun k => g k = i), centred N (σ k)) *
          ∑ l ∈ Finset.univ.filter (fun k => g k = j), centred N (σ l) := by
      funext σ
      rw [rankSum_sub, rankSum_sub]
    rw [hfun, permAverage_sum_mul hN]
    have hdisj : Finset.univ.filter (fun k => g k = i) ∩ Finset.univ.filter (fun k => g k = j) =
        ∅ := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false, not_and]
      intro hi hj
      exact hij (hi.symm.trans hj)
    have hi : ((Finset.univ.filter (fun k => g k = i)).card : ℝ) = sampleSize g i := rfl
    have hj : ((Finset.univ.filter (fun k => g k = j)).card : ℝ) = sampleSize g j := rfl
    rw [hdisj, hi, hj]
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul, sub_zero, zero_add]
    ring

end MathlibExt.Probability.Statistics.KruskalWallis
