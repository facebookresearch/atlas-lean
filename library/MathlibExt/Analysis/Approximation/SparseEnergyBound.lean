/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The energy bound for matrices with an upper restricted isometry bound

The upper restricted isometry inequality on sparse vectors controls the action of a complex
matrix on arbitrary vectors, with a correction term involving the sum of the coordinate norms.
The module `MathlibExt.Analysis.Approximation.SparseRestrictedIsometry`
studies the two-sided squared inequality for real matrices.

The proof is copied from a prior formalization of D. Needell and J. A. Tropp's paper
*CoSaMP: Iterative signal recovery from incomplete and inaccurate samples*, arXiv:0803.2392v2,
Proposition 3.5 (`FormalizedPapers/Analysis/NeedellTropp2008/EnergyBound/Main.lean`).
-/

noncomputable section

open scoped BigOperators

namespace Matrix

private def restrictVec {n : Type*} (S : Finset n)
    (x : EuclideanSpace ℂ n) : EuclideanSpace ℂ n :=
  WithLp.toLp 2 ((S : Set n).indicator x.ofLp)

private lemma norm_restrictVec_sq {n : Type*} [Fintype n]
    (S : Finset n) (x : EuclideanSpace ℂ n) :
    ‖restrictVec S x‖ ^ 2 = ∑ i ∈ S, ‖x i‖ ^ 2 := by
  classical
  rw [EuclideanSpace.norm_sq_eq]
  simp [restrictVec, Set.indicator, apply_ite]

private lemma norm_restrictVec_add_disjoint {n : Type*} [DecidableEq n]
    {S T : Finset n} (hST : Disjoint S T) (x : EuclideanSpace ℂ n) :
    restrictVec (S ∪ T) x = restrictVec S x + restrictVec T x := by
  ext i
  simpa [restrictVec] using congr_fun
    (Set.indicator_union_of_disjoint
      (show Disjoint (S : Set n) (T : Set n) by simpa using hST) x.ofLp) i

private lemma norm_restrictVec_mono {n : Type*} [Fintype n]
    {S T : Finset n} (hST : S ⊆ T) (x : EuclideanSpace ℂ n) :
    ‖restrictVec S x‖ ≤ ‖restrictVec T x‖ := by
  classical
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_restrictVec_sq,
    norm_restrictVec_sq]
  exact Finset.sum_le_sum_of_subset_of_nonneg hST (fun i _ _ => sq_nonneg ‖x i‖)

private lemma norm_restrictVec_le_div_sqrt {n : Type*} [Fintype n] [DecidableEq n]
    (r : ℕ) (l : List n) (hlcard : l.toFinset.card ≤ r)
    (x : EuclideanSpace ℂ n) (B : ℝ) (hB : 0 ≤ B)
    (hlarge : ∀ i ∈ l, ‖x i‖ ≤ B / (r : ℝ)) :
    ‖restrictVec l.toFinset x‖ ≤ B / Real.sqrt r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have he : l.toFinset = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hlcard)
    have h0 : ‖restrictVec l.toFinset x‖ ^ 2 = 0 := by rw [norm_restrictVec_sq, he]; simp
    simp [pow_eq_zero_iff, norm_eq_zero] at h0
    simp [h0]
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), norm_restrictVec_sq]
  have hrR : 0 < (r : ℝ) := by exact_mod_cast hr
  calc
    ∑ i ∈ l.toFinset, ‖x i‖ ^ 2
        ≤ (B / (r : ℝ)) * ∑ i ∈ l.toFinset, ‖x i‖ := by
          calc
            _ ≤ ∑ i ∈ l.toFinset, ((B / (r : ℝ)) * ‖x i‖) := by
                  gcongr with i hi
                  rw [pow_two]
                  exact mul_le_mul_of_nonneg_right
                    (hlarge i (List.mem_toFinset.mp hi)) (norm_nonneg _)
            _ = _ := by rw [Finset.mul_sum]
    _ ≤ (B / (r : ℝ)) * ((l.toFinset.card : ℝ) * (B / (r : ℝ))) := by
          apply mul_le_mul_of_nonneg_left
          · calc
              ∑ i ∈ l.toFinset, ‖x i‖
                  ≤ ∑ _i ∈ l.toFinset, B / (r : ℝ) := by
                    gcongr with i hi
                    exact hlarge i (List.mem_toFinset.mp hi)
              _ = (l.toFinset.card : ℝ) * (B / (r : ℝ)) := by simp
          · positivity
    _ ≤ (B / (r : ℝ)) * ((r : ℝ) * (B / (r : ℝ))) := by
          apply mul_le_mul_of_nonneg_left
          · apply mul_le_mul_of_nonneg_right
            · exact_mod_cast hlcard
            · positivity
          · positivity
    _ = (B / Real.sqrt r) ^ 2 := by
          rw [div_pow, Real.sq_sqrt hrR.le]
          field_simp

private def blockNormSum {n : Type*} [Fintype n] [DecidableEq n]
    (r : ℕ) (hr : 0 < r) (x : EuclideanSpace ℂ n) (l : List n) : ℝ :=
  if _h : l = [] then 0
  else ‖restrictVec (l.take r).toFinset x‖ + blockNormSum r hr x (l.drop r)
termination_by l.length
decreasing_by
  have hl : 0 < l.length := List.ne_nil_iff_length_pos.mp _h
  simp [List.length_drop]
  omega

private lemma blockNormSum_zero {n : Type*} [Fintype n] [DecidableEq n]
    (r : ℕ) (hr : 0 < r) (x : EuclideanSpace ℂ n) :
    blockNormSum r hr x [] = 0 := by
  rw [blockNormSum.eq_1]
  simp

private lemma blockNormSum_ne {n : Type*} [Fintype n] [DecidableEq n]
    (r : ℕ) (hr : 0 < r) (x : EuclideanSpace ℂ n) {l : List n} (hl : l ≠ []) :
    blockNormSum r hr x l =
      ‖restrictVec (l.take r).toFinset x‖ + blockNormSum r hr x (l.drop r) := by
  rw [blockNormSum.eq_1]
  simp [hl]

private lemma apply_restrictVec_le_blockNormSum
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (r : ℕ) (hr : 0 < r) (C : ℝ)
    (hA : ∀ S : Finset n, S.card ≤ r → ∀ z : EuclideanSpace ℂ n,
      (∀ i ∉ S, z i = 0) → ‖Matrix.toEuclideanLin A z‖ ≤ C * ‖z‖)
    (x : EuclideanSpace ℂ n) (l : List n) :
    ‖Matrix.toEuclideanLin A (restrictVec l.toFinset x)‖ ≤
      C * blockNormSum r hr x l := by
  suffices key : ∀ F : Finset n, F ⊆ l.toFinset →
      ‖Matrix.toEuclideanLin A (restrictVec F x)‖ ≤ C * blockNormSum r hr x l from
    key _ subset_rfl
  induction hlenrec : l.length using Nat.strongRecOn generalizing l with
  | ind k ih =>
      intro F hF
      by_cases hnil : l = []
      · subst l
        have hF0 : F = ∅ := Finset.subset_empty.mp (by simpa using hF)
        subst hF0
        rw [blockNormSum_zero]
        have hz : restrictVec (∅ : Finset n) x = 0 := by
          ext i
          simp [restrictVec]
        rw [hz, map_zero]
        simp
      · obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil l hnil
        have hC : 0 ≤ C := by
          have h1 := hA {i} (by simpa using Nat.one_le_iff_ne_zero.mpr hr.ne')
            (EuclideanSpace.single i 1) (by
            intro j hj
            simp only [Finset.mem_singleton] at hj
            simp [hj])
          have hn : ‖EuclideanSpace.single i (1 : ℂ)‖ = 1 := by simp
          rw [hn, mul_one] at h1
          exact (norm_nonneg _).trans h1
        let head := l.take r
        let tail := l.drop r
        have htail_len : tail.length < l.length := by
          simp [tail, List.length_drop]
          have : 0 < l.length := List.ne_nil_iff_length_pos.mp hnil
          omega
        have hhead_card : head.toFinset.card ≤ r :=
          (List.toFinset_card_le _).trans (by simp [head, List.length_take])
        have hunion : head.toFinset ∪ tail.toFinset = l.toFinset := by
          rw [← List.toFinset_append, List.take_append_drop]
        let F₁ := F ∩ head.toFinset
        let F₂ := F \ head.toFinset
        have hF₂ : F₂ ⊆ tail.toFinset := by
          intro j hj
          rw [Finset.mem_sdiff] at hj
          have := hF hj.1
          rw [← hunion, Finset.mem_union] at this
          exact this.resolve_left hj.2
        have hsplit : restrictVec F x = restrictVec F₁ x + restrictVec F₂ x := by
          ext j
          by_cases hjF : j ∈ F <;> by_cases hjH : j ∈ head <;>
            simp [restrictVec, F₁, F₂, hjF, hjH]
        have h₁ := hA F₁ ((Finset.card_le_card Finset.inter_subset_right).trans hhead_card)
          (restrictVec F₁ x) (by
            intro j hj
            change ((F₁ : Set n).indicator x.ofLp j) = 0
            rw [Set.indicator_of_notMem]
            simpa using hj)
        have h₁' : ‖restrictVec F₁ x‖ ≤ ‖restrictVec head.toFinset x‖ :=
          norm_restrictVec_mono Finset.inter_subset_right x
        have h₂ := ih tail.length (by simpa [hlenrec] using htail_len) tail rfl F₂ hF₂
        calc
          ‖Matrix.toEuclideanLin A (restrictVec F x)‖
              = ‖Matrix.toEuclideanLin A (restrictVec F₁ x) +
                  Matrix.toEuclideanLin A (restrictVec F₂ x)‖ := by
                    rw [← map_add, ← hsplit]
          _ ≤ ‖Matrix.toEuclideanLin A (restrictVec F₁ x)‖ +
                ‖Matrix.toEuclideanLin A (restrictVec F₂ x)‖ := norm_add_le _ _
          _ ≤ C * ‖restrictVec head.toFinset x‖ + C * blockNormSum r hr x tail := by
                gcongr
                exact h₁.trans (mul_le_mul_of_nonneg_left h₁' hC)
          _ = C * blockNormSum r hr x l := by
                rw [blockNormSum_ne r hr x hnil]
                simp only [head, tail]
                ring

private lemma blockNormSum_tail_le
    {n : Type*} [Fintype n] [DecidableEq n]
    (r : ℕ) (hr : 0 < r) (x : EuclideanSpace ℂ n) (l : List n) (hl : l.Nodup)
    (hsorted : l.Pairwise fun i j => ‖x i‖ ≥ ‖x j‖) :
    blockNormSum r hr x (l.drop r) ≤
      (∑ i ∈ l.toFinset, ‖x i‖) / Real.sqrt r := by
  induction hlenrec : l.length using Nat.strongRecOn generalizing l with
  | ind k ih =>
      let head := l.take r
      let tail := l.drop r
      by_cases htail_nil : tail = []
      · have h0 : 0 ≤ (∑ i ∈ l.toFinset, ‖x i‖) / Real.sqrt r :=
          div_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _) (Real.sqrt_nonneg _)
        simpa [tail, htail_nil, blockNormSum_zero] using h0
      · let next := tail.take r
        let rest := tail.drop r
        have htail_len : tail.length < l.length := by
          simp [tail, List.length_drop]
          have : r < l.length := by
            by_contra h
            have : tail = [] := by
              apply List.eq_nil_of_length_eq_zero
              simp [tail, List.length_drop]
              omega
            contradiction
          omega
        have hhead_nodup : head.Nodup := hl.take
        have htail_nodup : tail.Nodup := hl.drop
        have hnext_nodup : next.Nodup := htail_nodup.take
        have hhead_len : head.toFinset.card = r := by
          rw [List.toFinset_card_of_nodup hhead_nodup, List.length_take]
          have : r < l.length := by
            by_contra h
            have : tail = [] := by
              apply List.eq_nil_of_length_eq_zero
              simp [tail, List.length_drop]
              omega
            contradiction
          omega
        have hnext_card : next.toFinset.card ≤ r := by
          rw [List.toFinset_card_of_nodup hnext_nodup, List.length_take]
          omega
        let B : ℝ := ∑ j ∈ head.toFinset, ‖x j‖
        have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => norm_nonneg _
        have hnext_small : ∀ i ∈ next, ‖x i‖ ≤ B / (r : ℝ) := by
          intro i hi
          have hitail : i ∈ tail := List.mem_of_mem_take hi
          have hle_each : ∀ j ∈ head, ‖x i‖ ≤ ‖x j‖ := by
            intro j hj
            exact hsorted.rel_of_mem_take_of_mem_drop hj hitail
          have hsum_head : (r : ℝ) * ‖x i‖ ≤ B := by
            calc
              (r : ℝ) * ‖x i‖ = ∑ _j ∈ head.toFinset, ‖x i‖ := by
                rw [← hhead_len]
                simp
              _ ≤ ∑ j ∈ head.toFinset, ‖x j‖ := by
                gcongr with j hj
                exact hle_each j (List.mem_toFinset.mp hj)
              _ = B := rfl
          have hrR : 0 < (r : ℝ) := by exact_mod_cast hr
          apply (le_div_iff₀ hrR).2
          simpa [mul_comm] using hsum_head
        have hnext_norm := norm_restrictVec_le_div_sqrt r next hnext_card x B hB hnext_small
        have htail_sorted : tail.Pairwise fun i j => ‖x i‖ ≥ ‖x j‖ := hsorted.drop
        have hrest_bound := ih tail.length (by simpa [hlenrec] using htail_len) tail
          htail_nodup htail_sorted rfl
        have hhead_tail_disj : Disjoint head.toFinset tail.toFinset := by
          rw [Finset.disjoint_left]
          intro i hihead hitail
          exact (List.disjoint_take_drop hl le_rfl)
            (List.mem_toFinset.mp hihead) (List.mem_toFinset.mp hitail)
        have hhead_tail_union : head.toFinset ∪ tail.toFinset = l.toFinset := by
          rw [← List.toFinset_append, List.take_append_drop]
        rw [blockNormSum_ne r hr x htail_nil]
        calc
          ‖restrictVec next.toFinset x‖ + blockNormSum r hr x rest
              ≤ B / Real.sqrt r +
                (∑ i ∈ tail.toFinset, ‖x i‖) / Real.sqrt r := by
                  exact add_le_add hnext_norm hrest_bound
          _ = (B + ∑ i ∈ tail.toFinset, ‖x i‖) / Real.sqrt r := by rw [add_div]
          _ = (∑ i ∈ l.toFinset, ‖x i‖) / Real.sqrt r := by
                rw [← hhead_tail_union, Finset.sum_union hhead_tail_disj]

private lemma blockNormSum_le
    {n : Type*} [Fintype n] [DecidableEq n]
    (r : ℕ) (hr : 0 < r) (x : EuclideanSpace ℂ n) (l : List n) (hl : l.Nodup)
    (hsorted : l.Pairwise fun i j => ‖x i‖ ≥ ‖x j‖) :
    blockNormSum r hr x l ≤
      ‖restrictVec l.toFinset x‖ + (∑ i ∈ l.toFinset, ‖x i‖) / Real.sqrt r := by
  by_cases hnil : l = []
  · subst l
    simp [blockNormSum_zero, restrictVec]
  · let head := l.take r
    let tail := l.drop r
    have hhead_nodup : head.Nodup := hl.take
    have htail_nodup : tail.Nodup := hl.drop
    have hdisj : Disjoint head.toFinset tail.toFinset := by
      rw [Finset.disjoint_left]
      intro i hihead hitail
      exact (List.disjoint_take_drop hl le_rfl)
        (List.mem_toFinset.mp hihead) (List.mem_toFinset.mp hitail)
    have hunion : head.toFinset ∪ tail.toFinset = l.toFinset := by
      rw [← List.toFinset_append, List.take_append_drop]
    have hhead_norm : ‖restrictVec head.toFinset x‖ ≤ ‖restrictVec l.toFinset x‖ :=
      norm_restrictVec_mono (by
        intro i hi
        rw [← hunion]
        exact Finset.mem_union_left _ hi) x
    have htail_bound := blockNormSum_tail_le r hr x l hl hsorted
    rw [blockNormSum_ne r hr x hnil]
    exact add_le_add hhead_norm htail_bound

/-- If a complex matrix satisfies the upper restricted isometry inequality on vectors supported
on at most `r` coordinates, with `r > 0` and factor `√(1 + δ)` for any real `δ`, its action on
any vector is bounded by the same factor times the sum of the Euclidean norm and the coordinate
norm sum divided by `√r`. Needell and Tropp's Proposition 3.5, where `δ` is a restricted isometry
constant and so nonnegative, is the special case. -/
public theorem norm_toEuclideanLin_le_of_sparse {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (r : ℕ) (hr : 0 < r) (δ : ℝ)
    (hA : ∀ S : Finset n, S.card ≤ r → ∀ z : EuclideanSpace ℂ n,
      (∀ i ∉ S, z i = 0) →
        ‖Matrix.toEuclideanLin A z‖ ≤ Real.sqrt (1 + δ) * ‖z‖) :
    ∀ x : EuclideanSpace ℂ n,
      ‖Matrix.toEuclideanLin A x‖ ≤
        Real.sqrt (1 + δ) * (‖x‖ + (∑ i, ‖x i‖) / Real.sqrt r) := by
  intro x
  let R : n → n → Prop := fun i j => ‖x i‖ ≥ ‖x j‖
  let : Std.Total R := ⟨by
    intro i j
    unfold R
    exact le_total _ _⟩
  let : IsTrans n R := ⟨by
    intro i j k hij hjk
    unfold R at *
    exact hjk.trans hij⟩
  let l := (Finset.univ : Finset n).toList.mergeSort (fun i j => decide (R i j))
  have hlperm : l.Perm (Finset.univ : Finset n).toList := List.mergeSort_perm _ _
  have hl : l.Nodup := hlperm.nodup_iff.mpr (Finset.nodup_toList _)
  have hsorted : l.Pairwise fun i j => ‖x i‖ ≥ ‖x j‖ := by
    change l.Pairwise R
    exact List.pairwise_mergeSort' R _
  have hlfin : l.toFinset = Finset.univ := by
    apply Finset.ext
    intro i
    simpa using hlperm.mem_iff
  have hres : restrictVec l.toFinset x = x := by
    ext i
    simp [restrictVec, hlfin]
  calc
    ‖Matrix.toEuclideanLin A x‖
        = ‖Matrix.toEuclideanLin A (restrictVec l.toFinset x)‖ := by rw [hres]
    _ ≤ Real.sqrt (1 + δ) * blockNormSum r hr x l :=
      apply_restrictVec_le_blockNormSum A r hr (Real.sqrt (1 + δ)) hA x l
    _ ≤ Real.sqrt (1 + δ) * (‖restrictVec l.toFinset x‖ +
          (∑ i ∈ l.toFinset, ‖x i‖) / Real.sqrt r) := by
            exact mul_le_mul_of_nonneg_left (blockNormSum_le r hr x l hl hsorted)
              (Real.sqrt_nonneg _)
    _ = Real.sqrt (1 + δ) * (‖x‖ + (∑ i, ‖x i‖) / Real.sqrt r) := by rw [hres, hlfin]

end Matrix
