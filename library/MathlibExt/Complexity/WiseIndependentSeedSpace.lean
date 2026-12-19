/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Data.Finset.SymmDiff
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

open scoped symmDiff

/-- **Seed-space lower bound for bounded independence.** Let a uniformly chosen seed generate
$n$ signs with unbiased nonempty parities through size $k$. Any family of coordinate sets
whose pairwise unions have size at most $k$ has cardinality at most the number of seeds.
In particular this bounds the number of sets of size at most $\lfloor k/2\rfloor$, even
when several seeds give identical outputs.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Exercise 6.28(a–b), p. 167, asks for orthonormality and a size lower bound
from set families with bounded pairwise unions. The finite seed-space bound and its
low-cardinality specialization are proved here, without the odd-order refinement. -/
theorem wise_independent_seed_space {n k : ℕ} {I : Type*} [Fintype I] [Nonempty I]
    (G : I → BoolCube n) (wise : ∀ S : Finset (Fin n), S.Nonempty → S.card ≤ k →
      (𝔼 i, cubeChi n S (G i)) = 0) :
    (∀ F : Finset (Finset (Fin n)), (∀ S ∈ F, ∀ T ∈ F, (S ∪ T).card ≤ k) →
      F.card ≤ Fintype.card I) ∧
      (univ.filter (fun S : Finset (Fin n) => S.card ≤ k/2)).card ≤ Fintype.card I := by
  classical
  have same (S T : Finset (Fin n)) (x : BoolCube n) : cubeChi n S x * cubeChi n T x =
      cubeChi n (S ∆ T) x := by
    have all (U : Finset (Fin n)) : cubeChi n U x = ∏ i, if i ∈ U then cubeVal (x i) else 1 := by
      simp [cubeChi]
    simp_rw [all]; rw [← prod_mul_distrib]; apply prod_congr rfl; intro i _
    by_cases a : i ∈ S <;> by_cases b : i ∈ T <;> simp [Finset.mem_symmDiff,a,b]
  have size (F : Finset (Finset (Fin n))) (h : ∀ S ∈ F, ∀ T ∈ F, (S ∪ T).card ≤ k) := by
    let v (S : F) (i : I) := cubeChi n S.val (G i)
    have gram (S T : F) : (𝔼 i, v S i * v T i) = if S = T then 1 else 0 := by
      by_cases e : S = T
      · subst T; simp [v]
      · simp only [e,ite_false,v,same]; apply wise
        · apply nonempty_iff_ne_empty.mpr; intro eq; apply e; apply Subtype.ext
          ext j; by_contra bad
          have no := notMem_empty j; rw [← eq] at no; simp_all
        · exact (card_le_card Finset.symmDiff_subset_union).trans (h _ S.property _ T.property)
    have li : LinearIndependent ℝ v := by
      rw [Fintype.linearIndependent_iff]; intro c hc T
      have z (i : I) := congrFun hc i
      have eq : (𝔼 i, (∑ S, c S * v S i) * v T i) = 0 := by
        have zero i : ∑ S, c S * v S i = 0 := by simpa [Finset.sum_apply] using z i
        simp only [zero,zero_mul,Fintype.expect_const]
      simp only [sum_mul,mul_assoc,expect_sum_comm, ← mul_expect,gram,mul_ite,mul_one,
        mul_zero] at eq
      simpa using eq
    simpa [Module.finrank_pi] using li.fintype_card_le_finrank
  refine ⟨size,size _ ?_⟩
  intro S hs T ht; have a := (mem_filter.mp hs).2; have b := (mem_filter.mp ht).2
  have le := card_union_le S T; omega

end BooleanCube
