/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Find
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Kruskal rank of the Khatri–Rao product

The Khatri–Rao product takes the Kronecker product of corresponding columns, keeping their
common index. To isolate a coefficient in a linear relation, split the other columns between
two sets. One linear functional vanishes on the first set of left factors, and a second
vanishes on the remaining right factors. Both take value one on the chosen column's factors.
-/

@[expose] public section

open Finset

namespace Matrix

/-- The Khatri–Rao product has the same column labels as its two factors. Column $j$ is the
Kronecker product of column $j$ of each factor, with row labels given by ordered pairs. -/
def khatriRao {I J C R : Type*} [Mul R] (A : Matrix I C R) (B : Matrix J C R) :
    Matrix (I × J) C R := of fun t j ↦ A t.1 j * B t.2 j

/-- The Kruskal rank is the largest $k$ between zero and the number of columns for which
**every** selection of exactly $k$ columns is linearly independent. -/
noncomputable def kruskalRank {I C K : Type*} [Semiring K] [Fintype C] (A : Matrix I C K) : ℕ := by
  classical
  exact Nat.findGreatest (fun k ↦ ∀ S : Finset C, S.card = k →
    LinearIndependent K (fun i : S ↦ A.col i.val)) (Fintype.card C)

namespace KhatriRao

variable {K I J C : Type*} [Field K] [Fintype C]

private lemma independent_of_card_le (A : Matrix I C K) {S : Finset C}
    (hs : S.card ≤ A.kruskalRank) : LinearIndependent K (fun i : S ↦ A.col i.val) := by
  classical
  let q (k : ℕ) := ∀ T : Finset C, T.card = k → LinearIndependent K (fun i : T ↦ A.col i.val)
  have h0 : q 0 := by
    intro T hT
    obtain rfl : T = ∅ := card_eq_zero.mp hT
    exact linearIndependent_empty_type
  have htop : q A.kruskalRank := Nat.findGreatest_spec (Nat.zero_le _) h0
  have hle : A.kruskalRank ≤ Fintype.card C := Nat.findGreatest_le _
  obtain ⟨T, hST, _, hT⟩ := exists_subsuperset_card_eq S.subset_univ hs (by simpa using hle)
  exact (htop T hT).comp (fun i : S ↦ (⟨i.val, hST i.property⟩ : T))
    (fun _ _ he ↦ Subtype.ext (congrArg (fun y : T ↦ y.val) he))

-- Extend a coordinate functional on an independent family to its ambient vector space.
private lemma isolate {α E : Type*} [AddCommGroup E] [Module K E] [DecidableEq α]
    {v : α → E} (hv : LinearIndependent K v) (j : α) :
    ∃ L : E →ₗ[K] K, ∀ k, L (v k) = if k = j then 1 else 0 := by
  let F := Finsupp.linearCombination K v
  let L : E →ₗ[K] K := (Finsupp.lapply j).comp F.leftInverse
  refine ⟨L, fun k ↦ ?_⟩
  have h := F.leftInverse_apply_of_inj
    (LinearMap.ker_eq_bot.mpr hv.finsuppLinearCombination_injective) (Finsupp.single k 1)
  have he := congrArg (fun g : α →₀ K ↦ g j) h
  change (F.leftInverse (v k)) j = _
  simpa [F, Finsupp.linearCombination_single, Finsupp.single_apply, eq_comm] using he

private lemma double_eval {α : Type*} [Fintype α] (u : α → I → K) (v : α → J → K) (c : α → K)
    (h : ∀ i j, ∑ k, c k * (u k i * v k j) = 0) (L : (I → K) →ₗ[K] K) (M : (J → K) →ₗ[K] K) :
    ∑ k, c k * L (u k) * M (v k) = 0 := by
  have hv (j : J) : ∑ k, (c k * v k j) • u k = 0 := by
    ext i
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc]
      using h i j
  have hu : ∑ k, (c k * L (u k)) • v k = 0 := by
    ext j
    have hL := congrArg L (hv j)
    simpa [Finset.sum_apply, Pi.smul_apply, map_sum, map_smul, smul_eq_mul, mul_comm, mul_left_comm,
      mul_assoc] using hL
  simpa only [map_sum, map_smul, smul_eq_mul, map_zero] using congrArg M hu

private lemma product_independent (A : Matrix I C K) (B : Matrix J C K)
    (ha : 0 < A.kruskalRank) (hb : 0 < B.kruskalRank) (S : Finset C)
    (hs : S.card ≤ A.kruskalRank + B.kruskalRank - 1) :
    LinearIndependent K (fun i : S ↦ (A.khatriRao B).col i.val) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hsum j
  have h (i : I) (l : J) : ∑ k : S, c k * (A i k.val * B l k.val) = 0 := by
    have e := congrFun hsum (i, l)
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, khatriRao, Matrix.col] using e
  let T := S.erase j.val
  obtain ⟨P, hP, hp⟩ := exists_subset_card_eq (s := T) (min_le_right (A.kruskalRank - 1) T.card)
  let Q := T \ P
  have hjT : j.val ∉ T := by simp [T]
  have hPt : j.val ∉ P := fun hm ↦ hjT (hP hm)
  have hQt : j.val ∉ Q := fun hm ↦ hjT (mem_sdiff.mp hm).1
  have hcT : T.card = S.card - 1 := card_erase_of_mem j.property
  have hcQ : Q.card = T.card - P.card := card_sdiff_of_subset hP
  have hpa : (insert j.val P).card ≤ A.kruskalRank := by rw [card_insert_of_notMem hPt, hp]; omega
  have hqb : (insert j.val Q).card ≤ B.kruskalRank := by
    rw [card_insert_of_notMem hQt, hcQ, hp, hcT]; omega
  obtain ⟨L, hL⟩ := isolate (independent_of_card_le A hpa)
    (⟨j.val, mem_insert_self ..⟩ : (↑(insert j.val P) : Set C))
  obtain ⟨M, hM⟩ := isolate (independent_of_card_le B hqb)
    (⟨j.val, mem_insert_self ..⟩ : (↑(insert j.val Q) : Set C))
  have he := double_eval (fun k : S ↦ A.col k.val) (fun k : S ↦ B.col k.val) c h L M
  rw [sum_eq_single j] at he
  · simpa [hL ⟨j.val, mem_insert_self ..⟩, hM ⟨j.val, mem_insert_self ..⟩] using he
  · intro k _ hk
    have hn : k.val ≠ j.val := fun hkj ↦ hk (Subtype.ext hkj)
    by_cases hkp : k.val ∈ P
    · have heq : L (A.col k.val) = 0 := by
        simpa [hn] using hL ⟨k.val, mem_insert_of_mem hkp⟩
      rw [heq, mul_zero, zero_mul]
    · have hkq : k.val ∈ Q := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hn, k.property⟩, hkp⟩
      have heq : M (B.col k.val) = 0 := by
        simpa [hn] using hM ⟨k.val, mem_insert_of_mem hkq⟩
      rw [heq, mul_zero]
  · simp

end KhatriRao

open KhatriRao in
/-- **Kruskal-rank bound for the Khatri–Rao product.**
Let $A,B$ have $R$ common column labels and Kruskal ranks $k_A,k_B\ge1$. Then
$k_{A\odot B}\ge\min(R,k_A+k_B-1)$. In particular, every choice of at most this many columns
of the columnwise Kronecker product is linearly independent.

Source: stated in I. Domanov and L. De Lathauwer, *On the uniqueness of the canonical polyadic
decomposition of third-order tensors, Part I: Basic results and uniqueness of one factor matrix*,
SIAM Journal on Matrix Analysis and Applications 34 (2013), 855–875
(https://doi.org/10.1137/120877234), read in arXiv:1301.4602v1, Definition 1.7, p. 3 and
Corollary 1.18, p. 5 (https://arxiv.org/pdf/1301.4602v1#page=5). They cite [28, Lemma 1],
listed as N. D. Sidiropoulos and L. Xiangqian; that work was not read. Their field is real
or complex. The extension to any field is proved here. -/
theorem kruskalRank_khatriRao {I J C K : Type*} [Field K] [Fintype C]
    (A : Matrix I C K) (B : Matrix J C K) (ha : 0 < A.kruskalRank) (hb : 0 < B.kruskalRank) :
    let k := min (Fintype.card C) (A.kruskalRank + B.kruskalRank - 1)
    k ≤ (A.khatriRao B).kruskalRank ∧ ∀ S : Finset C, S.card ≤ k →
      LinearIndependent K (fun j : S ↦ (A.khatriRao B).col j.val) := by
  classical
  let k := min (Fintype.card C) (A.kruskalRank + B.kruskalRank - 1)
  have h (S : Finset C) (hs : S.card ≤ k) :=
    product_independent A B ha hb S (hs.trans (min_le_right _ _))
  exact ⟨Nat.le_findGreatest (min_le_left _ _) (fun S hS ↦ h S hS.le), h⟩

end Matrix
