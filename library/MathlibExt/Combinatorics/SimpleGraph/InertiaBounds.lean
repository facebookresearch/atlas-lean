/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import MathlibExt.LinearAlgebra.Matrix.RankAddGeneral
import Mathlib.Tactic.Linarith

/-!
# Graph bounds from Hermitian inertia

The common ingredient is a rank bound for the columns of a Hermitian weighted adjacency
matrix over an independent set. The positive and negative spectral factors have the same
Gram matrix on those columns. An independent set uses one such block; a coloring partitions
all columns into such blocks.
-/

namespace SimpleGraph

open Matrix Finset Module
open scoped ComplexOrder

variable {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℂ}

-- Square roots of the positive part of the spectrum, times the inverse eigenbasis matrix.
private noncomputable def factor (d : V → ℝ) (U : Matrix V V ℂ) :=
  diagonal (fun i => (Real.sqrt (d i) : ℂ)) * Uᴴ

private lemma gram_factor (d : V → ℝ) (U : Matrix V V ℂ) :
    (factor d U)ᴴ * factor d U = U * diagonal (fun i => ((max (d i) 0 : ℝ) : ℂ)) * Uᴴ := by
  classical
  let D := diagonal (fun i => (Real.sqrt (d i) : ℂ))
  have starD : Dᴴ = D := by simp [D, diagonal_conjTranspose, Pi.star_def]
  have DD : D * D = diagonal (fun i => ((max (d i) 0 : ℝ) : ℂ)) := by
    rw [show D * D = _ from diagonal_mul_diagonal ..]; congr 1; funext i
    simpa only [sq, Complex.ofReal_mul] using congrArg Complex.ofReal (Real.sq_sqrt' (x := d i))
  change (D * Uᴴ)ᴴ * (D * Uᴴ) = _
  rw [conjTranspose_mul, conjTranspose_conjTranspose, starD, mul_assoc, ← mul_assoc D, DD,
    mul_assoc]

private lemma split_gram (h : A.IsHermitian) :
    A = (factor h.eigenvalues h.eigenvectorUnitary)ᴴ * factor h.eigenvalues h.eigenvectorUnitary -
      (factor (-h.eigenvalues) h.eigenvectorUnitary)ᴴ *
        factor (-h.eigenvalues) h.eigenvectorUnitary := by
  rw [gram_factor, gram_factor, ← sub_mul, ← mul_sub, diagonal_sub]
  conv_lhs => rw [h.spectral_theorem, Unitary.conjStarAlgAut_apply]
  congr 3; funext i
  change (h.eigenvalues i : ℂ) = (max (h.eigenvalues i) 0 : ℝ) - (max (-h.eigenvalues i) 0 : ℝ)
  rw [← Complex.ofReal_sub]; congr 1; grind

private lemma factor_rank (d : V → ℝ) (U : Matrix V V ℂ) :
    (factor d U).rank ≤ (univ.filter fun i => 0 < d i).card := by
  classical
  apply (rank_mul_le_left _ _).trans; rw [rank_diagonal, Fintype.card_subtype]; apply le_of_eq
  congr 1; ext i; simp [Real.sqrt_ne_zero']

private def mask (s : Finset V) : Matrix V V ℂ := diagonal fun i => if i ∈ s then 1 else 0

omit [Fintype V] in
private lemma star_mask (s : Finset V) : (mask s)ᴴ = mask s := by
  simp [mask, diagonal_conjTranspose, Pi.star_def, apply_ite]

omit [DecidableEq V] in
private lemma rank_reversed_kernel {B C : Matrix V V ℂ} (le : B.mulVecLin.ker ≤ C.mulVecLin.ker) :
    C.rank ≤ B.rank := by
  have bc := B.mulVecLin.finrank_range_add_finrank_ker
  have cc := C.mulVecLin.finrank_range_add_finrank_ker
  change B.rank + _ = _ at bc; change C.rank + _ = _ at cc
  have := Submodule.finrank_mono le; omega

private lemma small_block (h : A.IsHermitian) (s : Finset V)
    (zero : ∀ i ∈ s, ∀ j ∈ s, A i j = 0) :
    (A * mask s).rank ≤ min (univ.filter fun i => 0 < h.eigenvalues i).card
      (univ.filter fun i => h.eigenvalues i < 0).card := by
  classical
  let P := factor h.eigenvalues h.eigenvectorUnitary
  let N := factor (-h.eigenvalues) h.eigenvectorUnitary
  let D := mask s
  have split : A = Pᴴ * P - Nᴴ * N := split_gram h
  have null : D * A * D = 0 := by
    ext i j; by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;>
      simp [D, mask, diagonal_mul, mul_diagonal, hi, hj, zero]
  have equal : (P * D)ᴴ * (P * D) = (N * D)ᴴ * (N * D) := by
    rw [split, mul_sub, sub_mul, sub_eq_zero] at null
    simpa only [conjTranspose_mul, star_mask, mul_assoc, D] using null
  have kerEq : (P * D).mulVecLin.ker = (N * D).mulVecLin.ker := by
    rw [← ker_mulVecLin_conjTranspose_mul_self, equal, ker_mulVecLin_conjTranspose_mul_self]
  have kerLe : (P * D).mulVecLin.ker ≤ (A * D).mulVecLin.ker := by
    intro x hx
    have hx' := kerEq.le hx
    change (P * D) *ᵥ x = 0 at hx; change (N * D) *ᵥ x = 0 at hx'
    change (A * D) *ᵥ x = 0
    rw [split, sub_mul, mul_assoc, mul_assoc, sub_mulVec, ← mulVec_mulVec x Pᴴ (P * D),
      ← mulVec_mulVec x Nᴴ (N * D), hx, hx']
    simp
  apply le_min
  · exact (rank_reversed_kernel kerLe).trans ((rank_mul_le_left P D).trans (factor_rank ..))
  · have le := rank_reversed_kernel (kerEq.ge.trans kerLe)
    simpa [Pi.neg_apply] using le.trans ((rank_mul_le_left N D).trans (factor_rank ..))

private lemma counts (h : A.IsHermitian) :
    A.rank = #{i | 0 < h.eigenvalues i} + #{i | h.eigenvalues i < 0} ∧
    A.rank + #{i | h.eigenvalues i = 0} = Fintype.card V := by
  classical
  rw [h.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  have hp := card_filter_add_card_filter_not
    (s := univ.filter fun i => h.eigenvalues i ≠ 0) (fun i => 0 < h.eigenvalues i)
  simp only [filter_filter] at hp
  have p : (fun i => h.eigenvalues i ≠ 0 ∧ 0 < h.eigenvalues i) =
      (fun i => 0 < h.eigenvalues i) := by
    funext i; apply propext; exact ⟨And.right, fun a => ⟨a.ne', a⟩⟩
  have m : (fun i => h.eigenvalues i ≠ 0 ∧ ¬0 < h.eigenvalues i) =
      (fun i => h.eigenvalues i < 0) := by
    funext i; apply propext; grind
  simp only [p, m] at hp
  exact ⟨hp.symm, by simpa [add_comm] using
    (card_filter_add_card_filter_not (s := univ) (fun i => h.eigenvalues i = 0))⟩

variable (G : SimpleGraph V)

omit [Fintype V] [DecidableEq V] in
private lemma zero_on {s : Finset V} (ind : G.IsIndepSet s)
    (supp : ∀ i j, ¬G.Adj i j → A i j = 0) : ∀ i ∈ s, ∀ j ∈ s, A i j = 0 := by
  intro i hi j hj; apply supp; intro adj; exact ind hi hj adj.ne adj

/-- **Cvetković's inertia bound for the independence number.** Let $W$ be any Hermitian
weighted adjacency matrix of a finite simple graph, with zero entries on the diagonal and
on nonedges. Its support need only be contained in the edges: an edge may have weight zero.
If it has $p$ positive, $q$ negative and $z$ zero eigenvalues counted with multiplicity, then
the independence number is at most $z+\min(p,q)$.

Source: D. Cvetković's bound as stated in P. Wocjan and C. Elphick,
[*An inertial upper bound for the quantum independence number of a graph*, §2, eq. (1), p. 2](https://arxiv.org/pdf/1808.10820#page=2),
for the classical independence number and a Hermitian weighted adjacency matrix. -/
public theorem indepNum_le_inertia (h : A.IsHermitian)
    (supp : ∀ i j, ¬G.Adj i j → A i j = 0) :
    G.indepNum ≤ #{i | h.eigenvalues i = 0} +
      min #{i | 0 < h.eigenvalues i} #{i | h.eigenvalues i < 0} := by
  classical
  obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
  have small := small_block h s (G.zero_on hs.isIndepSet supp)
  have rest := rank_mul_le_right A (mask sᶜ)
  have r : (mask sᶜ).rank = (sᶜ).card := by
    rw [mask, rank_diagonal, Fintype.card_subtype]; congr 1; ext v; simp
  rw [r, card_compl] at rest
  have split : A * mask s + A * mask sᶜ = A := by
    ext i j; by_cases mem : j ∈ s <;> simp [mask, mul_diagonal, mem]
  have le := Matrix.rank_add_le (A * mask s) (A * mask sᶜ)
  rw [split] at le; have total := (counts h).2
  have := card_le_univ s; have := hs.card_eq; omega

/-- **Division-free inertia obstruction to a coloring.** For any proper $c$-coloring of a
finite simple graph and any Hermitian weighted adjacency matrix vanishing on nonedges and the
diagonal, the positive and negative eigenvalue counts satisfy $p+q\le c\min(p,q)$.
The support need only be contained in the edges; weights on edges may be zero.

Source: C. Elphick and P. Wocjan, *An inertial lower bound for the chromatic number of a graph*,
[§2, proof of Theorem 1 and Corollary 5, p. 3](https://arxiv.org/pdf/1605.01978#page=3).
The proof of Theorem 1 gives the two rank inequalities for ordinary adjacency, and Corollary 5
states the Hermitian weighted ratio bound. The division-free formulation for any proper
$c$-coloring, including zero weights and the empty graph, is derived here. -/
public theorem Coloring.inertia_rank_le {c : ℕ} (color : G.Coloring (Fin c)) (h : A.IsHermitian)
    (supp : ∀ i j, ¬G.Adj i j → A i j = 0) :
    #{i | 0 < h.eigenvalues i} + #{i | h.eigenvalues i < 0} ≤
      c * min #{i | 0 < h.eigenvalues i} #{i | h.eigenvalues i < 0} := by
  classical
  let D (j : Fin c) := mask (univ.filter fun v => color v = j)
  have split : ∑ j, A * D j = A := by
    ext i v; simp [Matrix.sum_apply, D, mask, mul_diagonal]
  have bound (j : Fin c) : (A * D j).rank ≤ _ := small_block h _ (G.zero_on (by
    simpa [Coloring.colorClass] using color.isIndepSet_colorClass j) supp)
  have total := Matrix.rank_sum_le univ (fun j => A * D j)
  rw [split, (counts h).1] at total
  exact total.trans (by simpa using sum_le_sum (s := univ) (fun j _ => bound j))

/-- **Elphick–Wocjan inertia bound for the chromatic number.** For a finite simple graph and
a nonzero Hermitian weighted adjacency matrix with positive and negative eigenvalue counts $p,q$,
the chromatic number is at least $1+\max(p/q,q/p)$. Repeated eigenvalues are counted with
multiplicity. The support of $W$ need only be contained in the edges; edge weights may be zero
or nonreal. Since $W\ne0$ is Hermitian with zero diagonal, $p,q>0$.

Source: C. Elphick and P. Wocjan, *An inertial lower bound for the chromatic number of a graph*,
[Theorem 1, p. 1, and §2, Corollary 5, p. 3](https://arxiv.org/pdf/1605.01978#page=3),
for the ordinary and Hermitian weighted adjacency matrices, respectively. -/
public theorem inertia_ratio_le_chromaticNumber (h : A.IsHermitian)
    (supp : ∀ i j, ¬G.Adj i j → A i j = 0) (nonzero : A ≠ 0) :
    let p := #{i | 0 < h.eigenvalues i}
    let q := #{i | h.eigenvalues i < 0}
    1 + max ((p : ℝ) / q) ((q : ℝ) / p) ≤ (G.chromaticNumber.toNat : ℝ) := by
  intro p q
  obtain ⟨c⟩ := G.colorable_chromaticNumber_of_fintype
  have le := c.inertia_rank_le G h supp
  change p + q ≤ _ * min p q at le
  have rankPos : 0 < p + q := by
    rw [← (counts h).1, h.rank_eq_card_non_zero_eigs, Fintype.card_pos_iff]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (h.eigenvalues_eq_zero_iff.not.mpr nonzero)
    exact ⟨i, hi⟩
  have both : 0 < min p q := by
    by_contra! zero; rw [show min p q = 0 by omega, mul_zero] at le; omega
  obtain ⟨hp, hq⟩ := lt_min_iff.mp both
  have H (a b : ℕ) (hb : 0 < b) (h : a + b ≤ G.chromaticNumber.toNat * b) :
      (a : ℝ) / b ≤ G.chromaticNumber.toNat - 1 := by
    rw [div_le_iff₀ (by exact_mod_cast hb)]
    have hr : (a : ℝ) + b ≤ G.chromaticNumber.toNat * (b : ℝ) := by exact_mod_cast h
    linarith
  have pq := H p q hq (le.trans (Nat.mul_le_mul_left _ (min_le_right ..)))
  have qp := H q p hp (by rw [add_comm]; exact le.trans (Nat.mul_le_mul_left _ (min_le_left ..)))
  linarith [max_le pq qp]

/-- **Chromatic number from adjacency inertia.** For a finite simple graph with an edge, let
$p$ and $q$ be the numbers of positive and negative adjacency eigenvalues, counted with
multiplicity. Its chromatic number is at least $1+\max(p/q,q/p)$.

Source: C. Elphick and P. Wocjan, *An inertial lower bound for the chromatic number of a graph*,
[§2, Theorem 1, p. 1](https://arxiv.org/pdf/1605.01978#page=1). -/
public theorem adjMatrix_inertia_ratio_le_chromaticNumber [DecidableRel G.Adj] (edge : G ≠ ⊥) :
    let d := (G.isHermitian_adjMatrix ℂ).eigenvalues
    let p := #{i | 0 < d i}
    let q := #{i | d i < 0}
    1 + max ((p : ℝ) / q) ((q : ℝ) / p) ≤ (G.chromaticNumber.toNat : ℝ) := by
  apply G.inertia_ratio_le_chromaticNumber (G.isHermitian_adjMatrix ℂ)
    (fun i j no => by rw [adjMatrix_apply, ite_eq_right no])
  obtain ⟨i, j, adj⟩ := ne_bot_iff_exists_adj.mp edge
  intro eq; have h := congrFun (congrFun eq i) j
  change G.adjMatrix ℂ i j = 0 at h
  rw [adjMatrix_apply, ite_eq_left adj] at h; exact one_ne_zero h

end SimpleGraph
