/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Adjacency spectrum of bipartite simple graphs

For a finite bipartite simple graph $G$ with parts $S$ and $S^c$, conjugation by the diagonal
$\pm 1$ matrix $D = \operatorname{diag}(\varepsilon_S)$ negates $A(G)$, pairing eigenvectors of
eigenvalue $\lambda$ with eigenvectors of eigenvalue $-\lambda$ and equating eigenvalue
multiplicities. Conversely, symmetry of the adjacency eigenvalue multiplicities about $0$ implies
that every closed walk has even length and hence $G$ is bipartite.
-/

@[expose] public section

namespace SimpleGraph

open Matrix Polynomial

open Classical in
/-- **Bipartition sign assignment.** For a subset `S` of vertices, maps vertices in `S` to `1`
and vertices outside `S` to `-1`.

Source: derived here. -/
noncomputable def bipartiteSign {V : Type*} (S : Set V) (v : V) : ℝ :=
  if v ∈ S then 1 else -1

-- Squaring `bipartiteSign S v` always yields `1`.
theorem bipartiteSign_sq {V : Type*} (S : Set V) (v : V) :
    bipartiteSign S v * bipartiteSign S v = 1 := by
  unfold bipartiteSign
  split_ifs <;> norm_num

-- The magnitude of `bipartiteSign S v` is `1`.
theorem abs_bipartiteSign {V : Type*} (S : Set V) (v : V) :
    |bipartiteSign S v| = 1 := by
  unfold bipartiteSign
  split_ifs <;> norm_num

-- Conjugating by `diagonal (bipartiteSign S)` squares to the identity matrix.
theorem diagonal_bipartiteSign_mul_self {V : Type*} [Fintype V] [DecidableEq V]
    (S : Set V) :
    Matrix.diagonal (bipartiteSign S) * Matrix.diagonal (bipartiteSign S) =
      (1 : Matrix V V ℝ) := by
  rw [Matrix.diagonal_mul_diagonal]
  simp only [bipartiteSign_sq]
  exact Matrix.diagonal_one

private theorem bipartiteSign_adj_eq_neg_one {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hS : G.IsBipartiteWith S Sᶜ) {u v : V} (hadj : G.Adj u v) :
    bipartiteSign S u * bipartiteSign S v = -1 := by
  rcases hS.mem_of_adj hadj with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · have hv' : v ∉ S := hv
    simp only [bipartiteSign, hu, hv', ↓reduceIte]
    norm_num
  · have hu' : u ∉ S := hu
    simp only [bipartiteSign, hu', hv, ↓reduceIte]
    norm_num

-- Conjugating the adjacency matrix of a bipartite graph by `diagonal (bipartiteSign S)` negates
-- it.
theorem diagonal_bipartiteSign_mul_adjMatrix_mul {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Set V} (hS : G.IsBipartiteWith S Sᶜ) :
    Matrix.diagonal (bipartiteSign S) * G.adjMatrix ℝ * Matrix.diagonal (bipartiteSign S) =
      -G.adjMatrix ℝ := by
  rw [Matrix.mul_assoc]
  ext i j
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.neg_apply,
    SimpleGraph.adjMatrix_apply]
  split_ifs with h
  · rw [one_mul, bipartiteSign_adj_eq_neg_one hS h]
  · simp

-- The adjacency matrix of a bipartite graph anticommutes with `diagonal (bipartiteSign S)`.
theorem adjMatrix_mul_diagonal_bipartiteSign {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Set V} (hS : G.IsBipartiteWith S Sᶜ) :
    G.adjMatrix ℝ * Matrix.diagonal (bipartiteSign S) =
      -(Matrix.diagonal (bipartiteSign S) * G.adjMatrix ℝ) := by
  calc
    G.adjMatrix ℝ * Matrix.diagonal (bipartiteSign S)
      = (Matrix.diagonal (bipartiteSign S) * Matrix.diagonal (bipartiteSign S)) *
          (G.adjMatrix ℝ * Matrix.diagonal (bipartiteSign S)) := by
        rw [diagonal_bipartiteSign_mul_self, Matrix.one_mul]
    _ = Matrix.diagonal (bipartiteSign S) *
          (Matrix.diagonal (bipartiteSign S) * G.adjMatrix ℝ *
            Matrix.diagonal (bipartiteSign S)) := by
        simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal (bipartiteSign S) * (-G.adjMatrix ℝ) := by
        rw [diagonal_bipartiteSign_mul_adjMatrix_mul G hS]
    _ = -(Matrix.diagonal (bipartiteSign S) * G.adjMatrix ℝ) := by rw [Matrix.mul_neg]

private theorem unitary_coe_transpose_real {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix V V ℝ)ᵀ =
      (star hA.eigenvectorUnitary : Matrix V V ℝ) := by
  ext i j
  simp

private theorem adjMatrix_eigendecomp {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ U : Matrix V V ℝ, U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧
      G.adjMatrix ℝ = U * Matrix.diagonal (G.isHermitian_adjMatrix ℝ).eigenvalues * Uᵀ := by
  let hA := G.isHermitian_adjMatrix ℝ
  let U : Matrix V V ℝ := (hA.eigenvectorUnitary : Matrix V V ℝ)
  have hUT : Uᵀ = (star hA.eigenvectorUnitary : Matrix V V ℝ) :=
    unitary_coe_transpose_real hA
  refine ⟨U, ?_, ?_, ?_⟩
  · rw [hUT]
    exact Unitary.coe_mul_star_self hA.eigenvectorUnitary
  · rw [hUT]
    exact Unitary.coe_star_mul_self hA.eigenvectorUnitary
  · simpa [U, hUT, Unitary.conjStarAlgAut_apply, Function.comp_def] using hA.spectral_theorem

private theorem multiset_count_map_eq_card_filter {V : Type*} [Fintype V]
    (f : V → ℝ) (x : ℝ) :
    Multiset.count x (Multiset.map f Finset.univ.val) =
      (Finset.univ.filter fun v ↦ f v = x).card := by
  classical
  rw [Multiset.count_map, Finset.card_def, Finset.filter_val]
  exact congrArg Multiset.card (Multiset.filter_congr fun _ _ ↦ eq_comm)

private theorem multiset_map_neg_eq_of_card_filter {V : Type*} [Fintype V] (μ : V → ℝ)
    (hsym : ∀ lam : ℝ, (Finset.univ.filter fun v ↦ μ v = lam).card =
      (Finset.univ.filter fun v ↦ μ v = -lam).card) :
    Multiset.map (fun v ↦ -μ v) Finset.univ.val = Multiset.map μ Finset.univ.val := by
  ext lam
  rw [multiset_count_map_eq_card_filter, multiset_count_map_eq_card_filter, hsym lam]
  congr 1
  ext v
  simp [neg_eq_iff_eq_neg]

private theorem adjMatrix_pow_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Matrix V V ℝ) (μ : V → ℝ)
    (hUUT : U * Uᵀ = 1) (hUTU : Uᵀ * U = 1)
    (hspec : G.adjMatrix ℝ = U * Matrix.diagonal μ * Uᵀ) :
    ∀ k : ℕ, G.adjMatrix ℝ ^ k = U * Matrix.diagonal (fun v ↦ μ v ^ k) * Uᵀ
  | 0 => by
    simp only [pow_zero, Matrix.diagonal_one, Matrix.mul_one, hUUT]
  | k + 1 => by
    rw [pow_succ, adjMatrix_pow_eq G U μ hUUT hUTU hspec k]
    conv_lhs => rhs; rw [hspec]
    calc
      (U * Matrix.diagonal (fun v ↦ μ v ^ k) * Uᵀ) * (U * Matrix.diagonal μ * Uᵀ)
        = U * (Matrix.diagonal (fun v ↦ μ v ^ k) *
            ((Uᵀ * U) * Matrix.diagonal μ)) * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun v ↦ μ v ^ k) * Matrix.diagonal μ) * Uᵀ := by
          rw [hUTU, Matrix.one_mul]
      _ = U * Matrix.diagonal (fun v ↦ μ v ^ (k + 1)) * Uᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
          simp [pow_succ]

/-- **Adjacency spectral pairing for bipartite graphs.** If `G` is bipartite with parts `S` and
`Sᶜ`, then `D = Matrix.diagonal (bipartiteSign S)` maps each `lam`-eigenvector of
`G.adjMatrix ℝ` to a `(-lam)`-eigenvector, and `lam` and `-lam` occur with equal multiplicity
among the adjacency eigenvalues of `G`.

Sources:
[A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, author's version of February 1, 2011 (§3.4, Proposition 3.4.1(i), p. 38)](https://www.win.tue.nl/~aeb/2WF02/spectra.pdf#page=48)
and [E. H. Lieb, M. Loss and R. J. McCann, *Uniform density theorem for the Hubbard model*, arXiv:cond-mat/9304015v1, 1993 (p. 3)](https://arxiv.org/pdf/cond-mat/9304015v1#page=3). -/
public theorem isBipartiteWith_adjMatrix_pairing {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) :
    G.IsBipartiteWith S Sᶜ →
      (∀ (x : V → ℝ) (lam : ℝ), G.adjMatrix ℝ *ᵥ x = lam • x →
        G.adjMatrix ℝ *ᵥ (Matrix.diagonal (bipartiteSign S) *ᵥ x) =
          (-lam) • (Matrix.diagonal (bipartiteSign S) *ᵥ x)) ∧
      (∀ lam : ℝ,
        (Finset.univ.filter fun v ↦
          (G.isHermitian_adjMatrix ℝ).eigenvalues v = lam).card =
        (Finset.univ.filter fun v ↦
          (G.isHermitian_adjMatrix ℝ).eigenvalues v = -lam).card) := by
  intro hS
  refine ⟨?_, ?_⟩
  · intro x lam hx
    rw [Matrix.mulVec_mulVec, adjMatrix_mul_diagonal_bipartiteSign G hS, Matrix.neg_mulVec,
      ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_smul, neg_smul]
  · intro lam
    let A := G.adjMatrix ℝ
    let μ := (G.isHermitian_adjMatrix ℝ).eigenvalues
    have hchar_neg : (-A).charpoly = A.charpoly := by
      rw [← diagonal_bipartiteSign_mul_adjMatrix_mul G hS, Matrix.mul_assoc,
        Matrix.charpoly_mul_comm, Matrix.mul_assoc, diagonal_bipartiteSign_mul_self,
        Matrix.mul_one]
    obtain ⟨U, -, hUTU, hspec⟩ := adjMatrix_eigendecomp G
    have hneg_spec : -A = U * Matrix.diagonal (fun v ↦ -μ v) * Uᵀ := by
      have h1 : -A = -(U * Matrix.diagonal μ * Uᵀ) := congrArg Neg.neg hspec
      rw [h1, ← Matrix.neg_mul, ← Matrix.mul_neg, Matrix.diagonal_neg]
    have hchar_neg_prod : (-A).charpoly = ∏ v : V, (X - C (-μ v)) := by
      rw [hneg_spec, Matrix.mul_assoc, Matrix.charpoly_mul_comm, Matrix.mul_assoc, hUTU,
        Matrix.mul_one, Matrix.charpoly_diagonal]
    have hchar_prod : A.charpoly = ∏ v : V, (X - C (μ v)) :=
      (G.isHermitian_adjMatrix ℝ).charpoly_eq
    have hprods : (∏ v : V, (X - C (-μ v))) = ∏ v : V, (X - C (μ v)) := by
      rw [← hchar_neg_prod, hchar_neg, hchar_prod]
    have hroots := congrArg Polynomial.roots hprods
    have hroots_fn : ∀ f : V → ℝ,
        (∏ v : V, (X - C (f v))).roots = Multiset.map f Finset.univ.val := by
      intro f
      rw [Polynomial.roots_prod]
      · simp
      · exact Finset.prod_ne_zero_iff.mpr fun v _ ↦ Polynomial.X_sub_C_ne_zero _
    rw [hroots_fn (fun v ↦ -μ v), hroots_fn μ] at hroots
    have hcount := congrArg (Multiset.count lam) hroots
    rw [multiset_count_map_eq_card_filter, multiset_count_map_eq_card_filter] at hcount
    rw [← hcount]
    congr 1
    ext v
    simp [μ, neg_eq_iff_eq_neg]

/-- **Symmetric adjacency spectrum implies bipartiteness.** A finite simple graph whose adjacency
eigenvalues occur with equal multiplicity at `lam` and `-lam` for every `lam : ℝ` is bipartite.

Source:
[A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, author's version of February 1, 2011 (§3.4, Proposition 3.4.1(i), p. 38)](https://www.win.tue.nl/~aeb/2WF02/spectra.pdf#page=48). -/
public theorem exists_isBipartiteWith_of_adjMatrix_eigenvalues_symm
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∀ lam : ℝ,
      (Finset.univ.filter fun v ↦ (G.isHermitian_adjMatrix ℝ).eigenvalues v = lam).card =
      (Finset.univ.filter fun v ↦ (G.isHermitian_adjMatrix ℝ).eigenvalues v = -lam).card) →
      ∃ S : Set V, G.IsBipartiteWith S Sᶜ := by
  intro hsym
  let μ := (G.isHermitian_adjMatrix ℝ).eigenvalues
  obtain ⟨U, hUUT, hUTU, hspec⟩ := adjMatrix_eigendecomp G
  have hM_eq := multiset_map_neg_eq_of_card_filter μ hsym
  have htr_odd : ∀ m : ℕ, (G.adjMatrix ℝ ^ (2 * m + 1)).trace = 0 := by
    intro m
    have hpow := adjMatrix_pow_eq G U μ hUUT hUTU hspec (2 * m + 1)
    have htr : (G.adjMatrix ℝ ^ (2 * m + 1)).trace = ∑ v : V, μ v ^ (2 * m + 1) := by
      calc
        (G.adjMatrix ℝ ^ (2 * m + 1)).trace
          = ((U * Matrix.diagonal (fun v ↦ μ v ^ (2 * m + 1))) * Uᵀ).trace := by rw [hpow]
        _ = (Uᵀ * (U * Matrix.diagonal (fun v ↦ μ v ^ (2 * m + 1)))).trace := by
            rw [Matrix.trace_mul_comm]
        _ = ((Uᵀ * U) * Matrix.diagonal (fun v ↦ μ v ^ (2 * m + 1))).trace := by
            simp only [Matrix.mul_assoc]
        _ = ∑ v : V, μ v ^ (2 * m + 1) := by
            rw [hUTU, Matrix.one_mul]
            simp [Matrix.trace]
    have hsum_eq :
        (Multiset.map (fun t : ℝ ↦ t ^ (2 * m + 1))
            (Multiset.map (fun v ↦ -μ v) Finset.univ.val)).sum =
          (Multiset.map (fun t : ℝ ↦ t ^ (2 * m + 1))
            (Multiset.map μ Finset.univ.val)).sum :=
      congrArg (fun ms ↦ (Multiset.map (fun t : ℝ ↦ t ^ (2 * m + 1)) ms).sum) hM_eq
    have hneg_sum : -(∑ v : V, μ v ^ (2 * m + 1)) = ∑ v : V, μ v ^ (2 * m + 1) := by
      simpa [Multiset.map_map, Function.comp_def, Odd.neg_pow (⟨m, rfl⟩ : Odd (2 * m + 1)),
        Finset.sum_neg_distrib] using hsum_eq
    rw [htr]
    linarith
  have hno_odd : ∀ (v : V) (p : G.Walk v v), Even p.length := by
    intro v p
    by_contra hne
    obtain ⟨m, hm⟩ : Odd p.length := Nat.not_even_iff_odd.mp hne
    have hsum0 : ∑ w : V, (G.adjMatrix ℝ ^ (2 * m + 1)) w w = 0 := htr_odd m
    have hnonneg : ∀ w ∈ (Finset.univ : Finset V),
        0 ≤ (G.adjMatrix ℝ ^ (2 * m + 1)) w w := by
      intro w _
      rw [SimpleGraph.adjMatrix_pow_apply_eq_card_walk]
      exact Nat.cast_nonneg _
    have hv0 : (G.adjMatrix ℝ ^ (2 * m + 1)) v v = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 v (Finset.mem_univ v)
    rw [SimpleGraph.adjMatrix_pow_apply_eq_card_walk, Nat.cast_eq_zero] at hv0
    have hpos : 0 < Fintype.card { q : G.Walk v v | q.length = 2 * m + 1 } :=
      Fintype.card_pos_iff.mpr ⟨⟨p, hm⟩⟩
    omega
  obtain ⟨c⟩ := isBipartite_iff_forall_walk_even_length.mpr hno_odd
  refine ⟨{ v : V | c v = 0 }, disjoint_compl_right, fun {u v} huv ↦ ?_⟩
  have hvalid : c u ≠ c v := c.valid huv
  have hfin2 : ∀ a : Fin 2, a = 0 ∨ a = 1 := fun a ↦ by fin_cases a <;> simp
  rcases hfin2 (c u) with hu | hu <;> rcases hfin2 (c v) with hv | hv
  · exact absurd (hu.trans hv.symm) hvalid
  · left
    exact ⟨hu, fun hv0 ↦ by simp [hv] at hv0⟩
  · right
    exact ⟨fun hu0 ↦ by simp [hu] at hu0, hv⟩
  · exact absurd (hu.trans hv.symm) hvalid

end SimpleGraph
