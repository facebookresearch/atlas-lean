/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# The nonconstant adjacency spectrum of a finite regular graph

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §11.7, Exercise 11.11(1)–(3), pp. 229–230 asks for a spectral floor
using the trace of squared adjacency. Here the floor is for a two-sided bound on the remaining
spectrum, not the minimum of the two extreme magnitudes printed in the exercise.
-/

public section

namespace SimpleGraph

open Matrix Finset Polynomial Real Unitary

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Spectrum of squared adjacency, with multiplicities.**
Let $G$ be a finite undirected simple graph with decidable vertex equality and adjacency.
Let $A$ be its real adjacency matrix, and let $v_j,\mu_j$ be its real orthonormal eigenbasis
and corresponding eigenvalues. Then $A^2v_j=\mu_j^2v_j$ on that same basis, and the roots of
the characteristic polynomial of $A^2$ are exactly the squared $\mu_j$, counted with multiplicity.
No ordering of the squared values or connectivity of the graph is assumed.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §11.7, Exercise 11.11(1), p. 230. -/
theorem adjMatrix_sq_spectral_data :
    let A := G.adjMatrix ℝ
    let h := G.isHermitian_adjMatrix ℝ
    (∀ j, (A ^ 2) *ᵥ (h.eigenvectorBasis j).ofLp =
      h.eigenvalues j ^ 2 • (h.eigenvectorBasis j).ofLp) ∧
      (A ^ 2).charpoly.roots = univ.val.map (fun j ↦ h.eigenvalues j ^ 2) := by
  intro A h
  constructor
  · intro j
    rw [sq, ← mulVec_mulVec, h.mulVec_eigenvectorBasis, mulVec_smul, h.mulVec_eigenvectorBasis,
      smul_smul, sq]
  · have hcp : (A ^ 2).charpoly = ∏ j, (X - C (h.eigenvalues j ^ 2)) := by
      conv_lhs => rw [show A = _ from h.spectral_theorem, ← map_pow, diagonal_pow,
        conjStarAlgAut_apply, charpoly_mul_comm, ← mul_assoc, coe_star_mul_self, one_mul,
        charpoly_diagonal]
      rfl
    rw [hcp, Polynomial.roots_prod]
    · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
    · exact prod_ne_zero_iff.mpr fun _ _ ↦ X_sub_C_ne_zero _

/-- **Exact spectral mass after deleting one constant mode.**
Let $G$ be a finite simple undirected $d$-regular graph on $n\ge2$ vertices, with decidable
vertex equality and adjacency. The all-ones vector is an eigenvector of its real adjacency
matrix with eigenvalue $d$. In the eigenvalue list $\mu_j$ of an orthonormal eigenbasis,
delete any one occurrence of $d$. The remaining squared eigenvalues sum to $d(n-d)$. If $d$
is repeated, the other copies remain in the sum. Thus any nonnegative two-sided bound $L$
on the remaining magnitudes satisfies $(n-1)L^2\ge d(n-d)$. In particular, for any real
$c\ge0$ with $n-d\ge c(n-1)$ one has $L\ge\sqrt{cd}$. Subtractions here are real.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §11.7, Exercise 11.11(1)–(3), pp. 229–230. The requested
square-root bound is proved here for any common upper bound on all nonconstant magnitudes, not
their printed extremal minimum. Deleting one occurrence of $d$ leaves squared mass exactly
$d(n-d)$. -/
theorem regular_adjMatrix_spectral_floor {d : ℕ} (hd : G.IsRegularOfDegree d)
    (hn : 2 ≤ Fintype.card V) :
    let n : ℝ := Fintype.card V
    let μ := (G.isHermitian_adjMatrix ℝ).eigenvalues
    G.adjMatrix ℝ *ᵥ (1 : V → ℝ) = (d : ℝ) • (1 : V → ℝ) ∧ (∃ j, μ j = d) ∧
      ∀ j, μ j = d → (∑ k ∈ univ.erase j, μ k ^ 2) = d * (n - d) ∧
        ∀ L : ℝ, 0 ≤ L → (∀ k, k ≠ j → |μ k| ≤ L) →
          (d : ℝ) * (n - d) ≤ (n - 1) * L ^ 2 ∧
            ∀ c : ℝ, 0 ≤ c → c * (n - 1) ≤ n - d → √(c * d) ≤ L := by
  let A := G.adjMatrix ℝ
  let h := G.isHermitian_adjMatrix ℝ
  intro n μ
  have hsum : (∑ j, μ j ^ 2) = n * d := by
    have ht := Matrix.trace_eq_sum_roots_charpoly_of_splits ((h.pow 2).splits_charpoly)
    rw [(adjMatrix_sq_spectral_data G).2] at ht
    calc _ = (A ^ 2).trace := ht.symm
         _ = _ := by simp [A, trace, Matrix.diag, sq, G.adjMatrix_mul_self_apply_self, hd _, n]
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hs := hd.mem_spectrum_adjMatrix ℝ G
  rw [h.spectrum_real_eq_range_eigenvalues] at hs
  refine ⟨funext (fun v ↦ ?_), hs, fun j hj ↦ ?_⟩
  · exact adjMatrix_mulVec_const_apply_of_regular (a := (1 : ℝ)) hd
  · have he := sum_erase_add univ (fun k ↦ μ k ^ 2) (mem_univ j)
    rw [hj, hsum] at he
    have hrest : (∑ k ∈ univ.erase j, μ k ^ 2) = d * (n - d) := by linarith
    refine ⟨hrest, fun L hL hbound ↦ ?_⟩
    have hb := sum_le_sum (s := univ.erase j) (g := fun _ ↦ L ^ 2) fun k hk ↦
      (sq_le_sq₀ (abs_nonneg _) hL).mpr (hbound k (ne_of_mem_erase hk))
    simp only [sq_abs, hrest, sum_const, card_erase_of_mem (mem_univ j), nsmul_eq_mul, card_univ,
      Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one] at hb
    refine ⟨hb, fun c _hc hgap ↦ sqrt_le_iff.mpr ⟨hL, ?_⟩⟩
    have hpos : 0 < n - 1 := by
      have : (2 : ℝ) ≤ n := by dsimp [n]; exact_mod_cast hn
      linarith
    apply (mul_le_mul_iff_right₀ hpos).mp
    calc (n - 1) * (c * d) = d * (c * (n - 1)) := by ring
         _ ≤ d * (n - d) := mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg d)
         _ ≤ (n - 1) * L ^ 2 := hb

end SimpleGraph
