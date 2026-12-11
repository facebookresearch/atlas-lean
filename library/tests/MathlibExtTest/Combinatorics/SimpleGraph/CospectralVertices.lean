/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.CospectralVertices
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.RingTheory.Adjoin.Polynomial.Basic

open SimpleGraph Matrix Polynomial

-- A cospectral pair in different automorphism orbits. Vertex 7 is adjacent to
-- the leaf 4, whereas vertex 5 has no neighbor of degree one.
private abbrev G := fromRel (fun i j : Fin 8 => (i.val, j.val) ∈
  ([(1, 0),(2, 0),(5, 1),(5, 3),(6, 2),(6, 3),(6, 5),(7, 0),(7, 2),(7, 4)] : List (ℕ × ℕ)))

-- Twice a rational orthogonal involution exchanging vertices 7 and 5.
private def twice : Matrix (Fin 8) (Fin 8) ℤ := !![
  0, 0, 0, 0, 0, 0, 2, 0; 0, -1, 1, 1, 1, 0, 0, 0; 0, 1, 1, 1, -1, 0, 0, 0; 0, 1, 1, -1, 1, 0, 0, 0;
  0, 1, -1, 1, 1, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 2; 2, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 2, 0, 0]
private abbrev T := twice.map (Int.castRingHom ℚ)
private abbrev R := (1/2 : ℚ) • T

private lemma reflection : Rᵀ * R = 1 ∧ R * R = 1 ∧ Commute R (G.adjMatrix ℚ) ∧
    R *ᵥ (Pi.single 7 1 : Fin 8 → ℚ) = Pi.single 5 1 := by
  have square : twice*twice = (4 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) := by
    ext i j; revert i j; decide +kernel
  have tr : twiceᵀ = twice := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have comm : twice * G.adjMatrix ℤ = G.adjMatrix ℤ * twice := by
    ext i j; revert i j; decide +kernel
  have sq' : T*T = (4 : ℚ) • 1 := by
    rw [← Matrix.map_mul]; rw [square]; ext i j
    change ((4 * (1 : Matrix (Fin 8) (Fin 8) ℤ) i j : ℤ) : ℚ) =
      4 * (1 : Matrix (Fin 8) (Fin 8) ℚ) i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have tr' : Tᵀ = T := by change twiceᵀ.map (Int.castRingHom ℚ) = _; rw [tr]
  have adj : (G.adjMatrix ℤ).map (Int.castRingHom ℚ) = G.adjMatrix ℚ := by
    ext i j; by_cases h : G.Adj i j <;>
      simp only [adjMatrix_apply, map_apply, h,↓reduceIte, map_one, map_zero]
  have sqR : R * R = 1 := by
    rw [R, Matrix.smul_mul, Matrix.mul_smul, sq', smul_smul, smul_smul]; norm_num
  refine ⟨by rw [R, transpose_smul, tr']; exact sqR, sqR, ?_, ?_⟩
  · change R * G.adjMatrix ℚ = G.adjMatrix ℚ * R
    rw [R, Matrix.smul_mul, Matrix.mul_smul, ← adj, ← Matrix.map_mul, comm, Matrix.map_mul]
  · funext i; revert i; decide +kernel

private lemma cospectral : G.AreCospectral 7 5 :=
  (G.areCospectral_iff_rational_involution 7 5).mpr ⟨R, reflection⟩

example : G.AreCospectral 7 5 ∧ (∀ e : G ≃g G, e 7 ≠ 5) ∧ R 1 1 = -1/2 := by
  refine ⟨cospectral, ?_, by decide +kernel⟩
  intro e eq; have adj := e.map_adj_iff.mpr (by decide : G.Adj 7 4)
  have degree : G.degree (e 4) = 1 := (e.degree_eq 4).trans (by decide +kernel)
  rw [eq] at adj
  exact (by decide +kernel : ∀ w : Fin 8, G.Adj 5 w → G.degree w ≠ 1) _ adj degree

-- The all-length and walk-Gram consequences can now be used without taking
-- large matrix powers or constructing witnesses in the induced graphs.
example : (∀ k, Fintype.card {p : G.Walk 7 7 // p.length = k} =
    Fintype.card {p : G.Walk 5 5 // p.length = k}) ∧
    (G.vertexWalkMatrix 7)ᵀ * G.vertexWalkMatrix 7 =
      (G.vertexWalkMatrix 5)ᵀ * G.vertexWalkMatrix 5 :=
  ⟨((G.areCospectral_iff_walks 7 5).2.mp cospectral),
    (G.areCospectral_iff_walkGram 7 5).mp cospectral⟩

-- A different degree-three vertex is not cospectral with 7: length four separates them.
example : G.degree 5 = G.degree 7 ∧ G.degree 0 = G.degree 7 ∧ ¬G.AreCospectral 0 7 := by
  refine ⟨by decide +kernel, by decide +kernel, fun h => ?_⟩
  have walks := ((G.areCospectral_iff_walks 0 7).1.mp h) 4 (by decide)
  have diag (i : Fin 8) := G.adjMatrix_pow_apply_eq_card_walk (α := ℕ) 4 i i
  have values : (G.adjMatrix ℕ ^ 4) 0 0 = 14 ∧ (G.adjMatrix ℕ ^ 4) 7 7 = 13 := by decide +kernel
  have same := (diag 0).trans (walks.trans (diag 7).symm)
  rw [values.1, values.2] at same; contradiction

-- Controllability: for the path 0-1-2 the endpoint walk columns form a basis.
-- The unique endpoint exchange is A²-I, a genuinely quadratic polynomial.
private abbrev path₃ := pathGraph 3
private abbrev endSwap : Matrix (Fin 3) (Fin 3) ℚ := !![0, 0, 1;0, 1, 0;1, 0, 0]

example : Function.Surjective (path₃.vertexWalkMatrix 0).mulVecLin ∧
    (aeval (path₃.adjMatrix ℚ) (X^2-1 : ℚ[X])) = endSwap ∧
    ∀ S : Matrix (Fin 3) (Fin 3) ℚ, Commute S (path₃.adjMatrix ℚ) →
      S *ᵥ Pi.single 0 1 = Pi.single 2 1 → S = endSwap := by
  have mat : path₃.vertexWalkMatrix 0 =
      (!![1, 0, 1;0, 1, 0;0, 0, 1] : Matrix (Fin 3) (Fin 3) ℚ) := by
    ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
  have full : Function.Surjective (path₃.vertexWalkMatrix 0).mulVecLin := by
    rw [mat]
    change Function.Surjective (fun y : Fin 3 → ℚ =>
      (!![1, 0, 1;0, 1, 0;0, 0, 1] : Matrix (Fin 3) (Fin 3) ℚ) *ᵥ y)
    intro x; refine ⟨![x 0 - x 2, x 1, x 2], ?_⟩
    ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_succ]
  have orth : endSwapᵀ * endSwap = 1 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
  have sq : endSwap * endSwap = 1 := by ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
  have comm : Commute endSwap (path₃.adjMatrix ℚ) := by
    apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> decide +kernel
  have hit : endSwap *ᵥ Pi.single 0 1 = Pi.single 2 1 := by ext i; revert i; decide +kernel
  have cos := (path₃.areCospectral_iff_rational_involution 0 2).mpr ⟨endSwap, orth, sq, comm, hit⟩
  obtain ⟨c, _, _, _, _, _, unique⟩ := cos.controllable_interpolation path₃ full
  refine ⟨full, ?_, fun S cs hs => (unique S cs hs).trans (unique endSwap comm hit).symm⟩
  rw [map_sub, map_pow, aeval_X, map_one]; ext i j; fin_cases i <;> fin_cases j <;> decide +kernel

-- Ordinary cospectrality does not say the witness is a polynomial in adjacency.
-- On K₃ any such polynomial commutes with the swap fixing 0 and exchanging 1, 2.
private abbrev K := (⊤ : SimpleGraph (Fin 3))
private abbrev fix₀ : Matrix (Fin 3) (Fin 3) ℚ := !![1, 0, 0;0, 0, 1;0, 1, 0]
example : K.AreCospectral 0 2 ∧ ¬∃ p : ℚ[X],
    aeval (K.adjMatrix ℚ) p *ᵥ Pi.single 0 1 = Pi.single 2 1 := by
  constructor
  · apply (K.areCospectral_iff_rational_involution 0 2).mpr; refine ⟨endSwap, ?_, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
    · ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
    · apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> decide +kernel
    · ext i; revert i; decide +kernel
  · rintro ⟨p, h⟩
    have ha : Commute fix₀ (K.adjMatrix ℚ) := by
      apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> decide +kernel
    have commute : Commute fix₀ (aeval (K.adjMatrix ℚ) p) :=
      Algebra.commute_of_mem_adjoin_singleton_of_commute
        (Polynomial.aeval_mem_adjoin_singleton _ _) ha
    have fixed : fix₀ *ᵥ Pi.single 0 1 = Pi.single 0 1 := by ext i; revert i; decide +kernel
    have bad : fix₀ *ᵥ Pi.single 2 1 = Pi.single 2 1 := by
      rw [← h, mulVec_mulVec, commute.eq, ← mulVec_mulVec, fixed]
    have val := congrFun bad 1; norm_num [fix₀, Pi.single_apply] at val
