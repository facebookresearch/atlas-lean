/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Algebra.Order.Star.Real
import Domains.Chemistry.SpectralMolecularGraphTheory.HallAlternantBondOrderMatrixTheorem

/-!
# Hall's alternant bond-order matrix theorem: tests

Tests covering both a nonsingular alternant system ($K_2$, verifying $P = I + AT$, part balance,
idempotency of $P/2$, and $(BB^{\top})^{-1/2} B$) and a singular alternant system ($P_3$, verifying
$P = I + \operatorname{sgn}(A)$, diagonal entries $1$, and zero same-part bond order $P_{02} = 0$
despite $\det A = 0$).
-/

@[expose] public section

namespace DomainsTest.Chemistry.SpectralMolecularGraphTheory.HallAlternant

open Domains.Chemistry.SpectralMolecularGraphTheory
open WantedExt.Chemistry.SpectralMolecularGraphTheory
open Matrix

/-- On $K_2$ with parts $\{0\}$ and $\{1\}$, Hall's theorem gives part balance, idempotency of
$P/2$, $P = I + A$, and off-diagonal bond order $P_{01} = 1$. -/
private theorem K2_hall_bondOrderMatrix :
    let G : SimpleGraph (Fin 2) := ⊤
    let S : Finset (Fin 2) := {0}
    let U : Matrix (Fin 2) (Fin 2) ℝ := (Real.sqrt 2)⁻¹ • !![1, 1; 1, -1]
    let μ : Fin 2 → ℝ := ![1, -1]
    chargeBondOrderMatrix U μ = 1 + spectralCalculus U μ realSign ∧
      chargeBondOrderMatrix U μ 0 0 = 1 ∧
      chargeBondOrderMatrix U μ 1 1 = 1 ∧
      S.card = Sᶜ.card ∧
      ((1 / 2 : ℝ) • chargeBondOrderMatrix U μ) *
        ((1 / 2 : ℝ) • chargeBondOrderMatrix U μ) =
        (1 / 2 : ℝ) • chargeBondOrderMatrix U μ ∧
      chargeBondOrderMatrix U μ = 1 + G.adjMatrix ℝ * (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      chargeBondOrderMatrix U μ 0 1 =
        ((1 : Matrix {v // v ∈ S} {v // v ∈ S} ℝ) *
          (G.adjMatrix ℝ).submatrix (fun v : {v // v ∈ S} => v.1)
            (fun v : {v // v ∉ S} => v.1)) ⟨0, by decide⟩ ⟨1, by decide⟩ := by
  intro G S U μ
  have hbip : G.IsBipartiteWith (S : Set (Fin 2)) (S : Set (Fin 2))ᶜ := by
    refine ⟨disjoint_compl_right, ?_⟩
    intro v w hvw
    fin_cases v <;> fin_cases w <;> simp_all [G, S]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hinv2 : (Real.sqrt 2)⁻¹ ^ 2 = (2 : ℝ)⁻¹ := by
    rw [sq, ← mul_inv, hsq]
  have hU : U ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    have hStar : star U = Uᵀ := by ext; simp
    rw [Matrix.mem_unitaryGroup_iff, hStar]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf <;>
      norm_num [hinv2]
  have hEig : IsOrthonormalEigendecomposition (G.adjMatrix ℝ) U μ := by
    refine ⟨hU, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [G, U, μ, Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_two] <;>
      ring_nf <;>
      norm_num [hinv2]
  have hhall := hall_bondOrderMatrix G S U μ hbip hEig
  have hdet : (G.adjMatrix ℝ).det ≠ 0 := by
    have hmat : G.adjMatrix ℝ = !![(0 : ℝ), 1; 1, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [G, SimpleGraph.adjMatrix_apply]
    rw [hmat, Matrix.det_fin_two]
    norm_num
  have hnonsing := hhall.2.2.2.2 hdet
  have hAA : G.adjMatrix ℝ * G.adjMatrix ℝ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [G, Matrix.mul_apply, Fin.sum_univ_two]
  have hT_sq : (1 : Matrix (Fin 2) (Fin 2) ℝ) * 1 * (G.adjMatrix ℝ * G.adjMatrix ℝ) = 1 := by
    simp [hAA]
  have hBB : ((G.adjMatrix ℝ).submatrix (fun v : {v // v ∈ S} => v.1)
      (fun v : {v // v ∉ S} => v.1)) *
      ((G.adjMatrix ℝ).submatrix (fun v : {v // v ∈ S} => v.1)
      (fun v : {v // v ∉ S} => v.1))ᵀ = 1 := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    have hi0 : i = 0 := by simpa [S] using hi
    have hj0 : j = 0 := by simpa [S] using hj
    subst hi0; subst hj0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.one_apply,
      ite_true]
    have hEq : {v // v ∉ S} ≃ Unit :=
      ⟨fun _ => (), fun _ => ⟨1, by decide⟩,
        fun ⟨v, hv⟩ => by fin_cases v <;> simp [S] at hv ⊢, fun _ => rfl⟩
    have hconst :
        (fun x : {v // v ∉ S} => G.adjMatrix ℝ 0 x.1 * G.adjMatrix ℝ 0 x.1) =
          fun _ => G.adjMatrix ℝ 0 1 * G.adjMatrix ℝ 0 1 := by
      ext ⟨v, hv⟩
      have hv1 : v = 1 := by fin_cases v <;> simp [S] at hv ⊢
      subst hv1
      rfl
    rw [hconst, Fintype.sum_equiv hEq _ (fun _ => G.adjMatrix ℝ 0 1 * G.adjMatrix ℝ 0 1)
      fun _ => rfl]
    simp [G, SimpleGraph.adjMatrix_apply]
  have hTS_sq : (1 : Matrix {v // v ∈ S} {v // v ∈ S} ℝ) * 1 *
      (((G.adjMatrix ℝ).submatrix (fun v : {v // v ∈ S} => v.1)
        (fun v : {v // v ∉ S} => v.1)) *
      ((G.adjMatrix ℝ).submatrix (fun v : {v // v ∈ S} => v.1)
        (fun v : {v // v ∉ S} => v.1))ᵀ) = 1 := by
    rw [hBB]; simp
  refine ⟨hhall.1, hhall.2.2.1 0, hhall.2.2.1 1, hnonsing.1, hnonsing.2.2.2.1,
    hnonsing.2.2.2.2.1 1 Matrix.PosDef.one hT_sq,
    hnonsing.2.2.2.2.2 1 Matrix.PosDef.one hTS_sq ⟨0, by decide⟩ ⟨1, by decide⟩⟩

/-- Path graph $P_3$ on three vertices ($0 - 1 - 2$), which is bipartite with singular adjacency
matrix. -/
private def p3Graph : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
  symm := ⟨fun u v h => by fin_cases u <;> fin_cases v <;> simp_all⟩
  loopless := ⟨fun u h => by fin_cases u <;> simp_all⟩

private local instance : DecidableRel p3Graph.Adj := fun u v => by
  dsimp [p3Graph]
  infer_instance

/-- On singular $P_3$ with parts $\{0, 2\}$ and $\{1\}$, Hall's theorem gives
$P = I + \operatorname{sgn}(A)$, unit diagonal $P_{rr} = 1$, and zero same-part bond order
$P_{02} = 0$. -/
private theorem P3_hall_bondOrderMatrix :
    let S : Finset (Fin 3) := {0, 2}
    let a : ℝ := (2 : ℝ)⁻¹
    let b : ℝ := (Real.sqrt 2)⁻¹
    let U : Matrix (Fin 3) (Fin 3) ℝ := !![a, b, a; b, 0, -b; a, -b, a]
    let μ : Fin 3 → ℝ := ![Real.sqrt 2, 0, -Real.sqrt 2]
    S.card = 2 ∧
      Sᶜ.card = 1 ∧
      chargeBondOrderMatrix U μ = 1 + spectralCalculus U μ realSign ∧
      (chargeBondOrderMatrix U μ).IsSymm ∧
      chargeBondOrderMatrix U μ 0 0 = 1 ∧
      chargeBondOrderMatrix U μ 1 1 = 1 ∧
      chargeBondOrderMatrix U μ 2 2 = 1 ∧
      chargeBondOrderMatrix U μ 0 2 = 0 ∧
      chargeBondOrderMatrix U μ 2 0 = 0 := by
  intro S a b U μ
  have hbip : p3Graph.IsBipartiteWith (S : Set (Fin 3)) (S : Set (Fin 3))ᶜ := by
    refine ⟨disjoint_compl_right, ?_⟩
    intro v w hvw
    fin_cases v <;> fin_cases w <;> simp_all [p3Graph, S]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have ha2 : a + a = 1 := by norm_num [a]
  have hb2 : b * b = a := by
    dsimp [a, b]
    rw [← mul_inv, hsq]
  have hb_mul : b * Real.sqrt 2 = 1 :=
    inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))
  have ha_mul : a * Real.sqrt 2 = b := by
    rw [← hb2, mul_assoc, hb_mul, mul_one]
  have hab : a * Real.sqrt 2 * b * 2 = 1 := by
    rw [ha_mul, hb2]
    norm_num [a]
  have hba : b * Real.sqrt 2 * a * 2 = 1 := by
    rw [hb_mul, one_mul]
    norm_num [a]
  have hU : U ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    have hStar : star U = Uᵀ := by ext; simp
    rw [Matrix.mem_unitaryGroup_iff, hStar]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Fin.sum_univ_three] <;>
      ring_nf <;>
      linarith [show a ^ 2 * 2 + b ^ 2 = 1 by nlinarith [ha2, hb2],
        show a ^ 2 * 2 - b ^ 2 = 0 by nlinarith [ha2, hb2],
        show b ^ 2 * 2 = 1 by nlinarith [ha2, hb2]]
  have hEig : IsOrthonormalEigendecomposition (p3Graph.adjMatrix ℝ) U μ := by
    refine ⟨hU, ?_⟩
    have hmat : p3Graph.adjMatrix ℝ = !![(0 : ℝ), 1, 0; 1, 0, 1; 0, 1, 0] := by
      ext i j
      rw [SimpleGraph.adjMatrix_apply]
      fin_cases i <;> fin_cases j <;> simp [p3Graph]
    rw [hmat]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, μ, Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_three] <;>
      ring_nf <;>
      linarith [ha2, hab, hba]
  have hhall := hall_bondOrderMatrix p3Graph S U μ hbip hEig
  exact ⟨by decide, by decide, hhall.1, hhall.2.1, hhall.2.2.1 0, hhall.2.2.1 1,
    hhall.2.2.1 2, hhall.2.2.2.1 0 2 (by decide) (by simp [S]),
    hhall.2.2.2.1 2 0 (by decide) (by simp [S])⟩

end DomainsTest.Chemistry.SpectralMolecularGraphTheory.HallAlternant
