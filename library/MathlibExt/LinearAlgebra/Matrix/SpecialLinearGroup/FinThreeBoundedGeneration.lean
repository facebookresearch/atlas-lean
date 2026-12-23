/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import MathlibExt.LinearAlgebra.Matrix.TransvectionGeneration
import MathlibExt.LinearAlgebra.Matrix.TransvectionLength
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Bounded generation of `SL₃` over a field

`exists_list_transvectionStruct_prod_eq_fin_three`: every element of `SL₃(F)`, `F` a field, is
the product of at most `17` elementary transvections `1 + c e_ij`, `i ≠ j`. The bound does not
depend on `F`, which is what the proof of a uniform spectral gap for the Cayley graphs of
`SL₃(ZMod p)` needs.

The proof combines two results of this library: every square matrix is `L · D · L'` with at most
`N² = 9` transvections in the lists `L, L'`
(`exists_list_transvec_mul_diagonal_mul_list_transvec_length_le`, in the namespace
`MathlibExt.LinearAlgebra.Matrix.TransvectionLength`), and a diagonal matrix `diag(a, a⁻¹)` on
two coordinates is a product of four transvections
(`Matrix.GeneralLinearGroup.diagonal_pair_eq_transvection_mul`). A diagonal matrix of
determinant one in `SL₃` is the product of two such pairs.
-/

namespace Matrix.SpecialLinearGroup

open MathlibExt.LinearAlgebra.Matrix.TransvectionLength

variable {F : Type*} [Field F]

private theorem coe_list_prod_toSpecialLinearGroup (L : List (TransvectionStruct (Fin 3) F)) :
    ((L.map TransvectionStruct.toSpecialLinearGroup).prod : Matrix (Fin 3) (Fin 3) F) =
      (L.map TransvectionStruct.toMatrix).prod := by
  induction L with
  | nil => simp
  | cons t L ih =>
    rw [List.map_cons, List.prod_cons, coe_mul, ih, List.map_cons, List.prod_cons]
    rfl

/-- The four transvections of `diagonal_pair_eq_transvection_mul` as a list. -/
private def diagPairList {p q : Fin 3} (hpq : p ≠ q) (a : F) :
    List (TransvectionStruct (Fin 3) F) :=
  [⟨q, p, hpq.symm, (1 - a) / a⟩, ⟨p, q, hpq, 1⟩, ⟨q, p, hpq.symm, a - 1⟩, ⟨p, q, hpq, -a⁻¹⟩]

private theorem diagPairList_prod {p q : Fin 3} (hpq : p ≠ q) {a : F} (ha : a ≠ 0) :
    ((diagPairList hpq a).map TransvectionStruct.toMatrix).prod =
      diagonal (fun k => if k = p then a else if k = q then a⁻¹ else 1) := by
  rw [Matrix.GeneralLinearGroup.diagonal_pair_eq_transvection_mul hpq ha]
  simp [diagPairList, TransvectionStruct.toMatrix, Matrix.mul_assoc]

/-- **Bounded generation of $\mathrm{SL}_3$ over a field.** Let $F$ be a field. Every
$g \in \mathrm{SL}_3(F)$ is a product $g = \tau_1 \tau_2 \cdots \tau_m$ with $m \le 17$, where each
$\tau_l$ is an elementary transvection $1 + c\, e_{ab}$ with $a \ne b$ in $\{0, 1, 2\}$,
$c \in F$ (possibly $0$) and $e_{ab}$ the matrix unit; the empty product, $m = 0$, is the
identity. -/
theorem exists_list_transvectionStruct_prod_eq_fin_three (g : SpecialLinearGroup (Fin 3) F) :
    ∃ L : List (TransvectionStruct (Fin 3) F), L.length ≤ 17 ∧
      g = (L.map TransvectionStruct.toSpecialLinearGroup).prod := by
  obtain ⟨L, L', D, hg, hlen⟩ :=
    exists_list_transvec_mul_diagonal_mul_list_transvec_length_le (g : Matrix (Fin 3) (Fin 3) F)
  have hdet : D 0 * D 1 * D 2 = 1 := by
    have h := g.2
    rw [hg, det_mul, det_mul, TransvectionStruct.det_toMatrix_prod,
      TransvectionStruct.det_toMatrix_prod, det_diagonal, one_mul, mul_one,
      Fin.prod_univ_three] at h
    exact h
  have h0 : D 0 ≠ 0 := fun h => by simp [h] at hdet
  have h01 : D 0 * D 1 ≠ 0 := fun h => by simp [h] at hdet
  have hD : diagonal D =
      diagonal (fun k => if k = 0 then D 0 else if k = 1 then (D 0)⁻¹ else 1) *
        diagonal (fun k => if k = 1 then D 0 * D 1 else if k = 2 then (D 0 * D 1)⁻¹ else 1) := by
    rw [diagonal_mul_diagonal]
    congr 1
    funext k
    fin_cases k
    · simp
    · simp
      field_simp
    · simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte, one_mul]
      exact eq_inv_of_mul_eq_one_right hdet
  have h01' : (0 : Fin 3) ≠ 1 := by decide
  have h12' : (1 : Fin 3) ≠ 2 := by decide
  refine ⟨L ++ diagPairList h01' (D 0) ++ diagPairList h12' (D 0 * D 1) ++ L', ?_, ?_⟩
  · simp only [List.length_append, diagPairList, List.length_cons, List.length_nil,
      Fintype.card_fin] at hlen ⊢
    omega
  · apply Subtype.ext
    rw [coe_list_prod_toSpecialLinearGroup, List.map_append, List.map_append, List.map_append,
      List.prod_append, List.prod_append, List.prod_append, diagPairList_prod h01' h0,
      diagPairList_prod h12' h01, hg, hD]
    simp only [Matrix.mul_assoc]

end Matrix.SpecialLinearGroup

end
