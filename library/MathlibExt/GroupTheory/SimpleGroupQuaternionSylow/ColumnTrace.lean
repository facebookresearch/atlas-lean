/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SimpleGroupQuaternionSylow.BlockColumns
public import Mathlib.LinearAlgebra.Matrix.Permutation
import MathlibExt.GroupTheory.SimpleGroupQuaternionSylow.Characters

/-!
# Ordinary columns as traces of left-right translations

Translate the regular projector on the left and right. Summing its diagonal gives the pairing
of the corresponding ordinary columns, without requiring either element to have odd order.
-/

namespace MathlibExt.GroupTheory.SimpleGroupQuaternionSylow

open Matrix BurnsidePaqb

private theorem column_conjugator_sum {G : Type} [Group G] [Fintype G] (c : Irr G) (g h : G) :
    Irr.charFun G c 1 * ∑ x : G, Irr.charFun G c (x * g * x⁻¹ * h) =
      Fintype.card G * (Irr.charFun G c g * Irr.charFun G c h) := by
  classical
  let χ := Irr.charFun G c
  let S (u : G) := ∑ x : G, χ (x * u * x⁻¹ * h)
  have hconst (u : G) (hu : u ∈ conjClass g) : S u = S g := by
    obtain ⟨d, hd⟩ := isConj_iff.mp (mem_conjClass_iff.mp hu).symm
    rw [← hd]
    simpa only [S, Equiv.coe_mulRight, _root_.mul_inv_rev, mul_assoc] using
      Equiv.sum_comp (Equiv.mulRight d) (fun x ↦ χ (x * g * x⁻¹ * h))
  have hsum (x : G) : ∑ u ∈ conjClass g, χ (x * u * x⁻¹ * h) =
      ((conjClass g).card * χ g / χ 1) * χ h := sum_class_cyclic c g h x
  have havg : ((conjClass g).card : ℂ) * S g = Fintype.card G *
      (((conjClass g).card * χ g / χ 1) * χ h) := calc
    _ = ∑ u ∈ conjClass g, S u := by simp [Finset.sum_congr rfl hconst]
    _ = ∑ x : G, ∑ u ∈ conjClass g, χ (x * u * x⁻¹ * h) := Finset.sum_comm
    _ = _ := by simp [hsum]
  have hne : ((conjClass g).card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr
    ⟨g, mem_conjClass_iff.mpr (.refl _)⟩)
  have hdeg : χ 1 ≠ 0 := by
    let V := (Irr.repBundle G c).val
    have hs : CategoryTheory.Simple V := (Irr.repBundle G c).property
    let ρ : Representation ℂ G V := V.ρ
    have hr : ρ.IsIrreducible := irreducible_of_simple_fdrep_aux G V ρ rfl
    have hV : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) ρ.asModule
    change Irr.charFun G c 1 ≠ 0
    rw [Irr.charFun_one]
    exact Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℂ) (M := V)).ne'
  change χ 1 * S g = _
  field_simp at havg
  linear_combination havg

/-- **Character columns from a translated projector.** Suppose the entries of a matrix $E$ over
$R$ have the ordinary coefficient formula for a subset $B$ of the irreducible characters of a
finite group $G$, under a unital ring map $j:R\to\mathbb C$. If $T$ permutes the indices by
$x\mapsto hxg$, then $j(\operatorname{tr}(ET))=\sum_{\chi\in B}\chi(h)\chi(g)$. There is no
order condition on $h$ or $g$, and no conjugation of the two character values is implicit.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§12, ordinary column pairings, Theorem 12.13)][dade1971simple]. -/
public theorem trace_left_right_columns {G R : Type} [Group G] [Fintype G] [DecidableEq G]
    [CommRing R] (j : R →+* ℂ) (E : Matrix G G R) (B : Finset (Irr G))
    (hE : ∀ a b : G, (Fintype.card G : ℂ) * j (E a b) =
      ∑ c ∈ B, Irr.charFun G c 1 * Irr.charFun G c (a * b⁻¹)) (h g : G) :
    let T : Equiv.Perm G := (Equiv.mulLeft h).trans (Equiv.mulRight g)
    j ((E * T.permMatrix R).trace) = ∑ c ∈ B, Irr.charFun G c h * Irr.charFun G c g := by
  intro T
  have hsym (x : G) : T.symm x = h⁻¹ * x * g⁻¹ := by
    apply T.injective
    rw [T.apply_symm_apply]
    change x = h * (h⁻¹ * x * g⁻¹) * g
    group
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := G)) :
    (Fintype.card G : ℂ) ≠ 0)
  simp only [Equiv.Perm.permMatrix, PEquiv.mul_toMatrix_toPEquiv, Matrix.trace, Matrix.diag,
    submatrix_apply, id_eq, hsym, map_sum, Finset.mul_sum, hE, _root_.mul_inv_rev, inv_inv]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← Finset.mul_sum, mul_comm (Irr.charFun G c h), ← column_conjugator_sum c g h]
  simp only [mul_assoc]

end MathlibExt.GroupTheory.SimpleGroupQuaternionSylow
