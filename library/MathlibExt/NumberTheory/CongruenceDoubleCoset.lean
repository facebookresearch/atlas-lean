/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.GroupTheory.Index
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

/-!
# Finite right-coset decomposition of a congruence-group double coset

A group of positive level and a rational invertible matrix with positive determinant
have an intersection of finite relative index. Disjoint right-coset representatives
for that intersection give a finite, disjoint decomposition of the double coset.

Source: J. S. Milne, *Modular Functions and Modular Forms*, version 1.31 (2017),
Chapter I, §5, Lemmas 5.29–5.30, p. 80,
[course notes](https://www.jmilne.org/math/CourseNotes/MF.pdf).
-/

open scoped Pointwise

namespace CongruenceSubgroup

/-- For a group `Γ` of positive level `N` and a rational invertible matrix `α` with
positive determinant, `Γα = Γ ∩ α⁻¹Γα` has finite index in `Γ`. Every disjoint
right-coset decomposition `Γ = ⋃ i, Γα βᵢ` has finitely many indices and induces
`Γ α Γ = ⋃ i, Γ α βᵢ`, with the same representatives and pairwise disjoint right cosets.
The embedding `e` places integral special-linear matrices in the rational general
linear group; `H` is the embedded `Γ`, and `K` is `Γα` in the integral group.

Source: J. S. Milne, *Modular Functions and Modular Forms*, version 1.31 (2017),
Chapter I, §5, Lemmas 5.29–5.30, p. 80,
[course notes](https://www.jmilne.org/math/CourseNotes/MF.pdf). -/
public theorem finiteIndex_inter_conj_and_doubleCoset_decomposition
    (N : ℕ) (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ))
    (α : Matrix.GeneralLinearGroup (Fin 2) ℚ)
    (hN : 0 < N) (hΓ1 : Gamma1 N ≤ Γ) (hΓ0 : Γ ≤ Gamma0 N)
    (hα : 0 < (Matrix.GeneralLinearGroup.det α : ℚ)) :
    let e := Matrix.SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℚ
    let H := Γ.map e
    let K := Γ ⊓ H.comap ((MulAut.conj α).toMonoidHom.comp e)
    K.IsFiniteRelIndex Γ ∧
      ∀ (I : Type*) (β : I → Γ),
        (hcover : (Γ : Set (Matrix.SpecialLinearGroup (Fin 2) ℤ)) =
          ⋃ i, MulOpposite.op (β i : Matrix.SpecialLinearGroup (Fin 2) ℤ) •
            (K : Set (Matrix.SpecialLinearGroup (Fin 2) ℤ))) →
        (hdisjoint : Pairwise fun i j =>
          Disjoint
            (MulOpposite.op (β i : Matrix.SpecialLinearGroup (Fin 2) ℤ) •
              (K : Set (Matrix.SpecialLinearGroup (Fin 2) ℤ)))
            (MulOpposite.op (β j : Matrix.SpecialLinearGroup (Fin 2) ℤ) •
              (K : Set (Matrix.SpecialLinearGroup (Fin 2) ℤ)))) →
        Finite I ∧
          DoubleCoset.doubleCoset α (H : Set (Matrix.GeneralLinearGroup (Fin 2) ℚ)) H =
            ⋃ i, MulOpposite.op (α * e (β i)) •
              (H : Set (Matrix.GeneralLinearGroup (Fin 2) ℚ)) ∧
          Pairwise fun i j =>
            Disjoint
              (MulOpposite.op (α * e (β i)) •
                (H : Set (Matrix.GeneralLinearGroup (Fin 2) ℚ)))
              (MulOpposite.op (α * e (β j)) •
                (H : Set (Matrix.GeneralLinearGroup (Fin 2) ℚ)))
    := by
  classical
  obtain ⟨_, _⟩ := And.intro hΓ0 hα
  let e := Matrix.SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℚ
  let H := Γ.map e
  let K := Γ ⊓ H.comap ((MulAut.conj α).toMonoidHom.comp e)
  let : NeZero N := ⟨Nat.ne_of_gt hN⟩
  let : Γ.FiniteIndex := Subgroup.finiteIndex_of_le hΓ1
  obtain ⟨M, hM, hMΓ⟩ :=
    isCongruenceSubgroup_trans _ _ hΓ1 (Gamma1_is_congruence N)
  let : NeZero M := ⟨hM⟩
  obtain ⟨L, hL, hconj⟩ := exists_Gamma_le_conj α M
  let : NeZero L := ⟨hL⟩
  have hcomap : Gamma L ≤ H.comap ((MulAut.conj α).toMonoidHom.comp e) := by
    intro x hx
    exact (Subgroup.map_mono hMΓ) (hconj x hx)
  let : (H.comap ((MulAut.conj α).toMonoidHom.comp e)).FiniteIndex :=
    Subgroup.finiteIndex_of_le hcomap
  let : K.FiniteIndex := inferInstance
  refine ⟨Subgroup.isFiniteRelIndex_of_finiteIndex, ?_⟩
  intro I β hcover hdisjoint
  have : Finite (Matrix.SpecialLinearGroup (Fin 2) ℤ ⧸ K) :=
    Subgroup.finite_quotient_of_finiteIndex
  have hfinite : Finite I := by
    apply Finite.of_injective
      (fun i => (Quotient.mk'' ((β i : Matrix.SpecialLinearGroup (Fin 2) ℤ)⁻¹) :
        Matrix.SpecialLinearGroup (Fin 2) ℤ ⧸ K))
    intro i j hij
    by_contra hne
    have hrel : (β i : Matrix.SpecialLinearGroup (Fin 2) ℤ) *
        (β j : Matrix.SpecialLinearGroup (Fin 2) ℤ)⁻¹ ∈ K := by
      simpa only [inv_inv] using QuotientGroup.eq.mp hij
    exact Set.disjoint_left.mp (hdisjoint hne)
      (mem_own_rightCoset K.toSubmonoid (β i))
      ((mem_rightCoset_iff (β j : Matrix.SpecialLinearGroup (Fin 2) ℤ)).mpr hrel)
  refine ⟨hfinite, ?_, ?_⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨l, hl, r, hr, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hx
      obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.mp hr
      have hγ' : γ ∈ (Γ : Set (Matrix.SpecialLinearGroup (Fin 2) ℤ)) := hγ
      rw [hcover] at hγ'
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hγ'
      have hk : γ * (β i : Matrix.SpecialLinearGroup (Fin 2) ℤ)⁻¹ ∈ K :=
        (mem_rightCoset_iff (β i : Matrix.SpecialLinearGroup (Fin 2) ℤ)).mp hi
      have hc : α * e (γ * (β i : Matrix.SpecialLinearGroup (Fin 2) ℤ)⁻¹) * α⁻¹ ∈ H := hk.2
      apply Set.mem_iUnion.mpr
      refine ⟨i, (mem_rightCoset_iff (α * e (β i))).mpr ?_⟩
      simpa only [e, H, map_mul, map_inv, mul_inv_rev, mul_assoc, SetLike.mem_coe]
        using H.mul_mem hl hc
    · intro hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      obtain ⟨l, hl, rfl⟩ := hi
      exact DoubleCoset.mem_doubleCoset.mpr
        ⟨l, hl, e (β i), Subgroup.mem_map.mpr ⟨β i, (β i).prop, rfl⟩, by
          simp only [op_smul_eq_mul, mul_assoc, e]⟩
  · intro i j hne
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    have hi := (mem_rightCoset_iff (α * e (β i))).mp hxi
    have hj := (mem_rightCoset_iff (α * e (β j))).mp hxj
    have hc : α * e ((β i : Matrix.SpecialLinearGroup (Fin 2) ℤ) *
        (β j : Matrix.SpecialLinearGroup (Fin 2) ℤ)⁻¹) * α⁻¹ ∈ H := by
      simpa only [map_mul, map_inv, mul_inv_rev, inv_inv, mul_assoc,
        inv_mul_cancel_left] using H.mul_mem (H.inv_mem hi) hj
    have hk : (β i : Matrix.SpecialLinearGroup (Fin 2) ℤ) *
        (β j : Matrix.SpecialLinearGroup (Fin 2) ℤ)⁻¹ ∈ K :=
      ⟨Γ.mul_mem (β i).prop (Γ.inv_mem (β j).prop), hc⟩
    exact Set.disjoint_left.mp (hdisjoint hne)
      (mem_own_rightCoset K.toSubmonoid (β i))
      ((mem_rightCoset_iff (β j : Matrix.SpecialLinearGroup (Fin 2) ℤ)).mpr hk)

end CongruenceSubgroup
