/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Module.IntegerPrimary.Orthogonality
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Finite native integer primary support decomposition

Native finite torsion decomposition is applied to the actual finite power
witness of an element. This earns the supremum formula for the original native
primary supports over an arbitrary original ring. The resulting independence
uses original coprimality with each remaining product, rather than mere pairwise
disjointness or an assumed direct-sum outcome.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace Submodule

universe u v w

variable (R : Type u) [Ring R] (M : Type v) [AddCommGroup M] [Module R M]
variable {ι : Type w} [DecidableEq ι] (S : Finset ι) (p : ι → ℤ)

/-- The finite supremum lies in the native primary support of the original product. -/
theorem iSup_integerPrimaryOverRing_le_product :
    (⨆ i ∈ S, integerPrimaryOverRing R M (p i)) ≤
      integerPrimaryOverRing R M (∏ i ∈ S, p i) := by
  refine iSup_le fun i => iSup_le fun hi => ?_
  exact integerPrimaryOverRing_le_of_dvd R M (Finset.dvd_prod_of_mem p hi)

/-- Original pairwise coprimality earns the converse finite support inclusion. -/
theorem integerPrimaryOverRing_product_le_iSup
    (hp : (S : Set ι).Pairwise (fun i j => IsCoprime (p i) (p j))) :
    integerPrimaryOverRing R M (∏ i ∈ S, p i) ≤
      ⨆ i ∈ S, integerPrimaryOverRing R M (p i) := by
  intro x hx
  obtain ⟨r, hr⟩ := (integerPrimaryOverRing_mem_iff R M (∏ i ∈ S, p i) x).1 hx
  have hq : (S : Set ι).Pairwise (fun i j => IsCoprime (p i ^ r) (p j ^ r)) :=
    fun i hi j hj hij => (hp hi hj hij).pow
  have H := iSup_torsionBy_eq_torsionBy_prod ℤ M (S := S) (q := fun i => p i ^ r) hq
  have hT : torsionBy ℤ M (∏ i ∈ S, p i ^ r) ≤
      (⨆ i ∈ S, integerPrimaryOverRing R M (p i)).restrictScalars ℤ := by
    rw [← H]
    refine iSup_le fun i => iSup_le fun hi => ?_
    intro y hy
    have hy' := (mem_torsionBy_iff y).1 hy
    exact mem_iSup_of_mem i (mem_iSup_of_mem hi
      ((integerPrimaryOverRing_mem_iff R M (p i) y).2 ⟨r, hy'⟩))
  apply hT
  rw [mem_torsionBy_iff]
  simpa only [Finset.prod_pow] using hr

/-- The original finite pairwise-coprime support product has exactly the native support sum. -/
theorem iSup_integerPrimaryOverRing_eq_product
    (hp : (S : Set ι).Pairwise (fun i j => IsCoprime (p i) (p j))) :
    (⨆ i ∈ S, integerPrimaryOverRing R M (p i)) =
      integerPrimaryOverRing R M (∏ i ∈ S, p i) :=
  le_antisymm (iSup_integerPrimaryOverRing_le_product R M S p)
    (integerPrimaryOverRing_product_le_iSup R M S p hp)

/-- The original finite primary supports are independent over the original ring. -/
theorem integerPrimaryOverRing_supIndep
    (hp : (S : Set ι).Pairwise (fun i j => IsCoprime (p i) (p j))) :
    S.SupIndep (fun i => integerPrimaryOverRing R M (p i)) := by
  rw [Finset.supIndep_iff_disjoint_erase]
  intro i hi
  have hcop : IsCoprime (p i) (∏ j ∈ S.erase i, p j) := by
    apply IsCoprime.prod_right
    intro j hj
    exact hp hi (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm
  apply (integerPrimaryOverRing_disjoint R M (p i) (∏ j ∈ S.erase i, p j) hcop).mono_right
  rw [Finset.sup_eq_iSup]
  exact iSup_integerPrimaryOverRing_le_product R M (S.erase i) p

/-- Original product annihilation earns exhaustive finite primary support. -/
theorem iSup_integerPrimaryOverRing_eq_top
    (hp : (S : Set ι).Pairwise (fun i j => IsCoprime (p i) (p j)))
    (hM : ∀ x : M, (∏ i ∈ S, p i) • x = 0) :
    (⨆ i ∈ S, integerPrimaryOverRing R M (p i)) = ⊤ := by
  rw [iSup_integerPrimaryOverRing_eq_product R M S p hp]
  apply top_unique
  intro x hx
  exact (integerPrimaryOverRing_mem_iff R M (∏ i ∈ S, p i) x).2 ⟨1, by simpa using hM x⟩

end Submodule
