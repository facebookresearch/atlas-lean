/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import MathlibExt.GroupTheory.OutFreeGroupSharedDefs
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import MathlibExt.GroupTheory.BraidGroupFourAutFreeGroupTwo

/-!
# The outer automorphism group of the free group of rank two

The action of the automorphisms of the free group of rank two on its abelianization `ℤ²` identifies
the outer automorphism group with `GL₂(ℤ)`: every invertible integer matrix comes from an
automorphism, and the automorphisms acting trivially are the inner ones.
-/

open MathlibExt.GroupTheory.BraidGroupFourAutFreeGroupTwoKourovka17Problem14Wanted
  (coord action iaInner)
open MathlibExt.GroupTheory.OutFreeGroupShared (OutFreeGroup)
open FreeGroup (of lift)
open Matrix Multiplicative
open scoped MatrixGroups

private abbrev F := FreeGroup (Fin 2)

/- The image of an element in the abelianization is determined by its two exponent sums. -/
private theorem abelianization_eq (w : F) : Group.Abelianization.of w =
    Group.Abelianization.of (of 0 ^ (coord 0 w).toAdd * of 1 ^ (coord 1 w).toAdd) := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of i => fin_cases i <;> simp [coord]
  | inv_of i ih => fin_cases i <;> simp [coord]
  | mul x y hx hy =>
    rw [map_mul, hx, hy]
    simp only [map_mul, map_zpow, toAdd_mul, zpow_add]
    exact mul_mul_mul_comm _ _ _ _

/- The action on the abelianization, by invertible matrices. -/
private def toGL : MulAut F →* GL (Fin 2) ℤ := action.toHomUnits

private theorem toGL_ker : toGL.ker =
    Subgroup.normalClosure (Set.range (MulAut.conj : F →* MulAut F)) := by
  apply le_antisymm
  · intro φ hφ
    obtain ⟨w, rfl⟩ := iaInner φ (congrArg Units.val hφ)
    exact Subgroup.subset_normalClosure ⟨w, rfl⟩
  · apply Subgroup.normalClosure_le_normal
    rintro _ ⟨w, rfl⟩
    apply Units.ext
    ext i j
    simp [toGL, action, coord, Matrix.one_apply]

/- A matrix comes from an automorphism if words with its exponent sums define one. -/
private theorem mem_range_toGL (f g : Fin 2 → F) (h : ∀ i, lift g (f i) = of i)
    (h' : ∀ i, lift f (g i) = of i) (A : GL (Fin 2) ℤ)
    (hA : ∀ i j, (coord i (f j)).toAdd = A i j) : A ∈ toGL.range := by
  let φ : MulAut F := MonoidHom.toMulEquiv (lift f) (lift g)
    (FreeGroup.ext_hom _ _ fun i => by simpa using h i)
    (FreeGroup.ext_hom _ _ fun i => by simpa using h' i)
  refine ⟨φ, Units.ext (Matrix.ext fun i j => ?_)⟩
  rw [← hA]
  simp [toGL, action, φ]

/- The two standard generators of `SL₂(ℤ)` and one matrix of determinant `-1` come from
automorphisms. -/
private theorem toGL_surjective : Function.Surjective toGL := by
  have hs (s : SL(2, ℤ)) : (s : GL (Fin 2) ℤ) ∈ toGL.range := by
    suffices Subgroup.closure {ModularGroup.S, ModularGroup.T} ≤
        toGL.range.comap SpecialLinearGroup.toGL from
      this (SpecialLinearGroup.SL2Z_generators ▸ Subgroup.mem_top s)
    rw [Subgroup.closure_le]
    rintro _ (rfl | rfl)
    · refine mem_range_toGL ![of 1, (of 0)⁻¹] ![(of 1)⁻¹, of 0] ?_ ?_ _ ?_ <;>
        simp [Fin.forall_fin_two, coord, ModularGroup.S]
    · refine mem_range_toGL ![of 0, of 0 * of 1] ![of 0, (of 0)⁻¹ * of 1] ?_ ?_ _ ?_ <;>
        simp [Fin.forall_fin_two, coord, ModularGroup.T]
  have h1 (A : GL (Fin 2) ℤ) (h : A.det = 1) : A ∈ toGL.range := by
    convert hs ⟨A.val, congrArg Units.val h⟩
    exact Units.ext rfl
  let D : GL (Fin 2) ℤ := ⟨!![1, 0; 0, -1], !![1, 0; 0, -1], by decide, by decide⟩
  have hD : D ∈ toGL.range := by
    refine mem_range_toGL ![of 0, (of 1)⁻¹] ![of 0, (of 1)⁻¹] ?_ ?_ _ ?_ <;>
      simp [Fin.forall_fin_two, coord, D]
  have hd : D.det = -1 := Units.ext (by simp [D, Matrix.det_fin_two])
  intro A
  rcases Int.units_eq_one_or A.det with h | h
  · exact h1 A h
  · exact (Subgroup.mul_mem_cancel_right _ hD).mp (h1 (A * D) (by rw [map_mul, h, hd]; rfl))

/-- **Outer automorphisms of the free group of rank two.** Let $F_2$ be the free group with basis
$x_0, x_1$. There is an isomorphism from its outer automorphism group $\mathrm{Out}(F_2)$ onto
$\mathrm{GL}_2(\mathbb{Z})$ that sends the class of each automorphism $\varphi$ to the matrix
$(m_{ij})$ for which $\varphi(x_j)$ and $x_0^{m_{0j}} x_1^{m_{1j}}$ have the same image in the
abelianization of $F_2$, for $j = 0$ and $j = 1$.

Source: J. Nielsen, Math. Ann. 78 (1917); formalized here. -/
public theorem FreeGroup.exists_outFreeGroup_two_mulEquiv_GL :
    ∃ e : OutFreeGroup 2 ≃* GL (Fin 2) ℤ, ∀ (φ : MulAut (FreeGroup (Fin 2))) (j : Fin 2),
      Group.Abelianization.of (φ (of j)) = Group.Abelianization.of
        (of 0 ^ e (QuotientGroup.mk φ) 0 j * of 1 ^ e (QuotientGroup.mk φ) 1 j) :=
  ⟨(QuotientGroup.quotientMulEquivOfEq toGL_ker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ toGL_surjective),
    fun φ j => abelianization_eq (φ (of j))⟩
