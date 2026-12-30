/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Lie.E8TensorSquare.Action
public import MathlibExt.Algebra.Lie.E8TensorSquare.HighestWeight
public import MathlibExt.Algebra.Lie.G2TensorSquare
public import MathlibExt.Algebra.Lie.UniversalEnveloping.Induction
public import Mathlib.Algebra.Lie.TensorProduct
public import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-!
# Unitary modules of `e₈`

The enveloping algebra of `e₈` is an algebra with Chevalley generators in the sense of
`HighestWeight.ChevalleySystem`. A Lie module with an inner product for which the generators `e i`
and `f i` are adjoint to each other is called unitary; tensor products of unitary modules are
unitary, and finite-dimensional unitary modules are semisimple.
-/

@[expose] public section

open Module Set MathlibExt.Algebra.Lie.HighestWeight
open scoped TensorProduct InnerProductSpace

attribute [local instance 100] LieRing.ofAssociativeRing

open MathlibExt.GroupTheory.ExceptionalLieTensorSquareWanted.RepresentationTheory

namespace MathlibExt.Algebra.Lie.E8TensorSquare

/-- The universal enveloping algebra of `e₈`. -/
abbrev U := UniversalEnvelopingAlgebra ℂ L

section LieModules
variable {M : Type*} [AddCommGroup M] [Module ℂ M] [LieRingModule L M] [LieModule ℂ L M]

private theorem u_smul (u : U) (m : M) :
    u • m = UniversalEnvelopingAlgebra.lift ℂ (LieModule.toEnd ℂ L M) u m := rfl

/-- The image of `x` in the enveloping algebra acts on a Lie module by the bracket with `x`. -/
theorem iota_smul (x : L) (m : M) : UniversalEnvelopingAlgebra.ι ℂ x • m = ⁅x, m⁆ := by
  rw [u_smul, UniversalEnvelopingAlgebra.lift_ι_apply]; rfl

/-- The actions of `ℂ` and of the enveloping algebra on a Lie module are compatible. -/
scoped instance instScalarTowerU : IsScalarTower ℂ U M where
  smul_assoc c u m := by rw [u_smul, u_smul, map_smul]; rfl

end LieModules

-- The generators `e i` and `f i` generate the enveloping algebra.
private theorem U_adjoin : Algebra.adjoin ℂ
    (range (fun i => UniversalEnvelopingAlgebra.ι ℂ (gE i)) ∪
      range (fun i => UniversalEnvelopingAlgebra.ι ℂ (gF i)) : Set U) = ⊤ := by
  set S := Algebra.adjoin ℂ
    (range (fun i => UniversalEnvelopingAlgebra.ι ℂ (gE i)) ∪
      range (fun i => UniversalEnvelopingAlgebra.ι ℂ (gF i)) : Set U) with hS
  have h1 : ∀ x : L, UniversalEnvelopingAlgebra.ι ℂ x ∈ S := by
    intro x
    have hx : x ∈ LieSubalgebra.lieSpan ℂ L (range gE ∪ range gF) := by rw [gen_L]; trivial
    induction hx using LieSubalgebra.lieSpan_induction with
    | mem x hx =>
      rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩)
      · exact Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)
    | zero => rw [map_zero]; exact S.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact S.add_mem hx hy
    | smul c x _ hx => rw [map_smul]; exact S.smul_mem hx c
    | lie x y _ _ hx hy =>
      rw [LieHom.map_lie, LieRing.of_associative_ring_bracket]
      exact S.sub_mem (S.mul_mem hx hy) (S.mul_mem hy hx)
  refine Algebra.eq_top_iff.2 fun u => ?_
  induction u using UniversalEnvelopingAlgebra.induction with
  | algebraMap c => exact S.algebraMap_mem c
  | ι x => exact h1 x
  | mul a b ha hb => exact S.mul_mem ha hb
  | add a b ha hb => exact S.add_mem ha hb

/-- The enveloping algebra of `e₈` with its Chevalley generators. -/
@[no_expose]
noncomputable def T : ChevalleySystem ℂ C U where
  e i := UniversalEnvelopingAlgebra.ι ℂ (gE i)
  f i := UniversalEnvelopingAlgebra.ι ℂ (gF i)
  h i := UniversalEnvelopingAlgebra.ι ℂ (gH i)
  h_h i j := by
    have := (UniversalEnvelopingAlgebra.ι ℂ : L →ₗ⁅ℂ⁆ U).map_lie (gH i) (gH j)
    rw [lie_gH_gH, map_zero, LieRing.of_associative_ring_bracket] at this
    exact (sub_eq_zero.1 this.symm)
  e_f i j := by
    have := (UniversalEnvelopingAlgebra.ι ℂ : L →ₗ⁅ℂ⁆ U).map_lie (gE i) (gF j)
    rw [lie_gE_gF, LieRing.of_associative_ring_bracket] at this
    rw [← sub_eq_iff_eq_add', ← this]
    split_ifs <;> simp
  h_e i j := by
    have := (UniversalEnvelopingAlgebra.ι ℂ : L →ₗ⁅ℂ⁆ U).map_lie (gH i) (gE j)
    rw [lie_gH_gE, LieRing.of_associative_ring_bracket, map_smul] at this
    rw [← sub_eq_iff_eq_add', ← this]
  h_f i j := by
    have := (UniversalEnvelopingAlgebra.ι ℂ : L →ₗ⁅ℂ⁆ U).map_lie (gH i) (gF j)
    rw [lie_gH_gF, LieRing.of_associative_ring_bracket, map_neg, map_smul] at this
    rw [sub_eq_add_neg, ← sub_eq_iff_eq_add', ← this]
  gen := U_adjoin

/-- The element `T.e i` acts by the bracket with the generator `e i`. -/
@[simp] theorem T_e_smul {M : Type*} [AddCommGroup M] [Module ℂ M] [LieRingModule L M]
    [LieModule ℂ L M] (i : Fin 8) (m : M) : T.e i • m = ⁅gE i, m⁆ := iota_smul _ _

/-- The element `T.f i` acts by the bracket with the generator `f i`. -/
@[simp] theorem T_f_smul {M : Type*} [AddCommGroup M] [Module ℂ M] [LieRingModule L M]
    [LieModule ℂ L M] (i : Fin 8) (m : M) : T.f i • m = ⁅gF i, m⁆ := iota_smul _ _

/-- The element `T.h i` acts by the bracket with the generator `h i`. -/
@[simp] theorem T_h_smul {M : Type*} [AddCommGroup M] [Module ℂ M] [LieRingModule L M]
    [LieModule ℂ L M] (i : Fin 8) (m : M) : T.h i • m = ⁅gH i, m⁆ := iota_smul _ _

/-- The Cartan matrix applied to `x` gives the pairings of `x` with the simple roots. -/
theorem C_mulVec (x : Q) (i : Fin 8) : C.mulVec x i = ip (al i) x := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
  fin_cases i <;> simp [C, CartanMatrix.E, ip, B, al] <;> ring

/-- Multiplication by the Cartan matrix is injective on the root lattice. -/
theorem C_injective : Function.Injective C.mulVec := by
  intro x y h
  have h1 : ∀ i, ip (al i) (x + -y) = 0 := fun i => by
    rw [ip_add_right, ip_neg_right, ← C_mulVec, ← C_mulVec, h]; ring
  have h2 : ip (x + -y) (x + -y) = ∑ i, (x + -y) i * ip (al i) (x + -y) := by
    generalize x + -y = z
    rw [Fin.sum_univ_eight]
    simp [ip, B, al]
    ring
  rw [Finset.sum_eq_zero fun i _ => by rw [h1, mul_zero]] at h2
  have := eq_zero_of_ip_self h2
  rwa [← sub_eq_add_neg, sub_eq_zero] at this

section Unitary
variable (M : Type*) [NormedAddCommGroup M] [InnerProductSpace ℂ M] [LieRingModule L M]

/-- A module with an inner product is unitary if `e i` and `f i` act by adjoint operators. -/
def IsUnitary : Prop := ∀ (i : Fin 8) (x y : M), ⟪⁅gE i, x⁆, y⟫_ℂ = ⟪x, ⁅gF i, y⁆⟫_ℂ

variable {M}

/-- In a unitary module the bracket with `f i` moves across the inner product to that with `e i`. -/
theorem IsUnitary.symm (h : IsUnitary M) (i : Fin 8) (x y : M) :
    ⟪⁅gF i, x⁆, y⟫_ℂ = ⟪x, ⁅gE i, y⁆⟫_ℂ := by
  rw [← inner_conj_symm, ← h, inner_conj_symm]

variable [LieModule ℂ L M]

/-- The tensor product of two unitary modules is unitary. -/
theorem IsUnitary.tensor {N : Type*} [NormedAddCommGroup N] [InnerProductSpace ℂ N]
    [LieRingModule L N] [LieModule ℂ L N] (hM : IsUnitary M) (hN : IsUnitary N) :
    IsUnitary (M ⊗[ℂ] N) := by
  intro i x y
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => rw [lie_add, inner_add_left, inner_add_left, ha, hb]
  | tmul m n =>
    induction y using TensorProduct.inductionOn with
    | add a b ha hb => rw [lie_add, inner_add_right, inner_add_right, ha, hb]
    | tmul m' n' =>
      simp only [TensorProduct.LieModule.lie_tmul_right, inner_add_left, inner_add_right,
        TensorProduct.inner_tmul, hM i, hN i]

/-- A finite-dimensional unitary module is semisimple over the enveloping algebra. -/
theorem IsUnitary.isSemisimple [FiniteDimensional ℂ M] (h : IsUnitary M) :
    IsSemisimpleModule U M := by
  suffices ComplementedLattice (Submodule U M) from ⟨⟩
  refine ⟨fun N => ?_⟩
  let N' : Submodule U M := T.ofStable (N.restrictScalars ℂ)ᗮ
    (fun i m hm => by
      rw [Submodule.mem_orthogonal] at hm ⊢
      intro u hu
      rw [T_e_smul, ← h.symm]
      exact hm _ (by simpa using N.smul_mem (T.f i) hu))
    (fun i m hm => by
      rw [Submodule.mem_orthogonal] at hm ⊢
      intro u hu
      rw [T_f_smul, ← h]
      exact hm _ (by simpa using N.smul_mem (T.e i) hu))
  have key := Submodule.isCompl_orthogonal (K := N.restrictScalars ℂ)
  refine ⟨N', ?_, ?_⟩
  · rw [disjoint_iff, Submodule.eq_bot_iff]
    intro m hm
    have := key.disjoint.le_bot (x := m) ⟨hm.1, hm.2⟩
    simpa using this
  · rw [codisjoint_iff, Submodule.eq_top_iff']
    intro m
    have h1 : m ∈ (N.restrictScalars ℂ) ⊔ (N.restrictScalars ℂ)ᗮ := by
      rw [key.sup_eq_top]; trivial
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 h1
    exact Submodule.add_mem_sup (S := N) (T := N') ha hb

end Unitary

end MathlibExt.Algebra.Lie.E8TensorSquare
