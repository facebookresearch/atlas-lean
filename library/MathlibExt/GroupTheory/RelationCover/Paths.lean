/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.StdBasis
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.RingTheory.AlgebraTower
import Mathlib.Tactic.Group

/-!
# Integral edge chains of a free presentation

A word gives the signed sum of the edges traversed in the Cayley graph and its endpoint.
The resulting homomorphism into a semidirect product has kernel the derived subgroup of the
kernel of the presentation. Its image is specified just by the boundary map. We allow any
basis for the edges at the identity, so a change of basis identifying two boundary maps gives
an isomorphism over the presented group.
-/

noncomputable section

namespace MathlibExt.GroupTheory.RelationCover

open Function Multiplicative

variable {G : Type*} [Group G] {n : ℕ}

local notation "A" => MonoidAlgebra ℤ G
local notation "δ" => MonoidAlgebra.of ℤ G
local notation "C" => Fin n → A
local notation "F" => FreeGroup (Fin n)

private def translation : G →* MulAut (Multiplicative C) where
  toFun g := AddEquiv.toMultiplicative {
    toFun := fun v => δ g • v
    invFun := fun v => δ g⁻¹ • v
    left_inv := by intro v; dsimp; rw [← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
    right_inv := by intro v; dsimp; rw [← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]
    map_add' := smul_add _ }
  map_one' := by
    ext v : 1
    change ofAdd (δ 1 • v.toAdd) = v
    rw [map_one, one_smul, ofAdd_toAdd]
  map_mul' g h := by
    ext v : 1
    change ofAdd (δ (g * h) • v.toAdd) = ofAdd (δ g • δ h • v.toAdd)
    rw [map_mul, mul_smul]

local notation "P" => SemidirectProduct (Multiplicative C) G translation

variable (π : FreeGroup (Fin n) →* G)
  (B : Module.Basis (Fin n) (MonoidAlgebra ℤ G) (Fin n → MonoidAlgebra ℤ G))

private def walk : F →* P :=
  FreeGroup.lift fun i => ⟨ofAdd (B i), π (FreeGroup.of i)⟩

private lemma endpoint (w : F) : (walk π B w).right = π w := by
  have h : SemidirectProduct.rightHom.comp (walk π B) = π := by
    apply FreeGroup.ext_hom
    intro i
    simp [walk]
  exact DFunLike.congr_fun h w

private def chain (w : F) : C := (walk π B w).left.toAdd

private lemma chain_one : chain π B 1 = 0 := by simp [chain]

private lemma chain_of (i : Fin n) : chain π B (FreeGroup.of i) = B i := by simp [chain, walk]

private lemma chain_mul (x y : F) :
    chain π B (x * y) = chain π B x + δ (π x) • chain π B y := by
  unfold chain
  rw [map_mul, SemidirectProduct.mul_left, endpoint]
  rfl

private lemma chain_inv (x : F) : chain π B x⁻¹ = -(δ (π x)⁻¹ • chain π B x) := by
  have h := chain_mul π B x⁻¹ x
  rw [inv_mul_cancel, chain_one, map_inv] at h
  exact eq_neg_of_add_eq_zero_left h.symm

private def edges : Module.Basis (G × Fin n) ℤ C := (MonoidAlgebra.basis G ℤ).smulTower B

private lemma edges_apply (g : G) (i : Fin n) : edges B (g, i) = δ g • B i := by
  rw [edges, Module.Basis.smulTower_apply, MonoidAlgebra.basis_apply, MonoidAlgebra.of_apply]

private lemma section_exists (h : Surjective π) : ∃ t : G → F, (∀ g, π (t g) = g) ∧ t 1 = 1 := by
  classical
  refine ⟨fun g => if g = 1 then 1 else surjInv h g, ?_, by simp⟩
  intro g
  dsimp
  split
  · subst g; exact map_one _
  · exact surjInv_eq h g

variable {π} {t : G → FreeGroup (Fin n)} (ht : ∀ g, π (t g) = g)

private def loop (g : G) (x : F) : π.ker :=
  ⟨t g * x * (t (g * π x))⁻¹, by simp [MonoidHom.mem_ker, ht]⟩

private lemma loop_mul (g : G) (x y : F) :
    loop ht g (x * y) = loop ht g x * loop ht (g * π x) y := by
  apply Subtype.ext
  simp only [loop, Subgroup.coe_mul, map_mul, mul_assoc]
  group

private lemma loop_inv (g : G) (x : F) : loop ht g x⁻¹ = (loop ht (g * (π x)⁻¹) x)⁻¹ := by
  apply Subtype.ext
  simp [loop, mul_assoc]

-- Label an oriented edge by the closed path obtained by joining both its ends to the identity.
private def labels : (C) →ₗ[ℤ] Additive (Group.Abelianization π.ker) :=
  (edges B).constr ℤ fun p => Additive.ofMul (Group.Abelianization.of
    (loop ht p.1 (FreeGroup.of p.2)))

private lemma read_path (x : F) (g : G) :
    labels B ht (δ g • chain π B x) = Additive.ofMul (Group.Abelianization.of (loop ht g x)) := by
  induction x using FreeGroup.induction_on generalizing g with
  | one =>
    have h : loop ht g 1 = 1 := by ext; simp [loop]
    simp [chain_one, h]
  | of i =>
    rw [chain_of, ← edges_apply, labels, Module.Basis.constr_basis]
  | inv_of i ih =>
    rw [chain_inv, smul_neg, ← mul_smul, ← map_mul, map_neg, ih, loop_inv, map_inv]
    rfl
  | mul x y hx hy =>
    rw [chain_mul, smul_add, ← mul_smul, ← map_mul, map_add, hx, hy, loop_mul, map_mul]
    rfl

private lemma walk_kernel (h : Surjective π) : (walk π B).ker = ⁅π.ker, π.ker⁆ := by
  apply le_antisymm
  · intro x hx
    have he := MonoidHom.mem_ker.mp hx
    have hxπ : π x = 1 := by rw [← endpoint π B x, he]; rfl
    have hchain : chain π B x = 0 := by rw [chain, he]; rfl
    obtain ⟨s, hs, hs1⟩ := section_exists π h
    have hr := read_path B hs x 1
    rw [hchain, smul_zero, map_zero] at hr
    have hl : loop hs 1 x ∈ commutator π.ker := by
      rw [← Group.Abelianization.ker_of, MonoidHom.mem_ker]
      exact congrArg Additive.toMul hr.symm
    have hmap : (commutator π.ker).map π.ker.subtype = ⁅π.ker, π.ker⁆ := by
      rw [commutator_def, Subgroup.map_commutator, Subgroup.map_top, Subgroup.subtype_range]
    rw [← hmap]
    exact ⟨loop hs 1 x, hl, by simp [loop, hxπ, hs1]⟩
  · apply Subgroup.commutator_le.mpr
    intro x hx y hy
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    apply SemidirectProduct.ext
    · rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left, endpoint, endpoint,
        MonoidHom.mem_ker.mp hx, MonoidHom.mem_ker.mp hy, map_one]
      exact mul_comm _ _
    · simp [endpoint, MonoidHom.mem_ker.mp hx, MonoidHom.mem_ker.mp hy]

variable (π)

-- On the kernel the chain is additive. Its range consists of signed sums of loops.
private def closedChains : Additive π.ker →+ (C) where
  toFun x := chain π B x.toMul.val
  map_zero' := chain_one π B
  map_add' x y := by
    change chain π B (x.toMul.val * y.toMul.val) = _
    rw [chain_mul, MonoidHom.mem_ker.mp x.toMul.property, map_one, one_smul]

private lemma chain_loop (g : G) (x : F) :
    chain π B (loop ht g x).val =
      chain π B (t g) + δ g • chain π B x - chain π B (t (g * π x)) := by
  change chain π B (t g * x * (t (g * π x))⁻¹) = _
  rw [chain_mul, chain_mul, map_mul, ht, chain_inv, ht, smul_neg, ← mul_smul,
    ← map_mul, mul_inv_cancel, map_one, one_smul, sub_eq_add_neg]

variable (D : (Fin n → MonoidAlgebra ℤ G) →ₗ[MonoidAlgebra ℤ G] MonoidAlgebra ℤ G)
  (hD : ∀ i, D (B i) = MonoidAlgebra.of ℤ G (π (FreeGroup.of i)) - 1)

include hD in
private lemma boundary_chain (x : F) : D (chain π B x) = δ (π x) - 1 := by
  induction x using FreeGroup.induction_on with
  | one => rw [chain_one, map_zero, map_one, map_one, sub_self]
  | of i => rw [chain_of, hD]
  | inv_of i ih =>
    rw [chain_inv, map_neg, map_smul, ih, smul_eq_mul, mul_sub, ← map_mul,
      inv_mul_cancel, map_one, mul_one, map_inv π, neg_sub]
  | mul x y hx hy =>
    rw [chain_mul, map_add, map_smul, hx, hy, smul_eq_mul, mul_sub, mul_one, map_mul, map_mul]
    abel

-- The chain of the chosen lift of a vertex extends linearly to all vertex chains. On each
-- edge, subtracting this lift of the boundary leaves exactly the chain of the labelled loop.
include hD in
private lemma boundary_lift (h : Surjective π) (v : C) (g : G) (hv : D v = δ g - 1) :
    ∃ x : F, chain π B x = v ∧ π x = g := by
  obtain ⟨s, hs, hs1⟩ := section_exists π h
  let L := (MonoidAlgebra.basis G ℤ).constr ℤ fun y => chain π B (s y)
  have hL (y : G) : L (δ y) = chain π B (s y) :=
    (MonoidAlgebra.basis G ℤ).constr_basis ℤ (fun z => chain π B (s z)) y
  let Z := (closedChains π B).range
  have edge (y : G) (i : Fin n) : edges B (y, i) - L (D (edges B (y, i))) ∈ Z := by
    refine ⟨Additive.ofMul (loop hs y (FreeGroup.of i)), ?_⟩
    change chain π B (loop hs y (FreeGroup.of i)).val = _
    rw [chain_loop, chain_of, edges_apply, map_smul, hD, smul_eq_mul, mul_sub, mul_one,
      ← map_mul, map_sub, hL, hL]
    abel
  have all (u : C) : u - L (D u) ∈ Z := by
    have hu : u ∈ Submodule.span ℤ (Set.range (edges B)) := by
      rw [(edges B).span_eq]; trivial
    induction hu using Submodule.span_induction with
    | mem _ hx => obtain ⟨⟨y, i⟩, rfl⟩ := hx; exact edge y i
    | zero => simp
    | add x y _ _ hx hy =>
      rw [map_add, map_add, add_sub_add_comm]
      exact Z.add_mem hx hy
    | smul r x _ hx =>
      rw [map_zsmul, map_zsmul, ← smul_sub]
      exact Z.zsmul_mem hx r
  have h1 : L 1 = 0 := by simpa only [hs1, chain_one, map_one] using hL 1
  have hz := all v
  rw [hv, map_sub, hL, h1, sub_zero] at hz
  obtain ⟨k, hk⟩ := hz
  have hkπ := MonoidHom.mem_ker.mp k.toMul.property
  change chain π B k.toMul.val = v - chain π B (s g) at hk
  refine ⟨k.toMul.val * s g, ?_, by rw [map_mul, hkπ, one_mul, hs]⟩
  rw [chain_mul, hkπ, map_one, one_smul, hk, sub_add_cancel]

include hD in
private lemma walk_range (h : Surjective π) (p : P) :
    p ∈ (walk π B).range ↔ D p.left.toAdd = δ p.right - 1 := by
  constructor
  · rintro ⟨x, rfl⟩
    rw [endpoint]
    exact boundary_chain π B D hD x
  · intro hp
    obtain ⟨x, hx, hπ⟩ := boundary_lift π B D hD h p.left.toAdd p.right hp
    exact ⟨x, SemidirectProduct.ext (congrArg ofAdd hx) ((endpoint π B x).trans hπ)⟩

private def toRange (h : Surjective π) : F ⧸ ⁅π.ker, π.ker⁆ ≃* (walk π B).range :=
  (QuotientGroup.quotientMulEquivOfEq (walk_kernel B h).symm).trans
    (QuotientGroup.quotientKerEquivRange (walk π B))

private lemma toRange_right (h : Surjective π) (x : F) :
    (toRange π B h (QuotientGroup.mk x)).val.right = π x := by
  rw [toRange, MulEquiv.trans_apply, QuotientGroup.quotientMulEquivOfEq_mk]
  exact endpoint π B x

/-- For two free presentations of `G` of the same finite rank, suppose one left-linear map
on the free integral group-ring module sends the respective bases to the two lists of generator
images minus one. Then the quotients by the derived subgroups of the kernels are isomorphic
over `G`. -/
public theorem equiv_of_common_boundary (ρ : F →* G) (B' : Module.Basis (Fin n) A C)
    (hπ : Surjective π) (hρ : Surjective ρ) (D : (C) →ₗ[A] A)
    (h₁ : ∀ i, D (B i) = δ (π (FreeGroup.of i)) - 1)
    (h₂ : ∀ i, D (B' i) = δ (ρ (FreeGroup.of i)) - 1) :
    ∃ θ : F ⧸ ⁅π.ker, π.ker⁆ ≃* F ⧸ ⁅ρ.ker, ρ.ker⁆,
      ∀ x y : F, θ (QuotientGroup.mk x) = QuotientGroup.mk y → π x = ρ y := by
  have heq : (walk π B).range = (walk ρ B').range := by
    ext p : 1
    rw [walk_range π B D h₁ hπ, walk_range ρ B' D h₂ hρ]
  let e := (toRange π B hπ).trans (MulEquiv.subgroupCongr heq)
  refine ⟨e.trans (toRange ρ B' hρ).symm, ?_⟩
  intro x y hxy
  have hy := (toRange ρ B' hρ).symm_apply_eq.mp hxy
  rw [← toRange_right π B hπ x, ← toRange_right ρ B' hρ y]
  exact congrArg (fun z : (walk ρ B').range => z.val.right) hy

end MathlibExt.GroupTheory.RelationCover
