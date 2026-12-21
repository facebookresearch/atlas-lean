/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Algebra.Group.Subgroup.Pointwise

/-!
# Conjugate representation on a conjugate subgroup

For a subgroup `H` of a group `G`, a representation `ρ` of `H` on an `R`-module `V` and
`g : G`, the conjugate representation `ᵍV` of the conjugate subgroup `gHg⁻¹ = MulAut.conj g • H`
has the same underlying module, and `x ∈ gHg⁻¹` acts by `ρ (g⁻¹ x g)`.
-/

@[expose] public section

namespace MathlibExt.RepresentationTheory.ConjugateRepresentation

open scoped Pointwise

variable {R G V : Type*} [Semiring R] [Group G] [AddCommMonoid V] [Module R V]

/-- **Conjugate representation on a conjugate subgroup.** Let $H$ be a subgroup of a group $G$,
let $\rho$ be a representation of $H$ on a module $V$ over a semiring $R$, and fix $g \in G$.
The conjugate representation ${}^g V$ of the conjugate subgroup $gHg^{-1}$ has the same
underlying $R$-module as $V$, and an element $x \in gHg^{-1}$ acts on it by $\rho(g^{-1} x g)$.

Source: [P. Webb, *A Course in Finite Group Representation Theory* (§5.2, p. 76; §5.1,
p. 75)][webb2016course]. The source takes $G$ finite and $R$ a commutative ring with identity,
and fixes the convention ${}^g H = gHg^{-1}$ in §5.1. -/
noncomputable def conjRepresentation (H : Subgroup G) (ρ : Representation R H V) (g : G) :
    Representation R (MulAut.conj g • H : Subgroup G) V :=
  ρ.comp (Subgroup.equivSMul (MulAut.conj g) H).symm.toMonoidHom

-- The conjugate `g h g⁻¹` of `h ∈ H` lies in `gHg⁻¹`.
theorem conj_mem (H : Subgroup G) (g h : G) (hh : h ∈ H) :
    g * h * g⁻¹ ∈ (MulAut.conj g • H : Subgroup G) :=
  Subgroup.smul_mem_pointwise_smul h (MulAut.conj g) H hh

-- The element `g⁻¹ x g` of `H` for `x` in the conjugate subgroup `gHg⁻¹`.
theorem conj_inv_mul_mem (H : Subgroup G) (g : G) (x : (MulAut.conj g • H : Subgroup G)) :
    g⁻¹ * (x : G) * g ∈ H := by
  have hx := x.2
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hx
  simpa [MulAut.smul_def, MulAut.conj_apply, mul_assoc] using hx

-- The action of `x ∈ gHg⁻¹` on the conjugate representation is that of `g⁻¹ x g ∈ H`.
theorem conjRepresentation_apply (H : Subgroup G) (ρ : Representation R H V) (g : G)
    (x : (MulAut.conj g • H : Subgroup G)) :
    conjRepresentation H ρ g x = ρ ⟨g⁻¹ * (x : G) * g, conj_inv_mul_mem H g x⟩ := by
  unfold conjRepresentation
  simp only [MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom]
  congr 1

end MathlibExt.RepresentationTheory.ConjugateRepresentation
