/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.OperatorFamilySelectionQuotientLayers
public import Mathlib.Data.Fin.VecNotation
public meta import Mathlib.Tactic.FinCases

/-!
# Actual mixed-family quotient obstruction from forgetting one operator equation

Over ℤ, take M=ℤ² with source operators id_M and the projection onto the first
coordinate. The source common kernel is zero. Select only the projection as
the target family, whose common kernel contains the nonzero second generator.
The actual identity coefficient map intertwines the selected operator, but its
native quotient map kills a nonzero original class. This demonstrates the
necessity of selector-surjectivity or exact kernel-preimage reflection.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.MixedOperatorFamilyLayer

open MathlibExt.RelationKernelLattice

/-- **The original coefficient module has two integral coordinates.**
Let M=Fin2→ℤ with its native ℤ-module structure. All source and target
operator families in this client act on this same original carrier.

Source: derived here.
-/
abbrev M := Fin 2 → ℤ

/-- **The actual projection keeps the first coordinate and kills the second.**
For original x:M, p(x)=(x₀,0). This is a native linear map over ℤ,
with no assumption that its kernel is a prescribed expected submodule.

Source: derived here.
-/
def p : Module.End ℤ M where
  toFun x := ![x 0, 0]
  map_add' x y := by funext i; fin_cases i <;> rfl
  map_smul' r x := by funext i; fin_cases i <;> simp

/-- **The original two-operator family includes its identity and actual projection.**
Let a₀=id_M,a₁=p on M=ℤ². Their actual common kernel is zero because
membership includes the identity kernel; no expected common-kernel conclusion is supplied.

Source: derived here.
-/
def a : Fin 2 → Module.End ℤ M := ![1, p]

/-- **The selected target family consists of the same actual first-coordinate projection.**
For the singleton index Unit, b(*)=p. The selector r(*)=1 omits the
original identity operator, so it need not retain every original source equation.

Source: derived here.
-/
def b : Unit → Module.End ℤ M := fun _ => p

/-- **The actual family selector forgets the original identity equation.**
Let r:Unit→Fin2 be constantly 1. The target projection is a_{r(*)},
so the original identity coefficient map has its actual family intertwining square.

Source: derived here.
-/
def r : Unit → Fin 2 := fun _ => 1

/-- **The original identity coefficient map satisfies the selected operator square.**
For each target index, id_M∘a_{r(*)}=b_*∘id_M. This actual square
preserves common-kernel containment while not implying that every source equation is kept.

Source: derived here.
-/
theorem selected_identity_square (k : Unit) :
    (LinearMap.id : M →ₗ[ℤ] M).comp (a (r k)) = (b k).comp LinearMap.id := by
  rw [LinearMap.id_comp, LinearMap.comp_id]
  rfl

/-- **The actual original second generator is nonzero.**
Let x=(0,1)∈M=ℤ². Its second coordinate is one, so x≠0 in the
same original coefficient carrier used by both operator families.

Source: derived here.
-/
def x : M := ![0,1]

/-- **The original two-operator common kernel excludes the actual second generator.**
For a=(id_M,p), x∈⋂ker a would force id_M(x)=0. The original second
coordinate one contradicts this, so x is outside the actual source common kernel.

Source: derived here.
-/
theorem x_not_source_kernel : x ∉ (⨅ j, (a j).ker) := by
  intro hx
  rw [Submodule.mem_iInf] at hx
  have h0 : x = 0 := hx 0
  have h1 := congrFun h0 (1 : Fin 2)
  norm_num [x] at h1

/-- **The selected target projection kills the same actual second generator.**
For b(*)=p, the original x=(0,1) has p(x)=0, so x belongs to the
actual target common kernel. This is a direct value calculation, not a supplied kernel model.

Source: derived here.
-/
theorem x_mem_target_kernel : x ∈ (⨅ k, (b k).ker) := by
  rw [Submodule.mem_iInf]
  intro k
  change p x = 0
  funext i
  fin_cases i <;> rfl

/-- **The actual selected-family quotient map kills a nonzero original source class.**
For a,b,r,id_M and the actual selected square, native mapQ sends [x] to zero
because x is in the target common kernel, while [x] is nonzero because x is
outside the source common kernel. This is a genuine failure of quotient reflection.

Source: derived here.
-/
theorem selected_family_native_quotient_obstruction :
    (Submodule.Quotient.mk x : M ⧸ (⨅ j, (a j).ker)) ≠ 0 ∧
      Submodule.mapQ (⨅ j, (a j).ker) (⨅ k, (b k).ker) LinearMap.id
        (familyIntertwiner_kernel_containment a b r LinearMap.id selected_identity_square)
        (Submodule.Quotient.mk x) = 0 := by
  refine ⟨?_, ?_⟩
  · intro hz
    exact x_not_source_kernel (Submodule.Quotient.eq_zero_iff_mem.mp hz)
  · exact Submodule.Quotient.eq_zero_iff_mem.mpr x_mem_target_kernel

/-- **The actual selector is not surjective, as required by the reflection counterexample.**
For r(*)=1, no target index maps to the source identity index zero. This
checks the precise failed structural hypothesis in family reflection, without
a vague nonfaithful coefficient assumption or an expected outcome premise.

Source: derived here.
-/
theorem selector_not_surjective : ¬ Function.Surjective r := by
  intro h
  obtain ⟨k, hk⟩ := h 0
  have he : (1 : Fin 2) = 0 := hk
  exact (by decide : (1 : Fin 2) ≠ 0) he

end MathlibExtTest.MixedOperatorFamilyLayer
