/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.TensorPower.Cons
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# Exactness of contraction on tensor powers

Suppose a linear form on a free module has image an ideal and
kernel the multiples of the module by that ideal. On tensor powers
of positive degree, contraction of the first factor then has kernel
equal to the image of the next contraction. Both are the multiples
by the same ideal.
-/

@[expose] public noncomputable section

open TensorProduct

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N]
  [Module R M] [Module R N]

/-- Tensoring the inclusion of the multiples of a module by an
ideal has image the multiples of the tensor product by that ideal. -/
theorem Submodule.range_rTensor_smul_top (I : Ideal R) :
    LinearMap.range ((I • (⊤ : Submodule R M)).subtype.rTensor N) =
      I • (⊤ : Submodule R (M ⊗[R] N)) := by
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    induction z using TensorProduct.inductionOn with
    | add _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | tmul a b =>
      rw [LinearMap.rTensor_tmul, Submodule.subtype_apply]
      refine Submodule.smul_induction_on (p := fun z => z ⊗ₜ[R] b ∈
        I • (⊤ : Submodule R (M ⊗[R] N))) a.property ?_ ?_
      · intro r hr x _
        rw [← smul_tmul']
        exact Submodule.smul_mem_smul hr Submodule.mem_top
      · intro _ _ hx hy
        rw [add_tmul]; exact add_mem hx hy
  · refine Submodule.smul_le.mpr fun r hr z _ => ?_
    induction z using TensorProduct.inductionOn with
    | add _ _ hx hy => rw [smul_add]; exact add_mem (hx Submodule.mem_top) (hy Submodule.mem_top)
    | tmul a b =>
      exact ⟨(⟨r • a, Submodule.smul_mem_smul hr Submodule.mem_top⟩ :
        ↥(I • (⊤ : Submodule R M))) ⊗ₜ[R] b, by
          rw [LinearMap.rTensor_tmul]
          exact (smul_tmul' ..).symm⟩

/-- **Image of an ideal multiple after tensoring.** Let $R$ be a commutative ring with identity,
$J$ an ideal of $R$, and $M$ and $N$ any $R$-modules. For an $R$-module $X$ let $JX$ be the
submodule of the finite sums of products $jx$ with $j \in J$ and $x \in X$. For the inclusion
$i : JM \to M$, the image of $\mathrm{id} \otimes i : N \otimes_R JM \to N \otimes_R M$ is
$J(N \otimes_R M)$. A special case is the $I$-adic completion $N = \widehat R$ of $R$ for an
ideal $I$ of $R$.

See also Allen Altman and Steven Kleiman, A Term of Commutative Algebra, Worldwide Center of
Mathematics, 1 September 2013 (not read; unverified).
This formalization makes no claim of independence or priority. -/
theorem Submodule.range_lTensor_smul_top (J : Ideal R) :
    LinearMap.range ((J • (⊤ : Submodule R M)).subtype.lTensor N) =
      J • (⊤ : Submodule R (N ⊗[R] M)) := by
  rw [← LinearMap.comm_comp_rTensor_comp_comm_eq, LinearMap.range_comp,
    LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _), range_rTensor_smul_top,
    map_smul'', map_top, LinearEquiv.range]

namespace TensorPower

open PiTensorProduct

variable (l : M →ₗ[R] R) (n : ℕ)

/-- Apply a linear form to the first tensor factor, splitting
it off via `TensorPower.consEquiv`. -/
def contract : TensorPower R (n + 1) M →ₗ[R] TensorPower R n M :=
  (TensorProduct.lid R _).toLinearMap ∘ₗ l.rTensor _ ∘ₗ (consEquiv R M n).symm.toLinearMap

/-- The value of contraction on pure tensors, by
`TensorPower.consEquiv_symm_tprod`. -/
theorem contract_tprod (a : Fin (n + 1) → M) :
    contract l n (tprod R a) = l (a 0) • tprod R (Fin.tail a) := by
  simp only [contract, LinearMap.comp_apply, LinearEquiv.coe_coe, consEquiv_symm_tprod,
    LinearMap.rTensor_tmul, lid_tmul]

/-- The image of contraction is the multiples by the image ideal,
using `LinearMap.rTensor_range` and `Submodule.map_range_rTensor_subtype_lid`. -/
theorem range_contract :
    LinearMap.range (contract l n) = LinearMap.range l • ⊤ := by
  rw [contract, LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range,
    Submodule.map_top, LinearMap.rTensor_range, Submodule.map_range_rTensor_subtype_lid]

/-- On a free module where the kernel of the linear form is
precisely the multiples by its image ideal, the kernel of each
contraction is also the multiples by this ideal. Apply
`Module.Flat.rTensor_exact` using `Basis.piTensorProduct`. -/
theorem ker_contract [Module.Free R M]
    (h : LinearMap.ker l = LinearMap.range l • ⊤) :
    LinearMap.ker (contract l n) = LinearMap.range l • ⊤ := by
  have : Module.Free R (TensorPower R n M) :=
    Module.Free.of_basis
      (Basis.piTensorProduct fun _ : Fin n => Module.Free.chooseBasis R M)
  have he : Function.Exact (LinearMap.ker l).subtype l :=
    LinearMap.exact_iff.mpr (Submodule.range_subtype _).symm
  have hh := LinearMap.exact_iff.mp (Module.Flat.rTensor_exact (TensorPower R n M) he)
  rw [contract, LinearEquiv.ker_comp, LinearMap.ker_comp, hh, h,
    Submodule.range_rTensor_smul_top, Submodule.comap_equiv_eq_map_symm,
    Submodule.map_smul'', Submodule.map_top, LinearEquiv.range]

end TensorPower
