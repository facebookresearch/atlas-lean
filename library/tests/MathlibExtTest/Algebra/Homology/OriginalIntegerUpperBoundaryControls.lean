/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Homology.OriginalUpperTriangularSplitBoundary
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public meta import Lean.Elab.Tactic.Omega
public import Mathlib.Tactic.NormNum

/-!
# Genuine integer nonzero upper-triangular native boundary

The native split rows Z → Z⊞Z → Z carry an original upper-triangular
diagram with diagonal zero and off-diagonal multiplication by three.
The constructed kernel-to-cokernel boundary has scalar-three original
readout. It is nonzero and not surjective, with no desired boundary Iso
or weakened original coefficient predicate.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace OriginalIntegerUpperBoundaryControls

/-- **Original integer-module coefficient.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero and $Z=\mathbb Z$.
The original split rows are $Z\to Z\boxplus Z\to Z$, and their actual coefficient diagram
has diagonal zero and off-diagonal $b=3\cdot1_Z$.
Native zero-arrow kernel/cokernel Isos give the actual boundary's original reader $Z\to Z$.

In $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero, let $Z=\mathbb Z$.

Source: derived here.
-/
def Z : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ

/-- **Original nonzero off-diagonal multiplication by three.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero and $Z=\mathbb Z$.
The original split rows are $Z\to Z\boxplus Z\to Z$, and their actual coefficient diagram
has diagonal zero and off-diagonal $b=3\cdot1_Z$.
Native zero-arrow kernel/cokernel Isos give the actual boundary's original reader $Z\to Z$.

For $Z$ as above, put $b=3\cdot1_Z$.

Source: derived here.
-/
def b : Z ⟶ Z := (3 : ℕ) • 𝟙 Z

/-- **Actual original upper-triangular native boundary.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero and $Z=\mathbb Z$.
The original split rows are $Z\to Z\boxplus Z\to Z$, and their actual coefficient diagram
has diagonal zero and off-diagonal $b=3\cdot1_Z$.
Native zero-arrow kernel/cokernel Isos give the actual boundary's original reader $Z\to Z$.

The original native split biproduct rows and coefficient diagram $(0,b,0)$ give
$\partial:\operatorname{ker}(0:Z\to Z)\to\operatorname{coker}(0:Z\to Z)$.

Source: derived here.
-/
def boundary : kernel (0 : Z ⟶ Z) ⟶ cokernel (0 : Z ⟶ Z) :=
  originalDoubleKernelCokernelBoundary (originalUpperTriangularRowMap (0 : Z ⟶ Z) b 0)
    (ShortComplex.Splitting.ofHasBinaryBiproduct Z Z).shortExact
    (ShortComplex.Splitting.ofHasBinaryBiproduct Z Z).shortExact

/-- **The actual original integer boundary has its raw scalar-three quotient formula.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero and $Z=\mathbb Z$.
The original split rows are $Z\to Z\boxplus Z\to Z$, and their actual coefficient diagram
has diagonal zero and off-diagonal $b=3\cdot1_Z$.
Native zero-arrow kernel/cokernel Isos give the actual boundary's original reader $Z\to Z$.

The native upper-triangular formula gives $\partial=\iota_0;b;\pi_0$ on the actual
chosen original kernel and cokernel objects.

Source: derived here.
-/
theorem boundary_formula :
    boundary = kernel.ι (0 : Z ⟶ Z) ≫ b ≫ cokernel.π (0 : Z ⟶ Z) :=
  originalUpperTriangularBoundary_formula 0 b 0

/-- **Actual original integer-module readout of the boundary.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero and $Z=\mathbb Z$.
The original split rows are $Z\to Z\boxplus Z\to Z$, and their actual coefficient diagram
has diagonal zero and off-diagonal $b=3\cdot1_Z$.
Native zero-arrow kernel/cokernel Isos give the actual boundary's original reader $Z\to Z$.

The native zero-arrow kernel/cokernel Isos read the actual boundary as a map $Z\to Z$.

Source: derived here.
-/
def reader : Z ⟶ Z := kernelZeroIsoSource.inv ≫ boundary ≫ cokernelZeroIsoTarget.hom

/-- **The actual original integer readout is multiplication by three.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero and $Z=\mathbb Z$.
The original split rows are $Z\to Z\boxplus Z\to Z$, and their actual coefficient diagram
has diagonal zero and off-diagonal $b=3\cdot1_Z$.
Native zero-arrow kernel/cokernel Isos give the actual boundary's original reader $Z\to Z$.

The actual native reader equals $b=3\cdot1_Z$.

Source: derived here.
-/
theorem reader_three : reader = b := by
  rw [reader, boundary_formula, ← kernelZeroIsoSource_hom, ← cokernelZeroIsoTarget_inv]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- **The actual original integer boundary readout is nonzero.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero and $Z=\mathbb Z$.
The original split rows are $Z\to Z\boxplus Z\to Z$, and their actual coefficient diagram
has diagonal zero and off-diagonal $b=3\cdot1_Z$.
Native zero-arrow kernel/cokernel Isos give the actual boundary's original reader $Z\to Z$.

Its value at the genuine integer $1$ is $3\ne0$.

Source: derived here.
-/
theorem reader_nonzero : reader ≠ 0 := by
  rw [reader_three]
  intro h
  have hx := congrArg (fun f => f.hom (1 : ℤ)) h
  norm_num [b, ModuleCat.hom_nsmul, ModuleCat.hom_id, ModuleCat.hom_zero] at hx

/-- **The actual original integer readout is injective.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero and $Z=\mathbb Z$.
The original split rows are $Z\to Z\boxplus Z\to Z$, and their actual coefficient diagram
has diagonal zero and off-diagonal $b=3\cdot1_Z$.
Native zero-arrow kernel/cokernel Isos give the actual boundary's original reader $Z\to Z$.

Multiplication by three is injective on the original integer module, by integer cancellation.

Source: derived here.
-/
theorem reader_injective : Function.Injective reader.hom := by
  rw [reader_three]
  intro x y h
  simp only [b, ModuleCat.hom_nsmul, ModuleCat.hom_id, LinearMap.nsmul_apply,
    LinearMap.id_apply, nsmul_eq_mul] at h
  omega

/-- **The actual original integer readout is not surjective.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero and $Z=\mathbb Z$.
The original split rows are $Z\to Z\boxplus Z\to Z$, and their actual coefficient diagram
has diagonal zero and off-diagonal $b=3\cdot1_Z$.
Native zero-arrow kernel/cokernel Isos give the actual boundary's original reader $Z\to Z$.

No original integer maps to $1$ under multiplication by three.

Source: derived here.
-/
theorem reader_not_surjective : ¬ Function.Surjective reader.hom := by
  rw [reader_three]
  intro h
  obtain ⟨x, hx⟩ := h (1 : ℤ)
  simp only [b, ModuleCat.hom_nsmul, ModuleCat.hom_id, LinearMap.nsmul_apply,
    LinearMap.id_apply, nsmul_eq_mul] at hx
  omega

/-- **The actual native original integer boundary is nonzero.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero and $Z=\mathbb Z$.
The original split rows are $Z\to Z\boxplus Z\to Z$, and their actual coefficient diagram
has diagonal zero and off-diagonal $b=3\cdot1_Z$.
Native zero-arrow kernel/cokernel Isos give the actual boundary's original reader $Z\to Z$.

Its actual scalar-three original reader is nonzero, so $\partial\ne0$.

Source: derived here.
-/
theorem boundary_nonzero : boundary ≠ 0 := by
  intro h
  apply reader_nonzero
  simp only [reader, h, comp_zero, zero_comp]

/-- **The actual native original integer boundary is not surjective.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero and $Z=\mathbb Z$.
The original split rows are $Z\to Z\boxplus Z\to Z$, and their actual coefficient diagram
has diagonal zero and off-diagonal $b=3\cdot1_Z$.
Native zero-arrow kernel/cokernel Isos give the actual boundary's original reader $Z\to Z$.

Both zero-arrow native Isos are bijective, so a surjective actual boundary would
make the original scalar-three reader surjective, contradicting its integer obstruction.

Source: derived here.
-/
theorem boundary_not_surjective : ¬ Function.Surjective boundary.hom := by
  intro h
  apply reader_not_surjective
  let eK : kernel (0 : Z ⟶ Z) ≅ Z := kernelZeroIsoSource
  let eL : cokernel (0 : Z ⟶ Z) ≅ Z := cokernelZeroIsoTarget
  change Function.Surjective (fun x => eL.hom.hom (boundary.hom (eK.inv.hom x)))
  exact eL.toLinearEquiv.surjective.comp (h.comp eK.symm.toLinearEquiv.surjective)

/-- **The actual native original integer boundary is not an Iso.**
Local data: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero and $Z=\mathbb Z$.
The original split rows are $Z\to Z\boxplus Z\to Z$, and their actual coefficient diagram
has diagonal zero and off-diagonal $b=3\cdot1_Z$.
Native zero-arrow kernel/cokernel Isos give the actual boundary's original reader $Z\to Z$.

The proved original nonsurjectivity prevents the actual boundary from being an Iso.

Source: derived here.
-/
theorem boundary_not_isIso : ¬ IsIso boundary := by
  intro h
  letI : IsIso boundary := h
  exact boundary_not_surjective (asIso boundary).toLinearEquiv.surjective

end OriginalIntegerUpperBoundaryControls
