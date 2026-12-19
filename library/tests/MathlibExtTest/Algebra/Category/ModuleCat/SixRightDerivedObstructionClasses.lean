/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.DualRightDerivedOneObstructionSequence
public import MathlibExtTest.Algebra.Category.ModuleCat.CoextensionSixMappedHomologyDefect
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.CategoryTheory.Adjunction.Opposites

/-!
# Actual first-derived obstruction classes for the integer-to-mod-six ring map

Keep the original ring map \(\mathbb Z\to R=\mathbb Z/6\) and the original
integer short exact sequence
\(\mathbb Z\xrightarrow6\mathbb Z\xrightarrow qR\).
Native coextension \(G(X)=\operatorname{Hom}_{\mathbb Z}(R,X)\) sends \(q\)
to zero. Its original native connecting map \(G(R)\to R^1G(\mathbb Z)\)
is monic. The actual identity element produces a nonzero class with the
mod-six annihilator and the original scalar-two and scalar-three actions.

Native scalar extension \(F(X)=R\otimes_{\mathbb Z}X\) sends \(6\) to zero
on the module containing \(1\otimes1\ne0\). The dual first-derived obstruction
projection is epic onto this actual nonzero kernel, and hence has a genuine
nonzero derived preimage. Its derived object is stated in the exact opposite
native model. All native derived-category and resolution contexts are explicit.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct ChangeOfRings
open MathlibExtTest.NonflatSixMappedHomologyDefect

namespace MathlibExtTest.SixRightDerivedObstructionClasses

/-- **The original integer-module category.** Its module carriers lie in
the smallest universe and its coefficient ring is \(\mathbb Z\).

Source: derived here. -/
abbrev C := ModuleCat.{0} ℤ

/-- **The original mod-six target category.** Its module carriers lie in
the smallest universe and its coefficient ring is \(R=\mathbb Z/6\).

Source: derived here. -/
abbrev D := ModuleCat.{0} R

/-- **The actual left-exact coextension coefficient functor.** This is the
original native \(\operatorname{Hom}_{\mathbb Z}(R,-)\) functor for the displayed ring map.

Source: derived here. -/
abbrev Γ := MathlibExtTest.CoextensionSixMappedHomologyDefect.G

/-- **The original integer quotient to the coefficient module.** The map
\(q:\mathbb Z\to A\) is the same original quotient in the coextension client.

Source: derived here. -/
abbrev q := MathlibExtTest.CoextensionSixMappedHomologyDefect.quotient

private theorem six_quotient_zero : six ≫ q = 0 := by
  ext x
  change (((6 : ℕ) • (x : ℤ)) : ℤ) • (1 : A) = 0
  rw [nsmul_eq_mul, ModuleCat.restrictScalars.smul_def]
  change ringMap ((6 : ℤ) * x) * (1 : R) = 0
  rw [map_mul, show ringMap (6 : ℤ) = 0 by decide, zero_mul, zero_mul]

/-- **The same original integer short exact sequence.** Its objects are
\(M=\mathbb Z,M,A\), and its original maps are multiplication by six and the
integer quotient \(q\) to the native restricted coefficient ring.

Source: derived here. -/
def originalSequence : ShortComplex C :=
  ShortComplex.mk six q (by exact six_quotient_zero)

private theorem originalSequence_exact : originalSequence.Exact := by
  apply originalSequence.moduleCat_exact_iff.mpr
  intro x hx
  change (x : ℤ) • (1 : A) = 0 at hx
  rw [ModuleCat.restrictScalars.smul_def] at hx
  change (x : R) * 1 = 0 at hx
  rw [mul_one] at hx
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd x 6).mp hx
  obtain ⟨n, hn⟩ := hd
  refine ⟨n, ?_⟩
  change (6 : ℕ) • (n : ℤ) = x
  rw [nsmul_eq_mul]
  exact hn.symm

/-- **The original sequence is genuinely short exact.** Integer
multiplication by six is monic, the original quotient is epic, and its kernel
is the actual image of multiplication by six.

Source: derived here. -/
theorem originalSequence_shortExact : originalSequence.ShortExact :=
  ShortComplex.ShortExact.mk' originalSequence_exact source_six_mono
    MathlibExtTest.CoextensionSixMappedHomologyDefect.original_quotient_epi

local instance coextension_additive : Γ.Additive := by
  constructor
  intro X Y f g
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  change (f.hom + g.hom).comp φ = f.hom.comp φ + g.hom.comp φ
  exact LinearMap.add_comp _ _ _

local instance coextension_preservesFiniteLimits : PreservesFiniteLimits Γ := by
  letI : Γ.IsRightAdjoint := (ModuleCat.restrictCoextendScalarsAdj ringMap).isRightAdjoint
  infer_instance

variable [HasInjectiveResolutions C] [EnoughInjectives C]
  [HasDerivedCategory C] [HasDerivedCategory D]

/-- **The actual original coextension connecting map.** For the same
short exact sequence, the native degree-zero-to-one connecting map is
\(\delta:G(A)\to R^1G(M)\).

Source: derived here. -/
abbrev connecting : Γ.obj A ⟶ (Γ.rightDerived 1).obj M :=
  Γ.nativeRightDerivedZeroConnecting originalSequence originalSequence_shortExact

/-- **The actual coextension connecting map is monic.** Its original
mapped quotient is zero, so the native cokernel projection is an isomorphism.
The existing original obstruction inclusion is monic.

Source: derived here. -/
instance connecting_mono : Mono connecting := by
  rw [connecting, ← Γ.rightDerivedOneObstructionInclusion_projection
    originalSequence originalSequence_shortExact]
  letI : IsIso (cokernel.π (Γ.map originalSequence.g)) := by
    change IsIso (cokernel.π (Γ.map q))
    rw [MathlibExtTest.CoextensionSixMappedHomologyDefect.mapped_quotient_zero]
    infer_instance
  infer_instance

/-- **The actual first-derived identity class.** The original identity
integer map of \(A\) is an actual element of \(G(A)\); its image under
the original native connecting map is a class in \(R^1G(M)\).

Source: derived here. -/
def identityClass : (Γ.rightDerived 1).obj M :=
  connecting.hom MathlibExtTest.CoextensionSixMappedHomologyDefect.identityElement

/-- **The actual first-derived identity class is nonzero.** The native
connecting map is monic and its original identity element is nonzero.

Source: derived here. -/
theorem identityClass_ne_zero : identityClass ≠ 0 := by
  intro h
  have hi : Function.Injective connecting := (ModuleCat.mono_iff_injective _).mp inferInstance
  apply MathlibExtTest.CoextensionSixMappedHomologyDefect.identityElement_ne_zero
  apply hi
  simpa only [map_zero] using h

private theorem scalarClass_zero_iff_cast_zero (n : ℕ) :
    n • identityClass = 0 ↔ (n : R) = 0 := by
  have hi : Function.Injective connecting := (ModuleCat.mono_iff_injective _).mp inferInstance
  constructor
  · intro h
    have he : n • MathlibExtTest.CoextensionSixMappedHomologyDefect.identityElement = 0 := by
      apply hi
      rw [map_nsmul, map_zero]
      exact h
    have hv := congrArg (fun φ : Γ.obj A => φ (1 : R)) he
    change n • (1 : R) = 0 at hv
    rw [nsmul_eq_mul, mul_one] at hv
    exact hv
  · intro h
    rw [← Nat.cast_smul_eq_nsmul (R := R), h, zero_smul]

/-- **The actual identity class has the mod-six annihilator.** For each
\(n\in\mathbb N\), \(n\) kills the original first-derived class exactly when
\(6\) divides \(n\) as an integer. This retains the original native class.

Source: derived here. -/
theorem identityClass_annihilator (n : ℕ) :
    n • identityClass = 0 ↔ (6 : ℤ) ∣ (n : ℤ) :=
  (scalarClass_zero_iff_cast_zero n).trans
    (by simpa only [Int.cast_natCast] using ZMod.intCast_zmod_eq_zero_iff_dvd (n : ℤ) 6)

/-- **Both original nonidentity scalar cases remain nonzero on the derived class.**
Scalar two and scalar three do not kill the original identity connecting class.
Scalar six kills it in the actual coefficient module.

Source: derived here. -/
theorem identityClass_scalar_two_three_six :
    (2 : ℕ) • identityClass ≠ 0 ∧ (3 : ℕ) • identityClass ≠ 0 ∧
      (6 : ℕ) • identityClass = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · exact fun h => (by decide : (2 : R) ≠ 0) ((scalarClass_zero_iff_cast_zero 2).mp h)
  · exact fun h => (by decide : (3 : R) ≠ 0) ((scalarClass_zero_iff_cast_zero 3).mp h)
  · exact (scalarClass_zero_iff_cast_zero 6).mpr (by decide)

/-- **The original natural scalar coefficient transformation.** For
\(n\in\mathbb N\), multiplication by \(n\) is the original endomorphism
\(n\cdot1_G:G\to G\), with its actual module-category components.

Source: derived here. -/
abbrev scalarCoefficient (n : ℕ) : Γ ⟶ Γ := n • 𝟙 Γ

/-- **The actual first-derived coefficient component acts by the original scalar.**
The native degree-one component of \(R^1(n\cdot1_G)\) sends the original
identity class to \(n\) times that class. The original connecting square proves
the action, without assuming a derived scalar normalization.

Source: derived here. -/
theorem identityClass_coefficient_action (n : ℕ) :
    ((NatTrans.rightDerived (scalarCoefficient n) 1).app M).hom identityClass =
      n • identityClass := by
  have h := Functor.rightDerivedOneObstruction_connecting_coefficient
    (scalarCoefficient n) originalSequence originalSequence_shortExact
  have hv := congrArg
    (fun k : Γ.obj A ⟶ (Γ.rightDerived 1).obj M =>
      k.hom MathlibExtTest.CoextensionSixMappedHomologyDefect.identityElement) h
  change ((NatTrans.rightDerived (scalarCoefficient n) 1).app M).hom identityClass =
    connecting.hom (n • MathlibExtTest.CoextensionSixMappedHomologyDefect.identityElement) at hv
  rw [map_nsmul] at hv
  exact hv

/-- **The actual derived scalar-two and scalar-three components do not kill the class.**
Both original natural coefficient transformations act nontrivially on the
actual nonzero first-derived connecting class.

Source: derived here. -/
theorem identityClass_derived_two_three_actions :
    ((NatTrans.rightDerived (scalarCoefficient 2) 1).app M).hom identityClass ≠ 0 ∧
      ((NatTrans.rightDerived (scalarCoefficient 3) 1).app M).hom identityClass ≠ 0 := by
  rw [identityClass_coefficient_action, identityClass_coefficient_action]
  exact ⟨identityClass_scalar_two_three_six.1, identityClass_scalar_two_three_six.2.1⟩

local instance extension_additive : F.Additive := by
  constructor
  intro X Y f g
  apply ModuleCat.ExtendScalars.hom_ext (f := ringMap)
  intro x
  rw [ModuleCat.ExtendScalars.map_tmul]
  change (1 : R) ⊗ₜ[ℤ,ringMap] (f.hom x + g.hom x) =
    (F.map f).hom ((1 : R) ⊗ₜ[ℤ,ringMap] x) +
      (F.map g).hom ((1 : R) ⊗ₜ[ℤ,ringMap] x)
  rw [ModuleCat.ExtendScalars.map_tmul, ModuleCat.ExtendScalars.map_tmul,
    TensorProduct.tmul_add]

local instance extension_preservesFiniteColimits : PreservesFiniteColimits F := by
  letI : F.IsLeftAdjoint := (ModuleCat.extendRestrictScalarsAdj ringMap).isLeftAdjoint
  infer_instance

local instance extension_op_preservesFiniteLimits : PreservesFiniteLimits F.op := by
  letI : F.op.IsRightAdjoint := (ModuleCat.extendRestrictScalarsAdj ringMap).op.isRightAdjoint
  infer_instance

variable [HasInjectiveResolutions Cᵒᵖ] [EnoughInjectives Cᵒᵖ]
  [HasDerivedCategory Cᵒᵖ] [HasDerivedCategory Dᵒᵖ]

def kernelTensor : kernel (F.map six) := by
  letI : IsIso (kernel.ι (F.map six)) := by rw [mapped_six_zero]; infer_instance
  exact (asIso (kernel.ι (F.map six))).inv.hom unitTensor

private theorem kernelTensor_projection : (kernel.ι (F.map six)).hom kernelTensor = unitTensor := by
  letI : IsIso (kernel.ι (F.map six)) := by rw [mapped_six_zero]; infer_instance
  change ((asIso (kernel.ι (F.map six))).inv ≫ (asIso (kernel.ι (F.map six))).hom).hom
    unitTensor = unitTensor
  rw [Iso.inv_hom_id]
  rfl

private theorem kernelTensor_ne_zero : kernelTensor ≠ 0 := by
  intro h
  have hv := kernelTensor_projection
  rw [h, map_zero] at hv
  exact unitTensor_ne_zero hv.symm

/-- **The actual nonflat extension has a genuine dual first-derived class.**
For the same original integer short exact sequence, the native opposite
first-derived obstruction projection is epic onto \(\ker(F6)\).
Its actual nonzero unit tensor therefore has a nonzero derived preimage.
The derived object is the exact native \(R^1(F^{\mathrm{op}})\) model.

Source: derived here. -/
theorem exists_nonzero_dualRightDerived_class :
    ∃ x : F.dualRightDerivedOneObstructionObject originalSequence,
      x ≠ 0 ∧
      (F.dualRightDerivedOneObstructionProjection originalSequence
        originalSequence_shortExact).hom x = kernelTensor := by
  let p := F.dualRightDerivedOneObstructionProjection originalSequence originalSequence_shortExact
  have hp : Function.Surjective p := (ModuleCat.epi_iff_surjective _).mp inferInstance
  obtain ⟨x, hx⟩ := hp kernelTensor
  refine ⟨x, ?_, hx⟩
  intro h
  rw [h, map_zero] at hx
  exact kernelTensor_ne_zero hx.symm

/-- **The primal and dual witnesses retain the actual nonflat ring map.**
The coefficient module is not flat over the integers, the original integer
sequence is short exact, its coextension identity class is nonzero, and its
scalar-extension dual obstruction has a genuine nonzero derived preimage.

Source: derived here. -/
theorem original_ring_derived_obstruction_profile :
    ¬ Module.Flat ℤ R ∧ originalSequence.ShortExact ∧ identityClass ≠ 0 ∧
      ∃ x : F.dualRightDerivedOneObstructionObject originalSequence, x ≠ 0 :=
  ⟨coefficient_not_flat, originalSequence_shortExact, identityClass_ne_zero,
    by obtain ⟨x, hx, _⟩ := exists_nonzero_dualRightDerived_class; exact ⟨x, hx⟩⟩

end MathlibExtTest.SixRightDerivedObstructionClasses
