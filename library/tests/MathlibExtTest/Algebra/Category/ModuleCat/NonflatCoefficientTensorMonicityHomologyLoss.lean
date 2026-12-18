/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Algebra.Category.ModuleCat.NonflatCoefficientOriginalExactRows

/-!
# Nonflat tensoring kills the actual coefficient injection and creates homology

Tensoring the original injection Z/4 → Z/8 with the original nonflat Z/2
module makes the actual tensor map zero. The original tensor source is
nonzero: its original one-tensor-one class is detected by actual bilinear
multiplication after coefficient reduction modulo two.

The actual tensor map is therefore not monic. The original monicity
complex has zero native homology, but its native tensor image has nonzero
homology. This uses the actual coefficient map, tensor values and native
short-complex map, without an assumed exact-tensor or homology outcome.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped TensorProduct ModuleCat.UniverseTensor

namespace MathlibExtTest.NonflatCoefficientTensorMonicityHomologyLoss

open NonflatCoefficientZFourZEightData NonflatCoefficientOriginalExactRows

/-- **The actual coefficient reduction from Z/4 to Z/2.**
The map \(q_4:\mathbb Z/4\to\mathbb Z/2\) retains each original residue class.

**Context.** This is the native ring reduction for \(2\mid4\),
converted to its actual integer-linear map for the original tensor probe.

Source: derived here. -/
def reductionFour : (ZMod 4) →ₗ[ℤ] (ZMod 2) :=
  (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom.toIntLinearMap

/-- **The actual coefficient reduction retains its original value at one.**
One has \(q_4(1)=1\) in \(\mathbb Z/2\).

Source: derived here. -/
@[simp] theorem reductionFour_one : reductionFour (1 : ZMod 4) = (1 : ZMod 2) :=
  (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).map_one

/-- **The original tensor detector is actual integer-bilinear multiplication.**
The bilinear map is \(b(x,a)=xq_4(a)\) from \(\mathbb Z/2\times\mathbb Z/4\) to \(\mathbb Z/2\).

**Context.** Native coefficient reduction is integer-linear and
actual multiplication is additive and compatible with integer scalar action in both variables.

Source: derived here. -/
def tensorDetectorPair : (ZMod 2) →ₗ[ℤ] (ZMod 4) →ₗ[ℤ] (ZMod 2) where
  toFun x :=
    { toFun := fun a => x * reductionFour a
      map_add' := by intro a b; rw [reductionFour.map_add, mul_add]
      map_smul' := by intro r a; rw [reductionFour.map_smul]; exact mul_smul_comm _ _ _ }
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro a
    exact add_mul _ _ _
  map_smul' := by
    intro r x
    apply LinearMap.ext
    intro a
    exact smul_mul_assoc _ _ _

/-- **The native tensor detector retains the original bilinear values.**
The map \(D:(\mathbb Z/2)\otimes_{\mathbb Z}(\mathbb Z/4)\to\mathbb Z/2\)
sends \(x\otimes a\) to \(xq_4(a)\).

**Context.** The detector is the native tensor lift of the actual
bilinear map just constructed, with no assumed nonzero tensor value.

Source: derived here. -/
def tensorDetector : (M ⊗[ℤ] A) →ₗ[ℤ] (ZMod 2) := TensorProduct.lift tensorDetectorPair

/-- **The actual one-tensor-one class is detected as one.**
One has \(D(1\otimes1)=1\) in \(\mathbb Z/2\).

**Context.** The original coefficient reduction sends one to one,
and actual bilinear multiplication gives the native detector value.

Source: derived here. -/
theorem tensorDetector_one : tensorDetector ((1 : ZMod 2) ⊗ₜ[ℤ] (1 : ZMod 4)) = 1 := by
  change (1 : ZMod 2) * reductionFour (1 : ZMod 4) = 1
  rw [reductionFour_one, one_mul]

/-- **The original tensor source contains a genuine nonzero class.**
The actual class \(1\otimes1\in(\mathbb Z/2)\otimes_{\mathbb Z}(\mathbb Z/4)\) is nonzero.

**Context.** Its original native detector value is one, which is
nonzero in \(\mathbb Z/2\); zero would have detector value zero.

Source: derived here. -/
theorem original_tensor_generator_nonzero :
    ((1 : ZMod 2) ⊗ₜ[ℤ] (1 : ZMod 4) : M ⊗[ℤ] A) ≠ 0 := by
  intro hz
  have h := congrArg tensorDetector hz
  rw [tensorDetector_one, tensorDetector.map_zero] at h
  exact one_ne_zero h

/-- **The actual original tensor coefficient injection is zero.**
One has \(1_M\otimes i=0\) on \(M\otimes_{\mathbb Z}A\to M\otimes_{\mathbb Z}B\).

**Context.** The four original coefficient images are \(0,2,4,6\).
On a pure tensor, the even coefficient moves to the first factor and
vanishes in the actual original \(M=\mathbb Z/2\).

Source: derived here. -/
theorem tensor_inclusion_zero : (tensorLeft M).map inclusion = 0 := by
  apply ModuleCat.hom_ext
  apply TensorProduct.ext
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro a
  change x ⊗ₜ[ℤ] inclusion a = 0
  have hx : (2 : ℤ) • x = 0 := by fin_cases x <;> decide
  have heven : ∃ b : ZMod 8, inclusion a = (2 : ℤ) • b := by
    fin_cases a
    · exact ⟨0, by simpa only [smul_zero] using inclusion.hom.map_zero⟩
    · exact ⟨1, by rw [inclusion_one] <;> decide⟩
    · exact ⟨2, by rw [inclusion_two] <;> decide⟩
    · exact ⟨3, by rw [inclusion_three] <;> decide⟩
  obtain ⟨b, hb⟩ := heven
  rw [hb, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul, hx, TensorProduct.zero_tmul]

/-- **The actual tensor source object is nonzero in the native module category.**
One has \(M\otimes A\ne0\) as an actual module-category object.

**Context.** Zero of the object would make its identity morphism
zero and would kill the proved nonzero original one-tensor-one class.

Source: derived here. -/
theorem tensor_source_not_isZero : ¬ IsZero ((tensorLeft M).obj A) := by
  intro hz
  have h := congrArg (fun f : (tensorLeft M).obj A ⟶ (tensorLeft M).obj A =>
    f ((1 : ZMod 2) ⊗ₜ[ℤ] (1 : ZMod 4))) (hz.eq_of_src (𝟙 _) 0)
  change ((1 : ZMod 2) ⊗ₜ[ℤ] (1 : ZMod 4) : M ⊗[ℤ] A) = 0 at h
  exact original_tensor_generator_nonzero h

/-- **The actual tensor coefficient map loses original monicity.**
The original monic \(i\) has nonmonic actual tensor image \(1_M\otimes i\).

**Context.** The tensor image is the zero map with actual nonzero
source. Native monicity would cancel its zero equality with identity and kill that source.

Source: derived here. -/
theorem tensor_inclusion_not_mono : ¬ Mono ((tensorLeft M).map inclusion) := by
  intro hmono
  letI := hmono
  have h : (𝟙 ((tensorLeft M).obj A)) ≫ (tensorLeft M).map inclusion =
      (0 : (tensorLeft M).obj A ⟶ (tensorLeft M).obj A) ≫ (tensorLeft M).map inclusion := by
    rw [tensor_inclusion_zero, comp_zero, comp_zero]
  have hid := (cancel_mono ((tensorLeft M).map inclusion)).mp h
  exact tensor_source_not_isZero ((IsZero.iff_id_eq_zero _).mpr hid)

/-- **Nonflat tensoring creates nonzero actual native coefficient homology.**
One has \(H(0\to A\xrightarrow{i}B)=0\) but
\(H((0\to A\xrightarrow{i}B).map(\operatorname{tensorLeft}M))\ne0\).

**Context.** The original injection is monic; its actual tensor image
is proved zero and its tensor source contains the original nonzero detected class.

Source: derived here. -/
theorem actual_native_homology_vanishing_lost :
    IsZero originalMonicityComplex.homology ∧
      ¬ IsZero (originalMonicityComplex.map (tensorLeft M)).homology :=
  MathlibExt.TensorCoefficientQuotient.original_vanishing_tensor_homology_obstruction
    M originalMonicityComplex rfl tensor_inclusion_zero tensor_source_not_isZero

end MathlibExtTest.NonflatCoefficientTensorMonicityHomologyLoss
