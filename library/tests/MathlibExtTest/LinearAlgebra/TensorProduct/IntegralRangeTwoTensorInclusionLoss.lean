/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.PiOperatorNativeExactSequences
public import MathlibExtTest.LinearAlgebra.TensorProduct.NonflatIntegralPrincipalRelationControls
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.Algebra.Module.Submodule.Equiv
meta import Lean.Elab.Tactic.Omega

/-!
# Actual nonflat loss of the original integral range inclusion

The original range of multiplication by two is an actual free rank-one
submodule of the integers. Its inclusion is monic and belongs to the native
range/cokernel short exact sequence. Tensoring that inclusion with ZMod2 kills
a detected original nonzero tensor class. The original quotient has no linear
right section, so this is a genuinely nonsplit integral sequence.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace MathlibExtTest.IntegralRangeTwoTensorInclusion

open MathlibExt.FiniteRelationCoefficient MathlibExt.PiOperatorExact

/-- **Original integral operator and actual nonflat coefficient.**
Let \(b:\mathbb Z\to_{\mathbb Z}\mathbb Z\) be the existing principalRelation
at scalar two, so \(b(r)=2r\). It retains the original canonical scalar map.

Source: derived here.
-/
abbrev b : Module.End ℤ ℤ := principalRelation (2 : ℤ)

/-- **Original nonflat coefficient module.**
The coefficient is \(M=\mathbb Z/2\mathbb Z\), with its native \(\mathbb Z\)-module
structure. No flatness or exactness hypothesis is introduced.

Source: derived here.
-/
abbrev M := ZMod 2

/-- **The actual integral range is an earned free rank-one module.**
For the original \(b(r)=2r\), its injectivity and native surjective rangeRestrict
give \(e:\mathbb Z\simeq_{\mathbb Z}\operatorname{range}b\).
The map sends \(r\) to the original range element \(b(r)\).

Source: derived here.
-/
def rangeTwoIso : ℤ ≃ₗ[ℤ] LinearMap.range b :=
  LinearEquiv.ofBijective b.rangeRestrict
    ⟨(LinearMap.injective_rangeRestrict_iff b).mpr
      NonflatIntegralPrincipalRelationControls.integer_principal_injective,
      LinearMap.surjective_rangeRestrict b⟩

/-- **Original rank-one range isomorphism keeps the actual operator value.**
For \(r\in\mathbb Z\), \(e(r)=b.\mathrm{rangeRestrict}(r)\) as an element of
the actual original range, including its image witness.

Source: derived here.
-/
@[simp]
theorem rangeTwoIso_apply (r : ℤ) : rangeTwoIso r = b.rangeRestrict r := rfl

/-- **Actual original tensor range class.**
Let \(e\) be the earned rank-one range isomorphism and \(M=\mathbb Z/2\mathbb Z\).
The original tensor is \(w=1_M\otimes e(1)\in M\otimes_{\mathbb Z}\operatorname{range}b\).

Source: derived here.
-/
def w : M ⊗[ℤ] LinearMap.range b := (1 : M) ⊗ₜ[ℤ] rangeTwoIso 1

/-- **The actual tensor range class is nonzero.**
The native tensor inverse of \(e\), followed by the native right unit isomorphism,
sends \(w\) to \(1_M\ne0\). Thus \(w\ne0\) in the actual tensor of the original range.

Source: derived here.
-/
theorem w_nonzero : w ≠ 0 := by
  let E := rangeTwoIso.symm.lTensor M ≪≫ₗ TensorProduct.rid ℤ M
  have he : E w = (1 : M) := by
    simp only [E, w, LinearEquiv.trans_apply, LinearEquiv.lTensor_tmul,
      LinearEquiv.symm_apply_apply, TensorProduct.rid_tmul, one_smul]
  intro hw
  have h := congrArg E hw
  rw [he, map_zero] at h
  exact one_ne_zero h

/-- **The original range inclusion is injective.**
For \(p=\operatorname{range}b\), the actual map \(p.\mathrm{subtype}:p\to_{\mathbb Z}\mathbb Z\)
is injective by the native submodule subtype map, with no splitting assumption.

Source: derived here.
-/
theorem original_range_inclusion_injective : Function.Injective (LinearMap.range b).subtype :=
  (LinearMap.range b).injective_subtype

/-- **The actual nonflat tensor inclusion kills the original nonzero class.**
Tensoring the same original inclusion gives
\((1_M\otimes p.\mathrm{subtype})(w)=0\) in \(M\otimes_{\mathbb Z}\mathbb Z\).
The native right unit reads it as \(2\cdot1_M=0\), with \(w\ne0\) before mapping.

Source: derived here.
-/
theorem tensor_range_inclusion_w_zero : ((LinearMap.range b).subtype.lTensor M) w = 0 := by
  apply (TensorProduct.rid ℤ M).injective
  simp only [w, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_zero]
  all_goals
    change ((rangeTwoIso 1 : ℤ) • (1 : M)) = 0
    change (b (1 : ℤ)) • (1 : M) = 0
    decide

/-- **The actual tensorized original range inclusion is not injective.**
For the original \(b,p,M,w\), the map \(p.\mathrm{subtype}.\mathrm{lTensor}(M)\)
has the same image at \(w\ne0\) and zero. This exhibits actual monicity loss.

Source: derived here.
-/
theorem tensor_range_inclusion_not_injective :
    ¬ Function.Injective ((LinearMap.range b).subtype.lTensor M) := by
  intro hi
  exact w_nonzero (hi (tensor_range_inclusion_w_zero.trans (map_zero _).symm))

/-- **Original integral range/cokernel sequence is natively short exact.**
For \(p=\operatorname{range}b=2\mathbb Z\), the native shortComplexKer of
\(p.\mathrm{mkQ}:\mathbb Z\to\mathbb Z/p\) is short exact. Its source is
the actual original range through the native kernel equality.

Source: derived here.
-/
theorem original_range_cokernel_shortExact : b.range.mkQ.shortComplexKer.ShortExact :=
  operatorRangeCokernel_shortExact b

/-- **Original quotient class of the integral unit.**
For \(p=\operatorname{range}b\), let \(q=p.\mathrm{mkQ}(1)\in\mathbb Z/p\).
This is the actual original cokernel class, with no replacement model.

Source: derived here.
-/
def q : ℤ ⧸ LinearMap.range b := (LinearMap.range b).mkQ 1

/-- **The original integral unit cokernel class is nonzero.**
For \(q=[1]\in\mathbb Z/2\mathbb Z\) represented by the actual quotient by
\(\operatorname{range}b\), the equation \(2r=1\) has no integer solution, so \(q\ne0\).

Source: derived here.
-/
theorem q_nonzero : q ≠ 0 := by
  intro hq
  have hr : (1 : ℤ) ∈ LinearMap.range b := (Submodule.Quotient.mk_eq_zero).mp hq
  rcases hr with ⟨r, hr⟩
  change (2 : ℤ) * r = 1 at hr
  omega

/-- **The original cokernel unit is killed by integral scalar two.**
For the actual original \(q=[1]\), one has \(2q=0\), because \(2=b(1)\)
belongs to the original operator range.

Source: derived here.
-/
theorem two_smul_q_zero : (2 : ℤ) • q = 0 := by
  have h : (LinearMap.range b).mkQ ((2 : ℤ) • (1 : ℤ)) = 0 := by
    apply (Submodule.Quotient.mk_eq_zero).mpr
    exact ⟨1, rfl⟩
  simpa only [q, map_smul] using h

/-- **The original integral range/cokernel sequence has no linear right section.**
For \(p=2\mathbb Z\), no \(\mathbb Z\)-linear \(s:\mathbb Z/p\to\mathbb Z\)
has \(p.\mathrm{mkQ}\circ s=\mathrm{id}\). Linearity would make \(2s(q)=0\),
forcing \(s(q)=0\), while a right section would recover the original \(q\ne0\).

Source: derived here.
-/
theorem original_range_cokernel_no_section :
    ¬ ∃ s : (ℤ ⧸ LinearMap.range b) →ₗ[ℤ] ℤ,
      (LinearMap.range b).mkQ.comp s = LinearMap.id := by
  rintro ⟨s, hs⟩
  have hlin := s.map_smul (2 : ℤ) q
  rw [two_smul_q_zero, map_zero] at hlin
  have htwo : (2 : ℤ) * s q = 0 := hlin.symm
  have hsq : s q = 0 := (mul_eq_zero.mp htwo).resolve_left (by decide : (2 : ℤ) ≠ 0)
  have hread := LinearMap.congr_fun hs q
  change (LinearMap.range b).mkQ (s q) = q at hread
  rw [hsq, map_zero] at hread
  exact q_nonzero hread.symm

end MathlibExtTest.IntegralRangeTwoTensorInclusion
