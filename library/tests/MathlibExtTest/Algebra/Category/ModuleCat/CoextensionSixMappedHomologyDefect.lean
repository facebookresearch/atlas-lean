/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Algebra.Category.ModuleCat.NonflatSixMappedHomologyDefect

/-!
# A dual coefficient defect for the same integer-to-mod-six ring map

Let \(R=\mathbb Z/6\), let \(A\) be its native restricted integer module,
and let \(G\) be native coextension of scalars along \(\mathbb Z\to R\).
The original integer short complex
\(\mathbb Z\twoheadrightarrow A\xrightarrow0A\) is exact.

The module \(G(\mathbb Z)=\operatorname{Hom}_{\mathbb Z}(A,\mathbb Z)\) is zero,
whereas the original identity map of \(A\) is nonzero in \(G(A)\).
Both mapped arrows are zero. Thus the actual native mapped homology contains
a nonzero class, and the original epimorphism becomes a nonepic map.
The individual kernel of the original zero second arrow is preserved, so the
cokernel-of-mapped-lift defect model applies to this same original complex.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open MathlibExtTest.NonflatSixMappedHomologyDefect

namespace MathlibExtTest.CoextensionSixMappedHomologyDefect

/-- **The actual coextension coefficient functor.** For the original
integer-to-\(R\) ring map, native coextension gives
\(G(X)=\operatorname{Hom}_{\mathbb Z}(A,X)\), as an \(R\)-module.

Source: derived here. -/
abbrev G : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} R :=
  ModuleCat.coextendScalars ringMap

/-- **The actual original integer quotient map.** The map
\(q:M=\mathbb Z\to A\) sends \(m\) to \(m\cdot1_R\), with the original
restricted integer action on \(A\).

Source: derived here. -/
abbrev quotient : M ⟶ A := unitIntegerMap

/-- **The exact original quotient short complex.** Its actual maps are
the displayed \(q:\mathbb Z\to A\) and the zero endomorphism of \(A\).

Source: derived here. -/
def T : ShortComplex (ModuleCat.{0} ℤ) :=
  ShortComplex.mk quotient (0 : A ⟶ A) (by simp)

private theorem original_exact : T.Exact := by
  apply T.moduleCat_exact_iff.mpr
  intro x _
  refine ⟨(x : R).val, ?_⟩
  change (((x : R).val : ℤ) • (1 : A)) = x
  rw [ModuleCat.restrictScalars.smul_def]
  change (((x : R).val : ℤ) : R) * 1 = (x : R)
  rw [mul_one, Int.cast_natCast]
  exact ZMod.natCast_zmod_val _

private theorem integerHom_zero (φ : G.obj M) : φ = 0 := by
  apply LinearMap.ext
  intro r
  have hr : (6 : ℤ) • (r : A) = 0 := by
    rw [ModuleCat.restrictScalars.smul_def]
    change (6 : R) * (r : R) = 0
    rw [show (6 : R) = 0 by decide, zero_mul]
  have hv := φ.map_smul (6 : ℤ) r
  rw [hr, φ.map_zero] at hv
  have hzero : (6 : ℤ) * (φ r : ℤ) = 0 := by
    simpa only [zsmul_eq_mul] using hv.symm
  exact (mul_eq_zero.mp hzero).resolve_left (by decide)

local instance coextension_zero : G.PreservesZeroMorphisms := by
  constructor
  intro X Y
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  change (0 : X ⟶ Y).hom.comp φ = 0
  simp

local instance preserves_original_kernel : PreservesLimit (parallelPair T.g 0) G := by
  change PreservesLimit (parallelPair (0 : A ⟶ A) 0) G
  infer_instance

/-- **The original quotient map is epic.** Its short complex is exact with
zero second map, so the actual \(q:\mathbb Z\to A\) is epic.

Source: derived here. -/
theorem original_quotient_epi : Epi quotient :=
  original_exact.epi_f rfl

/-- **The actual coefficient quotient map is zero.** Every original
integer-linear map \(A\to\mathbb Z\) vanishes, since its image is killed by
the nonzero integer \(6\). Native coextension therefore sends \(q\) to zero.

Source: derived here. -/
theorem mapped_quotient_zero : G.map quotient = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  change quotient.hom.comp φ = 0
  rw [integerHom_zero φ, LinearMap.comp_zero]

/-- **The original identity is an actual coefficient element.** The
integer-linear identity of \(A\) is an element of the actual module \(G(A)\).

Source: derived here. -/
def identityElement : G.obj A := (LinearMap.id : A →ₗ[ℤ] A)

/-- **The actual coefficient identity element is nonzero.** Its value at
\(1_R\) is \(1_R\ne0\), which witnesses nonvanishing in \(G(A)\).

Source: derived here. -/
theorem identityElement_ne_zero : identityElement ≠ 0 := by
  intro h
  have hv := congrArg (fun φ : G.obj A => φ (1 : R)) h
  change (1 : R) = 0 at hv
  exact (by decide : (1 : R) ≠ 0) hv

/-- **Coextension fails to preserve the original epimorphism.** The map
\(Gq\) is zero, but its target has the actual nonzero identity element.
Thus \(Gq\) is not epic.

Source: derived here. -/
theorem mapped_quotient_not_epi : ¬ Epi (G.map quotient) := by
  intro h
  letI := h
  have hid : 𝟙 (G.obj A) = 0 := by
    apply (cancel_epi (G.map quotient)).mp
    rw [mapped_quotient_zero, zero_comp, comp_zero]
  have hv := congrArg (fun m : G.obj A ⟶ G.obj A => m.hom identityElement) hid
  change identityElement = 0 at hv
  exact identityElement_ne_zero hv

/-- **The same original quotient complex becomes nonexact.** Both actual
mapped arrows are zero, and the middle module has the nonzero identity
element. The native exactness test fails at that element.

Source: derived here. -/
theorem mapped_original_not_exact : ¬ (T.map G).Exact := by
  intro h
  have hv := (T.map G).moduleCat_exact_iff.mp h identityElement
    (by change (G.map (0 : A ⟶ A)).hom identityElement = 0; rw [G.map_zero]; rfl)
  obtain ⟨x, hx⟩ := hv
  change (G.map quotient).hom x = identityElement at hx
  rw [mapped_quotient_zero] at hx
  change 0 = identityElement at hx
  exact identityElement_ne_zero hx.symm

/-- **The native mapped homology is the actual coefficient module \(G(A)\).**
Both mapped arrows of the same original \(T\) are zero. The native
zero-arrow homology data therefore gives \(H(T\circ G)\cong G(A)\).

Source: derived here. -/
def mappedHomologyIso : (T.map G).homology ≅ G.obj A :=
  (ShortComplex.LeftHomologyData.ofZeros (T.map G)
    (by change G.map quotient = 0; exact mapped_quotient_zero)
    (by change G.map (0 : A ⟶ A) = 0; exact G.map_zero)).homologyIso

/-- **The actual nonzero coextension homology class.** The inverse native
comparison sends the original identity element to \(H(T\circ G)\).

Source: derived here. -/
def coefficientClass : (T.map G).homology :=
  mappedHomologyIso.inv.hom identityElement

/-- **The actual coextension homology class does not vanish.** The forward
native comparison recovers the nonzero original identity element.

Source: derived here. -/
theorem coefficientClass_ne_zero : coefficientClass ≠ 0 := by
  intro h
  have hv := congrArg (fun x : (T.map G).homology => mappedHomologyIso.hom.hom x) h
  simp only [map_zero] at hv
  change (mappedHomologyIso.inv ≫ mappedHomologyIso.hom).hom identityElement = 0 at hv
  rw [Iso.inv_hom_id] at hv
  change identityElement = 0 at hv
  exact identityElement_ne_zero hv

/-- **The preserved-kernel defect model applies to the same original complex.**
The individual kernel of the zero \(T.g\) is preserved. The actual model
therefore gives \(H(T\circ G)\cong\operatorname{coker}(G r_T)\), with the
original kernel lift \(r_T\).

Source: derived here. -/
def actualCokernelDefectIso :
    (T.map G).homology ≅ cokernel (G.map (ShortComplex.coefficientSourceLift T)) :=
  ShortComplex.mappedHomologyCokernelDefectIso T G

/-- **The original image-projection defect model also applies.** For the
proved exact \(T\), its actual mapped homology is the cokernel of the mapped
original categorical image projection of \(q\).

Source: derived here. -/
def actualImageCokernelDefectIso :
    (T.map G).homology ≅ cokernel (G.map (factorThruImage T.f)) :=
  ShortComplex.mappedHomologyImageCokernelIso T original_exact G

/-- **The dual coefficient profile retains one original quotient complex.**
Its original first map is epic, its actual mapped first map is zero and
nonepic, the mapped complex is nonexact, and its native homology class is nonzero.

Source: derived here. -/
theorem original_coextension_profile :
    Epi quotient ∧ G.map quotient = 0 ∧ ¬ Epi (G.map quotient) ∧
      ¬ (T.map G).Exact ∧ coefficientClass ≠ 0 :=
  ⟨original_quotient_epi, mapped_quotient_zero, mapped_quotient_not_epi,
    mapped_original_not_exact, coefficientClass_ne_zero⟩

end MathlibExtTest.CoextensionSixMappedHomologyDefect
