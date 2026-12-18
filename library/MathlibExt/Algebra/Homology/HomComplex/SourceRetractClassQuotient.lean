/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomComplex.SourceRetractClassModules

/-!
# Source-projector kernels and original class quotients

For an actual native homotopy retract \(QK\triangleleft QP\), source restriction
and extension give linear maps \(R,E\) over the opposite of the original
projector centralizer. The original class projector is \(E\circ R\).

Its complementary image is \(\ker R\), and the native linear quotient identifies
with the original smaller class group. Restriction therefore cancels on the
projector-fixed classes. Target postcomposition respects this source diagram.
These statements use original class groups in every integer degree and assume
no expected class decomposition or homology vanishing.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Limits.WeightedKernel

namespace CochainComplex.HomComplex

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C]
  (K P L : CochainComplex C ℤ) (n : ℤ)
  (r : Retract ((HomotopyCategory.quotient C (.up ℤ)).obj K)
    ((HomotopyCategory.quotient C (.up ℤ)).obj P))

local notation "A" => Subring.centralizer
  ({retractEndProjector r} : Set (End ((HomotopyCategory.quotient C (.up ℤ)).obj P)))

/-- **Original source extension is injective on classes.**
For the native source retract, applying its actual class restriction to
\(E(\xi)=E(\eta)\) recovers \(\xi=\eta\).

Source: derived here.
-/
theorem sourceRetractClassExtend_injective :
    letI := sourceRetractLargerClassModule K P L n r
    letI := sourceRetractSmallerClassModule K P L n r
    Function.Injective (sourceRetractClassExtend K P L n r) := by
  letI := sourceRetractLargerClassModule K P L n r
  letI := sourceRetractSmallerClassModule K P L n r
  intro x y h
  have h' := congrArg (sourceRetractClassRestrict K P L n r) h
  rw [sourceRetractClassRestrict_extend, sourceRetractClassRestrict_extend] at h'
  exact h'

/-- **The original class projector uses the actual source restriction and extension.**
For the two opposite-centralizer class modules, \(P_{\mathrm{cl}}=E\circ R\)
is a linear endomorphism of \(H^n\operatorname{Hom}^{\bullet}(P,L)\).

Source: derived here.
-/
def sourceRetractClassProjector :
    letI := sourceRetractLargerClassModule K P L n r
    letI := sourceRetractSmallerClassModule K P L n r
    CohomologyClass P L n →ₗ[Aᵐᵒᵖ] CohomologyClass P L n := by
  letI := sourceRetractLargerClassModule K P L n r
  letI := sourceRetractSmallerClassModule K P L n r
  exact (sourceRetractClassExtend K P L n r).comp (sourceRetractClassRestrict K P L n r)

/-- **The original class projector reads precomposition by the actual projector.**
For an original class \(\xi\), its chart is
\(\operatorname{chart}(\xi)\circ(i\circ r)\), with the native homotopy arrows.

Source: derived here.
-/
theorem sourceRetractClassProjector_chart (x : CohomologyClass P L n) :
    letI := sourceRetractLargerClassModule K P L n r
    letI := sourceRetractSmallerClassModule K P L n r
    CohomologyClass.homAddEquiv P L n (sourceRetractClassProjector K P L n r x) =
      (retractEndProjector r).asHom ≫ CohomologyClass.homAddEquiv P L n x := by
  letI := sourceRetractLargerClassModule K P L n r
  letI := sourceRetractSmallerClassModule K P L n r
  change CohomologyClass.homAddEquiv P L n
    (sourceRetractClassExtend K P L n r (sourceRetractClassRestrict K P L n r x)) = _
  rw [sourceRetractClassExtend_chart, sourceRetractClassRestrict_chart]
  exact (Category.assoc _ _ _).symm

/-- **The actual original class projector is idempotent.**
For \(P_{\mathrm{cl}}=E\circ R\), the original equation \(R\circ E=1\)
gives \(P_{\mathrm{cl}}^2=P_{\mathrm{cl}}\), without a splitting premise.

Source: derived here.
-/
theorem sourceRetractClassProjector_idempotent :
    letI := sourceRetractLargerClassModule K P L n r
    letI := sourceRetractSmallerClassModule K P L n r
    (sourceRetractClassProjector K P L n r).comp
        (sourceRetractClassProjector K P L n r) =
      sourceRetractClassProjector K P L n r := by
  letI := sourceRetractLargerClassModule K P L n r
  letI := sourceRetractSmallerClassModule K P L n r
  apply LinearMap.ext
  intro x
  change sourceRetractClassExtend K P L n r
      (sourceRetractClassRestrict K P L n r
        (sourceRetractClassExtend K P L n r (sourceRetractClassRestrict K P L n r x))) =
    sourceRetractClassExtend K P L n r (sourceRetractClassRestrict K P L n r x)
  rw [sourceRetractClassRestrict_extend]

/-- **The original class restriction kernel is the complementary projector image.**
For \(A=\operatorname{Cent}(i\circ r)\), the native \(A^{\mathrm{op}}\)-submodules
satisfy \(\ker R=\operatorname{im}(1-P_{\mathrm{cl}})\).

Source: derived here.
-/
theorem sourceRetractClassRestrict_ker_eq_complement_range :
    letI := sourceRetractLargerClassModule K P L n r
    letI := sourceRetractSmallerClassModule K P L n r
    (sourceRetractClassRestrict K P L n r).ker =
      (LinearMap.id - sourceRetractClassProjector K P L n r).range := by
  letI := sourceRetractLargerClassModule K P L n r
  letI := sourceRetractSmallerClassModule K P L n r
  ext x
  constructor
  · intro hx
    refine ⟨x, ?_⟩
    change x - sourceRetractClassExtend K P L n r
      (sourceRetractClassRestrict K P L n r x) = x
    rw [LinearMap.mem_ker.mp hx, map_zero, sub_zero]
  · rintro ⟨x, rfl⟩
    change sourceRetractClassRestrict K P L n r
      (x - sourceRetractClassExtend K P L n r (sourceRetractClassRestrict K P L n r x)) = 0
    rw [map_sub, sourceRetractClassRestrict_extend, sub_self]

/-- **The native quotient of original larger classes is the smaller class group.**
For the actual source restriction \(R\), its original class quotient by
\(\ker R\) identifies linearly with \(H^n\operatorname{Hom}^{\bullet}(K,L)\).
The inverse is earned from the original class extension.

Source: derived here.
-/
def sourceRetractClassQuotientEquiv :
    letI := sourceRetractLargerClassModule K P L n r
    letI := sourceRetractSmallerClassModule K P L n r
    (CohomologyClass P L n ⧸ (sourceRetractClassRestrict K P L n r).ker) ≃ₗ[Aᵐᵒᵖ]
      CohomologyClass K L n := by
  letI := sourceRetractLargerClassModule K P L n r
  letI := sourceRetractSmallerClassModule K P L n r
  exact (sourceRetractClassRestrict K P L n r).quotKerEquivOfSurjective
    (sourceRetractClassRestrict_surjective K P L n r)

/-- **The original quotient class is read by the actual class restriction.**
For \(\xi\in H^n\operatorname{Hom}^{\bullet}(P,L)\), its native quotient
class maps to \(R(\xi)\), without changing the original class representative.

Source: derived here.
-/
theorem sourceRetractClassQuotientEquiv_mk (x : CohomologyClass P L n) :
    letI := sourceRetractLargerClassModule K P L n r
    letI := sourceRetractSmallerClassModule K P L n r
    sourceRetractClassQuotientEquiv K P L n r (Submodule.Quotient.mk x) =
      sourceRetractClassRestrict K P L n r x := rfl

/-- **Source restriction cancels on original projector-fixed classes.**
For \(P_{\mathrm{cl}}(\xi)=\xi\) and \(P_{\mathrm{cl}}(\eta)=\eta\),
equality \(R(\xi)=R(\eta)\) implies \(\xi=\eta\). This is a statement about
the actual original classes, not a faithfulness assumption.

Source: derived here.
-/
theorem sourceRetractClassRestrict_cancel_fixed (x y : CohomologyClass P L n) :
    letI := sourceRetractLargerClassModule K P L n r
    letI := sourceRetractSmallerClassModule K P L n r
    sourceRetractClassProjector K P L n r x = x →
      sourceRetractClassProjector K P L n r y = y →
      sourceRetractClassRestrict K P L n r x =
        sourceRetractClassRestrict K P L n r y → x = y := by
  letI := sourceRetractLargerClassModule K P L n r
  letI := sourceRetractSmallerClassModule K P L n r
  intro hx hy h
  have hp := congrArg (sourceRetractClassExtend K P L n r) h
  change sourceRetractClassProjector K P L n r x =
    sourceRetractClassProjector K P L n r y at hp
  simpa only [hx, hy] using hp

/-- **Zero restriction has the original homotopy-arrow criterion.**
For an original class from \(P\), \(R(\xi)=0\) exactly when
\(\operatorname{chart}(\xi)\circ i=0\) in the native homotopy category.

Source: derived here.
-/
theorem sourceRetractClassRestrict_eq_zero_iff (x : CohomologyClass P L n) :
    letI := sourceRetractLargerClassModule K P L n r
    letI := sourceRetractSmallerClassModule K P L n r
    sourceRetractClassRestrict K P L n r x = 0 ↔
      r.i ≫ CohomologyClass.homAddEquiv P L n x = 0 := by
  letI := sourceRetractLargerClassModule K P L n r
  letI := sourceRetractSmallerClassModule K P L n r
  rw [← (CohomologyClass.homAddEquiv K L n).map_eq_zero_iff,
    sourceRetractClassRestrict_chart]

/-- **Actual target homotopy morphisms preserve the source-restriction square.**
For \(f:Q(L[n])\to Q(M[n])\), transporting an original larger class by
postcomposition and then restricting its source agrees with first restricting
and then postcomposing. The original additive charts define both transports.

Source: derived here.
-/
theorem sourceRetractClassRestrict_target_naturality
    (M : CochainComplex C ℤ)
    (f : (HomotopyCategory.quotient C (.up ℤ)).obj (L⟦n⟧) ⟶
      (HomotopyCategory.quotient C (.up ℤ)).obj (M⟦n⟧))
    (x : CohomologyClass P L n) :
    letI := sourceRetractLargerClassModule K P L n r
    letI := sourceRetractSmallerClassModule K P L n r
    letI := sourceRetractLargerClassModule K P M n r
    letI := sourceRetractSmallerClassModule K P M n r
    sourceRetractClassRestrict K P M n r
        ((CohomologyClass.homAddEquiv P M n).symm
          (CohomologyClass.homAddEquiv P L n x ≫ f)) =
      (CohomologyClass.homAddEquiv K M n).symm
        (CohomologyClass.homAddEquiv K L n (sourceRetractClassRestrict K P L n r x) ≫ f) := by
  letI := sourceRetractLargerClassModule K P L n r
  letI := sourceRetractSmallerClassModule K P L n r
  letI := sourceRetractLargerClassModule K P M n r
  letI := sourceRetractSmallerClassModule K P M n r
  apply (CohomologyClass.homAddEquiv K M n).injective
  simp only [sourceRetractClassRestrict_chart, AddEquiv.apply_symm_apply]
  exact (Category.assoc _ _ _).symm

end CochainComplex.HomComplex
