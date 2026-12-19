import MathlibExtTest.Algebra.Module.ProjectivePolynomialScalarNaturality
import MathlibExt.Algebra.Module.CoefficientNativeProjectiveResidualPreimages

/-!
# Literal signed projective values and native polynomial residual classes

The original polynomial scalar family retains its actual projective source quotient
and multiplier middle squares. The original eight-kernel class has literal connecting
representative \(8s\). Its native value and multiplier naturality have those same
original representatives; in particular the scalar negative-one value is negative eight.

For scalar three the original target eight-class has no first-coefficient preimage,
so its actual chosen native cokernel class is nonzero. Scalar two has zero native
residual quotient because its connecting map is an earned isomorphism. The same
published tensor-with-ZMod-eight reader still destroys the original polynomial sequence.

Source: original projective scalar normalization, original residual-preimage detection,
actual integer coefficient divisibility and the published polynomial nonflat control.
-/

noncomputable section

namespace MathlibExtTest.ProjectivePolynomialScalarConnecting

open CategoryTheory CategoryTheory.Limits
open PolynomialConnectingNativeZModEight

/-- The original polynomial \(8s\) belongs to the actual target projection kernel.
Source: the original scalar-eight second-kernel condition and the actual target quotient. -/
theorem scalarEightMultiple_targetKernel (s : ℤ) :
    targetFirstObservation.ker.mkQ (s • ((8 : ℤ) • (1 : coefficients))) ∈
      (LinearMap.coefficientComparisonProjection targetFirstObservation targetSecondObservation
        targetSecondObservation targetReadoutSquare).ker := by
  have h := scalarEight_sourceKernel s
  change targetSecondObservation.ker.mkQ (s • ((8 : ℤ) • (1 : coefficients))) = 0 at h
  exact h

/-- The literal original target connecting representative is the polynomial \(8s\)
in the actual lost-kernel module. Source: the earned target projection-kernel condition. -/
def scalarEightMultipleTargetClass (s : ℤ) :
    (LinearMap.coefficientComparisonProjection targetFirstObservation targetSecondObservation
      targetSecondObservation targetReadoutSquare).ker :=
  ⟨targetFirstObservation.ker.mkQ (s • ((8 : ℤ) • (1 : coefficients))),
    scalarEightMultiple_targetKernel s⟩

/-- The canonical projective connecting value at the original eight-class has
literal representative \(8s\). Source: actual identity-section normalization and
original coefficient quotient maps, with no assumed connecting-value equality. -/
theorem scalarProjectiveClass_eight_value (s : ℤ) :
    scalarProjectiveClass s (scalarEightKernelClass s) =
      (scalarComparisonKernelMap s).range.mkQ (scalarEightMultipleTargetClass s) := by
  rw [scalarProjectiveClass_identitySection, LinearMap.coefficientComparisonConnectingClass_apply]
  congr 1
  apply Subtype.ext
  rfl

/-- The original negative-one projective connecting class has the literal negative
original eight representative. Source: the actual scalar value formula and native
linearity of the original target quotient, preserving the native connecting sign. -/
theorem scalarProjectiveClass_negativeOne_eight_value :
    scalarProjectiveClass (-1) (scalarEightKernelClass (-1)) =
      (scalarComparisonKernelMap (-1)).range.mkQ (-polynomialEightTargetKernelClass) := by
  have h : scalarEightMultipleTargetClass (-1) = -polynomialEightTargetKernelClass := by
    apply Subtype.ext
    change targetFirstObservation.ker.mkQ ((-1 : ℤ) • ((8 : ℤ) • (1 : coefficients))) =
      -(targetFirstObservation.ker.mkQ ((8 : ℤ) • (1 : coefficients)))
    rw [neg_one_smul, map_neg]
  exact (scalarProjectiveClass_eight_value (-1)).trans
    (congrArg (scalarComparisonKernelMap (-1)).range.mkQ h)

/-- The chosen native connecting value on the original eight-class reads as \(8s\)
through the earned original quotient reader. This gives the actual negative-eight
value for scalar negative one. Source: the projective native square and literal raw value. -/
theorem scalarNativeδ_eight_original_value (s : ℤ) :
    scalarCokernelReader s ((scalarSnakeInput s).δ
      ((scalarKernelReader s).symm (scalarEightKernelClass s))) =
        (scalarComparisonKernelMap s).range.mkQ (scalarEightMultipleTargetClass s) := by
  have h := congrArg (fun f => f ((scalarKernelReader s).symm (scalarEightKernelClass s)))
    (scalarProjectiveClass_native_square s)
  have hv : scalarCokernelReader s ((scalarSnakeInput s).δ
      ((scalarKernelReader s).symm (scalarEightKernelClass s))) =
      scalarProjectiveClass s (scalarEightKernelClass s) := by
    simpa only [LinearEquiv.apply_symm_apply] using h
  exact hv.trans (scalarProjectiveClass_eight_value s)

/-- Actual multiplier maps preserve the original eight-kernel representative, and
its projective connecting value satisfies \(C(c,s)\Delta_{P,s}[8]=\Delta_{P,cs}[8]\).
Source: the earned original kernel inclusion readout and projective multiplier naturality. -/
theorem scalarProjectiveClass_eight_multiplier (c s : ℤ) :
    scalarCokernelClassMap c s (scalarProjectiveClass s (scalarEightKernelClass s)) =
      scalarProjectiveClass (c * s) (scalarEightKernelClass (c * s)) := by
  have hk : scalarKernelClassMap c s (scalarEightKernelClass s) =
      scalarEightKernelClass (c * s) :=
    Subtype.ext (scalarKernelClassMap_original_value c s (scalarEightKernelClass s))
  have h := congrArg (fun f => f (scalarEightKernelClass s)) (scalarProjectiveClass_naturality c s)
  change scalarCokernelClassMap c s (scalarProjectiveClass s (scalarEightKernelClass s)) =
    scalarProjectiveClass (c * s) (scalarKernelClassMap c s (scalarEightKernelClass s)) at h
  rw [hk] at h
  exact h

/-- The scalar-three original target eight-class gives an actual chosen native
cokernel class, using the earned original quotient reader inverse.
Source: the actual native cokernel projection and original target class representative. -/
def scalarThreeNativeResidualClass : cokernel (scalarSnakeInput 3).δ :=
  cokernel.π (scalarSnakeInput 3).δ ((scalarCokernelReader 3).symm
    ((scalarComparisonKernelMap 3).range.mkQ polynomialEightTargetKernelClass))

/-- The actual chosen scalar-three native cokernel class is nonzero.
Source: original residual-preimage detection and the original coefficient-zero obstruction
\(3\nmid8\), rather than a supplied nonzero kernel or cokernel class. -/
theorem scalarThreeNativeResidualClass_ne_zero : scalarThreeNativeResidualClass ≠ 0 := by
  intro hz
  have hl := (LinearMap.coefficientNativeProjectiveCokernel_original_representative_zero_iff
    sourceObservation sourceObservation sourceObservation sourceReadoutSquare
    targetFirstObservation targetSecondObservation targetSecondObservation targetReadoutSquare
    (scalarCoefficient 3) (scalarCoefficient 3) (scalarResidueCoefficient 3)
    (scalarFirstSquare 3) (scalarSecondSquare 3) polynomialEightTargetKernelClass).1 hz
  have hd := scalar_dvd_eight_of_eightClass_preimage 3 hl
  norm_num at hd

/-- Every actual chosen native residual class vanishes for scalar two.
Source: its earned connecting isomorphism, the native cokernel condition and epic cancellation. -/
theorem scalarTwoNativeResidual_projection_zero :
    ∀ y : (scalarSnakeInput 2).L₃.X₁, cokernel.π (scalarSnakeInput 2).δ y = 0 := by
  letI := (scalarNativeδ_isIso_iff_dvd_eight 2).2 (by norm_num)
  have h : cokernel.π (scalarSnakeInput 2).δ = 0 :=
    (cancel_epi (scalarSnakeInput 2).δ).1 (by rw [cokernel.condition, comp_zero])
  intro y
  exact congrArg (fun f => f y) h

/-- The scalar-three residual class is genuinely nonzero and scalar-two native
residual classes vanish, while the same actual polynomial tensor reader is nonflat.
Source: earned original residual controls and the published polynomial sequence failure. -/
theorem scalar_native_residual_and_nonflat_controls :
    scalarThreeNativeResidualClass ≠ 0 ∧
      (∀ y : (scalarSnakeInput 2).L₃.X₁, cokernel.π (scalarSnakeInput 2).δ y = 0) ∧
      ¬ (PolynomialCoefficientNonflatZModEight.originalShortComplex.map
        RelativeTensorAcyclicZModEight.tensorEight).ShortExact :=
  ⟨scalarThreeNativeResidualClass_ne_zero, scalarTwoNativeResidual_projection_zero,
    PolynomialCoefficientNonflatZModEight.tensor_originalShortComplex_not_shortExact⟩

end MathlibExtTest.ProjectivePolynomialScalarConnecting
