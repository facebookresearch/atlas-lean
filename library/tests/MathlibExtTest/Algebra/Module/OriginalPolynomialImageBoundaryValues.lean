import MathlibExtTest.Algebra.Module.OriginalPolynomialImageRowNonflatBoundary
import MathlibExtTest.Algebra.Module.SurjectiveIntegralCoefficientNonSurjectiveKernelControl

/-!
# Original four-polynomial representatives of the nonflat coefficient boundary

The native image-row boundary for the original eight-to-four K/N inclusion
and coefficient sequence ℤ --2→ ℤ → ℤ/2 sends the original g(p)⊗1 kernel class
to the quotient of the actual image element q₈(4p)⊗1 in range(2_N).

Both original lifts are explicit: the middle lift is g(p)⊗1 over ℤ, and the
image element is represented by q₈(2p)⊗1 under the coefficient-two tensor map.
No desired boundary equality or comparison isomorphism is an input.
Common notation: \(D\) is the original boundary, \(T\) its target, and
\(q:\operatorname{range}(f_N)\to T\) is the specified first image projection.
For the original polynomial values, \(\xi_p=q(z_{2,p})\) and \(\zeta_p=q(z_{4,p})\).
\(q_8\) is the original eight-observation projection, and \(k_p\) its four-polynomial kernel generator.
\(g_{\ker}\) is the actual last coefficient tensor map on the original source kernel.

Source: the original polynomial tensor-kernel and image representatives,
the earned native connecting value, and original quotient nonvanishing.
-/

noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.OriginalPolynomialImageBoundaryValues

open MathlibExt.TensorCoefficientImageRows
open MathlibExt.TensorSourceKernelCoefficients
open MathlibExtTest.OriginalPolynomialImageRowBoundary
open MathlibExtTest.OriginalNonsplitSourceRowTensorDetection
open MathlibExtTest.OriginalSourceKernelCoefficientSurjectivity
open MathlibExtTest.UnrestrictedPolynomialEightFourTwo
open scoped TensorProduct

/-- For an original polynomial p, g(p)⊗1 is an actual last tensor-kernel class.
Its source image vanishes by moving the original four-factor to ℤ/2.

\(x_p=k_p\otimes1\) in the original last tensor kernel.

Source: original generator, quotient linearity and native tensor balancing. -/
def originalPolynomialLastKernel (p : coefficients) :
    (sourceProjection.ker.subtype.rTensor (ZMod 2)).ker :=
  ⟨fourPolynomialGenerator p ⊗ₜ[ℤ] (1 : ZMod 2), by
    change observeEight.ker.mkQ ((4 : ℤ) • p) ⊗ₜ[ℤ] (1 : ZMod 2) = 0
    rw [map_smul, TensorProduct.smul_tmul]
    have h4 : (4 : ℤ) • (1 : ZMod 2) = 0 := by rw [zsmul_eq_mul]; norm_num
    rw [h4, TensorProduct.tmul_zero]⟩

/-- The original last class has middle integral lift g(p)⊗1. The coefficient
residue map takes its actual unit to residue one, retaining g(p).

\(g_{\ker}(k_p\otimes1)=x_p{}_{\rm val}\).

Source: native coefficient tensor pure value and integral cast unit. -/
theorem originalPolynomialLastKernel_middle_lift (p : coefficients) :
    (integerResidueTwo.lTensor sourceProjection.ker)
      (fourPolynomialGenerator p ⊗ₜ[ℤ] (1 : ℤ)) = (originalPolynomialLastKernel p).val := by
  change fourPolynomialGenerator p ⊗ₜ[ℤ] (integerResidueTwo 1) =
    fourPolynomialGenerator p ⊗ₜ[ℤ] (1 : ZMod 2)
  have h1 : integerResidueTwo 1 = 1 := by
    change ((1 : ℤ) : ZMod 2) = 1
    norm_num
  rw [h1]

/-- The original four-polynomial tensor lies in the actual coefficient-two
image on N. Its original preimage is q₈(2p)⊗1, with scalar balancing retaining
q₈(4p)⊗1 as the actual image value.

\(z_{4,p}=q_8(4p)\otimes1\) in the actual first tensor image.

Source: native tensor map, quotient scalar linearity and two-times-two arithmetic. -/
def originalPolynomialFourImage (p : coefficients) :
    (integerTwo.lTensor (coefficients ⧸ observeEight.ker)).range :=
  ⟨observeEight.ker.mkQ ((4 : ℤ) • p) ⊗ₜ[ℤ] (1 : ℤ),
    ⟨observeEight.ker.mkQ ((2 : ℤ) • p) ⊗ₜ[ℤ] (1 : ℤ), by
      change observeEight.ker.mkQ ((2 : ℤ) • p) ⊗ₜ[ℤ] (2 : ℤ) =
        observeEight.ker.mkQ ((4 : ℤ) • p) ⊗ₜ[ℤ] (1 : ℤ)
      calc
        _ = ((2 : ℤ) • observeEight.ker.mkQ ((2 : ℤ) • p)) ⊗ₜ[ℤ] (1 : ℤ) := by
          simpa only [zsmul_eq_mul, mul_one] using
            (TensorProduct.smul_tmul (2 : ℤ) (observeEight.ker.mkQ ((2 : ℤ) • p)) (1 : ℤ)).symm
        _ = observeEight.ker.mkQ ((4 : ℤ) • p) ⊗ₜ[ℤ] (1 : ℤ) := by
          rw [← map_smul, smul_smul]⟩⟩

/-- The original image value is exactly the source inclusion of the original
middle lift g(p)⊗1, preserving the actual original quotient/tensor representative.

\((z_{4,p})_{\rm val}=(i\otimes\mathrm{id}_{\mathbb Z})(k_p\otimes1)\).

Source: the original four-polynomial generator and native tensor inclusion value. -/
theorem originalPolynomialFourImage_middle_value (p : coefficients) :
    (originalPolynomialFourImage p).val =
      (sourceProjection.ker.subtype.rTensor ℤ)
        (fourPolynomialGenerator p ⊗ₜ[ℤ] (1 : ℤ)) := rfl

/-- The native original coefficient connecting map has the earned formula
D(g(p)⊗1)=[q₈(4p)⊗1] in the actual coefficient-two image quotient. Both
original lifts and the positive boundary sign are explicit, not a premise.

\(D(x_p)=q(z_{4,p})=\zeta_p\).

Source: the proved native individual-lift formula with the original middle/image lifts. -/
theorem originalPolynomialImageConnecting_value (p : coefficients) :
    tensorImageOriginalConnecting.{0, 0, 0, 0, 0, 0, 0}
      integerTwo integerResidueTwo integerTwoResidue_exact integerResidueTwo_surjective
        sourceProjection.ker.subtype (originalPolynomialLastKernel p) =
      (tensorImageSourceMap integerTwo sourceProjection.ker.subtype).range.mkQ
        (originalPolynomialFourImage p) :=
  tensorImageOriginalConnecting_eq.{0, 0, 0, 0, 0, 0, 0}
    integerTwo integerResidueTwo integerTwoResidue_exact integerResidueTwo_surjective
      sourceProjection.ker.subtype (originalPolynomialLastKernel p)
        (fourPolynomialGenerator p ⊗ₜ[ℤ] (1 : ℤ)) (originalPolynomialFourImage p)
          (originalPolynomialLastKernel_middle_lift p) (originalPolynomialFourImage_middle_value p)

/-- The primitive original four-image quotient class is nonzero, earned from
its actual native boundary value and the original residue-detected kernel class.

\(\zeta_1\ne0\) in the original image quotient.

Source: original primitive nonvanishing and the actual polynomial boundary formula. -/
theorem originalPolynomialFourImage_one_quotient_nonzero :
    (tensorImageSourceMap integerTwo sourceProjection.ker.subtype).range.mkQ
      (originalPolynomialFourImage 1) ≠ 0 := by
  intro h
  have hx := originalPolynomialImageConnecting_value (1 : coefficients)
  rw [h] at hx
  exact originalPolynomialImageConnecting_primitive_nonzero hx

/-- The original two-polynomial tensor belongs to the actual coefficient-two
image on N, with original preimage q₈(p)⊗1. Both tensor values are retained.

\(z_{2,p}=q_8(2p)\otimes1\) in the actual first tensor image.

Source: native tensor scalar balancing and original quotient linearity. -/
def originalPolynomialTwoImage (p : coefficients) :
    (integerTwo.lTensor (coefficients ⧸ observeEight.ker)).range :=
  ⟨observeEight.ker.mkQ ((2 : ℤ) • p) ⊗ₜ[ℤ] (1 : ℤ),
    ⟨observeEight.ker.mkQ p ⊗ₜ[ℤ] (1 : ℤ), by
      change observeEight.ker.mkQ p ⊗ₜ[ℤ] (2 : ℤ) =
        observeEight.ker.mkQ ((2 : ℤ) • p) ⊗ₜ[ℤ] (1 : ℤ)
      calc
        _ = ((2 : ℤ) • observeEight.ker.mkQ p) ⊗ₜ[ℤ] (1 : ℤ) := by
          simpa only [zsmul_eq_mul, mul_one] using
            (TensorProduct.smul_tmul (2 : ℤ) (observeEight.ker.mkQ p) (1 : ℤ)).symm
        _ = _ := by rw [map_smul]⟩⟩

/-- The original target image q₈(2)⊗1 has no middle K tensor lift through the
actual original subtype inclusion. The native integral unit square reads any
such lift as an original K element, whose reduction modulo four would then
kill2; coefficient-zero divisibility proves that impossible.

\((z_{2,1})_{\rm val}\notin\operatorname{range}(i\otimes\mathrm{id}_{\mathbb Z})\).

Source: original integral tensor unit square and the actual four-range kernel. -/
theorem originalPolynomialTwoImage_one_no_source_lift :
    ¬ ∃ y : sourceProjection.ker ⊗[ℤ] ℤ,
      (sourceProjection.ker.subtype.rTensor ℤ) y =
        (originalPolynomialTwoImage (1 : coefficients)).val := by
  rintro ⟨y, hy⟩
  have hr := congrArg (TensorProduct.rid ℤ (coefficients ⧸ observeEight.ker)) hy
  have hs := congrArg
    (fun f : sourceProjection.ker ⊗[ℤ] ℤ →ₗ[ℤ] (coefficients ⧸ observeEight.ker) => f y)
    originalSourceKernel_integer_unit_square
  change (TensorProduct.rid ℤ (coefficients ⧸ observeEight.ker))
      ((sourceProjection.ker.subtype.rTensor ℤ) y) =
    (TensorProduct.rid ℤ sourceProjection.ker y).val at hs
  have hread : (TensorProduct.rid ℤ (coefficients ⧸ observeEight.ker))
      (originalPolynomialTwoImage (1 : coefficients)).val =
        observeEight.ker.mkQ ((2 : ℤ) • (1 : coefficients)) := by
    change (TensorProduct.rid ℤ (coefficients ⧸ observeEight.ker))
        (observeEight.ker.mkQ ((2 : ℤ) • (1 : coefficients)) ⊗ₜ[ℤ] (1 : ℤ)) = _
    rw [TensorProduct.rid_tmul, one_smul]
  rw [hs, hread] at hr
  have hk := (TensorProduct.rid ℤ sourceProjection.ker y).property
  rw [hr] at hk
  change observeFour.ker.mkQ ((2 : ℤ) • (1 : coefficients)) = 0 at hk
  have hmem := Submodule.Quotient.mk_eq_zero.mp hk
  change (multiply 4).range.mkQ ((2 : ℤ) • (1 : coefficients)) = 0 at hmem
  obtain ⟨p, hp⟩ := Submodule.Quotient.mk_eq_zero.mp hmem
  have hc := congrArg (Polynomial.lcoeff ℤ 0) hp
  norm_num [map_zsmul, Polynomial.lcoeff_apply, zsmul_eq_mul] at hc
  have hdiv : (4 : ℤ) ∣ 2 := ⟨Polynomial.coeff p 0, hc.symm⟩
  norm_num at hdiv

/-- The original native image-row boundary is not surjective. Its sharp
original target-image criterion would lift q₈(2)⊗1, which the actual original
four-divisibility condition excludes. No non-surjective boundary premise is used.

\(D\text{ is not surjective}\).

Source: the earned original target-image criterion and explicit no-lift witness. -/
theorem originalPolynomialImageConnecting_not_surjective :
    ¬ Function.Surjective (tensorImageOriginalConnecting.{0, 0, 0, 0, 0, 0, 0}
      integerTwo integerResidueTwo integerTwoResidue_exact integerResidueTwo_surjective
        sourceProjection.ker.subtype) := by
  intro h
  have hi := (tensorImageOriginalConnecting_surjective_iff.{0, 0, 0, 0, 0, 0, 0}
    integerTwo integerResidueTwo integerTwoResidue_exact integerResidueTwo_surjective
      sourceProjection.ker.subtype).mp h
  exact originalPolynomialTwoImage_one_no_source_lift (hi (originalPolynomialTwoImage 1))

/-- For the original eight-to-four polynomial source and any p, multiplication
by2 on the actual coefficient-two image sends q₈(2p)⊗1 to q₈(4p)⊗1.
The equality retains both specified image subtypes and their tensor values.

\(2z_{2,p}=z_{4,p}\).

Source: native tensor scalar action and original quotient scalar linearity. -/
theorem originalPolynomialTwoImage_double (p : coefficients) :
    (2 : ℤ) • originalPolynomialTwoImage p = originalPolynomialFourImage p := by
  apply Subtype.ext
  change (2 : ℤ) • (observeEight.ker.mkQ ((2 : ℤ) • p) ⊗ₜ[ℤ] (1 : ℤ)) =
    observeEight.ker.mkQ ((4 : ℤ) • p) ⊗ₜ[ℤ] (1 : ℤ)
  simpa only [TensorProduct.smul_tmul', ← map_smul, smul_smul]

/-- Let q denote the original quotient by the actual image of the source
coefficient-two map. For every original p, the specified target classes satisfy
2 • q(q₈(2p)⊗1)=q(q₈(4p)⊗1), with the positive original boundary representative.

\(2\xi_p=\zeta_p\).

Source: original image-value doubling and the native quotient linear map. -/
theorem originalPolynomialTwoImage_quotient_double (p : coefficients) :
    (2 : ℤ) • (tensorImageSourceMap integerTwo sourceProjection.ker.subtype).range.mkQ
        (originalPolynomialTwoImage p) =
      (tensorImageSourceMap integerTwo sourceProjection.ker.subtype).range.mkQ
        (originalPolynomialFourImage p) := by
  rw [← map_smul, originalPolynomialTwoImage_double]

/-- For the original primitive p=1, q(q₈(2)⊗1) is a nonzero target obstruction
class. Its double is the nonzero native connecting value q(q₈(4)⊗1), so this
specific target class is detected without assuming any faithful tensor reader.

\(\xi_1\ne0\).

Source: the actual target doubling equation and the primitive boundary control. -/
theorem originalPolynomialTwoImage_one_quotient_nonzero :
    (tensorImageSourceMap integerTwo sourceProjection.ker.subtype).range.mkQ
      (originalPolynomialTwoImage (1 : coefficients)) ≠ 0 := by
  intro h
  have hd := originalPolynomialTwoImage_quotient_double (1 : coefficients)
  rw [h, smul_zero] at hd
  exact originalPolynomialFourImage_one_quotient_nonzero hd.symm

/-- In the original last coefficient kernel over ℤ/2, every actual tensor
class x is killed by2. This is earned from the public kernel coefficient
identity/zero/scalar laws and the literal zero coefficient endomorphism 2•id.

\(2x=0\) for each original last coefficient-kernel class.

Source: original coefficient-map scalar law and ℤ/2 scalar arithmetic. -/
theorem originalPolynomialLastKernel_two_zero
    (x : (sourceProjection.ker.subtype.rTensor (ZMod 2)).ker) : (2 : ℤ) • x = 0 := by
  have hc : (2 : ℤ) • (LinearMap.id : ZMod 2 →ₗ[ℤ] ZMod 2) = 0 := by
    apply LinearMap.ext
    intro c
    change (2 : ℤ) • c = 0
    rw [zsmul_eq_mul]
    norm_num
  have hmap := sourceTensorKernelCoefficientMap_smul sourceProjection.ker.subtype
    (2 : ℤ) (LinearMap.id : ZMod 2 →ₗ[ℤ] ZMod 2)
  rw [hc, sourceTensorKernelCoefficientMap_zero, sourceTensorKernelCoefficientMap_id] at hmap
  have he := congrArg
    (fun f : (sourceProjection.ker.subtype.rTensor (ZMod 2)).ker →ₗ[ℤ]
      (sourceProjection.ker.subtype.rTensor (ZMod 2)).ker => f x) hmap
  change (0 : (sourceProjection.ker.subtype.rTensor (ZMod 2)).ker) = (2 : ℤ) • x at he
  exact he.symm

/-- For any original last class x, its native image-row connecting value D(x)
is killed by2. The assertion concerns the original quotient class and follows
from actual ℤ-linearity, without a faithful-reader or exactness premise.

\(2D(x)=0\).

Source: original kernel coefficient annihilation and the native linear-map scalar law. -/
theorem originalPolynomialImageConnecting_two_zero
    (x : (sourceProjection.ker.subtype.rTensor (ZMod 2)).ker) :
    (2 : ℤ) • tensorImageOriginalConnecting.{0, 0, 0, 0, 0, 0, 0}
      integerTwo integerResidueTwo integerTwoResidue_exact integerResidueTwo_surjective
        sourceProjection.ker.subtype x = 0 := by
  rw [← map_smul, originalPolynomialLastKernel_two_zero, map_zero]

/-- For any original p, the target quotient class q(q₈(4p)⊗1) is killed by2,
because it is the proved native connecting value of g(p)⊗1 over ℤ/2.

\(2\zeta_p=0\).

Source: original boundary-value formula and actual connecting-map annihilation. -/
theorem originalPolynomialFourImage_quotient_two_zero (p : coefficients) :
    (2 : ℤ) • (tensorImageSourceMap integerTwo sourceProjection.ker.subtype).range.mkQ
        (originalPolynomialFourImage p) = 0 := by
  simpa only [originalPolynomialImageConnecting_value] using
    originalPolynomialImageConnecting_two_zero (originalPolynomialLastKernel p)

/-- The original target quotient representative q(q₈(2p)⊗1) is killed by4.
Its double is the specified four-polynomial boundary class, which is killed by2.

\(4\xi_p=0\).

Source: the actual quotient doubling equation and native scalar associativity. -/
theorem originalPolynomialTwoImage_quotient_four_zero (p : coefficients) :
    (4 : ℤ) • (tensorImageSourceMap integerTwo sourceProjection.ker.subtype).range.mkQ
        (originalPolynomialTwoImage p) = 0 := by
  have h4 : (4 : ℤ) = 2 * 2 := by norm_num
  rw [h4, ← smul_smul, originalPolynomialTwoImage_quotient_double,
    originalPolynomialFourImage_quotient_two_zero]

/-- For primitive p=1, twice the original two-image quotient class is nonzero.
Together with its actual four-annihilation, this exhibits a target obstruction
that cannot be the image of the two-annihilated last tensor kernel.

\(2\xi_1=\zeta_1\ne0\).

Source: original quotient doubling and the nonzero primitive four-image class. -/
theorem originalPolynomialTwoImage_one_twice_nonzero :
    (2 : ℤ) • (tensorImageSourceMap integerTwo sourceProjection.ker.subtype).range.mkQ
      (originalPolynomialTwoImage (1 : coefficients)) ≠ 0 := by
  simpa only [originalPolynomialTwoImage_quotient_double] using
    originalPolynomialFourImage_one_quotient_nonzero

/-- The actual primitive target class q(q₈(2)⊗1) has no native connecting
preimage. Every original D(x) is killed by2, whereas the displayed target
has a nonzero double. This is an explicit obstruction in the original quotient.

\(\xi_1\notin\operatorname{range}D\).

Source: actual connecting-map annihilation and the primitive target doubling control. -/
theorem originalPolynomialTwoImage_one_no_connecting_preimage :
    ¬ ∃ x : (sourceProjection.ker.subtype.rTensor (ZMod 2)).ker,
      tensorImageOriginalConnecting.{0, 0, 0, 0, 0, 0, 0}
        integerTwo integerResidueTwo integerTwoResidue_exact integerResidueTwo_surjective
          sourceProjection.ker.subtype x =
        (tensorImageSourceMap integerTwo sourceProjection.ker.subtype).range.mkQ
          (originalPolynomialTwoImage (1 : coefficients)) := by
  rintro ⟨x, hx⟩
  have hz := originalPolynomialImageConnecting_two_zero x
  rw [hx] at hz
  exact originalPolynomialTwoImage_one_twice_nonzero hz

end MathlibExtTest.OriginalPolynomialImageBoundaryValues
