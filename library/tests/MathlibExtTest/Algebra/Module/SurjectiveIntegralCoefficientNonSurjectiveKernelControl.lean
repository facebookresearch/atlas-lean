import MathlibExt.Algebra.Module.TensorSourceKernelCoefficientMaps
import MathlibExtTest.Algebra.Module.OriginalNonsplitSourceKernelTensorFourObstruction
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# An actual surjective coefficient can miss original source tensor-kernel classes

The original source map is the actual inclusion i:K→ℤ[X]/8ℤ[X] for the kernel
of polynomial reduction from eight to four. With integral coefficients, its
native tensor right-unit square earns ker(i⊗id_ℤ)=0. With ℤ/4 coefficients, the
reviewed actual tensor-four map is zero and has a detected nonzero kernel class.

The native integral coefficient ℤ→ℤ/4 is surjective. Its induced actual kernel
map is not surjective, because its zero domain cannot reach that nonzero class.
No false right exactness of the kernel reader, flatness or desired comparison
is assumed. All maps and classes retain the original polynomial representatives.
The original three306 source interface is closed; its public receipt is separate.
-/

noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.OriginalSourceKernelCoefficientSurjectivity

open MathlibExt.TensorSourceKernelCoefficients
open MathlibExtTest.OriginalNonsplitSourceRowTensorDetection
open MathlibExtTest.UnrestrictedPolynomialEightFourTwo
open scoped TensorProduct

/-- The actual source inclusion retains the native integral right-unit tensor
square. Its two linear routes are rid_N∘(i⊗id_ℤ) and i∘rid_K, using original K
and the original polynomial quotient.

Source: native pure tensors, right-unit values and original subtype linearity. -/
theorem originalSourceKernel_integer_unit_square :
    (TensorProduct.rid ℤ (coefficients ⧸ observeEight.ker)).toLinearMap.comp
        (sourceProjection.ker.subtype.rTensor ℤ) =
      sourceProjection.ker.subtype.comp (TensorProduct.rid ℤ sourceProjection.ker).toLinearMap := by
  apply TensorProduct.ext
  apply LinearMap.ext
  intro k
  apply LinearMap.ext
  intro r
  change r • k.val = (r • k).val
  rfl

/-- Every actual integral tensor-kernel class of the original inclusion is
zero, earned by the native right-unit equivalences and original subtype
injectivity. No zero-kernel hypothesis is supplied.

Source: the actual integral unit square and native subtype equality. -/
theorem originalSourceKernelIntegerClass_zero
    (x : (sourceProjection.ker.subtype.rTensor ℤ).ker) : x = 0 := by
  apply Subtype.ext
  apply (TensorProduct.rid ℤ sourceProjection.ker).injective
  apply Subtype.ext
  have hp : (sourceProjection.ker.subtype.rTensor ℤ) x.val = 0 := x.property
  have he := congrArg (TensorProduct.rid ℤ (coefficients ⧸ observeEight.ker)) hp
  have hs := congrArg
    (fun f : sourceProjection.ker ⊗[ℤ] ℤ →ₗ[ℤ] (coefficients ⧸ observeEight.ker) => f x.val)
    originalSourceKernel_integer_unit_square
  change (TensorProduct.rid ℤ (coefficients ⧸ observeEight.ker))
      ((sourceProjection.ker.subtype.rTensor ℤ) x.val) =
    sourceProjection.ker.subtype ((TensorProduct.rid ℤ sourceProjection.ker) x.val) at hs
  rw [hs, map_zero] at he
  simpa only [map_zero] using he

/-- The original four-polynomial tensor t=g(1)⊗1 defines an actual nonzero
candidate class in ker(i⊗id_(ℤ/4)); its membership is the earned tensor-four
inclusion calculation.

Source: the reviewed original tensor-four generator and its zero inclusion image. -/
def originalSourceKernelFourClass :
    (sourceProjection.ker.subtype.rTensor (ZMod 4)).ker :=
  ⟨originalKernelTensorFourGenerator, by
    change originalSourceKernelTensorFourInclusion originalKernelTensorFourGenerator = 0
    exact originalSourceKernelTensorFourGenerator_zero⟩

/-- The actual original target tensor-kernel class is nonzero. Its underlying
tensor is the original generator detected by residue-two multiplication.

Source: the earned original tensor detector, retaining original representatives. -/
theorem originalSourceKernelFourClass_nonzero : originalSourceKernelFourClass ≠ 0 := by
  intro h
  exact originalKernelTensorFourGenerator_nonzero (congrArg Subtype.val h)

/-- The actual integral coefficient is the native cast linear map ℤ→ℤ/4.
Source: `Int.castAddHom` and native integral linearity. -/
def integralCoefficientFour : ℤ →ₗ[ℤ] ZMod 4 := (Int.castAddHom (ZMod 4)).toIntLinearMap

/-- The original integral coefficient is surjective, using the actual native
integer representatives of residue classes; no coefficient section is assumed.

Source: native `ZMod.intCast_surjective`. -/
theorem integralCoefficientFour_surjective : Function.Surjective integralCoefficientFour := by
  change Function.Surjective ((↑) : ℤ → ZMod 4)
  exact ZMod.intCast_surjective

/-- The actual surjective integral coefficient misses the original nonzero
four-tensor kernel class. Every original integral kernel class is zero, so
j_π cannot be surjective onto ker(i⊗id_(ℤ/4)).

Source: the earned integral kernel vanishing and actual target class detector. -/
theorem integralCoefficientFour_kernel_not_surjective :
    ¬ Function.Surjective (sourceTensorKernelCoefficientMap sourceProjection.ker.subtype
      integralCoefficientFour) := by
  intro hs
  obtain ⟨x, hx⟩ := hs originalSourceKernelFourClass
  rw [originalSourceKernelIntegerClass_zero x, map_zero] at hx
  exact originalSourceKernelFourClass_nonzero hx.symm

/-- The original control retains a surjective coefficient, a nonzero actual
target tensor-kernel class, and a non-surjective induced kernel map. No flatness,
right-exact kernel functor or expected obstruction premise is supplied.

Source: actual integer residue representatives, unit tensor square and original detector. -/
theorem surjectiveOriginalCoefficientNonSurjectiveKernelControl :
    Function.Surjective integralCoefficientFour ∧ originalSourceKernelFourClass ≠ 0 ∧
      ¬ Function.Surjective (sourceTensorKernelCoefficientMap sourceProjection.ker.subtype
        integralCoefficientFour) :=
  ⟨integralCoefficientFour_surjective, originalSourceKernelFourClass_nonzero,
    integralCoefficientFour_kernel_not_surjective⟩

end MathlibExtTest.OriginalSourceKernelCoefficientSurjectivity
