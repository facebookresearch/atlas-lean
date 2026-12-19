/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: toskua
-/
module

public import MathlibExt.Algebra.Module.TensorCoefficientImageScalarExactRows
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Module.ULift

/-!
# Native common-carrier short exact rows of scalar boundary readouts

Keep an original exact coefficient pair f,g, a surjective last map g,
source i:M→N and scalar r annihilating C₂. Write D for the original
connecting map and ℓ:T/range(D)→T for its scalar readout. The already
earned row ker(ℓ)→T/range(D)→range(r•id_T) is short exact.

Canonical native ULift module equivalences put these three original
modules in one carrier universe containing every independent ring/module
world, the original connecting height, and a further arbitrary height.
ModuleCat.shortComplexOfConj constructs the native row. Its component
readers retain the original kernel inclusion and scalar image value.
No new lift instances, abstract short-exact factory, or expected chart
is introduced.

Common notation: \(D\) is the original boundary, \(T\) its target, and
\(A=T/\operatorname{range}D\), \(q_D:T\to A\), \(\ell(q_Dy)=ry\).
\(\mathcal S\) denotes the actual native common-carrier scalar row.

Source: the actual scalar exact row, ULift.moduleEquiv and the native
ModuleCat.shortComplexOfConj short-exact theorem.
-/

public section

noncomputable section

set_option autoImplicit false

namespace MathlibExt.TensorCoefficientImageScalarNativeShortExact

open CategoryTheory
open MathlibExt.TensorCoefficientImageRows
open MathlibExt.TensorCoefficientImageScalarObstructions
open MathlibExt.TensorCoefficientImageScalarExactRows

universe uR uM uN u0 u1 u2 uH uJ

variable {R : Type uR} [CommRing R]
variable {M : Type uM} {N : Type uN}
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable {C₀ : Type u0} {C₁ : Type u1} {C₂ : Type u2}
variable [AddCommGroup C₀] [Module R C₀] [AddCommGroup C₁] [Module R C₁]
variable [AddCommGroup C₂] [Module R C₂]
variable (f : C₀ →ₗ[R] C₁) (g : C₁ →ₗ[R] C₂)
variable (hfg : Function.Exact f g) (hg : Function.Surjective g) (i : M →ₗ[R] N)
variable (r : R) (hr : ∀ c : C₂, r • c = 0)

/-- Canonical ULift and the native conjugation constructor give the
actual scalar row in ModuleCat over one common carrier. Its height
contains uR,uM,uN,u0,u1,u2,uH and an independent extra uJ; the original
boundary and scalar witnesses are retained.

\(\mathcal S=\operatorname{ULift}(\ker\ell\to A\to\operatorname{range}(r\,\mathrm{id}_T))\).

Source: the actual exact row and native ModuleCat.shortComplexOfConj. -/
def tensorImageConnectingScalarNativeShortComplex.{uR, uM, uN, u0, u1, u2, uH, uJ} :
    ShortComplex (ModuleCat.{max uJ (max uH (max uR (max uM (max uN
      (max u0 (max u1 u2))))))} R) := by
  let T := (f.lTensor N).range ⧸ (tensorImageSourceMap f i).range
  let A := T ⧸ (tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH}
    f g hfg hg i).range
  let B := (r • (LinearMap.id : T →ₗ[R] T)).range
  let ℓ := tensorImageConnectingScalarReadout.{uR, uM, uN, u0, u1, u2, uH}
    f g hfg hg i r hr
  exact ModuleCat.shortComplexOfConj
    (ULift.moduleEquiv :
      ULift.{max uJ (max uH (max uR (max uM (max uN (max u0 (max u1 u2))))))} ℓ.ker ≃ₗ[R]
        ℓ.ker)
    (ULift.moduleEquiv :
      ULift.{max uJ (max uH (max uR (max uM (max uN (max u0 (max u1 u2))))))} A ≃ₗ[R] A)
    (ULift.moduleEquiv :
      ULift.{max uJ (max uH (max uR (max uM (max uN (max u0 (max u1 u2))))))} B ≃ₗ[R] B)
    ℓ.ker.subtype
    (tensorImageConnectingScalarRangeReadout.{uR, uM, uN, u0, u1, u2, uH}
      f g hfg hg i r hr)
    (tensorImageConnectingScalarRangeReadout_exact f g hfg hg i r hr).linearMap_comp_eq_zero

/-- The actual common-carrier native scalar row is short exact. Its
first injectivity, middle exactness and last surjectivity are earned
from the original kernel and scalar-image representatives.

\(\mathcal S\text{ is short exact}\) at the specified common carrier.

Source: native conjugation short exactness and the actual scalar exact row. -/
theorem tensorImageConnectingScalarNativeShortExact :
    (tensorImageConnectingScalarNativeShortComplex.{uR, uM, uN, u0, u1, u2, uH, uJ}
      f g hfg hg i r hr).ShortExact := by
  unfold tensorImageConnectingScalarNativeShortComplex
  apply ModuleCat.shortComplexOfConj_shortExact
  · exact tensorImageConnectingScalarRangeReadout_exact f g hfg hg i r hr
  · exact tensorImageConnectingScalarResidualKernel_injective f g hfg hg i r hr
  · exact tensorImageConnectingScalarRangeReadout_surjective f g hfg hg i r hr

/-- Reading down the first native component at an original residual
kernel class x recovers x.val in the original boundary cokernel. The
common lift changes only its carrier height.

\(\operatorname{down}(\mathcal S.f(\operatorname{up}x))=x_{\rm val}\).

Source: canonical ULift module equivalences and native conjugation values. -/
theorem tensorImageConnectingScalarNative_first_value
    (x : (tensorImageConnectingScalarReadout.{uR, uM, uN, u0, u1, u2, uH}
      f g hfg hg i r hr).ker) :
    ((tensorImageConnectingScalarNativeShortComplex.{uR, uM, uN, u0, u1, u2, uH, uJ}
      f g hfg hg i r hr).f.hom (ULift.up x)).down = x.val := by
  rfl

/-- Reading down the last native component at an original cokernel
class z recovers the actual scalar readout ℓ(z) in T. The scalar image,
original boundary and both lift heights are unchanged.

\((\operatorname{down}(\mathcal S.g(\operatorname{up}z)))_{\rm val}=\ell(z)\).

Source: canonical ULift readers and the original range-restricted scalar map. -/
theorem tensorImageConnectingScalarNative_last_value
    (z : ((f.lTensor N).range ⧸ (tensorImageSourceMap f i).range) ⧸
      (tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH}
        f g hfg hg i).range) :
    (((tensorImageConnectingScalarNativeShortComplex.{uR, uM, uN, u0, u1, u2, uH, uJ}
      f g hfg hg i r hr).g.hom (ULift.up z)).down).val =
        tensorImageConnectingScalarReadout.{uR, uM, uN, u0, u1, u2, uH}
          f g hfg hg i r hr z := by
  rfl

end MathlibExt.TensorCoefficientImageScalarNativeShortExact
