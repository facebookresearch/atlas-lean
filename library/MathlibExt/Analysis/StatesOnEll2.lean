/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.Module.Constructions
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# States on the bounded operators of ℓ²

The Hilbert space `ℓ²(ℕ)` and the states on `B(ℓ²)`: linear functionals `ψ` with `ψ 1 = 1` and
`ψ(T* T) ≥ 0`.

## References

* Operator Algebras and Representation Theory: Frames, Wavelets and Fractals, Oberwolfach Reports 8
  (2011), no. 1 (Report 17/2011), p. 902, DOI 10.4171/OWR/2011/17.
-/

@[expose] public section

namespace MathlibExt.Analysis.KadisonSingerPureStateExtensionOWR4807Problem001Wanted

open scoped ComplexOrder

/-- The Hilbert space `ℓ²(ℕ)`. -/
abbrev Ell2 : Type := lp (fun _ : ℕ => ℂ) 2

/-- A state on `B(ℓ²)`: a linear functional `ψ` with `ψ 1 = 1` and `ψ (T* T) ≥ 0` for all `T`. -/
def IsState (ψ : (Ell2 →L[ℂ] Ell2) →ₗ[ℂ] ℂ) : Prop :=
  ψ 1 = 1 ∧ ∀ T, 0 ≤ ψ (star T * T)

end MathlibExt.Analysis.KadisonSingerPureStateExtensionOWR4807Problem001Wanted
