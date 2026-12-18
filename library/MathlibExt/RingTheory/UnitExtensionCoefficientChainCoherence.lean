/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.QuotientUnitIdealActionCoefficientNaturality

/-!
# Original coefficient chains retain actual unit-extension and ideal-action composition

A chain of actual compatible ring maps gives the same original
ideal, quotient-unit and invisible-kernel coefficient maps through
either route. The higher action square retains their native composition order.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uS uT

namespace MathlibExt.UnitExtensionCoefficients

open MathlibExt.SquareZeroBoundary

variable {R : Type uR} [Ring R] {S : Type uS} [Ring S] {T : Type uT} [Ring T]

/-- **Original ideal coefficient chains compose on the same original element.**
Fix arbitrary rings \(R,S,T\), actual two-sided ideals \(I,J,K\),
and original ring maps \(f:R\to S\), \(g:S\to T\) preserving the displayed ideals.
All coefficient, unit and action maps retain original ring elements and composition order.

For original \(a\in I\), the actual native coefficient of \(g\circ f\)
is the coefficient of \(f\) followed by \(g\). The composite ideal inclusion
is obtained from the two original membership inclusions.

Source: derived here.
-/
theorem idealCoefficientAddMap_chain (I : Ideal R) (J : Ideal S) (K : Ideal T)
    (f : R →+* S) (g : S →+* T) (hf : I ≤ J.comap f) (hg : J ≤ K.comap g) (a : I) :
    idealCoefficientAddMap I K (g.comp f) (fun x hx => hg (hf hx)) a =
      idealCoefficientAddMap J K g hg (idealCoefficientAddMap I J f hf a) := rfl

/-- **The actual quotient-unit coefficient chain retains original unit values.**
Fix arbitrary rings \(R,S,T\), actual two-sided ideals \(I,J,K\),
and original ring maps \(f:R\to S\), \(g:S\to T\) preserving the displayed ideals.
All coefficient, unit and action maps retain original ring elements and composition order.

For original \(q\in(R/I)^\times\), the direct native coefficient map
for \(g\circ f\) equals the two actual quotient-unit maps in their original order.
Native quotient representatives and ring-map composition prove the equality.

Source: derived here.
-/
theorem quotientUnitCoefficientMap_chain (I : Ideal R) [I.IsTwoSided]
    (J : Ideal S) [J.IsTwoSided] (K : Ideal T) [K.IsTwoSided]
    (f : R →+* S) (g : S →+* T) (hf : I ≤ J.comap f) (hg : J ≤ K.comap g)
    (q : (R ⧸ I)ˣ) :
    quotientUnitCoefficientMap I K (g.comp f) (fun x hx => hg (hf hx)) q =
      quotientUnitCoefficientMap J K g hg (quotientUnitCoefficientMap I J f hf q) := by
  apply Units.ext
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective q.val
  change Ideal.quotientMap K (g.comp f) (fun x hx => hg (hf hx)) q.val =
    Ideal.quotientMap K g hg (Ideal.quotientMap J f hf q.val)
  rw [← hr, Ideal.quotientMap_mk, Ideal.quotientMap_mk, Ideal.quotientMap_mk] <;> rfl

/-- **Original invisible-kernel unit coefficient chains compose in native order.**
Fix arbitrary rings \(R,S,T\), actual two-sided ideals \(I,J,K\),
and original ring maps \(f:R\to S\), \(g:S\to T\) preserving the displayed ideals.
All coefficient, unit and action maps retain original ring elements and composition order.

For original \(u\) in the native reduction kernel, the direct coefficient
map of \(g\circ f\) is the original coefficient map of \(f\) followed by \(g\).
The native mapped unit values and inverse representatives are retained.

Source: derived here.
-/
theorem invisibleKernelUnitCoefficientMap_chain (I : Ideal R) [I.IsTwoSided]
    (J : Ideal S) [J.IsTwoSided] (K : Ideal T) [K.IsTwoSided]
    (f : R →+* S) (g : S →+* T) (hf : I ≤ J.comap f) (hg : J ≤ K.comap g)
    (u : (idealUnitReduction I).ker) :
    invisibleKernelUnitCoefficientMap I K (g.comp f) (fun x hx => hg (hf hx)) u =
      invisibleKernelUnitCoefficientMap J K g hg
        (invisibleKernelUnitCoefficientMap I J f hf u) := by
  apply Subtype.ext
  apply Units.ext
  rfl

/-- **The actual quotient-unit ideal action retains original coefficient-chain coherence.**
Fix arbitrary rings \(R,S,T\), actual two-sided ideals \(I,J,K\),
and original ring maps \(f:R\to S\), \(g:S\to T\) preserving the displayed ideals.
All coefficient, unit and action maps retain original ring elements and composition order.

For zero original products in \(I,K\), the coefficient of the original
action \(q\cdot a\) under \(g\circ f\) equals the actual target action on
the two-step original ideal coefficient and quotient-unit coefficient values.

Source: derived here.
-/
theorem quotientUnitIdealAction_coefficient_chain (I : Ideal R) [I.IsTwoSided]
    (J : Ideal S) [J.IsTwoSided] (K : Ideal T) [K.IsTwoSided]
    (f : R →+* S) (g : S →+* T) (hf : I ≤ J.comap f) (hg : J ≤ K.comap g)
    (hI : ∀ a : R, a ∈ I → ∀ b : R, b ∈ I → a * b = 0)
    (hK : ∀ a : T, a ∈ K → ∀ b : T, b ∈ K → a * b = 0)
    (q : (R ⧸ I)ˣ) (a : I) :
    idealCoefficientAddMap J K g hg (idealCoefficientAddMap I J f hf
      (quotientUnitIdealAction I hI q a)) =
      quotientUnitIdealAction K hK
        (quotientUnitCoefficientMap J K g hg (quotientUnitCoefficientMap I J f hf q))
        (idealCoefficientAddMap J K g hg (idealCoefficientAddMap I J f hf a)) := by
  rw [← idealCoefficientAddMap_chain, quotientUnitIdealAction_coefficient_naturality,
    quotientUnitCoefficientMap_chain, idealCoefficientAddMap_chain]

end MathlibExt.UnitExtensionCoefficients
