/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: toskua
-/
module

public import MathlibExt.Algebra.Module.TensorCoefficientSemilinearAnnihilatorCoherence
public import MathlibExtTest.Algebra.Module.OriginalIntegerToModEightSemilinearData

/-!
# The actual zero target coefficient ideal under integer-to-mod-eight transport

Keep σ:ℤ→S=ℤ/8 and the actual residue identity as a σ-semilinear map
from the original ℤ-module ℤ/8 to the regular S-module. Its source
coefficient annihilator is exactly ker(σ), while the target coefficient
annihilator is zero, earned from multiplication by the native unit1.

The original nonzero integer scalar8 lies in the source ideal and is
killed by the actual semilinear ideal map. Hence that map is noninjective.
No scalar-regularity transport, faithful-reader assumption or expected
annihilator comparison is supplied.

Common notation: \(\sigma:\mathbb Z\to\mathbb Z/8\), \(I_R=\operatorname{Ann}_{\mathbb Z}(\mathbb Z/8)\),
\(I_S=\operatorname{Ann}_{\mathbb Z/8}(\mathbb Z/8)\), and \(r_8=8\) is the original scalar.

Source: original integer scalar values, native coefficient annihilator
membership and the actual semilinear ideal-map kernel/value laws.
-/

public section

noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.OriginalIntegerEightAnnihilatorTransport

open MathlibExt.TensorCoefficientSemilinearAnnihilatorMap
open MathlibExt.TensorCoefficientSemilinearAnnihilatorCoherence
open MathlibExtTest.OriginalIntegerToModEightSemilinearData

/-- The actual residue identity is surjective as a raw σ-semilinear
coefficient map, with each original residue as its own preimage.

\(\mathrm{id}:\mathbb Z/8\to_\sigma\mathbb Z/8\) is surjective on the actual residues.

Source: the literal residue-identity value. -/
theorem residueEightSemilinearIdentity_surjective :
    Function.Surjective residueEightSemilinearIdentity := by
  intro c
  exact ⟨c, rfl⟩

/-- The actual source coefficient ideal is precisely the original
integer-cast kernel: \(\operatorname{Ann}_{\mathbb Z}(\mathbb Z/8)=\ker\sigma\).
The equality is earned from the native scalar action at1 and its
original multiplication values.

\(\operatorname{Ann}_{\mathbb Z}(\mathbb Z/8)=\ker(\mathbb Z\to\mathbb Z/8)\).

Source: native annihilator membership and actual integer scalar multiplication. -/
theorem originalResidueEight_annihilator_eq_cast_kernel :
    Module.annihilator ℤ (ZMod 8) = RingHom.ker integerToEight := by
  apply Ideal.ext
  intro r
  constructor
  · intro hr
    have he := Module.mem_annihilator.mp hr (1 : ZMod 8)
    simpa [integerToEight, zsmul_eq_mul] using he
  · intro hr
    apply Module.mem_annihilator.mpr
    intro c
    rw [zsmul_eq_mul]
    change integerToEight r * c = 0
    rw [hr, zero_mul]

/-- The actual target coefficient ideal is zero:
\(\operatorname{Ann}_{\mathbb Z/8}(\mathbb Z/8)=0\).
This is proved from its native regular-module scalar value at1.

\(\operatorname{Ann}_{\mathbb Z/8}(\mathbb Z/8)=0\), earned from its native unit value.

Source: actual annihilator membership and the native ring unit. -/
theorem targetResidueEight_annihilator_zero :
    Module.annihilator (ZMod 8) (ZMod 8) = ⊥ := by
  apply le_antisymm
  · intro r hr
    have he := Module.mem_annihilator.mp hr (1 : ZMod 8)
    have hz : r = 0 := by simpa using he
    exact hz
  · exact bot_le

/-- The actual nonzero scalar8 is an element of the original source
coefficient ideal, with its native residue annihilation witness.

\(r_8=8\in\operatorname{Ann}_{\mathbb Z}(\mathbb Z/8)\).

Source: native annihilator membership and original residue-eight scalar values. -/
def originalEightCoefficientAnnihilator : Module.annihilator ℤ (ZMod 8) :=
  ⟨8, Module.mem_annihilator.mpr residueEight_scalar_eight_zero⟩

/-- The specified source coefficient-ideal element8 is nonzero, as an
original integer scalar rather than an abstract quotient representative.

\(r_8\ne0\) as the original integer ideal element.

Source: literal native ideal-subtype value and integer nonvanishing. -/
theorem originalEightCoefficientAnnihilator_nonzero : originalEightCoefficientAnnihilator ≠ 0 := by
  intro h
  have he := congrArg Subtype.val h
  change (8 : ℤ) = 0 at he
  norm_num at he

/-- The actual semilinear coefficient-ideal map kills the nonzero
original scalar8. Its value is the native integer cast σ(8)=0.

\(\iota_\sigma(r_8)=0\).

Source: actual ideal-map value and original integer cast into ℤ/8. -/
theorem originalEightCoefficientAnnihilator_transport_zero :
    coefficientSemilinearAnnihilatorMap integerToEight residueEightSemilinearIdentity
      residueEightSemilinearIdentity_surjective originalEightCoefficientAnnihilator = 0 := by
  apply Subtype.ext
  change integerToEight (8 : ℤ) = 0
  norm_num [integerToEight]

/-- The actual coefficient-ideal map is noninjective, with the specified
nonzero original scalar8 and its proved zero transport as witnesses.

\(\iota_\sigma\text{ is noninjective}\), with the original nonzero scalar-eight witness.

Source: the original scalar witness and earned ideal-map value. -/
theorem originalResidueEight_coefficientIdealMap_not_injective :
    ¬ Function.Injective (coefficientSemilinearAnnihilatorMap integerToEight
      residueEightSemilinearIdentity residueEightSemilinearIdentity_surjective) := by
  intro h
  have he := originalEightCoefficientAnnihilator_transport_zero
  have hz : coefficientSemilinearAnnihilatorMap integerToEight residueEightSemilinearIdentity
      residueEightSemilinearIdentity_surjective originalEightCoefficientAnnihilator =
    coefficientSemilinearAnnihilatorMap integerToEight residueEightSemilinearIdentity
      residueEightSemilinearIdentity_surjective 0 := by simpa only [map_zero] using he
  exact originalEightCoefficientAnnihilator_nonzero (h hz)

end MathlibExtTest.OriginalIntegerEightAnnihilatorTransport
