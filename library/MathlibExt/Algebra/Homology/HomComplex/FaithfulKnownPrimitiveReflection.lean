/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.AdditiveCoefficientHomotopyTransport

/-!
# Faithful reflection of actual primitive equations

A faithful additive coefficient functor reflects the differential equation
of an actual original cochain. It also reflects the difference equation
for two original primitives. These statements do not lift an arbitrary
target cochain and do not assert reflection of primitive existence.

If a target primitive is accompanied by an actual original preimage,
faithfulness proves that the preimage satisfies the original equation.
The preimage is explicit cochain data, not a supplied lifting factory.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex.HomComplex

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasZeroObject C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [HasZeroObject D]
  (Φ : C ⥤ D) [Φ.Additive] [Φ.Faithful]
  {P J : CochainComplex C ℤ} {m n : ℤ}

/-- Faithfulness reflects the original differential equation of a known primitive. -/
lemma faithful_known_primitive_iff (b : Cochain P J m) (z : Cocycle P J n) :
    δ m n (b.map Φ) = (z : Cochain P J n).map Φ ↔
      δ m n b = (z : Cochain P J n) := by
  rw [δ_map]
  constructor
  · exact faithful_cochain_map_injective Φ
  · exact congrArg (fun c : Cochain P J n ↦ c.map Φ)

/-- Faithfulness reflects the original equation between two actual primitive cochains. -/
lemma faithful_known_primitive_difference_iff (b b' : Cochain P J m)
    (z z' : Cocycle P J n) :
    δ m n (b.map Φ - b'.map Φ) =
        (z : Cochain P J n).map Φ - (z' : Cochain P J n).map Φ ↔
      δ m n (b - b') = (z - z' : Cochain P J n) := by
  rw [← Cochain.map_sub, ← Cochain.map_sub, δ_map]
  constructor
  · exact faithful_cochain_map_injective Φ
  · exact congrArg (fun c : Cochain P J n ↦ c.map Φ)

/-- An explicit original preimage of a target primitive is an original primitive. -/
lemma original_primitive_of_explicit_target_preimage (b : Cochain P J m)
    (z : Cocycle P J n)
    (c : Cochain ((Φ.mapHomologicalComplex (.up ℤ)).obj P)
      ((Φ.mapHomologicalComplex (.up ℤ)).obj J) m)
    (hc : b.map Φ = c) (hz : δ m n c = (z : Cochain P J n).map Φ) :
    δ m n b = (z : Cochain P J n) := by
  apply (faithful_known_primitive_iff Φ b z).1
  rw [hc]
  exact hz

end CochainComplex.HomComplex
