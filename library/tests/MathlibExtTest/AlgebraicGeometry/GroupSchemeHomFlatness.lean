/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ConstantGroupScheme
public import MathlibExt.AlgebraicGeometry.GroupSchemeHomFlatness

/-!
# Tests for flatness at one point of a group homomorphism

The first example uses the identity on the trivial group scheme over the rationals. The second
uses a flat stalk on one component of the constant group of order two to prove flatness on the
other component.
-/

open CategoryTheory Limits AlgebraicGeometry
open WantedExt.AlgebraicGeometry.GroupSchemes

noncomputable section

namespace MathlibExtTest.GroupSchemeHomFlatness

/-- **The trivial group scheme over the rationals.** Its identity is flat by the one-point test. -/
public theorem trivialIdentity : Flat (𝟙 (Spec (.of ℚ))) := by
  let G := Grp.trivial (Over (Spec (.of ℚ)))
  have hft : isFiniteTypeOverField ℚ G := by
    change LocallyOfFiniteType (𝟙 _) ∧ QuasiCompact (𝟙 (Spec (.of ℚ)))
    exact ⟨inferInstance, inferInstance⟩
  exact flat_of_exists_flat_stalkMap_of_groupHom hft hft (𝟙 G.X)
    (((groupSchemeCharacterization _).2 G G _).mp inferInstance)
    ⟨IsLocalRing.closedPoint ℚ, Flat.stalkMap (𝟙 (Spec (.of ℚ))) _⟩

/-- **Flatness across two components.** On the constant group of order two over $k$, the identity
has a flat stalk on component $1$ by applying the one-point criterion on component $0$. -/
public theorem otherComponent (k : Type) [Field k] :
    (Scheme.Hom.stalkMap (𝟙 (Scheme.constant (Spec (.of k)) (Multiplicative (ZMod 2))).left)
      (Sigma.ι (fun _ : Multiplicative (ZMod 2) ↦ Spec (.of k)) (Multiplicative.ofAdd 1)
        (IsLocalRing.closedPoint k))).hom.Flat := by
  let G := Grp.mk (Scheme.constant (Spec (.of k)) (Multiplicative (ZMod 2)))
  let point (i : ZMod 2) : G.X.left :=
    Sigma.ι (fun _ : Multiplicative (ZMod 2) ↦ Spec (.of k)) (Multiplicative.ofAdd i)
      (IsLocalRing.closedPoint k)
  have hft : isFiniteTypeOverField k G := by
    change LocallyOfFiniteType (Scheme.constant (Spec (.of k)) (Multiplicative (ZMod 2))).hom ∧ _
    exact ⟨inferInstance, inferInstance⟩
  have hmul : preservesMultiplication G G (𝟙 G.X) :=
    ((groupSchemeCharacterization _).2 G G _).mp inferInstance
  have hflat := flat_of_exists_flat_stalkMap_of_groupHom hft hft (𝟙 G.X) hmul
    ⟨point 0, RingHom.Flat.of_bijective ((ConcreteCategory.isIso_iff_bijective _).mp
      (inferInstanceAs (IsIso (Scheme.Hom.stalkMap (𝟙 G.X.left) (point 0)))))⟩
  exact (Flat.iff_flat_stalkMap _).mp hflat (point 1)

end MathlibExtTest.GroupSchemeHomFlatness
