/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.JetArcFunctors
public import MathlibExt.AlgebraicGeometry.JetArcRepresentability
public import MathlibExt.AlgebraicGeometry.JetArcScheme.AffineLimit
public import Mathlib.CategoryTheory.Limits.Preorder
public import Mathlib.CategoryTheory.Limits.Yoneda

/-!
# The scheme of compatible jets

Let `X` be of finite type over a field `k`, with a representing jet model supplied for every
`n : ℕ`. Its jet schemes form a tower over the zeroth jet scheme. Affineness of truncation
gives a scheme limit, and Yoneda identifies its functor of points with the formal arc functor.

## References

* [L. Ein and M. Mustață, *Jet schemes and singularities*
  (§3)][ein-mustata-jet-schemes] (not read; unverified).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.JetArcFunctors

universe u

namespace MathlibExt.AlgebraicGeometry.JetArcFunctors

/-- The tower of supplied jet models, with the truncation induced by each disc inclusion. -/
def representedJetTower {k : Type u} [CommRing k] {X : OverBase k} (jets : ∀ n, JetModel k n X) :
    ℕᵒᵖ ⥤ OverBase k :=
  let P := (jetTower k X).copyObj (fun i ↦ yoneda.obj (jets i.unop).scheme)
    (fun i ↦ (jets i.unop).representation.symm)
  Functor.Faithful.div P yoneda (fun i ↦ (jets i.unop).scheme) (fun _ ↦ rfl)
    (fun {i j} f ↦ representedTruncation k (leOfHom f.unop) (jets i.unop) (jets j.unop))
    (fun {_ _ _} ↦ heq_of_eq (Yoneda.fullyFaithful.map_preimage _))

/-- For a finite-type scheme over a field, the tower of supplied jet models has a limit. -/
theorem hasLimit_representedJetTower {k : Type u} [Field k] {X : OverBase k}
    (finite : IsFiniteTypeOverBase k X) (jets : ∀ n, JetModel k n X) :
    HasLimit (representedJetTower jets) := by
  let o : IsTerminal (op (0 : ℕ)) := IsInitial.op ℕ isInitialBot
  have schemeLimit : HasLimit (representedJetTower jets ⋙ Over.forget _) :=
    Scheme.hasLimit_of_affine_to_terminal _ o fun i ↦
      WantedExt.AlgebraicGeometry.JetArcRepresentability.jetTruncationAffine k X finite 0 i.unop
        (Nat.zero_le _) (jets i.unop) (jets 0)
  have connected := isConnected_of_isTerminal _ o
  exact hasLimit_of_created (representedJetTower jets) (Over.forget _)

end MathlibExt.AlgebraicGeometry.JetArcFunctors

namespace WantedExt.AlgebraicGeometry.JetArcRepresentability

/-- The formal compatible jet limit is represented by an actual scheme. -/
public def arcScheme (k : Type u) [Field k] (X : OverBase k)
    (finite : IsFiniteTypeOverBase k X) (jets : ∀ n : ℕ, JetModel k n X) : ArcModel k X := by
  have towerLimit := hasLimit_representedJetTower finite jets
  let e : representedJetTower jets ⋙ yoneda ≅ jetTower k X :=
    NatIso.ofComponents (fun i ↦ (jets i.unop).representation) fun {i j} f ↦ by
      change yoneda.map (representedTruncation k (leOfHom f.unop) _ _) ≫ _ = _
      simp [representedTruncation, truncate]
      rfl
  exact ⟨limit (representedJetTower jets), preservesLimitIso yoneda _ ≪≫ HasLimit.isoOfNatIso e⟩

end WantedExt.AlgebraicGeometry.JetArcRepresentability
