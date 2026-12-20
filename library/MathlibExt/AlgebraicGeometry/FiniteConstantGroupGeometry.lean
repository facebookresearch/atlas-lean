/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicFinitePermutationModels
import MathlibExt.AlgebraicGeometry.ConstantGroupScheme

/-!
# The finite constant group on the spectrum of a product

Transport the coproduct group scheme across the canonical isomorphism to `Spec (H → k)`.
Each coproduct inclusion becomes evaluation at its index, so multiplication on these points
has the same order as multiplication in `H`.

Sources: The Stacks Project, Tag 03YW; Voevodsky, *Reduced power operations in motivic
cohomology*, Construction 5.3 (arXiv:math/0107109v1).
-/

namespace WantedExt.AlgebraicGeometry.MotivicPermutationBundleWanted

open CategoryTheory Limits CartesianMonoidalCategory _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.MotivicFinitePermutationModels
open scoped MonObj

/-- Construct the finite etale group structure on the literal Spec of the finite product. -/
@[instance_reducible]
public noncomputable def finiteConstantGroup (k H : Type) [Field k] [Group H] [Fintype H] :
    ConstantGroupGeometry (k := k) (H := H) := by
  let S := Spec (CommRingCat.of k)
  let e : Scheme.constant S H ≅ constantScheme (k := k) (H := H) :=
    Over.isoMk (Scheme.constantIsoSpec k H) (Scheme.constant_hom_eq k H).symm
  let j (h : H) : Over.mk (𝟙 S) ⟶ Scheme.constant S H :=
    Over.homMk (Sigma.ι (fun _ : H ↦ S) h) (Sigma.ι_comp_desc (fun _ : H ↦ 𝟙 S) h)
  have hj (h : H) : j h ≫ e.hom = constantPoint (k := k) h := by
    apply Over.OverMorphism.ext
    exact ι_sigmaSpec.{0, 0} (fun _ : H ↦ CommRingCat.of k) h
  have hindex (h : H) (x : S) : Scheme.constantHomEquiv S H _ (j h) x = h :=
    Scheme.constantIndex_ι h x
  have hmul (a b : H) : j a * j b = j (a * b) := by
    apply (Scheme.constantHomEquiv S H _).injective
    rw [Scheme.constantHomEquiv_mul]
    ext x
    exact (congrArg₂ (· * ·) (hindex a x) (hindex b x)).trans (hindex (a * b) x).symm
  letI : GrpObj (constantScheme (k := k) (H := H)) := GrpObj.ofIso e
  haveI : IsMonHom e.hom := isMonHom_ofIso e
  refine { group := ‹GrpObj _›, finite := ?_, etale := ?_, multiplication := ?_ }
  · rw [← Over.w e.inv]
    exact inferInstanceAs (IsFinite (e.inv.left ≫ (Scheme.constant S H).hom))
  · rw [← Over.w e.inv]
    exact inferInstanceAs (Etale (e.inv.left ≫ (Scheme.constant S H).hom))
  · intro a b
    change constantPoint (k := k) a * constantPoint (k := k) b = constantPoint (k := k) (a * b)
    rw [← hj, ← hj, ← hj, ← MonObj.mul_comp, hmul]

end WantedExt.AlgebraicGeometry.MotivicPermutationBundleWanted
