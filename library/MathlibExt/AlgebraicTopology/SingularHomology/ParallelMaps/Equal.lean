/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularHomology.ParallelMaps.Extension
import Mathlib.Tactic

/-!
# Equal attaching maps and the marked splitting
-/

@[expose] public noncomputable section
open CategoryTheory AlgebraicTopology
open scoped unitInterval
namespace HomotopyCoequalizer
universe u
variable {X Y : TopCat.{u}} (f : X ⟶ Y) (R : AddCommGrpCat.{u}) (n : ℤ)

private def retractFn : Space f.hom f.hom → Y
  | .base y => y
  | .middle q => f q.2

private lemma retract_tube (q : I × X) : retractFn f (tube f.hom f.hom q) = f q.2 := by
  change retractFn f (cylinderFn _ _ q) = _
  unfold cylinderFn; split <;> first | rfl | split <;> rfl

@[no_expose] def retract : (cover f f).X ⟶ Y := TopCat.ofHom ⟨retractFn f,
  (continuous_iff _ _ _).mpr ⟨continuous_id, (f.hom.continuous.comp continuous_snd).congr
    (fun q => (retract_tube f q).symm)⟩⟩

lemma j_retract : j f f ≫ retract f = 𝟙 Y := by unfold retract; rfl

private abbrev back := ((H R n).map (retract f)).hom
private lemma retract_read (b : A Y R n) : back f R n (push f f R n b) = b := by
  change ((H R n).map (j f f) ≫ (H R n).map (retract f)) b = _
  rw [← Functor.map_comp, j_retract, (H R n).map_id]; rfl

private lemma boundary_onto : Function.Surjective (boundary f f R n) := by
  intro a; apply ((exact_sequence f f R n).2.2 a).mp
  change ((induced f R (n - 1)) a - (induced f R (n - 1)) a) = 0; exact sub_self _

/-- **Equal attaching maps split the homotopy-coequalizer homology.** If both ends use the
same continuous map $f:X\to Y$, then $H_n(Z)$ identifies with
$H_n(Y)\times H_{n-1}(X)$ for any abelian coefficient group. The first coordinate is
induced by the retraction which uses $f$ throughout the cylinder. The second coordinate is
the signed connecting map. This splitting uses equality of maps, not just of induced maps.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, Example 2.48, printed p. 151, for the exact sequence and
the two-identity case. The marked splitting for arbitrary equal attachments is derived here. -/
@[no_expose] def equalSplit : AZ f f R n ≃+ (A Y R n × A X R (n - 1)) := by
  let i := (push f f R n).toIntLinearMap
  let d := (boundary f f R n).toIntLinearMap
  let r := (back f R n).toIntLinearMap
  have ex : Function.Exact i d := (exact_sequence f f R n).2.1
  have hi : r.comp i = LinearMap.id := LinearMap.ext (retract_read f R n)
  exact ((ex.splitInjectiveEquiv (boundary_onto f R n)) ⟨r, hi⟩).val.toAddEquiv

lemma equalSplit_read (z : AZ f f R n) : equalSplit f R n z =
    (((H R n).map (retract f)) z, boundary f f R n z) := by unfold equalSplit; rfl

end HomotopyCoequalizer
