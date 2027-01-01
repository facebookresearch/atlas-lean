/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.FundamentalGroupoid.MarkedLoopCriteria
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Connected.TotallyDisconnected

/-! # Endpoint replacement, the closing obstruction, and distinct replacement classes -/

open FundamentalGroupoid CategoryTheory Function Set
open scoped unitInterval

noncomputable section
namespace EndpointReplacementTest

private abbrev axis : Set (ℝ × ℝ) := {z | z.2 = 0}
private instance axis_pathConnected : PathConnectedSpace axis := by
  have hc : Convex ℝ axis := by
    intro x hx y hy a b _ _ _; change a * x.2 + b * y.2 = 0
    rw [show x.2 = 0 from hx, show y.2 = 0 from hy]; ring
  exact isPathConnected_iff_pathConnectedSpace.mp (hc.isPathConnected ⟨(0, 0), rfl⟩)
private abbrev leftEnd : axis := ⟨(0, 0), rfl⟩
private abbrev rightEnd : axis := ⟨(2, 0), rfl⟩
private def excursion : Path leftEnd.val rightEnd.val where
  toFun t := (2 * t.val, 4 * t.val * (1 - t.val))
  continuous_toFun := by fun_prop
  source' := by norm_num [leftEnd]
  target' := by norm_num [rightEnd]

-- The literal path leaves the subspace at its midpoint. The replacement fixes both endpoints
-- and needs only an ambient homotopy, not equality of the two parametrized paths.
example : ∃ u : Path leftEnd rightEnd, excursion.Homotopic (u.map continuous_subtype_val) ∧
    excursion ≠ u.map continuous_subtype_val := by
  let f : C(axis, ℝ × ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
  have hs : Surjective (FundamentalGroup.map f leftEnd) := fun g => ⟨1, Subsingleton.elim ..⟩
  obtain ⟨u, hu⟩ := (surjective_subtype_iff_endpoint_replacement axis leftEnd).mp hs _ _ excursion
  refine ⟨u, hu, fun he => ?_⟩
  let t : I := ⟨1 / 2, by constructor <;> norm_num⟩
  have e := congrArg (fun p : Path leftEnd.val rightEnd.val => (p t).2) he
  have hz : (u t).val.2 = 0 := (u t).property
  change 4 * t.val * (1 - t.val) = (u t).val.2 at e
  rw [hz] at e; norm_num [t] at e

private abbrev T := AddCircle (1 : ℝ)
private abbrev proj : C(ℝ, T) := ⟨(↑), QuotientAddGroup.continuous_mk⟩
private abbrev cov : IsCoveringMap proj := AddCircle.isCoveringMap_coe 1
private abbrev stay : Path (proj 0) (proj 1) :=
  (Path.refl (proj 0)).cast rfl (AddCircle.coe_period 1)
private abbrev travel : Path (0 : ℝ) 1 := Path.segment 0 1

-- The endpoints 0 and 1 above the same circle point are prescribed separately. The constant
-- circle path stays on sheet zero, whereas the image of the interval path ends on sheet one.
example : let l := (Path.refl (0 : ℝ)).map proj.continuous
    let r := travel.map proj.continuous
    closePathEquiv l r (.mk stay) ∉ (FundamentalGroup.map proj 0).range ∧
      closePathEquiv l r (.mk r) ∈ (FundamentalGroup.map proj 0).range := by
  intro l r; constructor
  · intro h
    obtain ⟨u, hu⟩ := (exists_replacement_iff_mem_range proj (Path.refl 0) travel stay).mpr h
    have e : (cov.monodromy (.mk stay) ⟨0, rfl⟩).val = (0 : ℝ) :=
      cov.monodromy_eq_apply_one (Γ := ContinuousMap.const I 0) rfl rfl
    rw [Path.Homotopic.Quotient.eq.mpr hu, Path.Homotopic.Quotient.mk_map] at e
    have moved : (cov.monodromy ((Path.Homotopic.Quotient.mk u).map proj) ⟨0, rfl⟩).val =
        (1 : ℝ) := congrArg Subtype.val (cov.monodromy_map (.mk u))
    exact one_ne_zero (moved.symm.trans e)
  · exact (exists_replacement_iff_mem_range proj (Path.refl 0) travel r).mp ⟨travel, .refl _⟩

private abbrev loop (n : ℤ) : Path (0 : T) 0 := AddCircle.zsmulLoop 1 0 n
private abbrev elt (n : ℤ) : FundamentalGroup T 0 := .of (.mk (loop n))
private lemma wind (n : ℤ) : (AddCircle.windingNumberIso (0 : T) (elt n)).toAdd = n :=
  AddCircle.windingNumber_zsmulLoop 0 n

private lemma close_value (i j k : ℤ) :
    (AddCircle.windingNumberIso (0 : T) (closePathEquiv (loop i) (loop j) (.mk (loop k)))).toAdd =
      i + k - j := by
  have eq : closePathEquiv (loop i) (loop j) (.mk (loop k)) = (elt j)⁻¹ * elt k * elt i := by
    rw [closePathEquiv_mk]; rfl
  simp only [eq, map_mul (AddCircle.windingNumberIso (0 : T)),
    map_inv (AddCircle.windingNumberIso (0 : T))]
  change -(AddCircle.windingNumberIso (0 : T) (elt j)).toAdd +
    (AddCircle.windingNumberIso (0 : T) (elt k)).toAdd +
    (AddCircle.windingNumberIso (0 : T) (elt i)).toAdd = _
  rw [wind, wind, wind]; abel

-- The two closing paths have different winding. Collapsing the circle identifies the
-- chosen reference class (+1) and another class (−1) in the target, but their kernel
-- coordinates differ: the reference is zero and the other coordinate is −2.
example : let f := ContinuousMap.const T ()
    let U := Path.Homotopic.Quotient.mk (loop 1)
    let V := Path.Homotopic.Quotient.mk (loop (-1))
    let K := replacementFiberEquivKer f (loop 2) (loop 5) U
    ∃ h : V.map f = U.map f, K ⟨U, rfl⟩ = 1 ∧
      (AddCircle.windingNumberIso (0 : T) (K ⟨V, h⟩).val).toAdd = -2 := by
  intro f U V K; refine ⟨Subsingleton.elim .., replacementFiberEquivKer_self .., ?_⟩
  change (AddCircle.windingNumberIso (0 : T)
    (replacementFiberEquivKer f (loop 2) (loop 5) U _).val).toAdd = -2
  rw [replacementFiberEquivKer_apply, map_mul, map_inv]
  change -(AddCircle.windingNumberIso (0 : T) (closePathEquiv _ _ U)).toAdd +
    (AddCircle.windingNumberIso (0 : T) (closePathEquiv _ _ V)).toAdd = -2
  rw [close_value, close_value]; norm_num

-- Loop surjectivity alone misses paths between distinct source components.
example : let f := ContinuousMap.const Bool ()
    (∀ b, Surjective (FundamentalGroup.map f b)) ∧ ¬(FundamentalGroupoid.map f).Full := by
  intro f; refine ⟨fun _ _ => ⟨1, Subsingleton.elim ..⟩, fun hf => ?_⟩
  obtain ⟨w, _⟩ := (full_iff_endpoint_replacement f).mp hf false true (Path.refl ())
  have h := pathComponent_subset_component false (show Joined false true from ⟨w⟩)
  rw [connectedComponent_eq_singleton] at h; cases (show true = false from h)

-- For the collapse of the circle, one mark meets its only component. All target paths can
-- be replaced, but the functor is not faithful: the chosen nonzero winding is killed.
example : let f := ContinuousMap.const T ()
    (FundamentalGroupoid.map f).Full ∧ (FundamentalGroupoid.map f).EssSurj ∧
      ¬ (FundamentalGroupoid.map f).IsEquivalence := by
  intro f
  have marks (a : T) : ∃ o ∈ ({0} : Set T), Joined o a :=
    ⟨0, rfl, ⟨PathConnectedSpace.somePath _ _⟩⟩
  have compBij : Bijective (TopCat.zerothHomotopyMap (TopCat.ofHom f)) :=
    ⟨fun _ _ _ => Subsingleton.elim .., fun _ => ⟨.mk 0, Subsingleton.elim ..⟩⟩
  have notInj : ¬ Injective (FundamentalGroup.map f 0) := by
    intro hi
    have e := congrArg (fun g => (AddCircle.windingNumberIso (0 : T) g).toAdd)
      (hi (a₁ := elt 1) (a₂ := elt 0) (Subsingleton.elim ..))
    change (AddCircle.windingNumberIso (0 : T) (elt 1)).toAdd =
      (AddCircle.windingNumberIso (0 : T) (elt 0)).toAdd at e
    rw [wind, wind] at e; norm_num at e
  refine ⟨(full_iff_components_and_loops f {0} marks).mpr
    ⟨compBij.1, fun _ _ _ => ⟨1, Subsingleton.elim ..⟩⟩,
    (essSurj_iff_components f).mpr compBij.2, fun h => ?_⟩
  exact notInj (((isEquivalence_iff_components_and_loops f {0} marks).mp h).2 0 rfl).1

-- A map may give every path class between its own image points, uniquely, yet miss an
-- entire target component. This differs from either of the preceding failures.
example : let f := ContinuousMap.const Unit false
    (FundamentalGroupoid.map f).Full ∧ (FundamentalGroupoid.map f).Faithful ∧
      ¬ (FundamentalGroupoid.map f).EssSurj := by
  intro f
  have marks (x : Unit) : ∃ o ∈ ({()} : Set Unit), Joined o x :=
    ⟨(), rfl, ⟨PathConnectedSpace.somePath _ _⟩⟩
  refine ⟨(full_iff_endpoint_replacement f).mpr ?_, (faithful_iff_marked_loops f {()} marks).mpr
    (fun _ _ _ _ _ => Subsingleton.elim ..), fun h => ?_⟩
  · rintro ⟨⟩ ⟨⟩ v
    have eq : v = (Path.refl ()).map f.continuous := by
      apply Path.ext; funext t
      exact (TotallyDisconnectedSpace.eq_of_continuous v v.continuous t 0).trans v.source
    exact ⟨Path.refl (), eq ▸ Path.Homotopic.refl _⟩
  · obtain ⟨q, hq⟩ := (essSurj_iff_components f).mp h (.mk true)
    obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective q
    have j : Joined false true := Quotient.exact (s := pathSetoid Bool) hq
    have he := pathComponent_subset_component false j
    rw [connectedComponent_eq_singleton] at he; cases (show true = false from he)

end EndpointReplacementTest
