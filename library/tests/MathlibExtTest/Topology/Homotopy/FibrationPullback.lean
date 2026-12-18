/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.FibrationPullback
import Mathlib.Topology.Connected.PathConnected

/-!
# Tests for strict and homotopy pullbacks of fibrations
-/

open CategoryTheory Limits TopCat ContinuousMap Set Topology
open scoped MonoidalCategory

namespace MathlibExtTest.FibrationPullback

private abbrev E := TopCat.of (Bool × ℝ)
private abbrev B := TopCat.of ℝ
private abbrev p : E ⟶ B := TopCat.ofHom ContinuousMap.snd

-- This is lifting for all parameter spaces, not just disk-parameterized homotopies.
private theorem projection_lifts (W : TopCat.{0}) : HasLiftingProperty (ι₀ (X := W)) p := by
  constructor; intro a b sq
  let l : W ⊗ TopCat.I ⟶ E := TopCat.ofHom (⟨fun z ↦ ((a z.1).1, b z),
    ((continuous_fst.comp a.hom.continuous).comp continuous_fst).prodMk b.hom.continuous⟩ :
      C((W ⊗ TopCat.I : TopCat), Bool × ℝ))
  refine CommSq.HasLift.mk' ⟨l, ConcreteCategory.hom_ext _ _ (fun w ↦ ?_), rfl⟩
  change ((a w).1, b (w, 0)) = a w
  exact Prod.ext rfl (ConcreteCategory.congr_hom sq.w w).symm

-- The two points over 1 give distinct components of the actual homotopy fiber; in both
-- cases the stored path is genuinely the constant path at 1.
example : let e := fiberEquivHomotopyFiber p projection_lifts (1 : ℝ)
    let a : p ⁻¹' {(1 : ℝ)} := ⟨(false, 1), rfl⟩
    let b : p ⁻¹' {(1 : ℝ)} := ⟨(true, 1), rfl⟩
    homotopyFiberPath p 1 (e a) = ContinuousMap.const TopCat.I 1 ∧
    ¬ Joined (e a) (e b) := by
  intro e a b; refine ⟨fiberEquivHomotopyFiber_path .., ?_⟩; rintro ⟨q⟩
  let bit : C(homotopyFiber p 1, Bool) := ContinuousMap.fst.comp (homotopyFiberToTotal p 1).hom
  let w := q.map bit.continuous
  have h := (isPreconnected_range w.continuous).subsingleton
    (Set.mem_range_self (f := ⇑w) 0) (Set.mem_range_self (f := ⇑w) 1)
  have he : bit (e a) = bit (e b) := w.source.symm.trans (h.trans w.target)
  change (homotopyFiberToTotal p 1 (e a)).1 = (homotopyFiberToTotal p 1 (e b)).1 at he
  have ha := congrArg (fun k : Bool × ℝ ↦ k.1)
    (fiberEquivHomotopyFiber_total p projection_lifts 1 a)
  have hb := congrArg (fun k : Bool × ℝ ↦ k.1)
    (fiberEquivHomotopyFiber_total p projection_lifts 1 b)
  exact Bool.noConfusion (show false = true from ha.symm.trans (he.trans hb))

-- Lifting cannot be omitted: the constant map from a point to 0 in the interval has no
-- strict point over 1, but the identity path supplies a point of the homotopy fiber over 1.
private abbrev U := TopCat.of Unit
private abbrev interval := TopCat.of unitInterval
private abbrev atZero : U ⟶ interval := TopCat.const 0
private abbrev atOne : TopCat.of PUnit.{1} ⟶ interval := TopCat.const 1

example : IsEmpty (atZero ⁻¹' {(1 : unitInterval)}) ∧ Nonempty (homotopyFiber atZero 1) := by
  refine ⟨⟨fun x ↦ (zero_ne_one (show (0 : unitInterval) = 1 from x.2)).elim⟩, ?_⟩
  let j := prod.lift (𝟙 U) (TopCat.const (Y := TopCat.of PUnit.{1}) PUnit.unit)
  let l : U ⟶ pathObject interval := TopCat.const (ContinuousMap.ofClass TopCat.I.homeomorph)
  have h : j ≫ prod.map atZero atOne = l ≫ pathEndpoints interval := by
    apply prod.hom_ext
    · simp only [Category.assoc, prod.map_fst, pathEndpoints, prod.lift_fst]
      exact ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
    · simp only [Category.assoc, prod.map_snd, pathEndpoints, prod.lift_snd]
      exact ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
  exact ⟨(pullback.lift j l h) ()⟩

-- A genuinely moving path starts above 0 and ends at 1. The inverse supplied by the
-- fiber-homotopy theorem must land above 1, not above its path's starting coordinate.
example : ∃ (r : homotopyPullback p (𝟙 B) ⟶ E) (w : homotopyPullback p (𝟙 B)),
    p (homotopyPullbackLeft p (𝟙 B) w) = 0 ∧ p (r w) = 1 := by
  let j : TopCat.of Unit ⟶ E ⨯ B := prod.lift (TopCat.const (false, (0 : ℝ))) (TopCat.const 1)
  let l : TopCat.of Unit ⟶ pathObject B := TopCat.const
    (⟨fun t ↦ (TopCat.I.homeomorph t : ℝ), continuous_subtype_val.comp
      TopCat.I.homeomorph.continuous⟩ : C(TopCat.I, ℝ))
  have h : j ≫ prod.map p (𝟙 B) = l ≫ pathEndpoints B := by
    apply prod.hom_ext
    · simp only [Category.assoc, prod.map_fst, pathEndpoints, prod.lift_fst]
      rw [← Category.assoc, show j ≫ prod.fst = TopCat.const (false, (0 : ℝ)) from prod.lift_fst ..]
      rfl
    · simp only [Category.assoc, prod.map_snd, pathEndpoints, prod.lift_snd, Category.comp_id]
      exact (prod.lift_snd ..).trans rfl
  let k := pullback.lift j l h
  have hpath : k ≫ homotopyPullbackPath p (𝟙 B) = l := pullback.lift_snd ..
  have h₀ := ConcreteCategory.congr_hom (homotopyPullbackPath_evalZero p (𝟙 B)) (k ())
  have h₁ := ConcreteCategory.congr_hom (homotopyPullbackPath_evalOne p (𝟙 B)) (k ())
  obtain ⟨r, hr, _, _⟩ := exists_mappingPathInverse p projection_lifts
  refine ⟨r, k (), h₀.symm.trans ?_, (ConcreteCategory.congr_hom hr _).trans (h₁.symm.trans ?_)⟩
  · exact DFunLike.congr_fun (ConcreteCategory.congr_hom hpath ()) 0
  · exact DFunLike.congr_fun (ConcreteCategory.congr_hom hpath ()) 1

end MathlibExtTest.FibrationPullback
