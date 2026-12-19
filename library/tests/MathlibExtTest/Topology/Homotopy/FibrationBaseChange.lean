/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.FibrationBaseChange
import Mathlib.Analysis.Convex.Contractible

/-!
# Tests for homotopic base changes of a fibration
-/

open CategoryTheory Limits ContinuousMap TopCat Set Topology
open scoped MonoidalCategory

namespace MathlibExtTest.FibrationBaseChange

private abbrev R := TopCat.of ℝ
private abbrev E := TopCat.of (Bool × ℝ)
private abbrev p : E ⟶ R := TopCat.ofHom ContinuousMap.snd
private abbrev f : R ⟶ R := TopCat.const 0
private abbrev g : R ⟶ R := 𝟙 R

private theorem lifts (W : TopCat.{0}) : HasLiftingProperty (ι₀ (X := W)) p := by
  constructor; intro a b sq
  let l : W ⊗ TopCat.I ⟶ E := TopCat.ofHom (⟨fun z ↦ ((a z.1).1, b z),
    ((continuous_fst.comp a.hom.continuous).comp continuous_fst).prodMk b.hom.continuous⟩ :
      C((W ⊗ TopCat.I : TopCat), Bool × ℝ))
  refine CommSq.HasLift.mk' ⟨l, ConcreteCategory.hom_ext _ _ (fun w ↦ ?_), rfl⟩
  change ((a w).1, b (w, 0)) = a w
  exact Prod.ext rfl (ConcreteCategory.congr_hom sq.w w).symm

-- Base change from the zero map to the identity on R. At parameter 2 the old total
-- coordinate is over 0; its new total coordinate must be over 2, and the parameter stays 2.
example : ∃ (e : FiberHomotopyEquiv (pullback.fst f p).hom (pullback.fst g p).hom)
    (w : (pullback f p : TopCat)), p (pullback.snd f p w) = 0 ∧
      pullback.fst g p (e.forward w) = 2 ∧ p (pullback.snd g p (e.forward w)) = 2 := by
  have H : f.hom.Homotopic g.hom := by
    refine ⟨{ toFun z := (z.1 : ℝ) * z.2
              continuous_toFun := continuous_fst.subtype_val.mul continuous_snd
              map_zero_left := fun x ↦ zero_mul x
              map_one_left := fun x ↦ one_mul x }⟩
  obtain ⟨e⟩ := nonempty_fiberHomotopyEquiv_pullback_of_homotopic p lifts H
  let z : {w : R × E // f w.1 = p w.2} := ⟨(2, (false, 0)), rfl⟩
  let w := (pullbackIsoProdSubtype f p).inv z
  have ha : pullback.fst f p w = 2 := pullbackIsoProdSubtype_inv_fst_apply f p z
  have hb := (e.forward_over w).trans ha
  exact ⟨e, w, congrArg p (pullbackIsoProdSubtype_inv_snd_apply f p z), hb,
    (ConcreteCategory.congr_hom (pullback.condition (f := g) (g := p)) (e.forward w)).symm.trans hb⟩

-- Corollary 4.63 at a prescribed point, which need not be the point used by the contraction.
example : ∃ e : FiberHomotopyEquiv p.hom (ContinuousMap.fst : C(R × (p ⁻¹' {(3 : ℝ)}), R)),
    (e.forward (false, -2)).1 = -2 ∧ p (e.forward (false, -2)).2.val = 3 ∧
      p (e.backward (7, ⟨(true, 3), rfl⟩)) = 7 := by
  have : ContractibleSpace R := inferInstanceAs (ContractibleSpace ℝ)
  obtain ⟨e⟩ := nonempty_fiberHomotopyEquiv_prod_of_contractible p lifts 3
  exact ⟨e, e.forward_over _, (e.forward _).2.2, e.backward_over _⟩

-- Without lifting, even homotopic maps from a point to the interval can give one inhabited
-- pullback and one empty pullback, so the equivalence cannot be inferred just from homotopy.
private abbrev U := TopCat.of Unit
private abbrev J := TopCat.of unitInterval
private abbrev z : U ⟶ J := TopCat.const 0
private abbrev o : U ⟶ J := TopCat.const 1

example : z.hom.Homotopic o.hom ∧
    IsEmpty (FiberHomotopyEquiv (pullback.fst z z).hom (pullback.fst o z).hom) := by
  refine ⟨⟨Path.id.toHomotopyConst⟩, ⟨fun e ↦ ?_⟩⟩
  let w := (pullbackIsoProdSubtype z z).inv ⟨((), ()), rfl⟩
  have h := ConcreteCategory.congr_hom (pullback.condition (f := o) (g := z)) (e.forward w)
  exact one_ne_zero (show (1 : unitInterval) = 0 from h)

end MathlibExtTest.FibrationBaseChange
