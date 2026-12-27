/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.ZMod.Basic
import MathlibExtTest.Topology.Covering.DoubleSimplex
import MathlibExt.AlgebraicTopology.SingularHomology.DoubleCover.SignTensor

open CategoryTheory Limits HomologicalComplex DoubleCover.Exchange DoubleCoverTest
open scoped Simplicial TensorProduct

noncomputable section

private abbrev V := ModuleCat.of ℤ ℤ
private abbrev U := chains V upstairs
private abbrev B := chains V downstairs

private abbrev gen (n : ℕ) (b : Bool) (k : ℤ) : U.X n :=
  (TopCat.toSSet.obj upstairs).ιChainComplex (R := V) (constSimplex n b) k

private lemma swap_gen (n : ℕ) (b : Bool) (k : ℤ) :
    (data.swapChains V).f n (gen n b k) = gen n (!b) k := by
  have h := ConcreteCategory.congr_hom
    (SSet.ι_chainComplexMap_f _ _ (TopCat.toSSet.map data.exchangeMap) V (constSimplex n b)) k
  change _ = (TopCat.toSSet.obj upstairs).ιChainComplex (R := V) (data.mate _) k at h
  rw [mate_const] at h; exact h

-- A signed difference is zero on equal sheet values, even in positive chain degree.
example : (data.difference V).f 3 (gen 3 true 5 + gen 3 false 5) = 0 := by
  apply (data.difference_zero_iff_norm V 3 _).mpr
  refine ⟨gen 3 true 5, ?_⟩; rw [swap_gen, Bool.not_true]

-- Transfer over a projected generator counts the two *distinct* lifts, not twice that lift.
example : (data.invariantLift V).f 3 ((projectChains V p).f 3 (gen 3 true 5)) =
    gen 3 true 5 + gen 3 false 5 := by rw [norm_formula, swap_gen, Bool.not_true]

-- Reading only one ordered lift shows that an integral chain of weight one on that lift
-- is not a sum of an invariant and an anti-invariant chain.
example : let s := project p (constSimplex 0 true)
    let g : B.X 0 := (TopCat.toSSet.obj downstairs).ιChainComplex (R := V) s 1
    let z := (data.paired V 0).symm (g, 0)
    ¬ ∃ a b : U.X 0, (data.swapChains V).f 0 a = a ∧
      (data.swapChains V).f 0 b = -b ∧ z = a + b := by
  intro s g z ⟨a,b,ha,hb,hz⟩
  let r : B.X 0 ⟶ V := Sigma.desc fun _ : simplex downstairs 0 => 𝟙 V
  let read : B.X 0 →ₗ[ℤ] ℤ := r.hom
  have h : read g = 1 := ConcreteCategory.congr_hom
     (Sigma.ι_comp_desc (fun _ : simplex downstairs 0 => 𝟙 V) s) (1 : ℤ)
  let e := data.paired V 0
  have ea : (e a).2 = (e a).1 :=
    congrArg Prod.fst ((data.paired_swap V 0 a).symm.trans (congrArg e ha))
  have ep := congrArg (fun w => (projectChains V p).f 0 w) hz
  have l : (projectChains V p).f 0 z = g := (data.paired_project V 0 z).trans (by
    change (e (e.symm (g, 0))).1 + (e (e.symm (g, 0))).2 = g
    rw [e.apply_symm_apply, add_zero])
  rw [map_add, (data.project_zero_iff V 0 b).mpr hb, add_zero] at ep
  have ev := l.symm.trans (ep.trans (data.paired_project V 0 a))
  have eg : g = (e a).1 + (e a).1 := ev.trans (congrArg ((e a).1 + ·) ea)
  have ee := congrArg read eg
  rw [h, map_add] at ee
  change (1 : ℤ) = read (e a).1 + read (e a).1 at ee
  omega

-- The sign quotient identifies translates with opposite signs, not identical coefficients.
example : data.signClass V 2 (gen 2 false 7) = -data.signClass V 2 (gen 2 true 7) := by
  have h := data.signClass_swap V 2 (gen 2 true 7)
  rw [swap_gen, Bool.not_true] at h; exact h

-- After comparison with the anti-invariant subcomplex, the scalar on a pure sign tensor
-- multiplies the actual difference of the two lifts.
example : (inclusion V p).f 0 ((data.signIso V).hom.f 0
    (data.pureClass V 0 (gen 0 true 1) (-3))) =
      (-3 : ℤ) • (gen 0 true 1 - gen 0 false 1) := by
  rw [signIso_tmul]
  erw [((inclusion V p).f 0).hom.map_smul (-3 : ℤ) _]
  rw [difference_apply, swap_gen, Bool.not_true]
  exact Int.cast_smul_eq_zsmul ℤ (-3) _

-- This particular double cover has a continuous section. Its connecting map vanishes
-- in every degree, not merely on a chosen test chain.
example (n : ℕ) : data.connecting V n = 0 := by
  let s : downstairs ⟶ upstairs := TopCat.ofHom (ContinuousMap.const _ true)
  let F := (AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) (n + 1)).obj V
  have hp : s ≫ p = 𝟙 _ := by ext
  have h : F.map s ≫ F.map p = 𝟙 _ := by rw [← F.map_comp, hp, F.map_id]
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
  apply ((data.sign_homology_exact V n).1 x).mpr
  exact ⟨F.map s x, ConcreteCategory.congr_hom h x⟩

-- An asymmetric choice of sheet values tests the sign in the integral coordinate reader.
example (a : B.X 2) : let e := data.paired V 2
    data.signedCoordinate V 2 ((data.difference V).f 2 (e.symm (4 • a, 7 • a))) = -(3 • a) := by
  intro e; rw [signedCoordinate_difference, e.apply_symm_apply]; dsimp; abel

-- In characteristic two a signed generator and its translate are equal rather than opposites.
-- The integral cover itself has not changed.
example (z : (chains (ModuleCat.of (ZMod 2) (ZMod 2)) upstairs).X 0) :
    let W := ModuleCat.of (ZMod 2) (ZMod 2)
    data.signClass W 0 ((data.swapChains W).f 0 z) = data.signClass W 0 z := by
  intro W; rw [signClass_swap, ← neg_one_smul (ZMod 2), show (-1 : ZMod 2) = 1 by decide, one_smul]
