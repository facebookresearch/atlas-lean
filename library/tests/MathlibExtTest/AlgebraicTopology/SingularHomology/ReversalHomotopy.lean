/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularHomology.ReversalHomotopy
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Data.ZMod.Basic

/-! # Reversing the universal edge with coefficients modulo five -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Convexity AlgebraicTopology
open scoped Simplicial

namespace SingularReversalTest

private abbrev IΔ := SimplexCategory.toTop₀.obj ⦋1⦌
private abbrev S := TopCat.toSSet.obj IΔ
private abbrev G := AddCommGrpCat.of (ZMod 5)
private abbrev K := S.chainComplex G
private abbrev rev : K ⟶ K := (SingularReversal.chainMap G).app IΔ
private abbrev edge : S _⦋1⦌ := (IΔ.toSSetObjEquiv _).symm (ContinuousMap.id _)
private abbrev incl {n : ℕ} (s : S _⦋n⦌) := S.ιChainComplex (R := G) s

private lemma opposite_edge : SingularReversal.simplex edge ≠ edge := by
  intro h
  have hv := congrArg (fun s : S _⦋1⦌ => (IΔ.toSSetObjEquiv _ s) (StdSimplex.single 0)) h
  change StdSimplex.map Fin.rev (StdSimplex.single (0 : Fin 2)) = StdSimplex.single 0 at hv
  rw [StdSimplex.map_single] at hv
  have hw := congrArg (fun s : StdSimplex ℝ (Fin 2) => s.weights 0) hv
  norm_num [Fin.rev] at hw

-- Read off the coefficient at the original oriented edge. This is not an unoriented
-- simplex model: the two parametrizations really are distinct singular generators.
private def readEdge : K.X 1 ⟶ G := by
  classical
  exact Sigma.desc fun s : S _⦋1⦌ => if s = edge then 𝟙 G else 0

private lemma read_incl (s : S _⦋1⦌) :
    incl s ≫ readEdge = (by classical exact if s = edge then 𝟙 G else 0) := by
  classical
  exact Sigma.ι_comp_desc _ _

-- A weight-two edge becomes a weight-three reversed edge. Its boundary is not zero:
-- the homotopy equation, with its vertex term zero, fills the sum of the two edges.
example : ∃ z : K.X 2,
    K.d 2 1 z = incl edge (2 : ZMod 5) + incl (SingularReversal.simplex edge) (2 : ZMod 5) ∧
    readEdge (K.d 2 1 z) = (2 : ZMod 5) ∧
    rev.f 1 (incl edge (2 : ZMod 5)) =
      incl (SingularReversal.simplex edge) (3 : ZMod 5) := by
  classical
  let P := SingularReversal.homotopy G IΔ
  let c := incl edge (2 : ZMod 5)
  let u : K.X 1 ⟶ K.X 2 := P.hom 1 2
  have hr : rev.f 1 c = (((-1 : ℤ) ^ ((1+1).choose 2)) •
      (incl (SingularReversal.simplex edge)).hom) (2 : ZMod 5) :=
    ConcreteCategory.congr_hom (SingularReversal.ι_chainMap G edge) (2 : ZMod 5)
  have hr' : rev.f 1 c =
      -incl (SingularReversal.simplex edge) (2 : ZMod 5) := by
    simp at hr; exact hr
  have eq := P.comm 1
  rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex] at eq
  have h₀ : P.hom 0 1 = 0 := SingularReversal.homotopy_zero G IΔ
  rw [h₀, comp_zero, zero_add] at eq
  have hv := ConcreteCategory.congr_hom eq c
  change rev.f 1 c = K.d 2 1 (u c) + c at hv
  have hb : K.d 2 1 (-(u c)) = c + incl (SingularReversal.simplex edge) 2 := by
    rw [hr'] at hv
    refine (map_neg (K.d 2 1).hom _).trans ?_
    rw [eq_sub_of_add_eq hv.symm, neg_sub, sub_neg_eq_add]
  refine ⟨_, hb, ?_, ?_⟩
  · rw [hb]; change readEdge.hom (c + _) = _
    rw [map_add]
    have h₁ := ConcreteCategory.congr_hom (read_incl edge) (2 : ZMod 5)
    have h₂ := ConcreteCategory.congr_hom (read_incl (SingularReversal.simplex edge)) (2 : ZMod 5)
    rw [ite_eq_left (rfl : edge = edge)] at h₁
    rw [ite_eq_right opposite_edge] at h₂
    change readEdge c = (2 : ZMod 5) at h₁
    change readEdge (incl (SingularReversal.simplex edge) 2) = 0 at h₂
    exact (congrArg₂ (· + ·) h₁ h₂).trans (add_zero _)
  · change rev.f 1 c = _
    rw [hr', show (3 : ZMod 5) = -2 by decide]; exact (map_neg _ _).symm

end SingularReversalTest
