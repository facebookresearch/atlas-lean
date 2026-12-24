/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularHomology.PairBoundary
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.Data.ZMod.Basic

/-! # The oriented edge relative to its endpoints, with coefficients modulo four -/

open CategoryTheory Limits HomologicalComplex Convexity AlgebraicTopology SingularPairBoundary
open scoped Simplicial

noncomputable section

private abbrev X := TopCat.of (StdSimplex ℝ (Fin 2))
private abbrev A : Set X := Set.range StdSimplex.single
private abbrev P := TopPair.ofSubset (X := X) A
private abbrev G := AddCommGrpCat.of (ZMod 4)
private abbrev S := (singularPairShortComplexFunctor AddCommGrpCat.{0} G).obj P
private abbrev Y := TopCat.toSSet.obj P.snd
private abbrev T := TopCat.toSSet.obj X
private def edge : T _⦋1⦌ := (X.toSSetObjEquiv _).symm (ContinuousMap.id _)
private def pt (i : Fin 2) : P.snd := ⟨StdSimplex.single i, i, rfl⟩
private def v (i : Fin 2) : Y _⦋0⦌ := TopCat.toSSetObj₀Equiv.symm (pt i)
private def loop₀ (i : Fin 2) : G ⟶ S.X₁.cycles 0 :=
  (Y.chainComplex G).liftCycles (Y.ιChainComplex (v i)) 0 (by simp) (by simp)

private lemma endpoint (i : Fin 2) :
    (TopCat.toSSet.map P.map).app _ (v (i.succAbove 0)) = T.δ i edge := by
  apply (X.toSSetObjEquiv _).injective
  apply ContinuousMap.ext
  intro t
  obtain rfl := Subsingleton.elim t (StdSimplex.single 0)
  change StdSimplex.single (R := ℝ) (i.succAbove 0) =
    StdSimplex.map i.succAbove (StdSimplex.single 0)
  rw [StdSimplex.map_single]

private lemma boundary_edge :
    S.f.f 0 (S.X₁.iCycles 0 (loop₀ 1 1 - loop₀ 0 1)) =
      S.X₂.d 1 0 (T.ιChainComplex (R := G) edge (1 : G)) := by
  have hp (i : Fin 2) : (loop₀ i ≫ S.X₁.iCycles 0) = Y.ιChainComplex (v i) :=
    (Y.chainComplex G).liftCycles_i _ _ _ _
  have he (i : Fin 2) : S.f.f 0 (S.X₁.iCycles 0 (loop₀ i 1)) =
      T.ιChainComplex (R := G) ((TopCat.toSSet.map P.map).app _ (v i)) 1 := by
    have h := ConcreteCategory.congr_hom (hp i) (1 : G)
    erw [h]
    exact ConcreteCategory.congr_hom (SSet.ι_chainComplexMap_f _ _ (TopCat.toSSet.map P.map) G _) 1
  rw [map_sub, map_sub, he, he]
  have d := T.ιChainComplex_d (R := G) edge
  change _ = ∑ i : Fin 2, (-1 : ℤ) ^ i.val • T.ιChainComplex (R := G) (T.δ i edge) at d
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul,
    neg_one_smul, ← sub_eq_add_neg] at d
  have e := ConcreteCategory.congr_hom d (1 : G)
  rw [← endpoint 0, ← endpoint 1] at e
  exact e.symm

-- Coefficients at the two components in H₀ distinguish the boundary from its negative.
private lemma signed_coordinate : ∃ ε : S.X₁.homology 0 ⟶ G,
    ε (S.X₁.homologyπ 0 (loop₀ 1 1 - loop₀ 0 1)) = 1 := by
  classical
  have hn : SSet.π₀.mk (v 0) ≠ SSet.π₀.mk (v 1) := by
    intro h
    have : T2Space X := (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin 2)).t2Space
    have : T1Space P.snd := inferInstanceAs (T1Space A)
    have : Finite P.snd := (Set.finite_range (StdSimplex.single (R := ℝ) (X := Fin 2))).to_subtype
    have hj : Joined (pt 0) (pt 1) := Quotient.exact (TopCat.zerothHomotopyEquiv.injective h)
    obtain ⟨p⟩ := hj
    have e := (isPreconnected_range p.continuous).subsingleton
      (Set.mem_range_self (0 : unitInterval)) (Set.mem_range_self (1 : unitInterval))
    have he : pt 0 = pt 1 := p.source.symm.trans (e.trans p.target)
    have hh := congrArg (fun x : P.snd => x.val.weights 0) he
    norm_num [pt, Finsupp.single_apply] at hh
  let proj (z : Y.π₀) : G ⟶ G := if z = .mk (v 1) then 𝟙 _ else 0
  let ε := (Y.homology₀Iso G).hom ≫ Sigma.desc proj
  have he (i : Fin 2) : loop₀ i ≫ S.X₁.homologyπ 0 ≫ ε = proj (.mk (v i)) := by
    dsimp only [loop₀, ε]
    erw [SSet.liftCycles_ιChainComplex_homologyπ_homology₀Iso_hom_assoc, Sigma.ι_comp_desc]
  refine ⟨ε, ?_⟩
  rw [map_sub, map_sub]
  have h₁ := ConcreteCategory.congr_hom (he 1) (1 : G)
  have h₀ := ConcreteCategory.congr_hom (he 0) (1 : G)
  rw [show proj (.mk (v 1)) = 𝟙 _ from ite_eq_left rfl] at h₁
  rw [show proj (.mk (v 0)) = 0 from ite_eq_right hn] at h₀
  change ε (S.X₁.homologyπ 0 (loop₀ 1 1)) = (1 : G) at h₁
  change ε (S.X₁.homologyπ 0 (loop₀ 0 1)) = (0 : G) at h₀
  exact (congrArg₂ (· - ·) h₁ h₀).trans (sub_zero _)

example : ∃ (h : S.X₃.homology 1) (ε : S.X₁.homology 0 ⟶ G),
    let k := (relativeSingularBoundary _ G 0).app P h
    Represents G P 0 h k (T.ιChainComplex (R := G) edge 1) ∧
      k = S.X₁.homologyπ 0 (loop₀ 1 1 - loop₀ 0 1) ∧ ε k = 1 := by
  let c := T.ιChainComplex (R := G) edge 1
  let a := loop₀ 1 1 - loop₀ 0 1
  let x := S.g.f 1 c
  have hx : S.X₃.d 1 0 x = 0 := by
    have e := ConcreteCategory.congr_hom (S.g.comm 1 0) c
    change S.X₃.d 1 0 x = S.g.f 0 (S.X₂.d 1 0 c) at e
    rw [e, ← boundary_edge]
    exact (S.map (eval _ _ 0)).ab_zero_apply _
  have hx' : x ∈ (S.X₃.sc 1).g.hom.ker := by
    change S.X₃.d 1 ((ComplexShape.down ℕ).next 1) x = 0
    rw [show (ComplexShape.down ℕ).next 1 = 0 by simp]
    exact hx
  let z := (S.X₃.sc 1).abCyclesIso.inv ⟨x, hx'⟩
  let h := S.X₃.homologyπ 1 z
  have hr : Represents G P 0 h (S.X₁.homologyπ 0 a) c :=
    ⟨z, a, ((S.X₃.sc 1).abCyclesIso_inv_apply_iCycles ⟨x, hx'⟩).symm, boundary_edge, rfl, rfl⟩
  have eq := ((exact_pair_with_coefficients G A).2.2 0 h (S.X₁.homologyπ 0 a)).2 ⟨c, hr⟩
  obtain ⟨ε, hε⟩ := signed_coordinate
  exact ⟨h, ε, eq.symm ▸ hr, eq, (congrArg (fun t => ε t) eq).trans hε⟩
