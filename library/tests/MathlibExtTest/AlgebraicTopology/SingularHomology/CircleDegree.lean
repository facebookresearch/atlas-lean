/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularHomology.CircleDegree

/-! # Tests for winding and homological degree -/

open CategoryTheory AlgebraicTopology Convexity AddCircle Opposite
open scoped Simplicial

noncomputable section

namespace CircleDegreeTest

private abbrev T := AddCircle (1 : ℝ)
private abbrev Z := AddCommGrpCat.of ℤ
private abbrev H := (singularHomologyFunctor AddCommGrpCat.{0} 1).obj Z
private abbrev S := TopCat.toSSet.obj (TopCat.of T)
private abbrev K := S.chainComplex Z
private abbrev D := StdSimplex ℝ (Fin 2)

-- A single edge winds three times from the half-turn back to the half-turn. Its chain is a
-- cycle, and two lifts differing by -7 read the same integer on its homology class.
example :
    let F : C(D, ℝ) := ⟨fun x => 3 * (StdSimplex.homeomorphI x : ℝ) + 1 / 2, by fun_prop⟩
    let s : S _⦋1⦌ := ((TopCat.of T).toSSetObjEquiv (op ⦋1⦌)).symm
      ⟨fun x => (F x : T), by fun_prop⟩
    let c := S.ιChainComplex (R := Z) s
    ∃ hc : c ≫ K.d 1 0 = 0, (K.liftCycles c 0 (by simp) hc ≫ K.homologyπ 1 ≫
      homologyWinding) 1 = 3 := by
  intro F s c
  have h₃ : ((3 : ℝ) : T) = 0 := by
    apply (coe_eq_zero_iff (1 : ℝ)).mpr
    exact ⟨3, by norm_num⟩
  have h₇ : ((7 : ℝ) : T) = 0 := by
    apply (coe_eq_zero_iff (1 : ℝ)).mpr
    exact ⟨7, by norm_num⟩
  have faces : S.δ (0 : Fin 2) s = S.δ 1 s := by
    apply TopCat.toSSetObj₀Equiv.injective
    rw [TopCat.toSSetObj₀Equiv_apply, TopCat.toSSetObj₀Equiv_apply,
      TopCat.toSSetObjEquiv_δ_apply, TopCat.toSSetObjEquiv_δ_apply,
      Subsingleton.elim (default : StdSimplex ℝ (Fin 1)) (.single 0)]
    simp [s, F, StdSimplex.map_single, h₃]
  have hc : c ≫ K.d 1 0 = 0 := by
    rw [SSet.ιChainComplex_d]
    change (∑ i : Fin 2, (-1 : ℤ) ^ i.val • S.ιChainComplex (R := Z) (S.δ i s)) = 0
    rw [Fin.sum_univ_two, faces]; simp
  refine ⟨hc, ?_⟩
  let G : C(D, ℝ) := ⟨fun x => F x - 7, by fun_prop⟩
  have hG (x : D) : (G x : T) = (TopCat.of T).toSSetObjEquiv _ s x := by
    change (((F x - 7 : ℝ)) : T) = (F x : T)
    rw [coe_sub, h₇, sub_zero]
  have he := homologyWinding_liftedEdge s G hG hc
  rw [he]; norm_num [G, F]

-- A nonlinear orientation-reversing circle map, not based at zero. The periodic real term
-- need not be small. The unshifted and integer-shifted lifts both give degree -3.
private def bump : C(T, ℝ) := ⟨fun z => 2 * (z.toCircle : ℂ).re + 1 / 4, by fun_prop⟩
private def twisted : C(T, T) := ⟨fun z => (-3 : ℤ) • z + (bump z : T), by fun_prop⟩
private def shifted (m : ℤ) : C(ℝ, ℝ) := ⟨fun r => -3 * r + bump (r : T) + m, by fun_prop⟩

private lemma shifted_lifts (m : ℤ) (r : ℝ) : (shifted m r : T) = twisted (r : T) := by
  have hm : ((m : ℝ) : T) = 0 := (coe_eq_zero_iff (1 : ℝ)).mpr ⟨m, by simp⟩
  change ((-3 * r + bump (r : T) + m : ℝ) : T) = (-3 : ℤ) • (r : T) + (bump (r : T) : T)
  rw [coe_add, hm, add_zero, coe_add, ← coe_zsmul]; norm_num [zsmul_eq_mul]

private lemma twisted_degree : circleMapDegree twisted = -3 := by
  have h := circleMapDegree_eq_lift twisted (shifted 8) (shifted_lifts 8)
  have h₁ : ((1 : ℝ) : T) = 0 := coe_period (1 : ℝ)
  simp [shifted, h₁] at h
  exact_mod_cast h

example : twisted 0 ≠ 0 ∧ circleMapDegree twisted = -3 ∧
    H.map (TopCat.ofHom twisted) = (-3 : ℤ) • 𝟙 (H.obj (TopCat.of T)) := by
  refine ⟨fun h => ?_, twisted_degree,
    (circleMapDegree_action twisted).trans (by rw [twisted_degree])⟩
  have hx : (((2 + 1 / 4 : ℝ)) : T) = 0 := by simpa [twisted, bump] using h
  obtain ⟨m, hm⟩ := (coe_eq_zero_iff (1 : ℝ)).mp hx
  have he : (m : ℝ) = 2 + 1 / 4 := by simpa using hm
  have h₂ : (2 : ℤ) < m := by exact_mod_cast (show (2 : ℝ) < m by linarith)
  have h₃ : m < (3 : ℤ) := by exact_mod_cast (show (m : ℝ) < 3 by linarith)
  omega

-- Free homotopy forgets the periodic perturbation, but not the sign of the degree.
example :
    let neg : C(T, T) := ⟨fun x => (-3 : ℤ) • x, by fun_prop⟩
    let pos : C(T, T) := ⟨fun x => (3 : ℤ) • x, by fun_prop⟩
    twisted.Homotopic neg ∧ ¬ twisted.Homotopic pos := by
  intro neg pos
  rw [homotopic_iff_circleMapDegree_eq, homotopic_iff_circleMapDegree_eq, twisted_degree,
    show circleMapDegree neg = -3 from circleMapDegree_zsmul _,
    show circleMapDegree pos = 3 from circleMapDegree_zsmul _]
  decide

-- Zeroth power on the complex unit circle means the constant map to one, not the identity.
-- Composing power -2 and power 3 acts by -6 rather than +6 on actual integral homology.
example :
    let powMap (d : ℤ) : C(Circle, Circle) := ⟨fun z => z ^ d, by fun_prop⟩
    H.map (TopCat.ofHom (powMap 0)) = 0 ∧
      H.map (TopCat.ofHom ((powMap 3).comp (powMap (-2)))) = (-6 : ℤ) • 𝟙 _ := by
  intro powMap
  constructor
  · simpa only [zero_smul] using Circle.homologyMap_zpow 0
  · change H.map (TopCat.ofHom (powMap (-2)) ≫ TopCat.ofHom (powMap 3)) = _
    rw [H.map_comp, Circle.homologyMap_zpow, Circle.homologyMap_zpow, Preadditive.zsmul_comp,
      Category.id_comp, smul_smul]
    norm_num

-- A degree-zero map can still be onto: the sine lift traverses a full set of representatives
-- on the first quarter-turn, then returns. Homotopy to a constant is not failure of surjectivity.
example : ∃ f : C(T, T), Function.Surjective f ∧ circleMapDegree f = 0 ∧
    f.Homotopic (ContinuousMap.const T 0) := by
  let F : C(ℝ, ℝ) := ⟨fun x => Real.sin (2 * Real.pi * x), by fun_prop⟩
  have per : Function.Periodic F 1 := by
    intro x; change Real.sin (2 * Real.pi * (x + 1)) = Real.sin _
    rw [mul_add, mul_one, Real.sin_add_two_pi]
  let f : C(T, T) := ⟨fun x => ((per.lift x : ℝ) : T), by
    rw [← QuotientAddGroup.isOpenQuotientMap_mk.continuous_comp_iff]
    exact continuous_quotient_mk'.comp F.continuous⟩
  have h0 : F 0 = 0 := by simp [F]
  have h1 : F 1 = 0 := by simpa [h0] using per 0
  have hq : F (1 / 4) = 1 := by
    change Real.sin (2 * Real.pi * (1 / 4)) = 1
    convert Real.sin_pi_div_two using 2; ring
  have hdeg : circleMapDegree f = 0 := by
    have e := circleMapDegree_eq_lift f F (fun _ => rfl)
    rw [h1, h0, sub_self] at e; exact_mod_cast e
  refine ⟨f, fun y => ?_, hdeg, ?_⟩
  · let r := equivIco (1 : ℝ) 0 y
    have hr : r.val ∈ Set.Icc (F 0) (F (1 / 4)) := by
      rw [h0, hq]; exact ⟨r.property.1, by simpa using r.property.2.le⟩
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 4)
      F.continuous.continuousOn hr
    exact ⟨(x : T), (congrArg (fun t : ℝ => (t : T)) hx).trans coe_equivIco⟩
  · apply (homotopic_iff_circleMapDegree_eq _ _).mpr
    rw [hdeg]
    have e := circleMapDegree_eq_lift (ContinuousMap.const T 0) (ContinuousMap.const ℝ 0)
      (fun _ => by simp)
    simp at e
    exact_mod_cast e.symm

end CircleDegreeTest
