/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.CircleLoopEvaluation
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Algebra.Algebra
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.GroupTheory.Perm.Fin

/-! # Evaluation loops and two noncommuting exchanges of three unordered plane points -/

noncomputable section

open Function Set Topology FundamentalGroup FundamentalGroup.Evaluation
open scoped unitInterval

namespace EvaluationSubgroupTest

private abbrev G := Equiv.Perm (Fin 3)
private abbrev Layout := {z : Fin 3 → ℝ × ℝ // Injective z}

private instance relabel : MulAction G Layout where
  smul g p := ⟨fun i => p.val (g.symm i), p.property.comp g.symm.injective⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

private instance relabelContinuous : ContinuousConstSMul G Layout :=
  ⟨fun g => by
    apply Continuous.subtype_mk; apply continuous_pi; intro i
    exact (continuous_apply (A := fun _ : Fin 3 => ℝ × ℝ) (g.symm i)).comp
      (continuous_subtype_val (p := Injective))⟩

private instance relabelFree : IsCancelSMul G Layout where
  right_cancel' g h p eq := by
    have e (i : Fin 3) := congrArg (fun v : Layout => v.val i) eq
    apply Equiv.symm_bijective.injective; apply Equiv.ext; intro i
    exact p.property (e i)

private instance layoutLC : LocallyCompactSpace Layout := by
  have openSet : IsOpen {z : Fin 3 → ℝ × ℝ | Injective z} := by
    have eq : {z : Fin 3 → ℝ × ℝ | Injective z} =
        ⋂ i, ⋂ j, {z | i = j ∨ z i ≠ z j} := by
      ext z; simp only [mem_ofPred_eq, mem_iInter]; exact ⟨fun h i j => or_iff_not_imp_left.mpr
        (fun hn e => hn (h e)), fun h i j eq => (h i j).resolve_right (not_not.mpr eq)⟩
    rw [eq]; apply isOpen_iInter_of_finite; intro i; apply isOpen_iInter_of_finite; intro j
    by_cases h : i = j
    · simp [h]
    · simpa [h] using isOpen_ne_fun (continuous_apply (A := fun _ : Fin 3 => ℝ × ℝ) i)
        (continuous_apply j)
  exact openSet.locallyCompactSpace

private abbrev Board := Quotient (MulAction.orbitRel G Layout)
private abbrev project : Layout → Board := Quotient.mk _
private lemma cover : IsQuotientCoveringMap project G :=
  isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

private def loc (i : Fin 3) : ℝ := i.val
private lemma loc_inj : Injective loc := by
  intro i j e; change (i.val : ℝ) = j.val at e; apply Fin.ext; exact_mod_cast e

private def start : Layout := ⟨fun i => (loc i, 0), fun _ _ e => loc_inj (congrArg Prod.fst e)⟩

-- Move the three points on distinct height levels at every interior time, then
-- set them back on the real axis in the prescribed permutation.
private def shift (g : G) (t : I) (i : Fin 3) : ℝ × ℝ :=
  ((1 - t.val) * loc i + t.val * loc (g.symm i), t.val * (1 - t.val) * loc i)

private def exchange (g : G) : Path start (g • start) where
  toFun t := ⟨shift g t, by
    intro i j h; by_cases h₀ : t.val = 0
    · apply loc_inj; simpa [shift, h₀] using congrArg Prod.fst h
    by_cases h₁ : t.val = 1
    · apply g.symm.injective; apply loc_inj; simpa [shift, h₁] using congrArg Prod.fst h
    have pos : 0 < t.val * (1 - t.val) := mul_pos (lt_of_le_of_ne t.property.1 (Ne.symm h₀))
      (sub_pos.mpr (lt_of_le_of_ne t.property.2 h₁))
    exact loc_inj (mul_left_cancel₀ pos.ne' (congrArg Prod.snd h))⟩
  continuous_toFun := by
    apply Continuous.subtype_mk; apply continuous_pi; intro i; dsimp [shift]; fun_prop
  source' := by apply Subtype.ext; funext i; simp [shift, start]
  target' := by apply Subtype.ext; funext i; change shift g 1 i = (loc (g.symm i), 0); simp [shift]

private abbrev o := project start
private def loop (g : G) : Path o o := ((exchange g).map cover.continuous).cast rfl
  (cover.map_smul g).symm
private abbrev cl (g : G) := fromPath (Path.Homotopic.Quotient.mk (loop g))
private abbrev mon := cover.fundamentalGroupToMulOpposite (⟨start, rfl⟩ : project ⁻¹' {o})
private lemma detect (g : G) : mon (cl g) = MulOpposite.op g :=
  cover.fundamentalGroupToMulOpposite_apply_mk_eq (Γ := (exchange g).toContinuousMap)
    rfl (exchange g).source (exchange g).target

private abbrev leftSwap : G := Equiv.swap 0 1
private abbrev rightSwap : G := Equiv.swap 1 2

private lemma not_commute : cl leftSwap * cl rightSwap ≠ cl rightSwap * cl leftSwap := by
  intro e; have h := congrArg mon e; simp only [map_mul, detect, ← MulOpposite.op_mul,
    MulOpposite.op_inj] at h
  exact (by decide : (rightSwap * leftSwap) 0 ≠ (leftSwap * rightSwap) 0) (DFunLike.congr_fun h 0)

-- The left exchange is realized when evaluating at itself, but the right one is
-- not: their monodromies disagree already on the label 0. The image is nontrivial
-- and proper. At the constant self-map evaluation has full image on this same space.
example : let a := loop leftSwap
    let θ := mapOfEq (FreeLoop.eval Board) (x := FreeLoop.ofPath a) a.source
    cl leftSwap ∈ θ.range ∧ cl leftSwap ≠ 1 ∧ cl rightSwap ∉ θ.range ∧
      subgroup (ContinuousMap.id Board) o ≠ ⊤ ∧ subgroup (ContinuousMap.const Board o) o = ⊤ := by
  intro a θ
  have r := FreeLoop.evaluation_range a
  change θ.range = Subgroup.centralizer {cl leftSwap} at r
  rw [r]; refine ⟨?_, ?_, ?_, ?_, eq_top_of_homotopic_const (.refl _) _⟩
  · rw [Subgroup.mem_centralizer_singleton_iff]; rfl
  · intro h; exact not_commute (by rw [h, one_mul, mul_one])
  · intro h; exact not_commute (Subgroup.mem_centralizer_iff.mp h _ rfl)
  · intro h
    have mem : cl rightSwap ∈ subgroup (ContinuousMap.id Board) o := h ▸ Subgroup.mem_top _
    exact not_commute ((Subgroup.mem_center_iff.mp (id_le_center o mem)) _)

-- Freely homotopic is not the same as joined with an arbitrary prescribed track.
-- Conjugate the left exchange by the right. The right exchange is a possible track
-- between the two loops, but a nullhomotopic track between those same loops is impossible.
example : let a := loop leftSwap
    let c := loop rightSwap
    ∃ b : Path o o,
      (∃ P : Path (FreeLoop.ofPath a) (FreeLoop.ofPath b),
        ((P.map (FreeLoop.eval Board).continuous).cast a.source.symm b.source.symm).Homotopic c) ∧
      ¬ ∃ P : Path (FreeLoop.ofPath a) (FreeLoop.ofPath b),
        ((P.map (FreeLoop.eval Board).continuous).cast a.source.symm b.source.symm).Homotopic
          (Path.refl o) := by
  intro a c; let b := (c.symm.trans a).trans c
  have move : (a.trans c).Homotopic (c.trans b) := by
    apply Path.Homotopic.Quotient.eq.mp; simp [b, ← Path.Homotopic.Quotient.trans_assoc]
  refine ⟨b, (FreeLoop.exists_path_iff a b c).mpr move, fun bad => ?_⟩
  have fixed := (FreeLoop.exists_path_iff a b (Path.refl o)).mp bad
  have same : b.Homotopic a := (Path.Homotopic.refl_trans b).symm.trans
    (fixed.symm.trans (Path.Homotopic.trans_refl a))
  have ex := move.trans ((Path.Homotopic.refl c).hcomp same)
  exact not_commute (CategoryTheory.End.ext (Path.Homotopic.Quotient.eq.mpr ex).symm)

-- A nonconstant interval map can be moved back to a constant map. Its evaluation
-- subgroup is full, despite the same target's failure of surjectivity at the identity map.
example : let a := loop leftSwap
    subgroup a.toContinuousMap (0 : I) = ⊤ ∧ ¬ a.Homotopic (Path.refl o) := by
  intro a; constructor
  · apply eq_top_of_homotopic_const (y := o) (x := (0 : I)); constructor
    exact { toFun := fun z : I × I => a (z.1 * z.2)
            continuous_toFun := a.continuous.comp (continuous_fst.mul continuous_snd)
            map_zero_left := fun t => by simp
            map_one_left := fun t => by simp }
  · intro h; have eq : cl leftSwap = 1 := CategoryTheory.End.ext (Path.Homotopic.Quotient.eq.mpr h)
    exact not_commute (by rw [eq, one_mul, mul_one])

-- Check the obstruction on the ordinary circle mapping space as well, with the
-- circle parametrization retaining the exchange at every time, not just its class.
private lemma proper {z : Board} (p : Path z z) (hz : z = o) (hp : ∀ t, p t = loop leftSwap t) :
    Subgroup.centralizer {fromPath (Path.Homotopic.Quotient.mk p)} ≠ ⊤ := by
  subst z; have eq : p = loop leftSwap := Path.ext (funext hp); subst p
  intro h
  have mem : cl rightSwap ∈ Subgroup.centralizer {cl leftSwap} := h ▸ Subgroup.mem_top _
  exact not_commute (Subgroup.mem_centralizer_iff.mp mem _ rfl)

example : ∃ f : C(UnitAddCircle, Board),
    (∀ t : I, f ((t : ℝ) : UnitAddCircle) = loop leftSwap t) ∧ subgroup f 0 ≠ ⊤ := by
  let e := FreeLoop.circleHomeomorph Board
  let f := e.symm (FreeLoop.ofPath (loop leftSwap))
  have val (t : I) : f ((t : ℝ) : UnitAddCircle) = loop leftSwap t :=
    (FreeLoop.circleHomeomorph_apply f t).symm.trans
      (congrArg (fun l : FreeLoop.Space Board => l.val t) (e.apply_symm_apply _))
  refine ⟨f, val, ?_⟩; rw [FreeLoop.circle_subgroup]
  exact proper (FreeLoop.turn f) ((val 0).trans (loop leftSwap).source) val

end EvaluationSubgroupTest
