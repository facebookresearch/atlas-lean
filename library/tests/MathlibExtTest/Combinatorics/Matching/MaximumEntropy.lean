/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Matching.MaximumEntropy
import Mathlib.Tactic.NormNum

open EndpointMapMultigraph InformationTheory

-- Three distinct parallel labels connecting the same two vertices.
private abbrev left : Fin 3 → Bool := fun _ => false
private abbrev right : Fin 3 → Bool := fun _ => true
private abbrev Outcome := {M : Finset (Fin 3) // IsLabelledPerfectMatching left right M}

private def oneEdge (i : Fin 3) : Outcome := ⟨{i}, isLabelledPerfectMatching_iff.mpr fun v => by
  cases v <;> simp [degreeWithin, left, right]⟩

private noncomputable def labels : Fin 3 ≃ Outcome := Equiv.ofBijective oneEdge (by
  constructor
  · intro i j h
    simpa [oneEdge] using congrArg Subtype.val h
  · intro M
    have hc : M.val.card = 1 := by
      simpa [degreeWithin, left, right] using isLabelledPerfectMatching_iff.mp M.property false
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc
    exact ⟨i, Subtype.ext hi.symm⟩)

private lemma indicator (i e : Fin 3) : labelledEdgeIndicator {i} e = if e = i then 1 else 0 := by
  by_cases he : e = i <;> simp [he]

private lemma marginal_eq_prob (p : PMF Outcome) (e : Fin 3) :
    matchingEdgeMarginals left right p e = (p (oneEdge e)).toReal := by
  classical
  rw [matchingEdgeMarginals, ← labels.sum_comp]
  rw [Finset.sum_eq_single e]
  · change (p (oneEdge e)).toReal * labelledEdgeIndicator {e} e = _
    simp
  · intro i _ hi
    change (p (oneEdge i)).toReal * labelledEdgeIndicator {i} e = 0
    simp [hi.symm]
  · simp

private lemma entropy_at {x : Fin 3 → ℝ} (hx : x ∈ labelledPerfectMatchingPolytope left right) :
    maxMatchingEntropy left right x = ∑ i, Real.negMulLog (x i) := by
  classical
  obtain ⟨p, hmean, hmax⟩ := exists_matchingLaw_entropy_eq_max left right
    (fun _ => Bool.false_ne_true) hx
  rw [← hmax, shannonEntropyNats, ← labels.sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg Real.negMulLog ((marginal_eq_prob p i).symm.trans (congrFun hmean i))

-- At an extreme point only one matching can occur, so its optimal entropy is zero.
example : maxMatchingEntropy left right (labelledEdgeIndicator {0}) = 0 := by
  change maxMatchingEntropy left right (labelledEdgeIndicator (oneEdge 0).val) = 0
  rw [entropy_at (labelledEdgeIndicator_mem_labelledPerfectMatchingPolytope (oneEdge 0).property)]
  norm_num [Fin.sum_univ_succ, oneEdge, indicator]

-- A boundary point with one zero coordinate need not have zero entropy: the two remaining
-- parallel labels each have marginal 1/2 and the maximum is log 2, in nats.
private noncomputable def boundary (e : Fin 3) : ℝ := if e = 2 then 0 else 1 / 2

private lemma convex_feasible : Convex ℝ (labelledPerfectMatchingPolytope left right) := by
  rw [labelledPerfectMatchingPolytope_eq_convexHull]; exact convex_convexHull ..

private lemma boundary_mem : boundary ∈ labelledPerfectMatchingPolytope left right := by
  have hm (i : Fin 3) := labelledEdgeIndicator_mem_labelledPerfectMatchingPolytope
    (oneEdge i).property
  have mix := convex_feasible (hm 0) (hm 1) (a := (1/2 : ℝ)) (b := 1/2) (by norm_num)
    (by norm_num) (by norm_num)
  have he : (1/2 : ℝ) • labelledEdgeIndicator (oneEdge 0).val +
      (1/2 : ℝ) • labelledEdgeIndicator (oneEdge 1).val = boundary := by
    ext e
    fin_cases e <;> norm_num [boundary, oneEdge, indicator]
  exact he ▸ mix

private lemma boundary_entropy : maxMatchingEntropy left right boundary = Real.log 2 := by
  rw [entropy_at boundary_mem]
  norm_num [boundary, Fin.sum_univ_succ, Real.negMulLog, Real.log_div]
  ring

open Set Filter Topology

-- Giving the third label weight s while rescaling the other two to (1-s)/2 approaches
-- the face from within the polytope. The limit is the positive face entropy, not zero.
example : let path (s : Set.Icc (0 : ℝ) 1) :=
      (1 - s.val) • boundary + s.val • labelledEdgeIndicator (oneEdge 2).val
    Tendsto (fun s => maxMatchingEntropy left right (path s))
      (𝓝 (⟨0, by simp⟩ : Set.Icc (0 : ℝ) 1)) (𝓝 (Real.log 2)) := by
  intro path
  have hc : Continuous (maxMatchingEntropy left right ∘ path) :=
    (continuousOn_maxMatchingEntropy left right).comp_continuous (by dsimp [path]; fun_prop)
      (fun s => convex_feasible boundary_mem
        (labelledEdgeIndicator_mem_labelledPerfectMatchingPolytope (oneEdge 2).property)
        (sub_nonneg.mpr s.property.2) s.property.1 (by ring))
  let z : Set.Icc (0 : ℝ) 1 := ⟨0, by simp⟩
  have hz : (maxMatchingEntropy left right ∘ path) z = Real.log 2 := by
    simpa [z, path, Function.comp_def] using boundary_entropy
  change Tendsto (maxMatchingEntropy left right ∘ path) (𝓝 z) (𝓝 (Real.log 2))
  rw [← hz]
  exact hc.continuousAt.tendsto

-- Relative neighborhoods are essential. Negative weight on the third edge is infeasible,
-- yet such vectors approach the same face point. The off-polytope value defaults to zero.
example : LowerSemicontinuousWithinAt (maxMatchingEntropy left right)
      (labelledPerfectMatchingPolytope left right) boundary ∧
    ¬LowerSemicontinuousAt (maxMatchingEntropy left right) boundary := by
  constructor
  · exact lowerSemicontinuousOn_maxMatchingEntropy left right (fun _ => Bool.false_ne_true)
      (by decide) boundary boundary_mem
  · intro hl
    let bad (s : ℝ) (i : Fin 3) : ℝ := if i = 2 then -s else 1/2
    have cont : Continuous bad := by
      apply continuous_pi; intro i; by_cases hi : i = 2 <;> simp [bad, hi] <;> fun_prop
    have atZero : bad 0 = boundary := by ext i; simp [bad, boundary]
    have tend : Tendsto bad (𝓝[>] (0 : ℝ)) (𝓝 boundary) := atZero ▸ cont.continuousWithinAt
    have pos : 0 < maxMatchingEntropy left right boundary := by
      rw [boundary_entropy]; exact Real.log_pos (by norm_num)
    obtain ⟨s, hs, hpos⟩ := (eventually_mem_nhdsWithin.and (tend.eventually (hl 0 pos))).exists
    have empty : {p : PMF Outcome | matchingEdgeMarginals left right p = bad s} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro p hp
      have h := congrFun (show matchingEdgeMarginals left right p = bad s from hp) 2
      simp only [marginal_eq_prob, bad, ite_true] at h
      have := ENNReal.toReal_nonneg (a := p (oneEdge 2))
      change 0 < s at hs
      linarith
    change 0 < maxMatchingEntropy left right (bad s) at hpos
    simp [maxMatchingEntropy, empty] at hpos
