/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.LOVOStructuralAlignment

/-!
# Tests for LOVO structural alignment

One displaced atom on either side exercises the real match score. Two consecutive gaps of the
same kind cost one opening. A tied minimum tests all active gradients, and a two-branch trace
with bounded smooth scores distinguishes strict ascent from finite switching.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace DomainsTest.Biology.ComputationalBiology.LOVOStructuralAlignment

open Domains.Biology.ComputationalBiology.LOVOStructuralAlignment
open Domains.Biology.ComputationalBiology.ProteinStructuralAlignment
open MathlibExt.Analysis.Optimization.LowOrderValue
open Filter Topology

-- At distance 1 the optimal match has a nonintegral score; rounding would change the optimum.
example : structalDP [0] [EuclideanSpace.single 0 1] id = 62720 / 3761 := by
  change max (max (pairScore (dist (0 : Position) (EuclideanSpace.single 0 1)) + 0)
    (-10 + (-10 + 0))) (-10 + (-10 + 0)) = _
  norm_num [pairScore, dist_zero_left]

-- The empty-side boundary charges one gap run, not two gap columns.
example : structalDP [0, 0] [] id = -10 := by
  change (-10 : ℝ) + (0 + 0) = -10
  norm_num

-- At a perfect match the pair distance vanishes, but the squared-distance score stays smooth.
example (n : WithTop ℕ∞) (A : Correspondence 1 1) :
    let f := dpScores [0] [0] (fun t : Position => AffineIsometryEquiv.constVAdd ℝ Position t) A
    ContDiff ℝ n f ∧ Continuous f := by
  have h : ∀ q : Position, ContDiff ℝ n fun t : Position =>
      AffineIsometryEquiv.constVAdd ℝ Position t q := fun q =>
    (contDiff_id.add (contDiff_const (c := q)))
  have hs := contDiff_dpScores [0] [0] h A
  exact ⟨hs, hs.continuous⟩

-- Either of two fixed atoms at the origin can be matched to the single moving atom.
-- For every translation the two choices tie; their optimal score is the pair score minus one gap.
private def leftMatch : Correspondence 2 1 :=
  ⟨[(some 0, some 0), (some 1, none)], by unfold Cslib.Algorithms.Lean.IsAlignment; decide⟩

private def rightMatch : Correspondence 2 1 :=
  ⟨[(some 0, none), (some 1, some 0)], by unfold Cslib.Algorithms.Lean.IsAlignment; decide⟩

private noncomputable def translate (t : Position) := AffineIsometryEquiv.constVAdd ℝ Position t

private theorem smooth_translate (q : Position) : ContDiff ℝ 1 fun t => translate t q :=
  contDiff_id.add (contDiff_const (c := q))

private noncomputable abbrev scores := dpScores [0, 0] [0] translate
private noncomputable abbrev costs := negStructalScore [0, 0] [0] translate

private theorem tied_scores (t : Position) : scores leftMatch t = pairScore ‖t‖ - 10 ∧
    scores rightMatch t = pairScore ‖t‖ - 10 := by
  simp [scores, dpScores, structalScore, leftMatch, rightMatch, matchScore, translate,
    gapCount, gapCountAux, dist_zero_left]

private theorem optimal_score (t : Position) :
    structalDP [0, 0] [0] (translate t) = pairScore ‖t‖ - 10 := by
  simp [structalDP, structalDPFrom, List.range_succ, matchScore, translate, dist_zero_left, max_def]
  split_ifs <;> linarith [pairScore_pos ‖t‖]

private theorem both_active (t : Position) :
    leftMatch ∈ activeMax scores t ∧ rightMatch ∈ activeMax scores t := by
  change scores leftMatch t = lovoMax scores t ∧ scores rightMatch t = lovoMax scores t
  rw [← structalDP_eq_lovoMax [0, 0] [0] translate, optimal_score]
  exact tied_scores t

private theorem maximum_at_zero : IsLocalMax (fun t => structalDP [0, 0] [0] (translate t)) 0 := by
  apply Eventually.of_forall
  intro t
  simp only [optimal_score, norm_zero, pairScore_zero, sub_le_sub_iff_right]
  exact pairScore_le_twenty _

example : gradient (scores leftMatch) 0 = 0 ∧ gradient (scores rightMatch) 0 = 0 ∧
    IsMaxCritical scores 0 := by
  obtain ⟨hz, hc, -⟩ := structalDP_localMax [0, 0] [0] smooth_translate maximum_at_zero
  exact ⟨hz _ (both_active 0).1, hz _ (both_active 0).2, hc⟩

example : IsClarkeStationary (lovoMin costs) 0 ∧
    (0 : Position) ∈ convexHull ℝ ((fun A => gradient (costs A) 0) '' activeMin costs 0) := by
  have hm : IsLocalMin (lovoMin costs) 0 := by
    filter_upwards [maximum_at_zero] with t ht
    change lovoMin (fun A y => -scores A y) 0 ≤ lovoMin (fun A y => -scores A y) t
    simpa only [lovoMin_neg, neg_le_neg_iff, ← structalDP_eq_lovoMax [0, 0] [0] translate] using ht
  have ha : leftMatch ∈ activeMin costs 0 := by
    rw [show activeMin costs 0 = activeMax scores 0 from activeMin_neg scores 0]
    exact (both_active 0).1
  obtain ⟨hz, -⟩ := negStructalScore_localMin [0, 0] [0] smooth_translate hm
  exact (negStructalScore_stationary [0, 0] [0] smooth_translate ⟨leftMatch, ha, hz _ ha⟩).2

-- From a unit translation, one exact fit superposes the atoms. The fixed score strictly
-- improves once, then stays optimal. No tie-induced switch is needed.
private noncomputable def fitTrace (k : ℕ) : Position :=
  if k = 0 then EuclideanSpace.single 0 1 else 0

example : let pick := fun _ : ℕ => leftMatch
    Monotone (fun k => structalDP [0, 0] [0] (translate (fitTrace k))) ∧
    (Function.Injective (fun k : Fin 1 => pick k) ∧ 1 ≤ Fintype.card (Correspondence 2 1)) ∧
    {k : ℕ | pick (k + 1) ≠ pick k}.Finite := by
  intro pick
  have ha (k : ℕ) : pick k ∈ activeMax scores (fitTrace k) := (both_active _).1
  have hfit (k : ℕ) (y : Position) : scores (pick k) y ≤ scores (pick k) (fitTrace (k + 1)) := by
    simp only [pick, (tied_scores _).1, fitTrace, Nat.succ_ne_zero, ite_false, norm_zero,
      pairScore_zero, sub_le_sub_iff_right]
    exact pairScore_le_twenty _
  have hs (k : ℕ) (hk : k < 1) :
      scores (pick k) (fitTrace k) < scores (pick k) (fitTrace (k + 1)) := by
    have : k = 0 := by omega
    subst k
    norm_num [pick, (tied_scores _).1, fitTrace, pairScore]
  exact ⟨structalDP_monotone [0, 0] [0] translate ha (fun k => hfit k (fitTrace k)),
    structal_exact_ascent_bound [0, 0] [0] translate 1 (fun k _ => ha k) hs (fun k _ => hfit k),
    structal_finite_switches [0, 0] [0] translate ha hfit (fun _ h => (h rfl).elim)⟩

-- An abstract LOVO counterexample uses the STRUCTAL pair score at two independent distances.
private def turn : ℕ → Bool
  | 0 => false
  | n + 1 => !(turn n)

private noncomputable def distances (k : ℕ) (i : Bool) : ℝ :=
  1 / (2 * (k : ℝ) + if i = turn k then 2 else 1)

private noncomputable def score (i : Bool) (x : Bool → ℝ) : ℝ := pairScore (x i)

example (i : Bool) (n : WithTop ℕ∞) : ContDiff ℝ n (score i) ∧
    ∀ x, score i x ∈ Set.Icc 0 20 := by
  refine ⟨?_, fun x => ⟨(pairScore_pos _).le, pairScore_le_twenty _⟩⟩
  unfold score pairScore
  apply contDiff_const.div
  · fun_prop (disch := norm_num)
  · intro x; positivity

private theorem distances_pos (k : ℕ) (i : Bool) : 0 < distances k i := by
  unfold distances
  split <;> positivity

private theorem distances_drop (k : ℕ) (i : Bool) : distances (k + 1) i < distances k i := by
  unfold distances
  apply one_div_lt_one_div_of_lt
  · split <;> positivity
  · push_cast; split <;> split <;> linarith

private theorem unique_active (k : ℕ) : activeMax score (distances k) = {turn k} := by
  ext i
  simp only [Set.mem_singleton_iff, mem_activeMax_iff]
  constructor
  · contrapose!
    intro h
    refine ⟨turn k, pairScore_lt_pairScore (distances_pos _ _).le ?_⟩
    simp only [distances, h, ite_true, ite_false]
    apply one_div_lt_one_div_of_lt <;> first | positivity | linarith
  · rintro rfl j
    by_cases h : j = turn k
    · subst j; rfl
    · apply pairScore_le_pairScore (distances_pos _ _).le
      simp only [distances, h, ite_true, ite_false]
      apply one_div_le_one_div_of_le <;> first | positivity | linarith

-- Even the unique active branch can switch at every step of a strict two-step ascent.
example : IsTwoStepAscent score distances turn ∧
    (∀ k, activeMax score (distances k) = {turn k}) ∧ (∀ k, turn (k + 1) ≠ turn k) := by
  refine ⟨fun k => ⟨?_, pairScore_lt_pairScore (distances_pos _ _).le (distances_drop k _)⟩,
    unique_active, ?_⟩
  · rw [unique_active]; rfl
  · intro k; simp [turn]

end DomainsTest.Biology.ComputationalBiology.LOVOStructuralAlignment
