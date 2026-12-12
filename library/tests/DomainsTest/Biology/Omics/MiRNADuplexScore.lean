/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.MiRNADuplexScore

/-! # Regression tests for position-weighted antiparallel duplex scoring -/

open Domains.Biology.Omics.MiRNADuplexScore
open Base
open Cslib.Algorithms.Lean

namespace DomainsTest.Biology.Omics.MiRNADuplexScore

-- Every ordered pair, including both wobble orientations and the ten mismatches.
private theorem pair_matrix : ([A, C, G, U].map fun a => [A, C, G, U].map (pairScore a)) =
    [[-3, -3, -3, 5], [-3, -3, 5, -3], [-3, 5, -3, 2], [5, -3, 2, -3]] := by decide

-- One-based positions; neither 2 nor 8 is an endpoint of the published profile.
private theorem position_boundaries : [0, 1, 2, 8, 9, 11, 12].map positionWeight = [1, 2, 2, 2, 2, 2, 1] := by decide

-- An eleven-base perfect proximal duplex contributes eleven times ten.
private theorem perfect_proximal : duplexScore (List.replicate 11 A) (List.replicate 11 U) = 110 := by decide +kernel

-- Reverse the target, but do not complement it twice. The wrong orientation loses one match.
private theorem antiparallel : duplexScore [A, C] [G, U] = 20 ∧ duplexScore [A, C] [U, G] = 10 := by decide +kernel

-- Local starts must keep their original indices. Pairing at residue 11 is still proximal;
-- shifting it to residue 12 halves the wobble score rather than restarting the weight profile.
private theorem internal_wobble : duplexScore (List.replicate 10 C ++ [G]) [U] = 4 ∧
    duplexScore (List.replicate 11 C ++ [G]) [U] = 2 := by decide +kernel

-- Either strand may contain a gap. A single interruption in six perfect pairs costs 8;
-- extending it costs only another 2, not a second opening or a proximal multiplier.
private theorem affine_gaps : duplexScore [A, A, A, C, C, C] [G, G, G, C, U, U, U] = 52 ∧
    duplexScore [A, A, A, C, C, C] [G, G, G, C, C, U, U, U] = 50 ∧
    duplexScore [A, A, A, G, G, C, C, C] [G, G, G, U, U, U] = 50 := by decide +kernel

-- The score can stop and start inside either strand: mismatching ends are not forced.
private theorem local_restart : duplexScore [C, A, A, C] [A, U, U, A] = 20 ∧ duplexScore [A, A] [C, C] = 0 ∧
    duplexScore [] [A] = 0 ∧ duplexScore [U] [] = 0 := by decide +kernel

-- Uniformly doubling only pair scores does not double the optimal *gapped* score.
private theorem fixed_gap_nonhomogeneity : siteScore (fun _ => 1) (-8) (-2) [A, A, A, C, C, C] [G, G, G, C, U, U, U] = 22 ∧
    siteScore (fun _ => 2) (-8) (-2) [A, A, A, C, C, C] [G, G, G, C, U, U, U] = 52 := by decide +kernel

-- A fixed trace containing a mismatch, a two-column gap and a wobble. Turning the mismatch at
-- position 2 into a Watson–Crick pair gains exactly 16, independently of that gap.
private theorem trace_improvement : let pre : Alignment (Base × ℕ) := [(some (A, 1), some (U, 1))]
          let post : Alignment (Base × ℕ) :=
            [(some (C, 3), none), (some (A, 4), none), (some (G, 5), some (U, 3))]
          let score := affineScore (weightedPair positionWeight) (-8) (-2)
          score (pre ++ (some (A, 2), some (U, 2)) :: post) = 14 ∧
            score (pre ++ (some (A, 2), some (C, 2)) :: post) = -2 := by decide +kernel

private def obs (s : Comparison) (i j matched total : ℕ) (orth : Bool := true) : SiteComparison :=
  ⟨s, orth, i, j, matched, total, 95, -18⟩

private def scored (id pos : ℕ) (s : ℤ) (g : ℚ) : Hit ℕ ℕ :=
  ⟨.human, 0, id, pos, s, g, [obs .humanRat 100 110 9 10]⟩

-- Fractional energy just below the cutoff passes. Equality on either axis fails, independently.
private theorem candidate_thresholds : candidateSite 91 (-171/10) = true ∧
    candidateSite 90 (-20) = false ∧ candidateSite 110 (-17) = false ∧
    candidateSite 110 (-169/10) = false := by decide +kernel

-- Inclusive identity and offset bounds; the distance is symmetric. Invalid evidence cannot pass.
private theorem conservation_boundaries :
    conserved (obs .humanMouse 100 110 9 10) = true ∧
    conserved (obs .humanRat 110 100 9 10) = true ∧
    conserved (obs .humanMouse 100 100 89 100) = false ∧
    conserved (obs .zebrafishFugu 100 100 7 10) = true ∧
    conserved (obs .zebrafishFugu 100 100 69 100) = false ∧
    conserved (obs .humanRat 100 111 10 10) = false ∧
    conserved (obs .humanRat 111 100 10 10) = false ∧
    conserved (obs .humanRat 100 100 9 10 false) = false ∧
    conserved (obs .humanRat 100 100 0 0) = false ∧
    conserved (obs .humanRat 100 100 11 10) = false := by decide +kernel

-- Alignment score and formation energy are separate inputs. A qualifying rat observation is
-- sufficient even when the mouse comparison fails; no observation is never enough.
private theorem raw_versus_retained :
    let h := scored 1 40 (duplexScore (List.replicate 11 A) (List.replicate 11 U)) (-18)
    retained { h with counterparts := [obs .humanMouse 0 0 8 10, obs .humanRat 0 10 9 10] } = true ∧
    retained { h with counterparts := [] } = false ∧ retained { h with energy := -17 } = false := by
  decide +kernel

-- Identical aligned positions and exactly 90% identity do not rescue a mouse site at either
-- strict cutoff. Both inequalities must hold for the *same* counterpart, as for the reference.
private theorem counterpart_thresholds :
    let h := scored 1 40 95 (-18)
    let mouse := obs .humanMouse 40 40 9 10
    let lowScore := { mouse with counterpartScore := 90 }
    let highEnergy := { mouse with counterpartEnergy := -17 }
    candidateSite h.score h.energy = true ∧
      retained { h with counterparts := [lowScore] } = false ∧
      retained { h with counterparts := [highEnergy] } = false ∧
      retained { h with counterparts := [lowScore, highEnergy] } = false ∧
      retained { h with counterparts := [mouse] } = true ∧
      retained { h with counterparts := [lowScore, mouse] } = true := by decide +kernel

-- All three species comparisons must belong to the reference. Wrong-reference evidence fails
-- even at perfect identity. A matching but subthreshold observation cannot borrow from it.
private theorem reference_specific :
    let h := scored 1 40 95 (-18)
    let fish := obs .zebrafishFugu 40 50 7 10
    let mouse := obs .humanMouse 50 40 9 10
    let rat := obs .humanRat 40 40 9 10
    let keep := fun ref obs => retained { h with reference := ref, counterparts := obs }
    keep .human [fish] = false ∧ keep .human [{ fish with identical := 10 }] = false ∧
    keep .zebrafish [mouse, rat] = false ∧ keep .zebrafish [fish] = true ∧
    keep .human [mouse] = true ∧ keep .human [rat] = true ∧
    keep .human [fish, { rat with identical := 8 }] = false ∧
    keep .zebrafish [mouse, { fish with identical := 6 }] = false := by decide +kernel

-- Use public sorting equations for kernel computation; the generic merge sort is opaque.
private theorem sort_three {α : Type*} (le : α → α → Bool) (a b c : α) :
    [a, b, c].mergeSort le = ([a, b].mergeSort le).merge [c] le := by
  simpa using List.mergeSort_append (le := le) [a, b] [c] (by simp) (by simp)

attribute [local cbv_eval] sort_three List.mergeSort_pair List.mergeSort_singleton
attribute [local cbv_eval] List.mergeSort_nil List.cons_merge_cons List.nil_merge List.merge_right

-- The highest score wins, even with worse energy. At equal score the lower energy wins.
private theorem two_key_ranking :
    let hits := [scored 1 10 95 (-30), scored 2 10 100 (-18), scored 3 10 100 (-20)]
    (rankedHits hits).map Hit.mirna = [3, 2, 1] ∧ (reportHits hits).map Hit.mirna = [3] := by
  cbv

-- At ±25 competitors are removed, at ±26 they survive. Use coordinates on the original
-- transcript for this comparison, never the aligned coordinates in the conservation evidence.
private theorem reporting_boundaries :
    let h := scored 1 50 110 (-20)
    let result := fun p => (reportHits [scored 2 p 100 (-21), h]).map Hit.mirna
    result 25 = [1] ∧ result 75 = [1] ∧ result 24 = [1, 2] ∧ result 76 = [1, 2] := by
  cbv

-- Distinct transcripts do not compete. Nor does the cross-miRNA rule remove two sites of
-- the same miRNA. On an exact two-key tie the chosen convention preserves input order.
private theorem reporting_identity :
    let a := scored 1 50 100 (-20)
    let b := scored 2 50 100 (-20)
    (reportHits [a, b]).map Hit.mirna = [1] ∧ (reportHits [b, a]).map Hit.mirna = [2] ∧
    (reportHits [a, { b with transcript := 1 }]).length = 2 ∧
    (reportHits [a, { a with position := 51 }]).length = 2 := by cbv

-- Transcript identifiers can be reused across reference genomes. Even an exact positional
-- collision of different microRNAs then denotes two distinct sites, both reportable.
private theorem separate_references :
    let a := scored 1 50 100 (-20)
    let b := { scored 2 50 100 (-21) with
      reference := .zebrafish
      counterparts := [obs .zebrafishFugu 50 50 7 10] }
    (reportHits [a, b]).map Hit.mirna = [2, 1] := by cbv

-- A discarded middle hit cannot suppress a distant one, and a high-scoring hit with no
-- conserved counterpart cannot win. This is not transitive clustering by proximity.
private theorem reporting_chain :
    let hits := [{ scored 4 50 150 (-21) with counterparts := [] }, scored 2 25 100 (-20),
      scored 3 50 95 (-20), scored 1 0 110 (-20)]
    (reportHits hits).map Hit.mirna = [1, 3] := by cbv

-- A correctly scored, conserved singleton satisfies the full contract. Reporting nothing fails
-- coverage, and no report can justify a recorded score higher than the true alignment optimum.
private theorem headline_nonvacuous :
    let m := List.replicate 11 A
    let t := List.replicate 11 U
    let h := scored 1 40 110 (-18)
    let bad := { h with score := 111 }
    PositionWeightedComplementarity [h] (fun _ => m) (fun _ => t) (reportHits [h]) ∧
      ¬ PositionWeightedComplementarity [h] (fun _ => m) (fun _ => t) [] ∧
      ¬ PositionWeightedComplementarity [bad] (fun _ => m) (fun _ => t) [bad] := by
  dsimp only
  let m := List.replicate 11 A
  let t := List.replicate 11 U
  let h := scored 1 40 110 (-18)
  let bad := { h with score := 111 }
  refine ⟨(reportHits_spec [h] (fun _ => m) (fun _ => t) ?_).1, ?_, ?_⟩
  · intro x hx
    rcases List.mem_singleton.mp hx with rfl
    exact perfect_proximal.symm
  · intro spec
    have hr : retained h = true := by decide +kernel
    have hc := (spec.1 h List.mem_cons_self).2.2 hr
    simp only [List.not_mem_nil, false_and, exists_false, or_self] at hc
  · intro spec
    have optimum := (spec.1 bad List.mem_cons_self).1
    have he : bad.score = duplexScore m t := optimum.unique (siteScore_isGreatest ..)
    rw [show duplexScore m t = 110 from perfect_proximal] at he
    exact (by decide : (111 : ℤ) ≠ 110) he

-- The specification admits either of two tied competitors on the same input; the algorithm
-- reports the first. Being a sublist of the ranked hits does not force the choice of winner.
private theorem tied_reports :
    let a := scored 1 50 110 (-18)
    let b := scored 2 50 110 (-18)
    let spec := PositionWeightedComplementarity [a, b] (fun _ => List.replicate 11 A)
      (fun _ => List.replicate 11 U)
    spec [a] ∧ spec [b] ∧ reportHits [a, b] = [a] := by
  let a := scored 1 50 110 (-18)
  let b := scored 2 50 110 (-18)
  have first : reportHits [a, b] = [a] := by cbv
  have honest := (reportHits_spec [a, b] (fun _ => List.replicate 11 A)
    (fun _ => List.replicate 11 U) (by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact perfect_proximal.symm
      obtain rfl := List.mem_singleton.mp hx
      exact perfect_proximal.symm)).1
  rw [first] at honest
  refine ⟨honest, ⟨?_, ?_, by simp, by simp⟩, first⟩
  · intro x hx
    refine ⟨(honest.1 x hx).1, (honest.1 x hx).2.1, fun _ => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Or.inr ⟨b, List.mem_singleton_self _, by decide +kernel, by decide +kernel⟩
    · exact Or.inl hx
  · rw [show rankedHits [a, b] = [a, b] by cbv]
    exact (List.Sublist.refl [b]).cons a

end DomainsTest.Biology.Omics.MiRNADuplexScore
