/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FeedbackTranscriptErrorFloor

open InformationTheory
open scoped ENNReal

-- One use, two messages, fair noise with an always-erased report. Even arbitrary randomized
-- input selection and randomized decoding cannot beat random guessing.
example (enc : Fin 2 → PMF Bool) (dec : (Fin 1 → Option Bool × Bool) → PMF (Fin 2)) :
    let z := PMF.uniformFintype Bool
    let W := fun x : Bool => z.bind fun b =>
      (erasureChannel 1 (by norm_num) b).map (fun r => (r,Bool.xor x b))
    (1/2 : ℝ) ≤ (∑ m, ∑ y, (∑ x, ((enc m) x).toReal * ((W x) (y 0)).toReal) *
      (1-((dec y) m).toReal))/2 := by
  intro z W
  have hz (b : Bool) : (z b).toReal = (1/2:ℝ) := by
    norm_num [z,PMF.uniformFintype_apply,ENNReal.toReal_inv]
  have h := (feedback_transcript_error_floor z 1 le_rfl (PMF.pure ()) 1 1
    (fun _ m => ⟨enc m,fun _ _ => PUnit.unit⟩) (fun _ => dec)).1
  simp only [Nat.cast_one,Nat.reduceAdd] at h
  let err : ℝ := (∑ m, ∑ y, (∑ x, ((enc m) x).toReal * ((W x) (y 0)).toReal) *
    (1-((dec y) m).toReal))/2
  change 1/2 ≤ err
  have step : (1:ℝ) * (2*ENNReal.toReal 1*min (z true).toReal (z false).toReal)^1 /
      (1+1) ≤ ∑ s : Unit, ((PMF.pure ()) s).toReal *
        ((∑ m,∑ y,(∑ x,((enc m) x).toReal * (((W x) (y 0)).toReal * 1)) *
          (1-((dec y) m).toReal))/(1+1)) := h
  rw [Fintype.sum_unique] at step
  simpa only [hz,min_self,ENNReal.toReal_one,one_mul,mul_one,pow_one,PMF.pure_apply_self,
    one_add_one_eq_two, show (2:ℝ)*(1/2)=1 by norm_num,err] using step
