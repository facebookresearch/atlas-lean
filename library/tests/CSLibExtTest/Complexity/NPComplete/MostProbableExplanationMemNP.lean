/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MostProbableExplanationMemNP
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# MOST PROBABLE EXPLANATION (D-MPE) NP membership tests

The tests decide:
* a two-node Bayesian network `X₀ → X₁` with rational probabilities and evidence `X₁ = 1` (optimal
  explanation `(0, 1)` with probability `3/8`: accepted at threshold `1/3`, rejected at `3/8`);
* degenerate cases: empty network (`n = 0`) with large domain `d = 1000`, threshold `0` vs `1`;
  single-value domain `d = 1` with a parent; negative threshold with zero-probability evidence
  (accepted) vs zero threshold with zero-probability evidence (rejected);
* malformed instances: zero domain, zero threshold denominator, non-topological parent `j ≥ k`,
  duplicate parents, nonempty CPT missing a required row (wrong row count), duplicate row keys,
  non-unit distribution sum, zero distribution denominator, duplicate evidence variables,
  out-of-range evidence;
* undecodable bit strings (`[]`, `[true]`);
* the concrete verifier `Verification.verify`: `[0, 1]` accepted and `[1, 0]` rejected on
  `chainYes`, a CPT missing a row rejected; extraction of the NP verifier.
-/

namespace CSLibExtTest.Complexity.NPComplete.MostProbableExplanationMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MostProbableExplanation
open Cslib.MachineLearning.GraphicalModels

private abbrev enc (i : MostProbableExplanationInstance) : List Bool := bitEncode i

private theorem accepts_iff (i : MostProbableExplanationInstance) :
    mostProbableExplanationDec (enc i) = true ↔
      WellFormed i ∧ MostProbableExplanationFeasible i := by
  simp [mostProbableExplanationDec, enc]

private theorem rejects_malformed (i : MostProbableExplanationInstance) (h : ¬ WellFormed i) :
    mostProbableExplanationDec (enc i) = false := by
  simp [mostProbableExplanationDec, enc, h]

/-! ### Empty network (`n = 0`) -/

private def bEmpty (d : ℕ) : BayesNet (Fin d) 0 := ⟨fun k => k.elim0, fun k => k.elim0⟩

/-- Empty network with large domain `d = 1000`, no evidence, threshold `0`: `Pr = 1 > 0`. -/
example : mostProbableExplanationDec (enc (1000, [], [], ((0, 0), 1))) = true := by
  refine (accepts_iff _).mpr ⟨by unfold WellFormed IsNode IsDistribution; decide, ⟨0⟩,
    bEmpty 1000, fun k => k.elim0, fun k => k.elim0, ?_⟩
  have h1 : (bEmpty 1000).joint (fun k => k.elim0) = 1 := Chain.joint_zero _ _
  simp [threshold, h1]

/-- Empty network with threshold `1`: `Pr = 1 ≯ 1`, so rejected. -/
example : mostProbableExplanationDec (enc (2, [], [], ((1, 0), 1))) = false := by
  classical
  simp only [mostProbableExplanationDec, enc, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, _, b, -, x, hlt⟩
  have h1 : b.joint x = 1 := Chain.joint_zero _ _
  simp [threshold, h1] at hlt

/-! ### Two-node chain `X₀ → X₁` with rational parameters and evidence `X₁ = 1` -/

-- `P(X₀ = 0) = 1/2, P(X₀ = 1) = 1/2`.
-- `P(X₁ = 0 | X₀ = 0) = 1/4, P(X₁ = 1 | X₀ = 0) = 3/4`.
-- `P(X₁ = 0 | X₀ = 1) = 3/4, P(X₁ = 1 | X₀ = 1) = 1/4`.
-- Evidence: `X₁ = 1`. Joint probabilities agreeing with evidence:
-- `Pr(0, 1) = 3/8`, `Pr(1, 1) = 1/8`.
private abbrev chainNodes : List Node :=
  [([], [([], [(1, 2), (1, 2)])]),
   ([0], [([0], [(1, 4), (3, 4)]), ([1], [(3, 4), (1, 4)])])]

private abbrev chainYes : MostProbableExplanationInstance :=
  (2, chainNodes, [(1, 1)], ((1, 0), 3))

private abbrev chainNo : MostProbableExplanationInstance :=
  (2, chainNodes, [(1, 1)], ((3, 0), 8))

private theorem chain_wf (thr : (ℕ × ℕ) × ℕ) (hq : 0 < thr.2) :
    WellFormed (2, chainNodes, [(1, 1)], thr) := by
  refine ⟨by norm_num, fun k hk => ?_, by simp, by simp, hq⟩
  match k with
  | 0 =>
    unfold IsNode IsDistribution
    norm_num
  | 1 =>
    unfold IsNode IsDistribution
    simp only [List.getElem_cons_succ, List.getElem_cons_zero]
    refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    intro row hrow
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
    rcases hrow with rfl | rfl <;> norm_num
  | k + 2 => simp at hk

private noncomputable def mkSimplex2 (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    Convexity.StdSimplex ℝ (Fin 2) where
  weights := Finsupp.equivFunOnFinite.symm fun v => if v = 0 then a else b
  nonneg v := by fin_cases v <;> simp [ha, hb]
  total := by
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    simp [Fin.sum_univ_two, hab]

private noncomputable def bChain : BayesNet (Fin 2) 2 where
  pa k :=
    match k with
    | ⟨0, _⟩ => ∅
    | ⟨1, _⟩ => {⟨0, Nat.zero_lt_one⟩}
  cpt k y :=
    match k with
    | ⟨0, _⟩ => mkSimplex2 (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    | ⟨1, _⟩ =>
      if y ⟨⟨0, Nat.zero_lt_one⟩, by simp⟩ = 0 then
        mkSimplex2 (1 / 4) (3 / 4) (by norm_num) (by norm_num) (by norm_num)
      else
        mkSimplex2 (3 / 4) (1 / 4) (by norm_num) (by norm_num) (by norm_num)

private theorem bChain_encodes (thr : (ℕ × ℕ) × ℕ) :
    Encodes (2, chainNodes, [(1, 1)], thr) bChain := by
  intro k
  fin_cases k
  · refine ⟨fun j => j.elim0, ?_⟩
    intro row hrow y _ v
    have hr : row = ([], [(1, 2), (1, 2)]) := by simpa using hrow
    subst hr
    fin_cases v <;> simp [bChain, mkSimplex2]
  · refine ⟨fun j => by fin_cases j; simp [bChain], ?_⟩
    intro row hrow y hy v
    have hy0 := hy ⟨⟨0, Nat.zero_lt_one⟩, by simp [bChain]⟩
    obtain ⟨m, hm1, hm2⟩ := hy0
    have hm : m = 0 := by
      cases m with
      | zero => rfl
      | succ m => simp at hm1
    subst hm
    have hrow' : row = ([0], [(1, 4), (3, 4)]) ∨ row = ([1], [(3, 4), (1, 4)]) := by
      simpa using hrow
    rcases hrow' with rfl | rfl
    · have hyval : (y ⟨⟨0, Nat.zero_lt_one⟩, by simp [bChain]⟩ : ℕ) = 0 := by
        simpa using hm2.symm
      fin_cases v <;>
        (simp only [bChain, mkSimplex2]; split <;> rename_i h
         · simp
         · exfalso; exact h (Fin.ext hyval))
    · have hyval : (y ⟨⟨0, Nat.zero_lt_one⟩, by simp [bChain]⟩ : ℕ) = 1 := by
        simpa using hm2.symm
      fin_cases v <;>
        (simp only [bChain, mkSimplex2]; split <;> rename_i h
         · exfalso; have h0 : (y ⟨⟨0, Nat.zero_lt_one⟩, by simp [bChain]⟩ : ℕ) = 0 :=
             congrArg Fin.val h; omega
         · simp)

private theorem chainYes_accepted : mostProbableExplanationDec (enc chainYes) = true := by
  refine (accepts_iff chainYes).mpr ⟨chain_wf _ (by decide), ⟨0⟩, bChain, bChain_encodes _,
    fun k => if k = 0 then 0 else 1, ?_⟩
  have hag : ∀ e ∈ chainYes.2.2.1, ∃ h : e.1 < chainYes.2.1.length,
      ((fun k : Fin 2 => if k = 0 then (0 : Fin 2) else 1) ⟨e.1, h⟩ : ℕ) = e.2 := by
    intro e he
    simp only [List.mem_singleton] at he
    subst he
    exact ⟨by decide, by decide⟩
  rw [ite_eq_left hag, BayesNet.joint_eq_prod]
  change threshold chainYes < ∏ k : Fin 2, _
  rw [Fin.prod_univ_two]
  simp only [bChain, mkSimplex2, threshold]
  norm_num

private theorem chainNo_rejected : mostProbableExplanationDec (enc chainNo) = false := by
  classical
  simp only [mostProbableExplanationDec, enc, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, _, b, hb, x, hlt⟩
  by_cases hag : ∀ e ∈ chainNo.2.2.1, ∃ h : e.1 < chainNo.2.1.length, (x ⟨e.1, h⟩ : ℕ) = e.2
  · rw [ite_eq_left hag, BayesNet.joint_eq_prod] at hlt
    have hx1 : x 1 = 1 := by
      obtain ⟨_, heq⟩ := hag (1, 1) (by simp)
      exact Fin.ext heq
    have hx0cases : x 0 = 0 ∨ x 0 = 1 := by
      have hlt2 : (x 0).1 < 2 := (x 0).2
      rcases Nat.eq_zero_or_pos (x 0).1 with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext (by change (x 0).1 = 1; omega))
    have h0 : (b.cpt 0 fun j => x (Fin.castLE (Nat.zero_le 2) j.1)).weights (x 0) = 1 / 2 := by
      have := (hb 0).2 ([], [(1, 2), (1, 2)]) (by simp)
        (fun j => x (Fin.castLE (Nat.zero_le 2) j.1)) (fun j => j.1.elim0) (x 0)
      rcases hx0cases with h | h <;> rw [h] at this ⊢ <;> simpa using this
    have h1 :
        (b.cpt 1 fun j => x (Fin.castLE (by decide : 1 ≤ 2) j.1)).weights (x 1) ≤ 3 / 4 := by
      rcases hx0cases with hx0 | hx0
      · have := (hb 1).2 ([0], [(1, 4), (3, 4)]) (by simp)
          (fun j => x (Fin.castLE (by decide : 1 ≤ 2) j.1))
          (fun j => by
            have hj : (j.1 : ℕ) = 0 := Nat.lt_one_iff.mp j.1.2
            have hjf : Fin.castLE (by decide : 1 ≤ 2) j.1 = 0 := Fin.ext hj
            exact ⟨0, by simp, by simp [hjf, hx0]⟩) (x 1)
        rw [hx1] at this ⊢
        rw [this]; norm_num
      · have := (hb 1).2 ([1], [(3, 4), (1, 4)]) (by simp)
          (fun j => x (Fin.castLE (by decide : 1 ≤ 2) j.1))
          (fun j => by
            have hj : (j.1 : ℕ) = 0 := Nat.lt_one_iff.mp j.1.2
            have hjf : Fin.castLE (by decide : 1 ≤ 2) j.1 = 0 := Fin.ext hj
            exact ⟨0, by simp, by simp [hjf, hx0]⟩) (x 1)
        rw [hx1] at this ⊢
        rw [this]; norm_num
    change threshold chainNo < ∏ k : Fin 2, _ at hlt
    rw [Fin.prod_univ_two] at hlt
    have h0' : (b.cpt 0 fun j => x (Fin.castLE (0 : Fin 2).2.le j.1)).weights (x 0) = 1 / 2 := h0
    have h1' : (b.cpt 1 fun j => x (Fin.castLE (1 : Fin 2).2.le j.1)).weights (x 1) ≤ 3 / 4 := h1
    rw [h0'] at hlt
    simp only [threshold] at hlt
    linarith
  · rw [ite_eq_right hag] at hlt
    simp only [threshold] at hlt
    norm_num at hlt

/-! ### Negative vs zero threshold with zero-probability evidence -/

private abbrev pointNodes : List Node := [([], [([], [(1, 1), (0, 1)])])]

private theorem point_wf (thr : (ℕ × ℕ) × ℕ) (hq : 0 < thr.2) :
    WellFormed (2, pointNodes, [(0, 1)], thr) := by
  refine ⟨by norm_num, fun k hk => ?_, by simp, by simp, hq⟩
  match k with
  | 0 =>
    unfold IsNode IsDistribution
    norm_num
    rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num
  | k + 1 => simp at hk

private noncomputable def bPoint : BayesNet (Fin 2) 1 :=
  ⟨fun _ => ∅, fun _ _ => Convexity.StdSimplex.single 0⟩

private theorem bPoint_encodes (thr : (ℕ × ℕ) × ℕ) :
    Encodes (2, pointNodes, [(0, 1)], thr) bPoint := by
  intro k
  fin_cases k
  refine ⟨fun j => j.elim0, ?_⟩
  intro row hrow y _ v
  have hr : row = ([], [(1, 1), (0, 1)]) := by simpa using hrow
  subst hr
  fin_cases v <;> simp [bPoint, Convexity.StdSimplex.single]

/-- Negative threshold `p = -1/2` with zero-probability evidence is accepted (`0 > -1/2`). -/
example : mostProbableExplanationDec (enc (2, pointNodes, [(0, 1)], ((0, 1), 2))) = true := by
  refine (accepts_iff _).mpr ⟨point_wf _ (by decide), ⟨0⟩, bPoint, bPoint_encodes _,
    fun _ => 1, ?_⟩
  have hag : ∀ e ∈ (2, pointNodes, [(0, 1)], ((0, 1), 2)).2.2.1,
      ∃ h : e.1 < (2, pointNodes, [(0, 1)], ((0, 1), 2)).2.1.length,
        (((fun _ : Fin 1 => (1 : Fin 2)) ⟨e.1, h⟩) : ℕ) = e.2 := by
    intro e he
    simp only [List.mem_singleton] at he
    subst he
    exact ⟨by decide, rfl⟩
  rw [ite_eq_left hag, BayesNet.joint_eq_prod]
  change threshold _ < ∏ k : Fin 1, _
  rw [Fin.prod_univ_one]
  simp only [bPoint, Convexity.StdSimplex.single, threshold]
  norm_num

/-- Zero threshold `p = 0` with zero-probability evidence is rejected (`0 ≯ 0`). -/
example : mostProbableExplanationDec (enc (2, pointNodes, [(0, 1)], ((0, 0), 1))) = false := by
  classical
  simp only [mostProbableExplanationDec, enc, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, _, b, hb, x, hlt⟩
  by_cases hag : ∀ e ∈ (2, pointNodes, [(0, 1)], ((0, 0), 1)).2.2.1,
      ∃ h : e.1 < (2, pointNodes, [(0, 1)], ((0, 0), 1)).2.1.length, (x ⟨e.1, h⟩ : ℕ) = e.2
  · rw [ite_eq_left hag, BayesNet.joint_eq_prod] at hlt
    have hx0 : x 0 = 1 := by
      obtain ⟨_, heq⟩ := hag (0, 1) (by simp)
      exact Fin.ext heq
    have hw := (hb 0).2 ([], [(1, 1), (0, 1)]) (by simp)
      (fun j => x (Fin.castLE (Nat.zero_le 1) j.1)) (fun j => j.1.elim0) (x 0)
    change threshold _ < ∏ k : Fin 1, _ at hlt
    rw [Fin.prod_univ_one] at hlt
    have hw' : (b.cpt 0 fun j => x (Fin.castLE (0 : Fin 1).2.le j.1)).weights (x 0) = _ := hw
    rw [hw', hx0] at hlt
    simp [threshold] at hlt
  · rw [ite_eq_right hag] at hlt
    simp [threshold] at hlt

/-! ### Degenerate domain `d = 1` with a parent (`1 ^ 1 = 1` row) -/

private abbrev unitNodes : List Node :=
  [([], [([], [(1, 1)])]), ([0], [([0], [(1, 1)])])]

example : mostProbableExplanationDec (enc (1, unitNodes, [(1, 0)], ((0, 0), 1))) = true := by
  refine (accepts_iff _).mpr ⟨?_, ⟨0⟩,
    ⟨fun k => match k with | ⟨0, _⟩ => ∅ | ⟨1, _⟩ => {⟨0, Nat.zero_lt_one⟩},
     fun _ _ => Convexity.StdSimplex.single 0⟩, ?_, fun _ => 0, ?_⟩
  · refine ⟨by decide, fun k hk => ?_, by decide, by decide, by decide⟩
    match k with
    | 0 =>
      unfold IsNode IsDistribution
      norm_num
    | 1 =>
      unfold IsNode IsDistribution
      norm_num
    | k + 2 => simp at hk
  · intro k
    fin_cases k
    · refine ⟨fun j => j.elim0, fun row hrow _ _ v => ?_⟩
      have hr : row = ([], [(1, 1)]) := by simpa using hrow
      subst hr; fin_cases v; simp [Convexity.StdSimplex.single]
    · refine ⟨fun j => by fin_cases j; simp, fun row hrow _ _ v => ?_⟩
      have hr : row = ([0], [(1, 1)]) := by simpa using hrow
      subst hr; fin_cases v; simp [Convexity.StdSimplex.single]
  · have hag : ∀ e ∈ (1, unitNodes, [(1, 0)], ((0, 0), 1)).2.2.1,
        ∃ h : e.1 < (1, unitNodes, [(1, 0)], ((0, 0), 1)).2.1.length,
          (((fun _ : Fin 2 => (0 : Fin 1)) ⟨e.1, h⟩) : ℕ) = e.2 := by
      intro e he; simp only [List.mem_singleton] at he; subst he; exact ⟨by decide, rfl⟩
    rw [ite_eq_left hag, BayesNet.joint_eq_prod]
    simp [Convexity.StdSimplex.single, threshold]

/-! ### Malformed instances and undecodable bit strings -/

/-- Zero domain `d = 0` is rejected. -/
example : mostProbableExplanationDec (enc (0, [], [], ((0, 0), 1))) = false :=
  rejects_malformed _ (by unfold WellFormed IsNode IsDistribution; decide)

/-- Zero threshold denominator `q = 0` is rejected. -/
example : mostProbableExplanationDec (enc (1, [], [], ((0, 0), 0))) = false :=
  rejects_malformed _ (by unfold WellFormed IsNode IsDistribution; decide)

/-- Non-topological parent `0` on node `0` is rejected. -/
example : mostProbableExplanationDec
    (enc (1, [([0], [([0], [(1, 1)])])], [], ((0, 0), 1))) = false :=
  rejects_malformed _ fun h => absurd ((h.2.1 0 (by decide)).2.1 0 (by decide)) (by decide)

/-- Duplicate parents on node `1` are rejected. -/
example : mostProbableExplanationDec
    (enc (1, [([], [([], [(1, 1)])]), ([0, 0], [([0, 0], [(1, 1)])])], [], ((0, 0), 1))) = false :=
  rejects_malformed _ fun h => absurd (h.2.1 1 (by decide)).1 (by decide)

/-- Nonempty CPT on node `1` with parent `0` and domain `{0, 1}` missing the row for `X₀ = 1`
(has `1` row instead of `2 ^ 1 = 2`). -/
private abbrev missingRowInst : MostProbableExplanationInstance :=
  (2, [([], [([], [(1, 1), (0, 1)])]), ([0], [([0], [(1, 1), (0, 1)])])], [], ((0, 0), 1))

example : mostProbableExplanationDec (enc missingRowInst) = false :=
  rejects_malformed _ fun h => absurd (h.2.1 1 (by decide)).2.2.2.1 (by decide)

/-- Duplicate row keys are rejected. -/
example : mostProbableExplanationDec
    (enc (2, [([], [([], [(1, 1), (0, 1)])]),
      ([0], [([0], [(1, 1), (0, 1)]), ([0], [(1, 1), (0, 1)])])], [], ((0, 0), 1))) = false :=
  rejects_malformed _ fun h => absurd (h.2.1 1 (by decide)).2.2.1 (by decide)

/-- Distribution not summing to `1` is rejected. -/
example : mostProbableExplanationDec
    (enc (2, [([], [([], [(1, 2), (1, 3)])])], [], ((0, 0), 1))) = false :=
  rejects_malformed _ fun h => by
    have := ((h.2.1 0 (by decide)).2.2.2.2 ([], [(1, 2), (1, 3)]) (by simp)).2.2.2.2
    norm_num at this

/-- Zero denominator inside a distribution is rejected. -/
example : mostProbableExplanationDec
    (enc (2, [([], [([], [(0, 0), (1, 1)])])], [], ((0, 0), 1))) = false :=
  rejects_malformed _ fun h => by
    have := ((h.2.1 0 (by decide)).2.2.2.2 ([], [(0, 0), (1, 1)]) (by simp)).2.2.2.1 (0, 0)
      (by simp)
    omega

/-- Duplicate evidence variables are rejected. -/
example : mostProbableExplanationDec
    (enc (2, pointNodes, [(0, 0), (0, 0)], ((0, 0), 1))) = false :=
  rejects_malformed _ fun h => absurd h.2.2.1 (by decide)

/-- Out-of-range evidence variable is rejected. -/
example : mostProbableExplanationDec
    (enc (2, [], [(0, 0)], ((0, 0), 1))) = false :=
  rejects_malformed _ fun h => absurd (h.2.2.2.1 (0, 0) (by simp)).1 (by decide)

/-- Out-of-range evidence value is rejected. -/
example : mostProbableExplanationDec
    (enc (2, pointNodes, [(0, 2)], ((0, 0), 1))) = false :=
  rejects_malformed _ fun h => absurd (h.2.2.2.1 (0, 2) (by simp)).2 (by decide)

/-- Undecodable bit strings are rejected. -/
example : mostProbableExplanationDec [] = false := by
  have h : bitDecode (α := MostProbableExplanationInstance) [] = none := rfl
  simp [mostProbableExplanationDec, h]

example : mostProbableExplanationDec [true] = false := by
  have h : bitDecode (α := MostProbableExplanationInstance) [true] = none := rfl
  simp [mostProbableExplanationDec, h]

/-! ### Concrete NP verifier tests and existential extraction -/

/-- On `bChain`, both `(0, 1)` and `(1, 0)` have joint probability `3 / 8 > 1 / 3`. -/
private theorem bChain_joint_both_above_threshold :
    bChain.joint (fun k => if k = 0 then 0 else 1) = 3 / 8 ∧
      bChain.joint (fun k => if k = 0 then 1 else 0) = 3 / 8 ∧ threshold chainYes < 3 / 8 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [BayesNet.joint_eq_prod, Fin.prod_univ_two, bChain, mkSimplex2, threshold] <;>
    norm_num

/-- On `chainYes`, `Verification.verify` accepts `[0, 1]` (evidence `X₁ = 1` holds). -/
example : Verification.verify (enc chainYes, bitEncode ([0, 1] : List ℕ)) = true := by
  rw [Verification.verify_of_decode (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

/-- On `chainYes`, `[1, 0]` has the same joint probability `3 / 8` but violates evidence
`X₁ = 1`, so `Verification.verify` rejects it. -/
example : Verification.verify (enc chainYes, bitEncode ([1, 0] : List ℕ)) = false := by
  rw [Verification.verify_of_decode (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

/-- On `chainNo` (threshold `3 / 8`), `Verification.verify` rejects `[0, 1]`. -/
example : Verification.verify (enc chainNo, bitEncode ([0, 1] : List ℕ)) = false := by
  rw [Verification.verify_of_decode (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

/-- `Verification.verify` rejects a nonempty CPT missing a required row. -/
example : Verification.verify (enc missingRowInst, bitEncode ([0, 0] : List ℕ)) = false := by
  rw [Verification.verify_of_decode (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  decide

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (enc chainYes).length ∧ R (enc chainYes, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (enc chainNo).length → R (enc chainNo, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := mostProbableExplanation_mem_NP
  refine ⟨p, R, hR, (h _).mp chainYes_accepted, fun w hw => ?_⟩
  cases hr : R (enc chainNo, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [chainNo_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.MostProbableExplanationMemNP
