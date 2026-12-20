/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.HMM.PosteriorViterbi
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum

/-!
# Tests for posterior-Viterbi decoding under a topology grammar

The fixtures use four hidden states with the topology labels `tmLabel = ![0, 1, 1, 2]`
(`0` inside, `1` membrane, `2` outside; states `1` and `2` are two membrane states) and the
grammar `tmGrammar`: the first state is `0` or `3`, and the allowed transitions are
`0 → 0`, `0 → 1`, `1 → 2`, `2 → 2`, `2 → 3` and `3 → 3`.

* `Grammar.Admissible` is checked on paths that fail exactly one condition (the first state, the
  first or the second transition, with a transition allowed only in the other direction), and
  `Grammar.LabelAdmissible` on label sequences that admissible paths carry and on two that none
  carries.
* `g1` is a hidden Markov model whose nonzero initial and transition weights give exactly
  `tmGrammar` (`Grammar.ofHMM`). For the observations `x1 = 0, 0, 1` its label marginals are
  computed exactly; the position-wise maximizers `0, 0, 2` do not form an admissible label
  sequence, while the posterior-Viterbi path `0, 0, 0` is admissible, as
  `admissible_posteriorViterbiPath_ofHMM` guarantees; the Viterbi path of `g1` is `3, 3, 3`.
  The expected number of correct labels, the type posterior of a summary map and the
  label-sequence posteriors are also computed exactly.
* `piP` is a table of label weights for which the start constraint, the transition constraint
  and the position dependence of the emissions each change the decoded path: the decoded path
  is `0, 1, 2`, while the decoders without the start indicator, without the transition
  indicators, or reading the weights of position `0` everywhere return other paths (computed
  here through the decoding model with a modified grammar or weights). Its position-wise
  maximizers `2, 1, 1` are not admissible.
* `piQ` has unique position-wise maximizers `0, 1, 1` that form an admissible label sequence;
  `label_posteriorViterbiPath_eq` then says that the decoded labels are these maximizers.
* `g2` is a hidden Markov model whose Viterbi path `1, 3, 3` is labelled `1, 2, 2`, while the
  most probable label sequence is `0, 1, 2` (`labelSeqPosterior`, compared with all 27 label
  sequences).
* `runs`, `segments`, `segmentScore` and `topologyScore` are evaluated on three label
  sequences with the weights `rho`; the topology score is attained at a membrane segment, at the
  N-terminal segment and at the C-terminal segment respectively, and each sequence has an
  excluded (non-membrane, interior) segment of smaller score.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Bioinformatics.HMM.PosteriorViterbiTest

open Cslib.MachineLearning.Sequence.HiddenMarkov Cslib.Bioinformatics.HMM.PosteriorViterbi

/-- The topology labels of the four states: inside, two membrane states, outside. -/
def tmLabel : Fin 4 → Fin 3 := ![0, 1, 1, 2]

/-- The topology grammar of the fixtures: start in `0` or `3`; transitions `0 → 0`, `0 → 1`,
`1 → 2`, `2 → 2`, `2 → 3`, `3 → 3`. -/
def tmGrammar : Grammar (Fin 4) where
  start := ![true, false, false, true]
  step := ![![true, true, false, false], ![false, false, true, false],
    ![false, false, true, true], ![false, false, false, true]]

/-! ## Admissibility -/

example : tmGrammar.Admissible ![0, 1, 2] := by decide +kernel
example : tmGrammar.Admissible ![3, 3, 3] := by decide +kernel
example : tmGrammar.Admissible (![3] : Fin 1 → Fin 4) := by decide +kernel
/-- Only the first state fails. -/
example : ¬ tmGrammar.Admissible ![1, 2, 3] := by decide +kernel
/-- Only the first transition fails. -/
example : ¬ tmGrammar.Admissible ![0, 2, 2] := by decide +kernel
/-- Only the second transition fails. -/
example : ¬ tmGrammar.Admissible ![0, 0, 2] := by decide +kernel
/-- Only the first transition fails: `3 → 2` is not allowed, although `2 → 3` is. -/
example : ¬ tmGrammar.Admissible ![3, 2, 2] := by decide +kernel
example : ¬ tmGrammar.Admissible (![2] : Fin 1 → Fin 4) := by decide +kernel

example : tmGrammar.LabelAdmissible tmLabel ![0, 1, 1] := by decide +kernel
example : tmGrammar.LabelAdmissible tmLabel ![2, 2, 2] := by decide +kernel
/-- Inside cannot be followed by outside without a membrane segment. -/
example : ¬ tmGrammar.LabelAdmissible tmLabel ![0, 0, 2] := by decide +kernel
/-- A membrane label cannot occupy the first position. -/
example : ¬ tmGrammar.LabelAdmissible tmLabel ![1, 1, 2] := by decide +kernel

/-! ## A hidden Markov model and its label marginals -/

/-- A four-state model over the observations `Fin 2`; its nonzero weights give `tmGrammar`. -/
def g1 : HMM (Fin 4) (Fin 2) ℚ where
  init := ![4/5, 0, 0, 4/5]
  trans := ![![4/5, 1/2, 0, 0], ![0, 0, 1/5, 0], ![0, 0, 3/10, 1/5], ![0, 0, 0, 3/5]]
  emit := ![![1/2, 4/5], ![3/10, 9/10], ![1/10, 2/5], ![9/10, 3/5]]

/-- The observations `0, 0, 1, 0, 0, …`. -/
def x1 : ℕ → Fin 2 := fun i => if i = 2 then 1 else 0

theorem g1_nonneg : g1.Nonneg := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

example : ∀ s, (Grammar.ofHMM g1).start s = tmGrammar.start s := by decide +kernel
example : ∀ s s', (Grammar.ofHMM g1).step s s' = tmGrammar.step s s' := by decide +kernel

example : likelihood g1 x1 2 = 4987 / 15625 := by decide +kernel

example : (List.finRange 3).map (labelPosterior x1 g1 tmLabel 2 0) =
    [2800 / 4987, 0, 2187 / 4987] := by decide +kernel
example : (List.finRange 3).map (labelPosterior x1 g1 tmLabel 2 1) =
    [2725 / 4987, 75 / 4987, 2187 / 4987] := by decide +kernel
example : (List.finRange 3).map (labelPosterior x1 g1 tmLabel 2 2) =
    [1600 / 4987, 1200 / 4987, 2187 / 4987] := by decide +kernel

/-- The position-wise maximizers of the label marginals of `g1`. -/
example : posteriorLabelPath (labelPosterior x1 g1 tmLabel 2) 2 = ![0, 0, 2] := by
  decide +kernel

/-- **Position-wise decoding can violate the grammar.** -/
example : ¬ (Grammar.ofHMM g1).LabelAdmissible tmLabel
    (posteriorLabelPath (labelPosterior x1 g1 tmLabel 2) 2) := by
  decide +kernel

example : posteriorViterbiPath (Grammar.ofHMM g1) tmLabel (labelPosterior x1 g1 tmLabel 2) 2 =
    ![0, 0, 0] := by
  decide +kernel

/-- **The decoder obeys the model's grammar** (an instance of
`admissible_posteriorViterbiPath_ofHMM`). -/
example : (Grammar.ofHMM g1).Admissible
    (posteriorViterbiPath (Grammar.ofHMM g1) tmLabel (labelPosterior x1 g1 tmLabel 2) 2) :=
  admissible_posteriorViterbiPath_ofHMM x1 g1 tmLabel g1_nonneg 2 (by decide +kernel)

/-- The Viterbi path of `g1` itself stays outside. -/
example : viterbiPath x1 g1 2 = ![3, 3, 3] := by decide +kernel

example : expectedCorrectLabels x1 g1 tmLabel 2 ![0, 0, 0] = 7125 / 4987 := by decide +kernel
example : expectedCorrectLabels x1 g1 tmLabel 2 ![0, 1, 2] = 5062 / 4987 := by decide +kernel

/-- A summary map: `true` for the membrane and outside states. -/
def tmType : Fin 4 → Bool := ![false, true, true, true]

example : typePosterior x1 g1 tmType 2 true = 3387 / 4987 := by decide +kernel
example : typePosterior x1 g1 tmType 2 false = 1600 / 4987 := by decide +kernel

example : labelSeqPosterior x1 g1 tmLabel 2 ![2, 2, 2] = 2187 / 4987 := by decide +kernel
example : labelSeqPosterior x1 g1 tmLabel 2 ![0, 0, 1] = 1125 / 4987 := by decide +kernel
example : labelSeqPosterior x1 g1 tmLabel 2 ![0, 0, 2] = 0 := by decide +kernel

/-! ## Decoding a table of label weights -/

/-- Label weights at positions `0, 1, 2` (and `0` beyond). -/
def piP : ℕ → Fin 3 → ℚ := fun i =>
  if h : i < 3 then ![![9/20, 3/5, 17/20], ![1/20, 3/4, 2/5], ![1/10, 3/10, 1/5]] ⟨i, h⟩
  else fun _ => 0

theorem piP_nonneg : ∀ i a, 0 ≤ piP i a := by
  intro i a
  unfold piP
  split_ifs with h
  · interval_cases i <;> fin_cases a <;> norm_num
  · exact le_rfl

example : score piP tmLabel ![0, 1, 2] = 81 / 800 := by decide +kernel
example : (decodingHMM tmGrammar tmLabel piP).init 3 = 1 := by decide +kernel
example : (decodingHMM tmGrammar tmLabel piP).init 2 = 0 := by decide +kernel
example : (decodingHMM tmGrammar tmLabel piP).trans 1 2 = 1 := by decide +kernel
example : (decodingHMM tmGrammar tmLabel piP).trans 2 1 = 0 := by decide +kernel
example : (decodingHMM tmGrammar tmLabel piP).emit 2 1 = 3 / 4 := by decide +kernel
example : (decodingHMM tmGrammar tmLabel piP).emit 3 0 = 17 / 20 := by decide +kernel
example : pathProb (decodingHMM tmGrammar tmLabel piP) id 2 ![0, 1, 2] = 81 / 800 := by
  decide +kernel
example : pathProb (decodingHMM tmGrammar tmLabel piP) id 2 ![3, 1, 1] = 0 := by
  decide +kernel

example : (List.finRange 4).map (viterbi (decodingHMM tmGrammar tmLabel piP) id 2) =
    [9 / 4000, 27 / 4000, 81 / 800, 17 / 250] := by
  decide +kernel

example : posteriorViterbiPath tmGrammar tmLabel piP 2 = ![0, 1, 2] := by decide +kernel

/-- Without the start indicator the decoder would start in a membrane state. -/
example : posteriorViterbiPath { tmGrammar with start := fun _ => true } tmLabel piP 2 =
    ![1, 2, 2] := by
  decide +kernel

/-- Without the transition indicators the decoder would jump between labels. -/
example : posteriorViterbiPath { tmGrammar with step := fun _ _ => true } tmLabel piP 2 =
    ![3, 1, 1] := by
  decide +kernel

/-- With the weights of position `0` everywhere the decoder would stay outside. -/
example : posteriorViterbiPath tmGrammar tmLabel (fun _ => piP 0) 2 = ![3, 3, 3] := by
  decide +kernel

example : posteriorLabelPath piP 2 = ![2, 1, 1] := by decide +kernel
example : ¬ tmGrammar.LabelAdmissible tmLabel (posteriorLabelPath piP 2) := by decide +kernel

/-- **The decoded path is the argmax over admissible paths** (an instance of
`isGreatest_score_posteriorViterbiPath`). -/
example : IsGreatest
    ((fun w : Fin 3 → Fin 4 => score piP tmLabel w) '' {w | tmGrammar.Admissible w})
    (81 / 800) := by
  have h := isGreatest_score_posteriorViterbiPath (G := tmGrammar) (ℓ := tmLabel) piP_nonneg
    (z := ![0, 1, 2]) (by decide +kernel) (by decide +kernel)
  rwa [show score piP tmLabel (posteriorViterbiPath tmGrammar tmLabel piP 2) = 81 / 800 by
    decide +kernel] at h

/-! ## Agreement with position-wise decoding -/

/-- Label weights whose position-wise maximizers `0, 1, 1` are unique and admissible. -/
def piQ : ℕ → Fin 3 → ℚ := fun i =>
  if h : i < 3 then ![![7/10, 1/5, 1/10], ![3/20, 13/20, 1/5], ![1/4, 11/20, 1/5]] ⟨i, h⟩
  else fun _ => 0

theorem piQ_nonneg : ∀ i a, 0 ≤ piQ i a := by
  intro i a
  unfold piQ
  split_ifs with h
  · interval_cases i <;> fin_cases a <;> norm_num
  · exact le_rfl

example : posteriorLabelPath piQ 2 = ![0, 1, 1] := by decide +kernel

/-- **Decoding agrees with admissible position-wise decoding** (an instance of
`label_posteriorViterbiPath_eq`). -/
example (i : Fin 3) :
    tmLabel (posteriorViterbiPath tmGrammar tmLabel piQ 2 i) = posteriorLabelPath piQ 2 i :=
  label_posteriorViterbiPath_eq piQ_nonneg (by decide +kernel) (by decide +kernel)
    (by decide +kernel) i

example : posteriorViterbiPath tmGrammar tmLabel piQ 2 = ![0, 1, 2] := by decide +kernel

/-! ## The Viterbi path and the most probable label sequence -/

/-- A four-state model whose Viterbi path is not labelled by the most probable label
sequence. -/
def g2 : HMM (Fin 4) (Fin 2) ℚ where
  init := ![1/5, 1/5, 0, 0]
  trans := ![![1/5, 2/5, 2/5, 0], ![0, 1/10, 0, 3/5], ![0, 0, 3/5, 4/5], ![3/10, 0, 0, 4/5]]
  emit := ![![3/10, 7/10], ![3/10, 3/10], ![1/2, 2/5], ![2/5, 2/5]]

example : viterbiPath x1 g2 2 = ![1, 3, 3] := by decide +kernel
example : labelSeqPosterior x1 g2 tmLabel 2 ![1, 2, 2] = 768 / 3049 := by decide +kernel
example : labelSeqPosterior x1 g2 tmLabel 2 ![0, 1, 2] = 928 / 3049 := by decide +kernel
/-- `0, 1, 2` is the most probable label sequence of `g2`. -/
example : ∀ y : Fin 3 → Fin 3, labelSeqPosterior x1 g2 tmLabel 2 y ≤ 928 / 3049 := by
  decide +kernel

/-! ## Segments and confidence scores -/

example : runs ([] : List (Fin 3)) = [] := by decide +kernel
example : runs [(1 : Fin 3)] = [(1, 1)] := by decide +kernel
example : runs [(0 : Fin 3), 0, 1, 1, 1, 2, 2, 0] = [(0, 2), (1, 3), (2, 2), (0, 1)] := by
  decide
example : segments [(0 : Fin 3), 0, 1, 1, 1, 2, 2, 0] =
    [(0, 2, 0), (2, 3, 1), (5, 2, 2), (7, 1, 0)] := by
  decide
example : segments [(2 : Fin 3), 1, 1, 0, 0, 1, 1, 0] =
    [(0, 1, 2), (1, 2, 1), (3, 2, 0), (5, 2, 1), (7, 1, 0)] := by
  decide

/-- Label weights at positions `0, …, 7` (and `0` beyond). -/
def rho : ℕ → Fin 3 → ℚ := fun i =>
  if h : i < 8 then
    ![![9/20, 3/4, 3/5], ![3/5, 3/4, 4/5], ![7/20, 13/20, 17/20], ![2/5, 1/20, 1/5],
      ![13/20, 4/5, 3/4], ![7/20, 17/20, 1/5], ![1/2, 17/20, 9/20], ![11/20, 3/10, 13/20]]
      ⟨i, h⟩
  else fun _ => 0

/-- Membrane labels. -/
def isMem : Fin 3 → Bool := fun a => a == 1

example : segmentScore rho (2, 3, 1) = 1 / 2 := by decide +kernel
example : segmentScore rho (0, 2, 0) = 21 / 40 := by decide +kernel
example : segmentScore rho (5, 2, 2) = 13 / 40 := by decide +kernel
example : segmentScore rho (3, 3, 2) = 23 / 60 := by decide +kernel
example : segmentScore rho (3, 2, 0) = 21 / 40 := by decide +kernel

/-- Attained at the membrane segment `(2, 3, 1)`; the interior outside segment has score
`13 / 40`. -/
example : topologyScore rho isMem [0, 0, 1, 1, 1, 2, 2, 0] = 1 / 2 := by decide +kernel
/-- Attained at the N-terminal segment `(0, 1, 0)`; the interior outside segment `(3, 3, 2)`
has score `23 / 60`. -/
example : topologyScore rho isMem [0, 1, 1, 2, 2, 2, 1, 2] = 9 / 20 := by decide +kernel
/-- Attained at the C-terminal segment `(7, 1, 0)`; the interior inside segment `(3, 2, 0)`
has score `21 / 40`. -/
example : topologyScore rho isMem [2, 1, 1, 0, 0, 1, 1, 0] = 11 / 20 := by decide +kernel

end Cslib.Bioinformatics.HMM.PosteriorViterbiTest
