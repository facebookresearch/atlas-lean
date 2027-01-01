/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.DLCoalQuartetGap
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-! # Boundary checks for quartet geometry and the birth–death marginals -/

open Biology.Phylogenetics.DLCoal

-- In a caterpillar the ancestor used for the sharing count is not the quartet root.
example : ancestor (ancestor [false, false, false] [false, false, true]) [false, true] = [false] ∧
    ancestor [false] [true] = [] := by decide

-- On the *same* caterpillar, the matching split is accepted and a discordant one rejected.
example :
    displaysABCD ![[false, false, false], [false, false, true], [false, true], [true]] = true ∧
    displaysABCD ![[false, false, false], [false, true], [false, false, true], [true]] = false := by
  decide

-- The resolved split persists if the outgroup is relabeled A instead of D.
example :
    displaysABCD ![[true], [false, true], [false, false, false], [false, false, true]] = true := by
  decide

-- An extinct child supplied no tip, but its parent copy crossed the species vertex.
example : copiesAt [] [] (.fork 1 (some []) .lost .lost) = [[]] ∧
    copiesAt [false] [] (.fork 1 (some []) .lost .lost) = [] := by decide

-- Each daughter surviving a duplication is a distinct locus copy at the same species.
example : copiesAt [true] [] (.fork 1 none (.tip [true]) (.tip [true])) = [[false], [true]] := by
  decide

-- With two equally represented loci, the fixed-count collision bound is attained.
example : (∑ j : Fin 2, ((![2, 2] j : ℕ) : ℝ) ^ 2) / (∑ j : Fin 2, ((![2, 2] j : ℕ) : ℝ)) ^ 2 =
    1 / 2 := by norm_num [Fin.sum_univ_two]

-- A locus with no descendants does not count towards the sampling weights.
example : (∑ j : Fin 2, ((![0, 3] j : ℕ) : ℝ) ^ 2) / (∑ j : Fin 2, ((![0, 3] j : ℕ) : ℝ)) ^ 2 =
    1 := by norm_num [Fin.sum_univ_two]

open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent
open scoped ENNReal

-- With no duplication, a terminal branch survives exactly when its loss clock has not rung.
example (m : Model) (t : ℝ) (p : List Bool) (k : ℕ) (h : m.birth = 0) :
    forward m (k + 1) (.leaf ()) p t (fun | .tip _ => 1 | _ => 0) =
      ENNReal.ofReal (Real.exp (-(m.loss : ℝ) * t)) := by
  simp [forward, h]

-- Two lineages arriving from tips must merge on a daughter edge. Keeping all histories
-- would give weight one instead of the Kingman two-to-one transition.
example (chosen : Fin 4 → List Bool) (t : ℝ) :
    coal chosen [] (some (0, true)) (.fork t (some []) (.tip [false]) (.tip [true]))
      (fun _ _ _ => 1) = 1 - Real.exp (-t) := by
  have h : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  simp [coal, Locus.survives, branchStep, h, tavareProb_two_one]

-- If an older observed duplication did mark this edge, pruning a later loss must preserve
-- that mark and give the pair the entire combined time to coalesce.
example (chosen : Fin 4 → List Bool) (t u : ℝ) :
    coal chosen [] (some (0, true)) (.fork t none .lost
      (.fork u (some []) (.tip [false]) (.tip [true]))) (fun _ _ _ => 1) =
        1 - Real.exp (-(t + u)) := by
  have h : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  simp [coal, Locus.survives, branchStep, h, tavareProb_two_one]

-- On the AB branch of (((A,B),C),D), a duplication has a surviving daughter and a lost
-- mother. Both positive halves of the AB branch survive contraction, for a total of log 2.
private noncomputable def lostMotherTree : Locus :=
  .fork 0 (some [])
    (.fork 1 (some [false])
      (.fork (Real.log 2 / 2) none
        (.fork (Real.log 2 / 2) (some [false, false])
          (.tip [false, false, false]) (.tip [false, false, true])) .lost)
      (.tip [false, true])) (.tip [true])

private def rawCopies : Fin 4 → List Bool :=
  ![[false, false, false, false], [false, false, false, true], [false, true], [true]]

private theorem lostMother_weight (E : Finset (Finset (Fin 4)) → Prop) [DecidablePred E] :
    geneWeight lostMotherTree rawCopies (fun cs => if E cs then 1 else 0) =
      geneTreeProb (caterpillar 1 (Real.log 2)) E := by
  have ha : Finset.univ.filter (fun j => rawCopies j = [false, false, false, false]) = {0} := by
    decide
  have hb : Finset.univ.filter (fun j => rawCopies j = [false, false, false, true]) = {1} := by
    decide
  have hc : Finset.univ.filter (fun j => rawCopies j = [false, true]) = {2} := by decide
  have hd : Finset.univ.filter (fun j => rawCopies j = [true]) = {3} := by decide
  simp [geneWeight, lostMotherTree, coal, Locus.survives, geneTreeProb, exitLaw, caterpillar,
    ha, hb, hc, hd, add_halves]

-- This is the production numerator divided by its daughter-conditioning normalizer.
-- Keeping the deleted duplication as a bottleneck would instead force a concordant split.
example : geneWeight lostMotherTree rawCopies (fun cs => if DisplaysSplit 0 1 cs then 1 else 0) /
    geneWeight lostMotherTree rawCopies (fun _ => 1) = 2 / 3 := by
  have den := lostMother_weight (fun _ => True)
  simp only [ite_true, geneTreeProb_true] at den
  rw [lostMother_weight, den, div_one, geneTreeProb_caterpillar_split_01, Real.exp_neg,
    Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num

example (m : Model) (h : m.birth = m.loss) : m.maxExpectedCopies ≤ 1 := by
  simpa [h] using maxExpectedCopies_le m
