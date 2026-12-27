/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.EditDistance.Script
public import Mathlib.Basic.NNReal.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Edit distance under general letter costs

The edit scripts of `Cslib.Algorithms.Lean.EditScript` priced by a cost function: each deletion,
insertion and substitution of letters has its own nonnegative real cost, and keeping a letter `a`
costs as much as substituting `a` by itself. The edit distance from one list to another is the
least cost of an edit script transforming the first into the second.

## Main definitions

* `EditCosts`: deletion, insertion and substitution costs on an alphabet.
* `EditScript.weightedCost`: the cost of an edit script under given letter costs.
* `weightedEditDistance`: the edit distance under given letter costs.

## Main results

* `weightedEditDistance_le`: no script from `x` to `y` costs less than the distance.
* `exists_transforms_weightedCost_eq`: some script from `x` to `y` costs exactly the distance.

## References

* [G. Navarro, *A Guided Tour to Approximate String Matching* (Section 3.1, p. 7 of the
  author's copy)][navarro2001guided]
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean

open scoped NNReal

universe u

variable {α : Type u}

/-- **Letter costs for edit scripts.** A cost function on an alphabet $\alpha$ assigns
nonnegative real numbers $\mathrm{del}(a)$ to deleting a letter $a$, $\mathrm{ins}(b)$ to
inserting a letter $b$, and $\mathrm{sub}(a, b)$ to substituting $b$ for $a$, for all
$a, b \in \alpha$ (the cost $\mathrm{sub}(a, a)$ included).

Source: [G. Navarro, *A Guided Tour to Approximate String Matching* (Section 3.1, p. 7 of the
author's copy)][navarro2001guided], where a substitution replaces a letter by a different one;
the cost $\mathrm{sub}(a, a)$ is a convention here. -/
structure EditCosts (α : Type u) where
  /-- The cost of deleting a letter. -/
  delete : α → ℝ≥0
  /-- The cost of inserting a letter. -/
  insert : α → ℝ≥0
  /-- The cost of substituting the second letter for the first. -/
  substitute : α → α → ℝ≥0

/-- **Cost of an edit step under letter costs.** Under a cost function with deletion costs
$\mathrm{del}$, insertion costs $\mathrm{ins}$ and substitution costs $\mathrm{sub}$, deleting
$a$ costs $\mathrm{del}(a)$, inserting $b$ costs $\mathrm{ins}(b)$, substituting $b$ for $a$
costs $\mathrm{sub}(a, b)$, and keeping $a$ costs $\mathrm{sub}(a, a)$.

Source: [G. Navarro, *A Guided Tour to Approximate String Matching* (Section 3.1, p. 7 of the
author's copy)][navarro2001guided], where keeping a letter is free; the cost
$\mathrm{sub}(a, a)$ of keeping $a$ is a convention here. -/
def EditStep.weightedCost (costs : EditCosts α) : EditStep α → ℝ≥0
  | .keep value => costs.substitute value value
  | .delete value => costs.delete value
  | .insert value => costs.insert value
  | .substitute source target => costs.substitute source target

/-- **Cost of an edit script under letter costs.** Under a cost function, the cost of an edit
script is the sum of the costs of its steps; the empty script costs $0$.

Source: [G. Navarro, *A Guided Tour to Approximate String Matching* (Section 3.1, p. 7 of the
author's copy)][navarro2001guided]. -/
def EditScript.weightedCost (costs : EditCosts α) (script : EditScript α) : ℝ≥0 :=
  (script.map (EditStep.weightedCost costs)).sum

/-- **Edit distance under general letter costs.** Over an alphabet $\alpha$ with decidable
equality, fix a cost function with nonnegative real deletion costs $\mathrm{del}(a)$, insertion
costs $\mathrm{ins}(b)$ and substitution costs $\mathrm{sub}(a, b)$. An edit script, read from
left to right, consumes a source word and produces a target word: keeping $a$ consumes the next
source letter, which must be $a$, and produces $a$; deleting $a$ consumes it, which must be $a$,
and produces nothing; substituting $b$ for $a$ consumes it, which must be $a$, and produces $b$;
inserting $b$ produces $b$ and consumes nothing. A script transforms $x$ into $y$ when it
consumes all of $x$ and produces exactly $y$. Its cost is the sum of the costs of its
operations, keeping $a$ costing $\mathrm{sub}(a, a)$. The edit distance $d(x, y)$ is the
infimum of the costs of the scripts transforming $x$ into $y$.

Source: [G. Navarro, *A Guided Tour to Approximate String Matching* (Section 3.1, p. 7 of the
author's copy)][navarro2001guided], where keeping a letter is free; the cost
$\mathrm{sub}(a, a)$ of keeping $a$ is a convention here. -/
noncomputable def weightedEditDistance [DecidableEq α] (costs : EditCosts α)
    (source target : List α) : ℝ≥0 :=
  ⨅ script : {script : EditScript α // script.Transforms source target},
    script.1.weightedCost costs

/-! ### The minimum is attained -/

-- Every edit script from `source` to `target` among finitely many candidates: delete or keep
-- or substitute the first source letter, or insert the first target letter.
private def candidateScripts : List α → List α → List (EditScript α)
  | [], [] => [[]]
  | [], targetValue :: target =>
      (candidateScripts [] target).map (EditStep.insert targetValue :: ·)
  | sourceValue :: source, [] =>
      (candidateScripts source []).map (EditStep.delete sourceValue :: ·)
  | sourceValue :: source, targetValue :: target =>
      (candidateScripts source (targetValue :: target)).map (EditStep.delete sourceValue :: ·) ++
      (candidateScripts (sourceValue :: source) target).map (EditStep.insert targetValue :: ·) ++
      (candidateScripts source target).map (EditStep.substitute sourceValue targetValue :: ·) ++
      (candidateScripts source target).map (EditStep.keep sourceValue :: ·)

private theorem mem_candidateScripts [DecidableEq α] :
    ∀ (script : EditScript α) (source target : List α),
      script.Transforms source target → script ∈ candidateScripts source target
  | [], source, target, h => by
      cases source <;> simp_all [EditScript.Transforms, EditScript.apply?, candidateScripts]
  | .keep value :: script, [], target, h => by
      simp [EditScript.Transforms, EditScript.apply?] at h
  | .keep value :: script, sourceValue :: source, target, h => by
      simp only [EditScript.Transforms, EditScript.apply?, beq_iff_eq] at h
      split_ifs at h with hvalue
      obtain ⟨output, houtput, rfl⟩ := Option.map_eq_some_iff.mp h
      subst hvalue
      simp [candidateScripts, mem_candidateScripts script source output houtput]
  | .delete value :: script, [], target, h => by
      simp [EditScript.Transforms, EditScript.apply?] at h
  | .delete value :: script, sourceValue :: source, target, h => by
      simp only [EditScript.Transforms, EditScript.apply?, beq_iff_eq] at h
      split_ifs at h with hvalue
      subst hvalue
      have hmem := mem_candidateScripts script source target h
      cases target <;> simp [candidateScripts, hmem]
  | .insert value :: script, source, target, h => by
      simp only [EditScript.Transforms, EditScript.apply?] at h
      obtain ⟨output, houtput, rfl⟩ := Option.map_eq_some_iff.mp h
      have hmem := mem_candidateScripts script source output houtput
      cases source <;> simp [candidateScripts, hmem]
  | .substitute value targetValue :: script, [], target, h => by
      simp [EditScript.Transforms, EditScript.apply?] at h
  | .substitute value targetValue :: script, sourceValue :: source, target, h => by
      simp only [EditScript.Transforms, EditScript.apply?, beq_iff_eq] at h
      split_ifs at h with hvalue
      obtain ⟨output, houtput, rfl⟩ := Option.map_eq_some_iff.mp h
      subst hvalue
      simp [candidateScripts, mem_candidateScripts script source output houtput]

private theorem transforms_insertAll [DecidableEq α] :
    ∀ target : List α,
      EditScript.Transforms (target.map EditStep.insert) [] target
  | [] => by simp [EditScript.Transforms, EditScript.apply?]
  | targetValue :: target => by
      have h := transforms_insertAll target
      simp only [EditScript.Transforms] at h
      simp [EditScript.Transforms, EditScript.apply?, h]

private theorem transforms_deleteAll_insertAll [DecidableEq α] (target : List α) :
    ∀ source : List α,
      EditScript.Transforms (source.map EditStep.delete ++ target.map EditStep.insert)
        source target
  | [] => by simpa using transforms_insertAll target
  | sourceValue :: source => by
      have h := transforms_deleteAll_insertAll target source
      simp only [EditScript.Transforms] at h
      simp [EditScript.Transforms, EditScript.apply?, h]

/-- **No edit script costs less than the general-cost edit distance.** Over an alphabet
$\alpha$ with decidable equality, for every cost function and every edit script that
transforms a list $x$ into a list $y$, the edit distance $d(x, y)$ under that cost function
is at most the cost of the script. -/
theorem weightedEditDistance_le [DecidableEq α] (costs : EditCosts α)
    {source target : List α} {script : EditScript α}
    (h : script.Transforms source target) :
    weightedEditDistance costs source target ≤ script.weightedCost costs :=
  ciInf_le (OrderBot.bddBelow _) (⟨script, h⟩ : {script : EditScript α //
    script.Transforms source target})

/-- **The general-cost edit distance is attained.** Over an alphabet $\alpha$ with decidable
equality, for every cost function and all lists $x$ and $y$, some edit script transforms
$x$ into $y$ and costs exactly the edit distance $d(x, y)$ under that cost function.

Source: [G. Navarro, *A Guided Tour to Approximate String Matching* (Section 3.1, p. 7 of the
author's copy)][navarro2001guided], where the distance is defined as a least cost; that the
infimum is attained is derived here. -/
theorem exists_transforms_weightedCost_eq [DecidableEq α] (costs : EditCosts α)
    (source target : List α) :
    ∃ script : EditScript α, script.Transforms source target ∧
      script.weightedCost costs = weightedEditDistance costs source target := by
  let cost := fun script : {script : EditScript α // script.Transforms source target} =>
    script.1.weightedCost costs
  have hnonempty : (Set.range cost).Nonempty :=
    ⟨_, ⟨_, transforms_deleteAll_insertAll target source⟩, rfl⟩
  have hfinite : (Set.range cost).Finite := by
    refine ((candidateScripts source target).toFinset.finite_toSet.image
      (EditScript.weightedCost costs)).subset ?_
    rintro _ ⟨script, rfl⟩
    exact ⟨script.1, by simpa using mem_candidateScripts script.1 source target script.2, rfl⟩
  obtain ⟨script, hscript⟩ := hnonempty.csInf_mem hfinite
  exact ⟨script.1, script.2, hscript⟩

end Cslib.Algorithms.Lean
