/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logic.StableModelsSupported
public import CSLibExt.Languages.LogicProgramming.NormalProgram.Tightness

/-!
# Stable models of tight programs are the supported models

For a tight finite ground normal logic program, an interpretation is a stable model exactly when
it is a supported model. The one-rule program `p ← p` is not tight, and its supported model `{p}`
is not stable, so tightness cannot be dropped.

## Main results

* `isStableModel_iff_isSupportedModel_of_tight`: the theorem.

## References

* [V. Lifschitz, *Foundations of logic programming* (Proposition 3.5 (for tight programs, answer
  sets are the consistent sets that are closed under the program and supported by it) and
  Problem 3.5)][lifschitz1996foundations] (not read; unverified)
-/

public section

open Cslib.LogicProgramming
open MetaMathlibExt.Complexity.NPComplete.StableModelExistence
open MathlibExt.Logic.SupportedModelsWanted

namespace Cslib.LogicProgramming.NormalProgram

-- A supported model of a tight program is stable: its atoms enter the least model of the
-- reduct level by level.
private theorem stable_of_supported_of_tight (P : NormalProgram ℕ)
    (htight : (Wanted.tightness ℕ).1 P) (M : Finset ℕ) (hM : IsSupportedModel P (M : Set ℕ)) :
    IsStableModel P.toStableModelInstance M := by
  obtain ⟨level, hlevel⟩ := ((Wanted.tightness ℕ).2 P).1 htight
  obtain ⟨hmod, hsupp⟩ := hM
  unfold IsStableModel
  apply Finset.Subset.antisymm
  · -- The least model of the reduct is contained in `M`, a model of the reduct.
    apply Cslib.Algorithms.SAT.Horn.close_subset (Finset.empty_subset _)
    intro a ha
    obtain ⟨r, hr, hn, hp, rfl⟩ := (mem_derive_reduct_iff P M M a).1 ha
    exact hmod r hr ⟨fun b hb => hp hb, fun b hb => hn b hb⟩
  · -- Every atom of `M` lies in it, by induction on its level.
    have key : ∀ n, ∀ a ∈ M, level a ≤ n →
        a ∈ Cslib.Algorithms.SAT.Horn.close (reduct P.toStableModelInstance M) ∅ := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro a ha hlev
        obtain ⟨r, hr, hhead, hbody⟩ := hsupp a ha
        apply Cslib.Algorithms.SAT.Horn.derive_close_subset
        rw [mem_derive_reduct_iff]
        refine ⟨r, hr, fun b hb => hbody.2 b hb, fun b hb => ?_, hhead⟩
        have hb' : level b < n := lt_of_lt_of_le (hhead ▸ hlevel r hr b hb) hlev
        exact ih (level b) hb' b (hbody.1 b hb) le_rfl
    intro a ha
    exact key (level a) a ha le_rfl

/-- **Stable models of tight programs are the supported models.** Let $P$ be a tight finite
ground normal logic program. An interpretation is a stable model of $P$ if and only if it is a
supported model of $P$. Tightness cannot be dropped: the supported model $\{p\}$ of
$p \leftarrow p$ is not stable.

Here atoms are natural numbers and interpretations are finite sets of atoms, as for stable models,
and the program $p \leftarrow p$ is also shown not to be tight.

Source: as stated on the repository page *Stable models of tight programs are the supported
models* (`stable-models-of-tight-programs-are-the-supported-models.md` in the folder
`logic-programs` of `graph/roadmap/Logic/propositional-logic`), which credits [V. Lifschitz,
*Foundations of logic programming* (Proposition 3.5 (for tight programs, answer sets are the
consistent sets that are closed under the program and supported by it) and
Problem 3.5)][lifschitz1996foundations] (not read; unverified). -/
theorem isStableModel_iff_isSupportedModel_of_tight :
    (∀ P : NormalProgram ℕ, (Wanted.tightness ℕ).1 P → ∀ M : Finset ℕ,
      IsStableModel P.toStableModelInstance M ↔ IsSupportedModel P (M : Set ℕ)) ∧
    (∀ p : ℕ, let P : NormalProgram ℕ := {GroundRule.ofLists p [p] []}
      ¬(Wanted.tightness ℕ).1 P ∧ IsSupportedModel P {p} ∧
        ¬IsStableModel P.toStableModelInstance {p}) := by
  refine ⟨fun P hP M => ⟨stableModels_supported_and_not_conversely.1 P M,
    stable_of_supported_of_tight P hP M⟩, fun p => ?_⟩
  refine ⟨?_, stableModels_supported_and_not_conversely.2 p⟩
  intro htight
  obtain ⟨level, hlevel⟩ := ((Wanted.tightness ℕ).2 _).1 htight
  have := hlevel (GroundRule.ofLists p [p] []) (Finset.mem_singleton_self _) p
    (by simp [GroundRule.ofLists])
  simp [GroundRule.ofLists] at this

end Cslib.LogicProgramming.NormalProgram
