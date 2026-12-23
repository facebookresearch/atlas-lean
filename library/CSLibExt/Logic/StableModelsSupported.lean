/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logic.StableModelsMinimal
public import CSLibExt.Logic.SupportedModels
import CSLibExt.Languages.LogicProgramming.LeastHerbrandModel
import Mathlib.Data.Set.Finite.Basic

/-!
# Stable models are supported models

For finite ground normal programs, stability implies support, but support together with
modelhood does not imply stability.
-/

public section

open Cslib.LogicProgramming
open MetaMathlibExt.Complexity.NPComplete.StableModelExistence
open MathlibExt.Logic.SupportedModelsWanted

namespace Cslib.LogicProgramming.NormalProgram

open Cslib.Algorithms.SAT

private theorem supported_of_stable (P : NormalProgram ℕ) (M : Finset ℕ)
    (h : IsStableModel P.toStableModelInstance M) : IsSupportedModel P (M : Set ℕ) := by
  have hM := (isMinimalModel_of_isStableModel.1 P M h).1
  refine ⟨hM, ?_⟩
  -- Read the reduct as definite clauses, with the same heads and positive bodies.
  let Q : Set (DefiniteClause ℕ) := {c | ∃ r ∈ P, (∀ a ∈ r.neg, a ∉ M) ∧
    (⟨r.head, r.pos.toList⟩ : DefiniteClause ℕ) = c}
  obtain ⟨-, hleast, hlfp, -⟩ := leastModel_characterization Q
  have hsub : leastModel Q ⊆ (M : Set ℕ) := by
    apply hleast.2
    rintro _ ⟨r, hr, hn, rfl⟩ hb
    exact hM r hr ⟨fun a ha => hb a (Finset.mem_toList.mpr ha), hn⟩
  -- Its least Herbrand model is finite and closed under the Horn representation of the reduct.
  have hfin := M.finite_toSet.subset hsub
  have hclosed : Horn.derive (reduct P.toStableModelInstance M) hfin.toFinset ⊆
      hfin.toFinset := by
    intro a ha
    obtain ⟨r, hr, hn, hp, rfl⟩ := (mem_derive_reduct_iff P M _ a).mp ha
    exact hfin.mem_toFinset.mpr (hleast.1 ⟨r.head, r.pos.toList⟩ ⟨r, hr, hn, rfl⟩
      fun b hb => hfin.mem_toFinset.mp (hp (Finset.mem_toList.mp hb)))
  have hback := Horn.close_subset (Finset.empty_subset _) hclosed
  unfold IsStableModel at h
  rw [h] at hback
  have hfixed : LogicProgramming.immediateConsequence Q (leastModel Q) = leastModel Q := by
    rw [hlfp, OrderHom.map_lfp]
  intro a ha
  have ha' := hfin.mem_toFinset.mp (hback ha)
  rw [← hfixed] at ha'
  obtain ⟨_, ⟨r, hr, hn, rfl⟩, he, hb⟩ := ha'
  exact ⟨r, hr, he, fun b hpos => hsub (hb b (Finset.mem_toList.mpr hpos)), hn⟩

/-- Every stable model of a finite ground normal logic program is a supported model: it satisfies
all rules, and each of its atoms heads a rule whose positive body is contained in the model and
whose negative body is disjoint from it. Atoms are labelled by natural numbers and stable models
are finite sets of atoms. The converse fails: for any atom `p`, the singleton `{p}` is a
supported but not a stable model of the one-rule program `p ← p`. -/
theorem stableModels_supported_and_not_conversely :
    (∀ (P : NormalProgram ℕ) (M : Finset ℕ),
      IsStableModel P.toStableModelInstance M → IsSupportedModel P (M : Set ℕ)) ∧
    (∀ p : ℕ, let P : NormalProgram ℕ := {GroundRule.ofLists p [p] []}
      IsSupportedModel P {p} ∧ ¬IsStableModel P.toStableModelInstance {p}) := by
  refine ⟨supported_of_stable, ?_⟩
  intro p P
  obtain ⟨hloop, hproper⟩ := supportedModels_selfLoop p
  refine ⟨(hloop {p}).2 (Or.inr rfl), ?_⟩
  intro hstable
  have hmin := isMinimalModel_of_isStableModel.1 P {p} hstable
  rw [Finset.coe_singleton] at hmin
  exact hproper.2 (hmin.2 ((hloop ∅).2 (Or.inl rfl)).1 hproper.1)

end Cslib.LogicProgramming.NormalProgram

namespace WantedExt.Logic.StableModelsSupportedWanted

/-- **Stable models are supported models.** Every stable model of a finite ground normal
logic program is a supported model:
it satisfies the program, and each of its atoms is the head of a rule whose positive body
is contained in the model and whose negative body is disjoint from it. Atoms are natural
numbers, and the stable model is a finite set of atoms.

Sources: V. Lifschitz, "Foundations of logic programming", in G. Brewka (ed.),
Principles of Knowledge Representation, CSLI Publications, 1996, pp. 69–127,
Propositions 3.2 and 3.3 and Section 3.8, https://www.cs.utexas.edu/~vl/papers/flp.ps;
P. Hitzler, Operator-based semantics for logic programs, TU Dresden lecture notes,
2004/05, Theorems 2.22(i) and 2.25(ii),
https://people.cs.ksu.edu/~hitzler/topics/teaching/ws04/plecture.pdf. -/
public theorem isSupportedModel_of_isStableModel
    (P : NormalProgram ℕ) (M : Finset ℕ) :
    IsStableModel P.toStableModelInstance M → IsSupportedModel P (M : Set ℕ) :=
  NormalProgram.stableModels_supported_and_not_conversely.1 P M

end WantedExt.Logic.StableModelsSupportedWanted
