/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Finpartition.MultiMerge
public import MathlibExt.Probability.Statistics.Bayesian.FinitePosterior
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

/-!
# Agglomerative clustering by posterior probabilities of a shared class

A latent partition records which observations share a class. Starting from singletons, merge
two blocks maximizing the posterior probability that all their members belong to one class.
The stopping rule may inspect the entire history, and tied maxima need not be resolved uniquely.
-/

@[expose] public section

namespace Cslib.MachineLearning.Clustering.BayesianHierarchy

open Finset MathlibExt.Probability.Statistics.Bayesian

variable {α : Type*} [DecidableEq α] {s : Finset α}

/-- **Prior and data likelihood for latent partitions.** The prior weights and the likelihood
of the observed data under each partition of the finite sample `s` are nonnegative. Positive
evidence suffices; the prior weights need not be normalized. -/
structure Model (s : Finset α) where
  prior : Finpartition s → ℝ
  likelihood : Finpartition s → ℝ
  prior_nonneg : ∀ Q, 0 ≤ prior Q
  likelihood_nonneg : ∀ Q, 0 ≤ likelihood Q
  evidence_pos : 0 < finiteEvidence prior likelihood

variable (m : Model s)

open scoped Classical in
/-- **Posterior merge score.** The posterior probability that some single block of the latent
partition contains the union of the proposed blocks `K`. -/
noncomputable def Model.score (K : Finset (Finset α)) : ℝ :=
  ∑ Q ∈ univ.filter (fun Q : Finpartition s => ∃ B ∈ Q.parts, K.sup id ⊆ B),
    finitePosterior m.prior m.likelihood Q

/-- **Range of posterior merge scores.** Under any nonnegative prior and likelihood with
positive evidence the common-class probability of every proposal lies in `[0, 1]`. -/
theorem Model.score_mem_unitInterval (K : Finset (Finset α)) : m.score K ∈ Set.Icc (0 : ℝ) 1 := by
  have h := finitePosterior_nonneg m.prior_nonneg m.likelihood_nonneg
  exact ⟨sum_nonneg fun Q _ => h Q,
    (sum_le_univ_sum_of_nonneg h).trans_eq (sum_finitePosterior m.evidence_pos.ne')⟩

/-- **Posterior agglomeration history.** `History m stop past P` starts at the singleton
partition and has reached `P`, with the preceding partitions in `past` in reverse order.
Before each merge the rule `stop` must be false on the current and earlier partitions, newest
first. Any pair of distinct blocks attaining the largest posterior merge score may be used. -/
inductive History (stop : List (Finpartition s) → Prop) :
    List (Finpartition s) → Finpartition s → Prop
  | start : History stop [] ⊥
  | merge {past P K} (prev : History stop past P) (go : ¬ stop (P :: past))
      (hk : K ∈ P.parts.powersetCard 2)
      (best : ∀ J ∈ P.parts.powersetCard 2, m.score J ≤ m.score K) :
      History stop (P :: past) (P.mergeParts K (mem_powersetCard.mp hk).1
        (card_pos.mp (by rw [(mem_powersetCard.mp hk).2]; decide)))

variable {m} {stop : List (Finpartition s) → Prop}

/-- **Nesting and length.** Each partition in a posterior agglomeration history strictly
coarsens every earlier one. The number of merges plus the remaining block count is `#s`. -/
theorem History.nested {past P} (h : History m stop past P) :
    (P :: past).Pairwise (· > ·) ∧ past.length + #P.parts = #s := by
  induction h with
  | start => simp
  | @merge past P K prev go hk best ih =>
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hk
    have hne : K.Nonempty := card_pos.mp (by omega)
    have he := Finpartition.card_mergeParts hsub hne (by omega)
    have hlt : P < P.mergeParts K hsub hne := by
      refine lt_of_le_of_ne (Finpartition.le_mergeParts hsub hne) fun h => ?_
      have := congrArg (fun Q : Finpartition s => #Q.parts) h
      omega
    refine ⟨List.pairwise_cons.mpr ⟨?_, ih.1⟩, ?_⟩
    · intro Q hQ
      rcases List.mem_cons.mp hQ with rfl | hQ
      · exact hlt
      · exact lt_trans ((List.pairwise_cons.mp ih.1).1 Q hQ) hlt
    · rw [List.length_cons]
      omega

/-- **Termination for arbitrary stopping rules.** Every model with positive evidence admits
a history ending either at a stop requested by the rule or with fewer than two blocks left. -/
theorem exists_stopped (m : Model s) (stop : List (Finpartition s) → Prop) :
    ∃ past P, History m stop past P ∧ (stop (P :: past) ∨ #P.parts < 2) := by
  classical
  suffices ∀ n : ℕ, ∀ past P, History m stop past P → #P.parts ≤ n →
      ∃ hist Q, History m stop hist Q ∧ (stop (Q :: hist) ∨ #Q.parts < 2) from
    this _ [] ⊥ .start le_rfl
  intro n
  induction n with
  | zero => exact fun past P h hn => ⟨past, P, h, .inr (by omega)⟩
  | succ n ih =>
    intro past P h hn
    by_cases done : stop (P :: past) ∨ #P.parts < 2
    · exact ⟨past, P, h, done⟩
    obtain ⟨go, htwo⟩ := not_or.mp done
    obtain ⟨K, hk, best⟩ :=
      exists_max_image _ m.score (powersetCard_nonempty.mpr (le_of_not_gt htwo))
    refine ih _ _ (.merge h go hk best) ?_
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hk
    have := Finpartition.card_mergeParts hsub (card_pos.mp (by omega)) (by omega)
    omega

end Cslib.MachineLearning.Clustering.BayesianHierarchy
