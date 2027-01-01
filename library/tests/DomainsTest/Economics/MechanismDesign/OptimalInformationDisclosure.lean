/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.MechanismDesign.OptimalInformationDisclosure
import Mathlib.Tactic

/-!
# Tests for disclosure to a receiver with a uniform outside option

Two equally likely prospects, one profitable to the Sender and worthless to the Receiver, the other
the reverse, so that their payoffs are strictly unordered:

* full pooling gives the Sender $1/4$ and the Receiver $1/8$;
* full separation gives the Sender $0$ and the Receiver $1/4$, and the pool of each signal is its
  prospect;
* a rule that always shows the same signal sends only that signal, and the other signal's pool is
  empty.

With one prospect, every rule gives the Sender the same payoff, so every rule is profit-maximizing.
-/

namespace DomainsTest.Economics.MechanismDesign.OptimalInformationDisclosure

open Convexity Domains.Economics.MechanismDesign.OptimalInformationDisclosure

-- Two equally likely prospects with payoffs `(1, 0)` and `(0, 1)`.
noncomputable def P : DisclosureProblem 2 where
  prob _ := 1 / 2
  profit i := if i = 0 then 1 else 0
  value i := if i = 0 then 0 else 1
  prob_pos _ := by norm_num
  sum_prob := by norm_num [Fin.sum_univ_two]
  value_mem i := by split_ifs <;> norm_num

-- Full pooling: one signal for both prospects.
noncomputable def pooling : DisclosureRule 2 Unit := fun _ => StdSimplex.single ()

-- Full separation: each prospect is shown as itself.
noncomputable def separation : DisclosureRule 2 (Fin 2) := fun i => StdSimplex.single i

-- The two prospects are strictly unordered.
example : StrictlyUnordered (P.payoffs 0) (P.payoffs 1) := by
  simp only [StrictlyUnordered, Unordered, Ordered, DisclosureProblem.payoffs, P]
  norm_num [Prod.le_def]

-- Full pooling sends its signal with probability one.
example : P.signalProb pooling () = 1 := by
  norm_num [DisclosureProblem.signalProb, P, pooling, Fin.sum_univ_two]

-- Full pooling gives the Sender `1 / 4` and the Receiver `1 / 8`, in the model's terms.
example : (disclosureModel P Unit).1.senderPayoff pooling = 1 / 4 ∧
    (disclosureModel P Unit).1.receiverPayoff pooling = 1 / 8 := by
  rw [(disclosureModel P Unit).2.2.2.2.1, (disclosureModel P Unit).2.2.2.2.2.1]
  norm_num [DisclosureProblem.senderPayoff, DisclosureProblem.receiverPayoff,
    DisclosureProblem.sentSignals, DisclosureProblem.signalProb, DisclosureProblem.posteriorProfit,
    DisclosureProblem.posteriorValue, P, pooling, Fin.sum_univ_two, Finset.filter_true_of_mem]

-- Full separation gives the Sender `0` and the Receiver `1 / 4`.
example : P.senderPayoff separation = 0 ∧ P.receiverPayoff separation = 1 / 4 := by
  norm_num [DisclosureProblem.senderPayoff, DisclosureProblem.receiverPayoff,
    DisclosureProblem.sentSignals, DisclosureProblem.signalProb, DisclosureProblem.posteriorProfit,
    DisclosureProblem.posteriorValue, P, separation, Fin.sum_univ_two, Finsupp.single_apply,
    Finset.filter_true_of_mem]

-- Under full separation the pool of each signal is its prospect.
example (i : Fin 2) : pool separation i = {i} := by
  ext j
  by_cases h : j = i
  · subst h
    simp [pool, separation, StdSimplex.weights_single]
  · simp [pool, separation, StdSimplex.weights_single, Finsupp.single_apply, h]

-- The rule that always shows the signal `0`.
noncomputable def constant : DisclosureRule 2 (Fin 2) := fun _ => StdSimplex.single 0

-- It sends only the signal `0`, and the pool of the signal `1` is empty.
example : P.sentSignals constant = {0} ∧ pool constant 1 = ∅ := by
  constructor
  · ext s
    fin_cases s <;> simp [DisclosureProblem.sentSignals, DisclosureProblem.signalProb, constant, P,
      Finsupp.single_apply]
  · ext i
    simp [pool, constant]

-- One prospect, with payoffs `(1, 1)`.
noncomputable def Q : DisclosureProblem 1 where
  prob _ := 1
  profit _ := 1
  value _ := 1
  prob_pos _ := one_pos
  sum_prob := by simp
  value_mem _ := by norm_num

-- With one prospect, every rule gives the Sender `1`.
theorem senderPayoff_Q {S : Type} [Fintype S] (σ : DisclosureRule 1 S) : Q.senderPayoff σ = 1 := by
  have hq : ∀ s, Q.signalProb σ s = (σ 0).weights s := fun s => by
    simp [DisclosureProblem.signalProb, Q]
  have hterm : ∀ s ∈ Q.sentSignals σ,
      Q.signalProb σ s * Q.posteriorProfit σ s * Q.posteriorValue σ s = (σ 0).weights s := by
    intro s hs
    have hpos : 0 < (σ 0).weights s := by
      simpa [DisclosureProblem.sentSignals, hq] using hs
    simp only [DisclosureProblem.posteriorProfit, DisclosureProblem.posteriorValue, hq]
    simp only [Q, Fin.sum_univ_one, one_mul, mul_one]
    field_simp
  rw [DisclosureProblem.senderPayoff, Finset.sum_congr rfl hterm, DisclosureProblem.sentSignals,
    Finset.sum_filter_of_ne fun s _ hs => by
      rw [hq]
      exact lt_of_le_of_ne ((σ 0).weights_nonneg s) (Ne.symm hs)]
  exact StdSimplex.total_of_fintype (σ 0)

-- So every rule is profit-maximizing.
example {S : Type} [Fintype S] (σ : DisclosureRule 1 S) : Q.IsProfitMaximizing σ :=
  fun _ _ σ' => by rw [senderPayoff_Q, senderPayoff_Q]

end DomainsTest.Economics.MechanismDesign.OptimalInformationDisclosure
