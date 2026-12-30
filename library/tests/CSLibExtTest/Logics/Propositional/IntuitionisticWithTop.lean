/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Propositional.IntuitionisticWithTop

/-!
# Tests for natural deduction for intuitionistic propositional logic with a truth constant

Small derivations in $\mathrm{NJ}_0$: axioms, also with a repeated hypothesis, the truth
constant, ex falso, the identity $p \to p$, commuted conjunctions and disjunctions, modus ponens,
and derivability from a finite and from an infinite set of formulas.
-/

open Cslib.Logic.IntuitionisticWithTop

namespace CSLibExtTest.Logics.Propositional.IntuitionisticWithTop

-- The letters `p` and `q` used below.
private abbrev p : Formula ℕ := .atom 0
private abbrev q : Formula ℕ := .atom 1

-- Negation is implication into falsity.
example : p.neg = .imp p .bot := rfl

-- A sequent is a multiset of hypotheses with a conclusion.
example : (⟨{p, q}, p⟩ : Sequent ℕ).ctx = {p, q} := rfl

-- (ax): `p ⊢ p`.
example : Derivable ⟨{p}, p⟩ := by
  simpa using Derivable.ax (0 : Multiset (Formula ℕ)) p

-- (ax) with a repeated hypothesis: the context is a multiset, so `p, p ⊢ p` is an axiom too.
example : Derivable ⟨{p, p}, p⟩ := by
  simpa using Derivable.ax ({p} : Multiset (Formula ℕ)) p

-- (⊤_I): `⊢ ⊤` with no hypotheses.
example : Derivable (⟨0, .top⟩ : Sequent ℕ) := Derivable.topI 0

-- (⊥_E): `⊥ ⊢ q`.
example : Derivable ⟨{.bot}, q⟩ :=
  Derivable.botE q (by simpa using Derivable.ax (0 : Multiset (Formula ℕ)) .bot)

-- (→_I): `⊢ p → p`.
example : Derivable ⟨0, .imp p p⟩ :=
  .impI (by simpa using Derivable.ax (0 : Multiset (Formula ℕ)) p)

-- (∧_I), (∧_E): `p ∧ q ⊢ q ∧ p`.
example : Derivable ⟨{.and p q}, .and q p⟩ := by
  have h : Derivable ⟨{.and p q}, .and p q⟩ := by
    simpa using Derivable.ax (0 : Multiset (Formula ℕ)) (.and p q)
  exact .andI (.andE₂ h) (.andE₁ h)

-- (∨_I), (∨_E): `p ∨ q ⊢ q ∨ p`.
example : Derivable ⟨{.or p q}, .or q p⟩ := by
  have h : Derivable ⟨{.or p q}, .or p q⟩ := by
    simpa using Derivable.ax (0 : Multiset (Formula ℕ)) (.or p q)
  exact .orE h (.orI₂ q (Derivable.ax _ p)) (.orI₁ p (Derivable.ax _ q))

-- (→_E): `p → q, p ⊢ q`.
example : Derivable ⟨{.imp p q, p}, q⟩ := by
  have h₁ : Derivable ⟨{.imp p q, p}, .imp p q⟩ := by
    simpa using Derivable.ax ({p} : Multiset (Formula ℕ)) (.imp p q)
  have h₂ : Derivable ⟨{.imp p q, p}, p⟩ := by
    rw [Multiset.pair_comm]
    exact Derivable.ax {.imp p q} p
  exact .impE h₁ h₂

-- Derivability from a set: `{p} ⊢ p`, using the finite subset `{p}`.
example : DerivableFrom {p} p :=
  ⟨{p}, by simp, by simpa using Derivable.ax (0 : Multiset (Formula ℕ)) p⟩

-- Derivability from an infinite set: every letter is in `E`, and `E ⊢ p ∧ q`.
example : DerivableFrom (Set.range Formula.atom) (.and p q) := by
  refine ⟨Finset.cons p {q} (by simp [p, q]), ?_, ?_⟩
  · intro φ hφ
    simp only [Finset.coe_cons, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hφ
    rcases hφ with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  · have hp : Derivable ⟨p ::ₘ {q}, p⟩ := Derivable.ax {q} p
    have hq : Derivable ⟨p ::ₘ {q}, q⟩ := by
      rw [show (p ::ₘ {q} : Multiset (Formula ℕ)) = q ::ₘ {p} from Multiset.cons_swap p q 0]
      exact Derivable.ax {p} q
    exact .andI hp hq

end CSLibExtTest.Logics.Propositional.IntuitionisticWithTop
