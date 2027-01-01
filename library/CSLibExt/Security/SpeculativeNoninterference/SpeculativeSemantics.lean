/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Security.SpeculativeNoninterference.MuASM

/-!
# Speculative execution of μASM

A prediction starts a transaction. The stack and branch history are both in chronological
order, with the newest entry on the right. Each transition emits a list of observations.

## References

* ATLAS roadmap, *Speculative semantics with prediction oracles*, citing
  [M. Guarnieri, B. Köpf, J. F. Morales, J. Reineke and A. Sánchez, *SPECTECTOR: Principled
  Detection of Speculative Information Flows* (IEEE S&P 2020, §IV, Figure 6 and
  Proposition 1)][guarnieri2020spectector] (not read; unverified).
-/

@[expose] public section

namespace Cslib.Security.MuASM

/-- A branching history lists triples of branch label, transaction identifier and destination
in time order. A prediction records the predicted destination and a resolution the actual one.

Source: ATLAS roadmap, *Speculative semantics with prediction oracles*, citing
[Guarnieri et al., *SPECTECTOR* (§IV, Figure 6)][guarnieri2020spectector] (not read; unverified). -/
abbrev History := List (ℕ × ℕ × Value)

/-- A prediction oracle takes a program, history and label of a conditional branch and returns
a destination and a natural transaction length. The destination must be the next label or
the branch's explicit target, which may be bottom.

Source: ATLAS roadmap, *Speculative semantics with prediction oracles*, citing
[Guarnieri et al., *SPECTECTOR* (§IV, prediction oracles)][guarnieri2020spectector]
(not read; unverified). -/
structure PredictionOracle (R : Type*) where
  predict : (p : Program R) → History → (n : ℕ) →
    (∃ x t, p.lookup n = some (.beqz x t)) → Value × ℕ
  valid : ∀ p h n x t (b : p.lookup n = some (.beqz x t)),
    let target := (predict p h n ⟨x, t, b⟩).1
    target = some (n + 1) ∨ target = t

variable {R : Type*}

/-- An oracle has speculative window at most `w` if every length it returns, for any program,
history and branch label, is at most `w`.

Source: ATLAS roadmap, *Speculative semantics with prediction oracles*, citing
[Guarnieri et al., *SPECTECTOR* (§IV, prediction oracles)][guarnieri2020spectector]
(not read; unverified). -/
def PredictionOracle.WindowAtMost (O : PredictionOracle R) (w : ℕ) : Prop :=
  ∀ p h n b, (O.predict p h n b).2 ≤ w

/-- A transaction stores the configuration before the branch, an identifier, the number of
steps remaining and the predicted destination.

Source: ATLAS roadmap, *Speculative semantics with prediction oracles*, citing
[Guarnieri et al., *SPECTECTOR* (§IV, Figure 6)][guarnieri2020spectector] (not read; unverified). -/
structure Transaction (R : Type*) where
  snapshot : Config R
  ident : ℕ
  remaining : ℕ
  prediction : Value

/-- Decrease every remaining length by one, with subtraction truncated at zero, leaving all
other transaction data in place.

Source: ATLAS roadmap, *Speculative semantics with prediction oracles*, citing
[Guarnieri et al., *SPECTECTOR* (§IV, Figure 6)][guarnieri2020spectector] (not read; unverified). -/
def decr (s : List (Transaction R)) : List (Transaction R) :=
  s.map fun t => { t with remaining := t.remaining - 1 }

/-- Set all remaining lengths to zero without changing any other transaction data.

Source: ATLAS roadmap, *Speculative semantics with prediction oracles*, citing
[Guarnieri et al., *SPECTECTOR* (§IV, Figure 6)][guarnieri2020spectector] (not read; unverified). -/
def zeroes (s : List (Transaction R)) : List (Transaction R) :=
  s.map fun t => { t with remaining := 0 }

/-- A stack is enabled if none of its remaining lengths is zero. This includes the empty stack.

Source: ATLAS roadmap, *Speculative semantics with prediction oracles*, citing
[Guarnieri et al., *SPECTECTOR* (§IV, Figure 6)][guarnieri2020spectector] (not read; unverified). -/
def Enabled (s : List (Transaction R)) : Prop := ∀ t ∈ s, t.remaining ≠ 0

/-- An extended configuration consists of the next transaction identifier, the live μASM
configuration, a stack of transactions (innermost last) and the branching history.

Source: ATLAS roadmap, *Speculative semantics with prediction oracles*, citing
[Guarnieri et al., *SPECTECTOR* (§IV, Figure 6)][guarnieri2020spectector] (not read; unverified). -/
structure ExtConfig (R : Type*) where
  ctr : ℕ
  config : Config R
  stack : List (Transaction R)
  history : History

/-- Extended observations are ordinary μASM observations and transaction starts, commits and
rollbacks, each marker carrying the transaction's identifier.

Source: ATLAS roadmap, *Speculative semantics with prediction oracles*, citing
[Guarnieri et al., *SPECTECTOR* (§IV, Figure 6)][guarnieri2020spectector] (not read; unverified). -/
inductive ExtObservation where
  | ordinary (o : Observation)
  | start (ident : ℕ)
  | commit (ident : ℕ)
  | rollback (ident : ℕ)

namespace Program

/-- A speculative transition of a μASM program under a prediction oracle.

* On an enabled stack a non-branch takes its ordinary step, including silent termination at
  a missing label. It keeps the same observations, counter and history and decrements every
  length, except that a barrier sets them all to zero.
* On an enabled stack a conditional branch sets the program counter to the oracle's prediction,
  decrements all older lengths and pushes the snapshot with the old counter as identifier,
  the returned length and the prediction. It increments the counter, records the prediction
  in the history and emits a start followed by the predicted target.
* A zero-length transaction with enabled younger suffix resolves using the ordinary successor
  of its snapshot. Both outcomes record the actual destination in the history and preserve the
  counter. A correct prediction emits a commit and removes only that transaction without changing
  the live configuration. Otherwise a rollback followed by the actual target is emitted; the
  successor replaces the live configuration and the transaction and its suffix are discarded.

Source: ATLAS roadmap, *Speculative semantics with prediction oracles*, citing
[Guarnieri et al., *SPECTECTOR* (§IV, Figure 6)][guarnieri2020spectector] (not read; unverified). -/
inductive SpecStep (p : Program R) (O : PredictionOracle R) :
    ExtConfig R → List ExtObservation → ExtConfig R → Prop where
  | nonBranch {c n : ℕ} {σ σ' : Config R} {s : List (Transaction R)} {h : History}
      {o : Option Observation} (enabled : Enabled s) (pc : σ.pc = some n)
      (other : ∀ x t, p.lookup n ≠ some (.beqz x t)) (step : p.lts.Tr σ o σ') :
      SpecStep p O ⟨c, σ, s, h⟩ (o.toList.map .ordinary)
        ⟨c, σ', (match p.lookup n with | some .spbarr => zeroes s | _ => decr s), h⟩
  | branch {c n w : ℕ} {σ : Config R} {s : List (Transaction R)} {h : History}
      {x : Reg R} {t l : Value} (enabled : Enabled s) (pc : σ.pc = some n)
      (instr : p.lookup n = some (.beqz x t))
      (prediction : O.predict p h n ⟨x, t, instr⟩ = (l, w)) :
      SpecStep p O ⟨c, σ, s, h⟩ [.start c, .ordinary (.pc l)]
        ⟨c + 1, { σ with pc := l }, decr s ++ [⟨σ, c, w, l⟩], h ++ [(n, c, l)]⟩
  | commit {c n i : ℕ} {σ σ₀ σ' : Config R} {s u : List (Transaction R)} {h : History}
      {o : Option Observation} {l : Value} (enabled : Enabled u) (pc : σ₀.pc = some n)
      (step : p.lts.Tr σ₀ o σ') (correct : l = σ'.pc) :
      SpecStep p O ⟨c, σ, s ++ [⟨σ₀, i, 0, l⟩] ++ u, h⟩ [.commit i]
        ⟨c, σ, s ++ u, h ++ [(n, i, σ'.pc)]⟩
  | rollback {c n i : ℕ} {σ σ₀ σ' : Config R} {s u : List (Transaction R)} {h : History}
      {o : Option Observation} {l : Value} (enabled : Enabled u) (pc : σ₀.pc = some n)
      (step : p.lts.Tr σ₀ o σ') (wrong : l ≠ σ'.pc) :
      SpecStep p O ⟨c, σ, s ++ [⟨σ₀, i, 0, l⟩] ++ u, h⟩ [.rollback i, .ordinary (.pc σ'.pc)]
        ⟨c, σ', s, h ++ [(n, i, σ'.pc)]⟩

/-- A completed speculative run connects an initial configuration (counter zero, empty stack
and history) to a final configuration with empty stack by finitely many speculative steps.
Its trace concatenates their lists of observations in order. The final counter and history
are unrestricted.

Source: ATLAS roadmap, *Speculative semantics with prediction oracles*, citing
[Guarnieri et al., *SPECTECTOR* (§IV, runs)][guarnieri2020spectector] (not read; unverified). -/
def specRuns (p : Program R) (O : PredictionOracle R) :
    Set (Config R × List ExtObservation × Config R) :=
  let system : LTS (ExtConfig R) (List ExtObservation) := ⟨p.SpecStep O⟩
  {r | r.1.Initial ∧ r.2.2.Final ∧ ∃ c h labels,
    system.MTr ⟨0, r.1, [], []⟩ labels ⟨c, r.2.2, [], h⟩ ∧ labels.flatten = r.2.1}

open scoped Classical in
/-- The speculative trace at a configuration is absent if no completed speculative run starts
there, and otherwise is the observation list of a chosen such run.

Source: ATLAS roadmap, *Speculative semantics with prediction oracles*, citing
[Guarnieri et al., *SPECTECTOR* (§IV, traces)][guarnieri2020spectector] (not read; unverified). -/
noncomputable def specTrace (p : Program R) (O : PredictionOracle R) (σ : Config R) :
    Option (List ExtObservation) :=
  if h : ∃ τ σ', (σ, τ, σ') ∈ p.specRuns O then some h.choose else none

end Program

/-- The non-speculative projection of a speculative trace keeps ordinary observations in order
except within segments from a start through the rollback with the same identifier. It removes
all transaction markers. A corrected target after a rollback is retained unless covered by
another rolled-back segment.

Source: ATLAS roadmap, *Speculative semantics with prediction oracles*, citing
[Guarnieri et al., *SPECTECTOR* (§IV, projections)][guarnieri2020spectector]
(not read; unverified). -/
def nonSpecProjection (τ : List ExtObservation) : List Observation :=
  τ.zipIdx.filterMap fun (o, k) =>
    match o with
    | .ordinary a =>
      let covered := (τ.take k).any fun
        | .start i => (τ.drop (k + 1)).any fun
          | .rollback j => i == j
          | _ => false
        | _ => false
      if covered then none else some a
    | _ => none

end Cslib.Security.MuASM
