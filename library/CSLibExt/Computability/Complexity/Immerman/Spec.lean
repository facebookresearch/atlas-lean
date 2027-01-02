/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.InteractiveProofs.IPSubsetPSPACE.Routines

/-!
# Exact specifications of register programs

Tools for stating exactly which runs a register program has under the bounded semantics `Exec`:
inversion lemmas for every command, uniqueness of the runs of commands that call no procedure
and only oracles with a functional answer relation (`oraclesOnly`), and a command `rejectCmd`
with no run at all, which a nondeterministic program uses to reject.

## Main definitions

- `Cslib.Complexity.Immerman.oraclesOnly`: commands calling no procedure and only oracles from
  a given set.
- `Cslib.Complexity.Immerman.rejectCmd`: a command with no run.
- `Cslib.Complexity.Immerman.assertT`: continue only if the top bit of a register is true.

## Main results

- `Cslib.Complexity.Immerman.exec_unique_of_oraclesOnly`: such commands, with functional oracle
  answers, have at most one run from each state.
- `Cslib.Complexity.Immerman.not_exec_rejectCmd`: `rejectCmd` has no run.
-/

@[expose] public section

namespace Cslib.Complexity.Immerman

open Function Cslib.Complexity.InteractiveProofs.IPSubsetPSPACE

variable {R J P : Type}

/-- **Commands calling only allowed oracles.** `oraclesOnly F c = true` says that the command $c$
calls no procedure and calls only oracles $j$ with $F(j) = \mathrm{true}$. -/
def oraclesOnly (F : J → Bool) : Cmd R J P → Bool
  | .skip => true
  | .push _ _ => true
  | .pop _ => true
  | .seq c d => oraclesOnly F c && oraclesOnly F d
  | .ifh _ cn cf ct => oraclesOnly F cn && oraclesOnly F cf && oraclesOnly F ct
  | .whl _ _ _ c => oraclesOnly F c
  | .proc _ => false
  | .call j _ _ => F j

-- **Branches of an allowed command are allowed.** If `cn`, `cf` and `ct` call only allowed
-- oracles, so does `pick cn cf ct o`.
private theorem oraclesOnly_pick {F : J → Bool} {cn cf ct : Cmd R J P}
    (h : (oraclesOnly F cn && oraclesOnly F cf && oraclesOnly F ct) = true) :
    ∀ o : Option Bool, oraclesOnly F (pick cn cf ct o) = true := by
  simp only [Bool.and_eq_true] at h
  intro o
  rcases o with _ | _ | _
  exacts [h.1.1, h.1.2, h.2]

variable [DecidableEq R] {body : P → Cmd R J P} {Ret : J → List Bool → List Bool → Prop} {B : ℕ}

/-! ### Inversion lemmas -/

-- **Runs of `skip`.**
theorem exec_skip_iff {n : ℕ} {s s' : Regs R} :
    Exec body Ret B n .skip s s' ↔ Fits B n s ∧ s' = s :=
  ⟨fun h => by cases h with | skip h => exact ⟨h, rfl⟩,
   fun ⟨h, e⟩ => by subst e; exact .skip h⟩

-- **Runs of `push`.**
theorem exec_push_iff {n : ℕ} {s s' : Regs R} {r : R} {b : Bool} :
    Exec body Ret B n (.push r b) s s' ↔
      Fits B n (update s r (b :: s r)) ∧ s' = update s r (b :: s r) :=
  ⟨fun h => by cases h with | push h => exact ⟨h, rfl⟩,
   fun ⟨h, e⟩ => by subst e; exact .push h⟩

-- **Runs of `pop`.**
theorem exec_pop_iff {n : ℕ} {s s' : Regs R} {r : R} :
    Exec body Ret B n (.pop r) s s' ↔ Fits B n s ∧ s' = update s r (s r).tail :=
  ⟨fun h => by cases h with | pop h => exact ⟨h, rfl⟩,
   fun ⟨h, e⟩ => by subst e; exact .pop h⟩

-- **Runs of a sequence.**
theorem exec_seq_iff {n : ℕ} {s s' : Regs R} {c d : Cmd R J P} :
    Exec body Ret B n (.seq c d) s s' ↔
      ∃ t, Exec body Ret B (n + 1) c s t ∧ Exec body Ret B n d t s' :=
  ⟨fun h => by cases h with | seq h1 h2 => exact ⟨_, h1, h2⟩,
   fun ⟨_, h1, h2⟩ => .seq h1 h2⟩

-- **Runs of a branch.**
theorem exec_ifh_iff {n : ℕ} {s s' : Regs R} {r : R} {cn cf ct : Cmd R J P} :
    Exec body Ret B n (.ifh r cn cf ct) s s' ↔
      Exec body Ret B n (pick cn cf ct (s r).head?) s s' :=
  ⟨fun h => by cases h with | ifh h => exact h, fun h => .ifh h⟩

-- **Runs of a loop.**
theorem exec_whl_iff {n : ℕ} {s s' : Regs R} {r : R} {onF onT : Bool} {c : Cmd R J P} :
    Exec body Ret B n (.whl r onF onT c) s s' ↔
      (loopOn onF onT (s r).head? = false ∧ Fits B n s ∧ s' = s) ∨
      (loopOn onF onT (s r).head? = true ∧
        ∃ t, Exec body Ret B (n + 1) c s t ∧ Exec body Ret B n (.whl r onF onT c) t s') := by
  constructor
  · intro h
    cases h with
    | whlT hl h1 h2 => exact Or.inr ⟨hl, _, h1, h2⟩
    | whlF hl hf => exact Or.inl ⟨hl, hf, rfl⟩
  · rintro (⟨hl, hf, rfl⟩ | ⟨hl, t, h1, h2⟩)
    · exact .whlF hl hf
    · exact .whlT hl h1 h2

-- **Runs of an oracle call.**
theorem exec_call_iff {n : ℕ} {s s' : Regs R} {j : J} {i o : R} :
    Exec body Ret B n (.call j i o) s s' ↔
      ∃ out, Ret j (s i) out ∧ Fits B n (update s o (out.reverse ++ s o)) ∧
        s' = update s o (out.reverse ++ s o) :=
  ⟨fun h => by cases h with | call h1 h2 => exact ⟨_, h1, h2, rfl⟩,
   fun ⟨_, h1, h2, e⟩ => by subst e; exact .call h1 h2⟩

/-! ### Determinism -/

/-- **Deterministic commands have at most one run.** If every oracle $j$ with $F(j)$ has a
functional answer relation and the command $c$ calls only such oracles and no procedure, then
two runs of $c$ from the same state at the same depth end in the same state. -/
theorem exec_unique_of_oraclesOnly {F : J → Bool}
    (hF : ∀ j, F j = true → ∀ w o o', Ret j w o → Ret j w o' → o = o')
    {n : ℕ} {c : Cmd R J P} {s s₁ : Regs R} (h₁ : Exec body Ret B n c s s₁) :
    oraclesOnly F c = true → ∀ {s₂ : Regs R}, Exec body Ret B n c s s₂ → s₁ = s₂ := by
  induction h₁ with
  | skip _ => intro _ _ h₂; cases h₂; rfl
  | push _ => intro _ _ h₂; cases h₂; rfl
  | pop _ => intro _ _ h₂; cases h₂; rfl
  | seq _ _ ih₁ ih₂ =>
    intro hD _ h₂
    simp only [oraclesOnly, Bool.and_eq_true] at hD
    cases h₂ with
    | seq h₂₁ h₂₂ =>
      obtain rfl := ih₁ hD.1 h₂₁
      exact ih₂ hD.2 h₂₂
  | ifh _ ih =>
    intro hD _ h₂
    cases h₂ with
    | ifh h₂ => exact ih (oraclesOnly_pick hD _) h₂
  | whlT hl _ _ ih₁ ih₂ =>
    intro hD _ h₂
    cases h₂ with
    | whlT _ h₂₁ h₂₂ =>
      obtain rfl := ih₁ hD h₂₁
      exact ih₂ hD h₂₂
    | whlF hl' _ => rw [hl] at hl'; exact absurd hl' (by decide)
  | whlF hl _ =>
    intro _ _ h₂
    cases h₂ with
    | whlT hl' _ _ => rw [hl] at hl'; exact absurd hl' (by decide)
    | whlF _ _ => rfl
  | proc _ _ => intro hD; simp [oraclesOnly] at hD
  | call h₁ _ =>
    intro hD _ h₂
    cases h₂ with
    | call h₂ _ =>
      obtain rfl := hF _ hD _ _ _ h₁ h₂
      rfl

/-- **Runs of a deterministic command.** If oracles $j$ with $F(j)$ answer functionally, $c$
calls only such oracles and no procedure, and $c$ runs from $s$ to $t$, then the runs of $c$
from $s$ are exactly the runs ending in $t$. -/
theorem exec_iff_of_oraclesOnly {F : J → Bool}
    (hF : ∀ j, F j = true → ∀ w o o', Ret j w o → Ret j w o' → o = o') {n : ℕ}
    {c : Cmd R J P} (hD : oraclesOnly F c = true) {s t s' : Regs R} (h : Exec body Ret B n c s t) :
    Exec body Ret B n c s s' ↔ s' = t :=
  ⟨fun h' => (exec_unique_of_oraclesOnly hF h hD h').symm, fun e => by subst e; exact h⟩

/-- **Runs of a command calling no oracle.** If $c$ calls no oracle and no procedure and runs
from $s$ to $t$, then the runs of $c$ from $s$ are exactly the runs ending in $t$. -/
theorem exec_iff_of_noOracle {n : ℕ} {c : Cmd R J P} (hD : oraclesOnly (fun _ => false) c = true)
    {s t s' : Regs R} (h : Exec body Ret B n c s t) : Exec body Ret B n c s s' ↔ s' = t :=
  exec_iff_of_oraclesOnly (fun _ h => absurd h (by decide)) hD h

/-! ### Rejection -/

/-- **Spinning.** `spinCmd r` loops forever with an empty body while the top bit of $r$ is true. -/
def spinCmd (r : R) : Cmd R J P := .whl r false true .skip

/-- **Rejection.** `rejectCmd r` pushes `true` onto $r$ and spins; it has no run. -/
def rejectCmd (r : R) : Cmd R J P := .seq (.push r true) (spinCmd r)

-- **A spinning loop runs only when its condition fails.** If a loop with body `skip` runs from
-- $s$, then its condition fails on $s$.
private theorem loopOn_of_exec_spinCmd {n : ℕ} {r : R} {onF onT : Bool} {s s' : Regs R}
    (h : Exec body Ret B n (.whl r onF onT .skip) s s') : loopOn onF onT (s r).head? = false := by
  generalize hc : (Cmd.whl r onF onT .skip : Cmd R J P) = c at h
  induction h with
  | skip _ => cases hc
  | push _ => cases hc
  | pop _ => cases hc
  | seq _ _ _ _ => cases hc
  | ifh _ _ => cases hc
  | whlT _ hb _ _ ih =>
    cases hc
    cases hb
    exact ih rfl
  | whlF hl _ => cases hc; exact hl
  | proc _ _ => cases hc
  | call _ _ => cases hc

/-- **`rejectCmd` has no run.** For every depth $n$ and states $s$, $s'$, there is no run of
`rejectCmd r` from $s$ to $s'$. -/
theorem not_exec_rejectCmd {n : ℕ} {r : R} {s s' : Regs R} : ¬ Exec body Ret B n
    (rejectCmd r) s s' := by
  intro h
  obtain ⟨t, h1, h2⟩ := exec_seq_iff.1 h
  obtain ⟨_, rfl⟩ := exec_push_iff.1 h1
  have := loopOn_of_exec_spinCmd h2
  simp [loopOn, pick] at this

/-- **Assertion.** `assertT f` pops the top bit of $f$ if it is true, and rejects otherwise. -/
def assertT (f : R) : Cmd R J P := .ifh f (rejectCmd f) (rejectCmd f) (.pop f)

/-- **Runs of `assertT`.** `assertT f` runs from $s$ to $s'$ exactly when the top bit of $f$ in
$s$ is true, $s$ fits the bound at depth $n$, and $s'$ is $s$ with that bit popped. -/
theorem exec_assertT_iff {n : ℕ} {f : R} {s s' : Regs R} :
    Exec body Ret B n (assertT f) s s' ↔
      (s f).head? = some true ∧ Fits B n s ∧ s' = update s f (s f).tail := by
  rw [assertT, exec_ifh_iff]
  rcases h : (s f).head? with _ | _ | _
  · exact iff_of_false not_exec_rejectCmd (by simp)
  · exact iff_of_false not_exec_rejectCmd (by simp)
  · simp only [pick, exec_pop_iff, true_and]

omit [DecidableEq R] in
-- **`rejectCmd` calls nothing.**
private theorem oraclesOnly_rejectCmd (F : J → Bool) (r : R) : oraclesOnly (P := P) F
    (rejectCmd r) = true := rfl

omit [DecidableEq R] in
-- **`assertT` calls nothing.**
private theorem oraclesOnly_assertT (F : J → Bool) (f : R) : oraclesOnly (P := P) F
    (assertT f) = true := rfl

end Cslib.Complexity.Immerman
