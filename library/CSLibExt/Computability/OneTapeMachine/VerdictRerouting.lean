/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.OneTapeMachine

/-!
# Rerouting the two halting states of a one-tape machine

A transition entering a halting state can instead enter either halting state or a fresh
nonhalting sink, without changing the symbol written or the head move. The simulation below
relates whole configurations at the same time, including after entry into the sink.

Erickson allows a finite input alphabet and a semi-infinite tape, on which moving off the left
end can crash (Lecture 6, §6.2). Here inputs are bit words, the tape is two-sided, and the
head may stay still. There is no crash: halting means reaching state `1` or `2`, and every
subsequent step then returns the same configuration. The machine recognizing the halting inputs
of a given machine need not decide that language.

Source: Jeff Erickson, *Models of Computation*, Fall 2016 lecture, 28 December 2018 compilation,
Lecture 7, §7.1 and §7.3,
Lemma 1(a–c), printed pp. 1–2 (PDF pp. 122–123),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
-/

public section

namespace CSLibExt.Computability.OneTapeMachine.Machine

@[expose] section

/-- **Accepting language.** The bit words on which a run reaches state `1`.

Source: Jeff Erickson, *Models of Computation*, Fall 2016 lecture, 28 December 2018 compilation,
Lecture 7, §7.1, printed p. 1,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. -/
def acceptingLanguage (M : Machine) : Language Bool := {w | ∃ t, (run M w t).state = 1}

/-- **Rejecting language.** The bit words on which a run reaches state `2`.

Source: Jeff Erickson, *Models of Computation*, Fall 2016 lecture, 28 December 2018 compilation,
Lecture 7, §7.1, printed p. 1,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. -/
def rejectingLanguage (M : Machine) : Language Bool := {w | ∃ t, (run M w t).state = 2}

/-- **Diverging language.** The bit words on which no finite run reaches either halting state.

Source: Jeff Erickson, *Models of Computation*, Fall 2016 lecture, 28 December 2018 compilation,
Lecture 7, §7.1, printed p. 1,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. -/
def divergingLanguage (M : Machine) : Language Bool := {w | ∀ t, ¬ Halted (run M w t)}

end

-- The numerals denote distinct states even at the minimum state count.
@[local simp] private theorem two_ne_one {n : ℕ} : (2 : Fin (n + 3)) ≠ 1 := by
  simp (disch := omega) [Fin.ext_iff, Nat.mod_eq_of_lt]

@[local simp] private theorem one_ne_two {n : ℕ} : (1 : Fin (n + 3)) ≠ 2 :=
  Ne.symm two_ne_one

@[local simp] private theorem zero_ne_two {n : ℕ} : (0 : Fin (n + 3)) ≠ 2 := by
  simp (disch := omega) [Fin.ext_iff, Nat.mod_eq_of_lt]

@[local simp] private theorem castSucc_eq_one {n : ℕ} (q : Fin (n + 3)) :
    q.castSucc = 1 ↔ q = 1 := by simp [Fin.ext_iff]

@[local simp] private theorem castSucc_eq_two {n : ℕ} (q : Fin (n + 3)) :
    q.castSucc = 2 ↔ q = 2 := by simp (disch := omega) [Fin.ext_iff, Nat.mod_eq_of_lt]

@[local simp] private theorem last_ne_one {n : ℕ} : Fin.last (n + 3) ≠ 1 := by simp [Fin.ext_iff]

@[local simp] private theorem last_ne_two {n : ℕ} : Fin.last (n + 3) ≠ 2 := by
  simp (disch := omega) [Fin.ext_iff, Nat.mod_eq_of_lt]

private inductive Target where
  | accept | reject | sink
  deriving DecidableEq

private def Target.state {n : ℕ} : Target → Fin (n + 4)
  | .accept => 1
  | .reject => 2
  | .sink => Fin.last (n + 3)

private def redirect {n : ℕ} (a r : Target) (q : Fin (n + 3)) : Fin (n + 4) :=
  if q = 1 then a.state else if q = 2 then r.state else q.castSucc

private def compile (M : Machine) (a r : Target) : Machine where
  extraSymbols := M.extraSymbols
  extraStates := M.extraStates + 1
  transition q x := Fin.lastCases (Fin.last _, x, .stay) (fun p =>
    let t := M.transition p x
    (redirect a r t.1, t.2)) q

private def liftCfg {M : Machine} (a r : Target) (c : Configuration M) :
    Configuration (compile M a r) := ⟨redirect a r c.state, c.head, c.tape⟩

private theorem step_target (M : Machine) (a r v : Target) (h : ℤ)
    (s : ℤ → Fin (M.extraSymbols + 3)) :
    step (compile M a r) ⟨v.state, h, s⟩ = ⟨v.state, h, s⟩ := by
  cases v with
  | accept => exact step_of_halted _ (Or.inl rfl)
  | reject => exact step_of_halted _ (Or.inr rfl)
  | sink =>
    have hl : ¬ Halted (M := compile M a r) ⟨Target.sink.state, h, s⟩ :=
      not_or_intro last_ne_one last_ne_two
    unfold Halted at hl
    unfold step
    rw [ite_eq_right hl]
    simp [compile, Target.state, Move.displacement]

private theorem step_liftCfg {M : Machine} (a r : Target) (c : Configuration M) :
    step (compile M a r) (liftCfg a r c) = liftCfg a r (step M c) := by
  by_cases ha : c.state = 1
  · rw [step_of_halted _ (Or.inl ha)]
    simpa [liftCfg, redirect, ha] using step_target M a r a c.head c.tape
  by_cases hr : c.state = 2
  · rw [step_of_halted _ (Or.inr hr)]
    simpa [liftCfg, redirect, ha, hr] using step_target M a r r c.head c.tape
  have hl : ¬ Halted (liftCfg a r c) := by
    change ¬ (redirect a r c.state = 1 ∨ redirect a r c.state = 2)
    simp only [redirect, ite_eq_right ha, ite_eq_right hr]
    exact not_or_intro (ha ∘ (castSucc_eq_one _).mp) (hr ∘ (castSucc_eq_two _).mp)
  unfold Halted at hl
  unfold step
  rw [ite_eq_right hl, ite_eq_right (not_or_intro ha hr)]
  simp [liftCfg, compile, redirect, ha, hr]

private theorem run_liftCfg (M : Machine) (a r : Target) (w : List Bool) (t : ℕ) :
    run (compile M a r) w t = liftCfg a r (run M w t) := by
  induction t with
  | zero =>
    simp [run, initial, liftCfg, redirect, compile]
    rfl
  | succ t ih =>
    simp only [run, Function.iterate_succ_apply'] at ih ⊢
    rw [ih, step_liftCfg]

private theorem run_state (M : Machine) (a r : Target) (w : List Bool) (t : ℕ) :
    (run (compile M a r) w t).state = redirect a r (run M w t).state :=
  congrArg Configuration.state (run_liftCfg M a r w t)

private theorem not_accept_of_reject (M : Machine) (w : List Bool) (hr : w ∈ M.rejectingLanguage) :
    w ∉ M.acceptingLanguage := by
  obtain ⟨s, hs⟩ := hr
  rintro ⟨t, ht⟩
  have fixed {k : ℕ} (h : Halted (run M w k)) (j : ℕ) : run M w (j + k) = run M w k := by
    exact (Function.iterate_add_apply ..).trans (Function.iterate_fixed (step_of_halted _ h) j)
  have eq := (fixed (Or.inl ht) s).symm.trans ((Nat.add_comm s t) ▸ fixed (Or.inr hs) t)
  have := (ht.symm.trans (congrArg Configuration.state eq)).trans hs
  simp at this

private theorem redirect_one {n : ℕ} (a r : Target) (q : Fin (n + 3)) :
    redirect a r q = 1 ↔ (q = 1 ∧ a = .accept) ∨ (q = 2 ∧ r = .accept) := by
  have target (v : Target) : (v.state : Fin (n + 4)) = 1 ↔ v = .accept := by
    cases v <;> simp (disch := omega) [Target.state, Fin.ext_iff, Nat.mod_eq_of_lt]
  by_cases ha : q = 1 <;> by_cases hr : q = 2 <;> simp_all [redirect]

private theorem redirect_two {n : ℕ} (a r : Target) (q : Fin (n + 3)) :
    redirect a r q = 2 ↔ (q = 1 ∧ a = .reject) ∨ (q = 2 ∧ r = .reject) := by
  have target (v : Target) : (v.state : Fin (n + 4)) = 2 ↔ v = .reject := by
    cases v <;> simp (disch := omega) [Target.state, Fin.ext_iff, Nat.mod_eq_of_lt]
  by_cases ha : q = 1 <;> by_cases hr : q = 2 <;> simp_all [redirect]

private theorem mem_compile_accepting (M : Machine) (a r : Target) (w : List Bool) :
    w ∈ (compile M a r).acceptingLanguage ↔
      (w ∈ M.acceptingLanguage ∧ a = .accept) ∨ (w ∈ M.rejectingLanguage ∧ r = .accept) := by
  change (∃ t, (run (compile M a r) w t).state = 1) ↔ _
  simp only [run_state]
  change (∃ t, redirect a r (run M w t).state = (1 : Fin (M.extraStates + 4))) ↔ _
  simp only [redirect_one, exists_or, exists_and_right]
  rfl

private theorem mem_compile_rejecting (M : Machine) (a r : Target) (w : List Bool) :
    w ∈ (compile M a r).rejectingLanguage ↔
      (w ∈ M.acceptingLanguage ∧ a = .reject) ∨ (w ∈ M.rejectingLanguage ∧ r = .reject) := by
  change (∃ t, (run (compile M a r) w t).state = 2) ↔ _
  simp only [run_state]
  change (∃ t, redirect a r (run M w t).state = (2 : Fin (M.extraStates + 4))) ↔ _
  simp only [redirect_two, exists_or, exists_and_right]
  rfl

private theorem mem_diverging (M : Machine) (w : List Bool) : w ∈ M.divergingLanguage ↔
    w ∉ M.acceptingLanguage ∧ w ∉ M.rejectingLanguage := by
  change (∀ t, ¬ ((run M w t).state = 1 ∨ (run M w t).state = 2)) ↔
    (¬ ∃ t, (run M w t).state = 1) ∧ (¬ ∃ t, (run M w t).state = 2)
  simp [not_or, forall_and]

/-- **Swap the verdicts.** Run the one-tape machine with destinations `1` and `2` exchanged
on transitions out of nonhalting states.

Source: Jeff Erickson, *Models of Computation*, Fall 2016, Lecture 7, §7.3, Lemma 1(a), p. 2,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The lemma asserts existence of a machine that swaps acceptance and rejection. The explicit
transition redirection on a two-sided tape is defined here; the lecture leaves the proof to the
reader. -/
def swapVerdicts (M : Machine) : Machine := compile M .reject .accept

/-- **Silence rejection.** Redirect each transition into the rejecting state to a fresh
nonhalting state that loops without changing the tape or head.

Source: Jeff Erickson, *Models of Computation*, Fall 2016, Lecture 7, §7.3, Lemma 1(b), p. 2,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The lemma asserts existence of a machine that preserves acceptance and never rejects. The
explicit transition redirection on a two-sided tape is defined here; the lecture leaves the proof
to the reader. -/
def silenceRejection (M : Machine) : Machine := compile M .accept .sink

/-- **Accept on halting.** Redirect transitions into either halting state to state `1`.

Source: Jeff Erickson, *Models of Computation*, Fall 2016, Lecture 7, §7.3, Lemma 1(c), p. 2,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The lemma asserts existence of a machine that accepts originally halting inputs and never
rejects. The explicit transition redirection on a two-sided tape is defined here; the lecture
leaves the proof to the reader. -/
def acceptOnHalt (M : Machine) : Machine := compile M .accept .accept

/-- **Swapping verdicts interchanges the accepting and rejecting languages** of any deterministic
one-tape machine on bit words and leaves its diverging language unchanged.

Source: Jeff Erickson, *Models of Computation*, Fall 2016, Lecture 7, §7.3, Lemma 1(a), p. 2,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The lemma states the accepting and rejecting language identities and leaves the proof to the
reader. The two-sided simulation and preservation of divergence are proved here. -/
theorem swapVerdicts_languages (M : Machine) :
    M.swapVerdicts.acceptingLanguage = M.rejectingLanguage ∧
    M.swapVerdicts.rejectingLanguage = M.acceptingLanguage ∧
    M.swapVerdicts.divergingLanguage = M.divergingLanguage := by
  refine ⟨Language.ext fun w => ?_, Language.ext fun w => ?_, Language.ext fun w => ?_⟩
  · simp [swapVerdicts, mem_compile_accepting]
  · simp [swapVerdicts, mem_compile_rejecting]
  · simp [mem_diverging, swapVerdicts, mem_compile_accepting, mem_compile_rejecting, and_comm]

/-- **Silencing rejection preserves the accepting language** of any deterministic one-tape
machine on bit words. The rejecting language becomes empty, and the machine diverges exactly
on the originally rejected or diverging inputs.

Source: Jeff Erickson, *Models of Computation*, Fall 2016, Lecture 7, §7.3, Lemma 1(b), p. 2,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The lemma states the accepting and rejecting language identities and leaves the proof to the
reader. The two-sided simulation and the resulting divergence language are proved here. -/
theorem silenceRejection_languages (M : Machine) :
    M.silenceRejection.acceptingLanguage = M.acceptingLanguage ∧
    M.silenceRejection.rejectingLanguage = 0 ∧
    M.silenceRejection.divergingLanguage = M.rejectingLanguage + M.divergingLanguage := by
  refine ⟨Language.ext fun w => ?_, Language.ext fun w => ?_, Language.ext fun w => ?_⟩
  · simp [silenceRejection, mem_compile_accepting]
  · simp [silenceRejection, mem_compile_rejecting]
  · by_cases h : w ∈ M.rejectingLanguage <;>
      simp [Language.mem_add, mem_diverging, silenceRejection, mem_compile_accepting,
        mem_compile_rejecting, h, not_accept_of_reject M w]

/-- **Accepting on halting recognizes the halting language** of any deterministic one-tape
machine on bit words: the new accepting language is the union of the old accepting and
rejecting languages. The new machine never rejects and diverges exactly when the old one does.

Source: Jeff Erickson, *Models of Computation*, Fall 2016, Lecture 7, §7.3, Lemma 1(c), p. 2,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The lemma states the accepting and rejecting language identities and leaves the proof to the
reader. The two-sided simulation and the stated divergence identity are proved here. -/
theorem acceptOnHalt_languages (M : Machine) :
    M.acceptOnHalt.acceptingLanguage = M.acceptingLanguage + M.rejectingLanguage ∧
    M.acceptOnHalt.rejectingLanguage = 0 ∧
    M.acceptOnHalt.divergingLanguage = M.divergingLanguage := by
  refine ⟨Language.ext fun w => ?_, Language.ext fun w => ?_, Language.ext fun w => ?_⟩
  · simp [acceptOnHalt, mem_compile_accepting, Language.mem_add]
  · simp [acceptOnHalt, mem_compile_rejecting]
  · simp [mem_diverging, acceptOnHalt, mem_compile_accepting, mem_compile_rejecting, not_or]

end CSLibExt.Computability.OneTapeMachine.Machine
