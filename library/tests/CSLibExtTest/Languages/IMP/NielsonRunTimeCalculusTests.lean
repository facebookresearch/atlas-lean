/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.IMP.NielsonRunTimeCalculus
public import CSLibExt.Languages.IMP.ProbabilisticProgramRuntime
public import Cslib.Probability.PMF

/-!
# Tests for Nielson's calculus for run-time bounds

The concrete programs use one program variable (`Unit`) with natural-number values. The
countdown loop `while (x ≠ 0) { x := x - 1 }` runs from `x = n` in `n` steps, since its guard
evaluations cost nothing. The general diagnostics check that every derivable correctness
property is valid, with one constant factor for all states and logical contexts, and that
the two calculi only speak about deterministic programs.
-/

@[expose] public section

namespace Cslib.IMP.NielsonRunTimeCalculusTests

open Cslib.IMP Cslib.IMP.NielsonRunTime

/-- The state in which the only program variable holds `n`. -/
def st (n : ℕ) : Unit → ℕ := fun _ => n

theorem st_apply (σ : Unit → ℕ) : st (σ ()) = σ := by
  funext u
  rfl

theorem update_eq_st (σ : Unit → ℕ) (v : ℕ) : Function.update σ () v = st v := by
  funext u
  simp [st]

/-- `x := x - 1`. -/
noncomputable def decr : ProbabilisticProgram Unit ℕ :=
  .assign () fun σ => PMF.pure (σ () - 1)

/-- `while (x ≠ 0) { x := x - 1 }`. -/
noncomputable def countdown : ProbabilisticProgram Unit ℕ :=
  .while (fun σ => PMF.pure (decide (σ () ≠ 0))) decr

/-- The page's example `if (true) { skip } else { skip }`. -/
noncomputable def trueSkip : ProbabilisticProgram Unit ℕ :=
  .ite (fun _ => PMF.pure true) .skip .skip

theorem eq_of_pure_eq_pure {α : Type*} {a b : α} (h : PMF.pure a = PMF.pure b) : a = b := by
  have h' := congrArg PMF.support h
  simpa [PMF.support_pure] using h'

theorem pure_true_ne_pure_false : PMF.pure true ≠ PMF.pure false :=
  fun h => Bool.noConfusion (eq_of_pure_eq_pure h)

/-! ### Deterministic programs -/

example : countdown.IsDeterministic :=
  ⟨fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩⟩

example : trueSkip.IsDeterministic :=
  ⟨fun _ => ⟨_, rfl⟩, trivial, trivial⟩

example :
    ¬ (ProbabilisticProgram.choice .skip .skip : ProbabilisticProgram Unit ℕ).IsDeterministic :=
  id

example : ¬ (ProbabilisticProgram.empty : ProbabilisticProgram Unit ℕ).IsDeterministic :=
  id

example : ¬ (ProbabilisticProgram.halt : ProbabilisticProgram Unit ℕ).IsDeterministic :=
  id

/-- A fair coin, CSLib's uniform distribution on the truth values, is not a point mass. -/
theorem uniformOfFintype_bool_ne_pure (b : Bool) :
    Cslib.Probability.PMF.uniformOfFintype Bool ≠ PMF.pure b := by
  intro h
  have h' := congrArg (fun p : PMF Bool => p b) h
  simp [Cslib.Probability.PMF.uniformOfFintype_apply] at h'

/-- A fair coin as a guard is not a point mass. -/
example : ¬ (ProbabilisticProgram.ite (fun _ => Cslib.Probability.PMF.uniformOfFintype Bool)
    .skip .skip : ProbabilisticProgram Unit ℕ).IsDeterministic := by
  rintro ⟨hguard, -, -⟩
  obtain ⟨b, hb⟩ := hguard (st 0)
  exact uniformOfFintype_bool_ne_pure b hb

/-- Sampling a fair coin is not a deterministic assignment. -/
example : ¬ (ProbabilisticProgram.assign () fun _ => Cslib.Probability.PMF.uniformOfFintype Bool :
    ProbabilisticProgram Unit Bool).IsDeterministic := by
  intro hdet
  obtain ⟨v, hv⟩ := hdet (fun _ => true)
  exact uniformOfFintype_bool_ne_pure v hv

/-! ### The step-counting semantics -/

/-- The page's example takes one step here: only the executed `skip` counts. -/
example (σ : Unit → ℕ) : TimedBigStep trueSkip σ 1 σ :=
  .iteTrue rfl (.skip σ)

/-- Every run of the page's example takes exactly one step. -/
example (σ τ : Unit → ℕ) (n : ℕ) (h : TimedBigStep trueSkip σ n τ) : n = 1 ∧ τ = σ := by
  cases h with
  | iteTrue _ hbranch =>
    cases hbranch
    exact ⟨rfl, rfl⟩
  | iteFalse hguard _ => exact absurd hguard pure_true_ne_pure_false

/-- In the costed step semantics of the prerequisite model, the same program costs two units: one
for the guard evaluation, then one for the `skip`. -/
example (σ : Unit → ℕ) :
    trueSkip.step σ [] = (1, [PMF.pure (some (σ, [.skip]))]) ∧
      (ProbabilisticProgram.skip : ProbabilisticProgram Unit ℕ).step σ [] =
        (1, [PMF.pure (some (σ, []))]) := by
  simp [trueSkip, PMF.pure_map]

/-- A loop whose guard is false at once runs in zero steps. -/
example (σ : Unit → ℕ) :
    TimedBigStep (.while (fun _ => PMF.pure false) .skip : ProbabilisticProgram Unit ℕ) σ 0 σ :=
  .whileFalse rfl

theorem decr_run (n : ℕ) : TimedBigStep decr (st (n + 1)) 1 (st n) := by
  have h := TimedBigStep.assign (x := ()) (σ := st (n + 1))
    (μ := fun σ : Unit → ℕ => PMF.pure (σ () - 1)) (v := n) (by simp [st])
  rwa [update_eq_st] at h

/-- The countdown from `x = n` takes `n` steps. -/
theorem countdown_run (n : ℕ) : TimedBigStep countdown (st n) n (st 0) := by
  induction n with
  | zero => exact .whileFalse (by simp [st])
  | succ n ih =>
    have h := TimedBigStep.whileTrue (by simp [st]) (decr_run n) ih
    rw [Nat.add_comm 1 n] at h
    exact h

/-- The countdown from `x = 3` takes three steps. -/
example : TimedBigStep countdown (st 3) 3 (st 0) :=
  countdown_run 3

/-- Every run of the countdown takes as many steps as the initial value of `x`. -/
theorem countdown_steps {σ τ : Unit → ℕ} {n : ℕ} (h : TimedBigStep countdown σ n τ) :
    n = σ () := by
  obtain ⟨m, hm⟩ : ∃ m, σ () = m := ⟨_, rfl⟩
  induction m generalizing σ n τ with
  | zero =>
    cases h with
    | whileFalse _ => exact hm.symm
    | whileTrue hguard _ _ =>
      have hguard' : PMF.pure false = PMF.pure true := by simpa [hm] using hguard
      exact absurd hguard'.symm pure_true_ne_pure_false
  | succ m ih =>
    cases h with
    | whileFalse hguard =>
      have hguard' : PMF.pure true = PMF.pure false := by simpa [hm] using hguard
      exact absurd hguard' pure_true_ne_pure_false
    | whileTrue _ hbody hrest =>
      cases hbody with
      | assign hvalue =>
        have hv := eq_of_pure_eq_pure hvalue
        have hrest' := ih hrest (by simp [← hv, hm])
        simp only [Function.update_self] at hrest'
        omega

/-! ### Validity -/

/-- The countdown satisfies `{true} countdown {x + 1 ⇓ x = 0}` with the constant `1`. -/
theorem countdown_valid :
    Valid (fun _ (_ : Unit) => True) countdown (fun σ => σ () + 1) (fun σ _ => σ () = 0) := by
  refine ⟨1, fun σ _ _ => ⟨σ (), st 0, ?_, by dsimp only; omega, rfl⟩⟩
  simpa [st_apply] using countdown_run (σ ())

/-- The bound `0` is not valid for `skip`, which takes one step. -/
example : ¬ Valid (fun _ (_ : Unit) => True) (.skip : ProbabilisticProgram Unit ℕ) 0
    (fun _ _ => True) := by
  rintro ⟨k, hk⟩
  obtain ⟨n, τ, hrun, hn, -⟩ := hk (st 0) () trivial
  cases hrun
  simp at hn

/-- Guard evaluations cost nothing: a loop that exits at once has the bound `0`. -/
example : Valid (fun _ (_ : Unit) => True)
    (.while (fun _ => PMF.pure false) .skip : ProbabilisticProgram Unit ℕ) 0 (fun _ _ => True) :=
  ⟨0, fun σ _ _ => ⟨0, σ, .whileFalse rfl, le_rfl, trivial⟩⟩

/-- For each fixed initial value `z`, the countdown has the constant bound `1`, with the factor
`z`. -/
example (z : ℕ) : Valid (L := Unit) (fun σ _ => σ () = z) countdown 1 (fun _ _ => True) := by
  refine ⟨z, fun σ _ h => ⟨z, st 0, ?_, by simp, trivial⟩⟩
  simpa [← h, st_apply] using countdown_run (σ ())

/-- With the initial value as a logical variable, no single factor works: validity takes one
constant factor for all logical contexts. -/
example : ¬ Valid (L := ℕ) (fun σ l => σ () = l) countdown 1 (fun _ _ => True) := by
  rintro ⟨k, hk⟩
  obtain ⟨n, τ, hrun, hn, -⟩ := hk (st (k + 1)) (k + 1) rfl
  have hsteps := countdown_steps hrun
  simp only [st, Pi.one_apply, mul_one] at hsteps hn
  omega

/-! ### Nielson's inference system -/

/-- The loop rule for the countdown, with `P(z)` the assertion `x = z`, the bound `E = x + 1`, the
remaining time `E' = x` and the body bound `E₁ = 1`. -/
theorem countdown_derivable :
    Derivable (L := Unit) (fun σ _ => ∃ n, σ () = n) countdown (fun σ => σ () + 1)
      (fun σ _ => σ () = 0) := by
  refine Derivable.while (P := fun n σ _ => σ () = n) (ξ := fun σ => decide (σ () ≠ 0))
    (C := decr) (E' := fun σ => σ ()) (E₁ := 1) ?_ ?_ ?_
  · refine Derivable.consequence 1 ?_ (Derivable.assign () (fun σ => σ () - 1) _)
      (fun _ _ h => h)
    rintro σ ⟨l, z, u⟩ ⟨hz, hu⟩
    dsimp only at hz hu ⊢
    simp only [Function.update_self, Pi.one_apply]
    omega
  · intro n σ l (h : σ () = n + 1)
    refine ⟨by simp [h], ?_⟩
    simp only [Pi.one_apply]
    omega
  · intro σ l (h : σ () = 0)
    simp [h]

/-- The sequence rule with its fresh variable `u`: `x := 5; countdown` has the bound `1 + 6`,
where `6` is the countdown's bound `x + 1` read in the initial state. -/
example : Derivable (L := Unit) (fun _ _ => True)
    (.seq (.assign () fun _ => PMF.pure 5) countdown) (1 + fun _ => 6) (fun σ _ => σ () = 0) := by
  refine Derivable.seq (Q := fun σ _ => ∃ n, σ () = n) ?_ countdown_derivable
  refine Derivable.consequence 1 ?_ (Derivable.assign () (fun _ => 5) _) (fun _ _ h => h)
  rintro σ ⟨l, u⟩ ⟨-, hu⟩
  dsimp only at hu ⊢
  simp only [Function.update_self, Pi.one_apply]
  exact ⟨⟨⟨5, rfl⟩, by omega⟩, le_rfl⟩

/-- The conditional rule: `if (x = 0) { skip } else { x := 0 }` ends with `x = 0` in one step. -/
example : Derivable (L := Unit) (fun _ _ => True)
    (.ite (fun σ => PMF.pure (decide (σ () = 0))) .skip (.assign () fun _ => PMF.pure 0)) 1
    (fun σ _ => σ () = 0) := by
  refine Derivable.ite (ξ := fun σ => decide (σ () = 0)) ?_ ?_
  · refine Derivable.consequence 1 ?_ (Derivable.skip _) (fun _ _ h => h)
    rintro σ l ⟨-, h⟩
    exact ⟨by simpa using h, le_rfl⟩
  · refine Derivable.consequence 1 ?_ (Derivable.assign () (fun _ => 0) _) (fun _ _ h => h)
    intro σ l _
    simp

/-- A logical variable remembers the initial value: `{x = ℓ} x := x + 1 {1 ⇓ x = ℓ + 1}`. -/
theorem increment_derivable :
    Derivable (L := ℕ) (fun σ l => σ () = l) (.assign () fun σ => PMF.pure (σ () + 1)) 1
      (fun σ l => σ () = l + 1) :=
  .consequence 1 (fun σ l h => ⟨by simp [h], le_rfl⟩) (.assign () (fun σ => σ () + 1) _)
    (fun _ _ h => h)

/-! ### The total-correctness calculus -/

/-- The loop rule of the total-correctness calculus for the countdown. -/
theorem countdown_totalDerivable :
    TotalDerivable (L := Unit) (fun σ _ => ∃ n, σ () = n) countdown (fun σ _ => σ () = 0) := by
  refine TotalDerivable.while (P := fun n σ _ => σ () = n) (ξ := fun σ => decide (σ () ≠ 0))
    (C := decr) ?_ ?_ ?_
  · refine TotalDerivable.consequence ?_ (TotalDerivable.assign () (fun σ => σ () - 1) _)
      (fun _ _ h => h)
    rintro σ ⟨l, z⟩ (hz : σ () = z + 1)
    simp only [Function.update_self]
    omega
  · intro n σ l h
    simp [h]
  · intro σ l h
    simp [h]

example : TotalDerivable (L := Unit) (fun _ _ => True)
    (.seq (.assign () fun _ => PMF.pure 5) countdown) (fun σ _ => σ () = 0) :=
  .seq (.consequence (fun _ _ _ => ⟨5, by simp⟩) (.assign () (fun _ => 5) _) (fun _ _ h => h))
    countdown_totalDerivable

/-! ### General diagnostics -/

section General

variable {Var Val : Type*} [DecidableEq Var]

/-- Every derivable correctness property is valid. -/
theorem valid_of_derivable {L : Type*} {P Q : (Var → Val) → L → Prop}
    {C : ProbabilisticProgram Var Val} {E : (Var → Val) → ℕ} (h : Derivable P C E Q) :
    Valid P C E Q := by
  induction h with
  | skip P => exact ⟨1, fun σ l hP => ⟨1, σ, .skip σ, by simp, hP⟩⟩
  | assign x e Q => exact ⟨1, fun σ l hQ => ⟨1, _, .assign rfl, by simp, hQ⟩⟩
  | @seq L P Q R C₁ C₂ E₁ E₂ E₂' hfirst hsecond ih₁ ih₂ =>
    obtain ⟨k₁, h₁⟩ := ih₁
    obtain ⟨k₂, h₂⟩ := ih₂
    refine ⟨k₁ + k₂, fun σ l hP => ?_⟩
    obtain ⟨n₁, τ, hrun₁, hn₁, hQ, hE₂⟩ := h₁ σ (l, E₂' σ) ⟨hP, rfl⟩
    obtain ⟨n₂, ρ, hrun₂, hn₂, hR⟩ := h₂ τ l hQ
    refine ⟨n₁ + n₂, ρ, .seq hrun₁ hrun₂, ?_, hR⟩
    calc n₁ + n₂ ≤ k₁ * E₁ σ + k₂ * E₂' σ :=
          Nat.add_le_add hn₁ (hn₂.trans (Nat.mul_le_mul_left _ hE₂))
      _ ≤ (k₁ + k₂) * (E₁ + E₂') σ := by
          simp only [Pi.add_apply]
          nlinarith [Nat.zero_le (k₁ * E₂' σ), Nat.zero_le (k₂ * E₁ σ)]
  | @ite L P Q ξ C₁ C₂ E hthen helse ih₁ ih₂ =>
    obtain ⟨k₁, h₁⟩ := ih₁
    obtain ⟨k₂, h₂⟩ := ih₂
    refine ⟨max k₁ k₂, fun σ l hP => ?_⟩
    cases hξ : ξ σ
    · obtain ⟨n, τ, hrun, hn, hQ⟩ := h₂ σ l ⟨hP, hξ⟩
      exact ⟨n, τ, .iteFalse (by simp only [hξ]) hrun,
        hn.trans (Nat.mul_le_mul_right _ (le_max_right _ _)), hQ⟩
    · obtain ⟨n, τ, hrun, hn, hQ⟩ := h₁ σ l ⟨hP, hξ⟩
      exact ⟨n, τ, .iteTrue (by simp only [hξ]) hrun,
        hn.trans (Nat.mul_le_mul_right _ (le_max_left _ _)), hQ⟩
  | @«while» L P ξ C E E' E₁ hbody hsucc hzero ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨k, fun σ l hP => ?_⟩
    obtain ⟨n, hP⟩ := hP
    induction n generalizing σ with
    | zero =>
      exact ⟨0, σ, .whileFalse (by simp only [(hzero σ l hP).1]), Nat.zero_le _, hP⟩
    | succ n ihn =>
      obtain ⟨hξ, hE⟩ := hsucc n σ l hP
      obtain ⟨m, τ, hrun, hm, hPτ, hEτ⟩ := hk σ (l, n, E' σ) ⟨hP, rfl⟩
      obtain ⟨m', ρ, hrun', hm', hP₀⟩ := ihn τ hPτ
      refine ⟨m + m', ρ, .whileTrue (by simp only [hξ]) hrun hrun', ?_, hP₀⟩
      calc m + m' ≤ k * E₁ σ + k * E' σ :=
            Nat.add_le_add hm (hm'.trans (Nat.mul_le_mul_left _ hEτ))
        _ = k * (E₁ σ + E' σ) := by ring
        _ ≤ k * E σ := Nat.mul_le_mul_left _ hE
  | @consequence L P P' Q Q' C E E' k hpre hderiv hpost ih =>
    obtain ⟨k', hk'⟩ := ih
    refine ⟨k' * k, fun σ l hP => ?_⟩
    obtain ⟨hP', hE'⟩ := hpre σ l hP
    obtain ⟨n, τ, hrun, hn, hQ'⟩ := hk' σ l hP'
    refine ⟨n, τ, hrun, ?_, hpost τ l hQ'⟩
    calc n ≤ k' * E' σ := hn
      _ ≤ k' * (k * E σ) := Nat.mul_le_mul_left _ hE'
      _ = k' * k * E σ := by ring

/-- Every derivable total-correctness property holds: from each state satisfying the
precondition, the program terminates in a state satisfying the postcondition. -/
theorem terminates_of_totalDerivable {L : Type*} {P Q : (Var → Val) → L → Prop}
    {C : ProbabilisticProgram Var Val} (h : TotalDerivable P C Q) :
    ∀ σ l, P σ l → ∃ n τ, TimedBigStep C σ n τ ∧ Q τ l := by
  induction h with
  | skip P => exact fun σ l hP => ⟨1, σ, .skip σ, hP⟩
  | assign x e Q => exact fun σ l hQ => ⟨1, _, .assign rfl, hQ⟩
  | seq hfirst hsecond ih₁ ih₂ =>
    intro σ l hP
    obtain ⟨n₁, τ, hrun₁, hQ⟩ := ih₁ σ l hP
    obtain ⟨n₂, ρ, hrun₂, hR⟩ := ih₂ τ l hQ
    exact ⟨n₁ + n₂, ρ, .seq hrun₁ hrun₂, hR⟩
  | @ite L P Q ξ C₁ C₂ hthen helse ih₁ ih₂ =>
    intro σ l hP
    cases hξ : ξ σ
    · obtain ⟨n, τ, hrun, hQ⟩ := ih₂ σ l ⟨hP, hξ⟩
      exact ⟨n, τ, .iteFalse (by simp only [hξ]) hrun, hQ⟩
    · obtain ⟨n, τ, hrun, hQ⟩ := ih₁ σ l ⟨hP, hξ⟩
      exact ⟨n, τ, .iteTrue (by simp only [hξ]) hrun, hQ⟩
  | @«while» L P ξ C hbody hsucc hzero ih =>
    rintro σ l ⟨n, hP⟩
    induction n generalizing σ with
    | zero => exact ⟨0, σ, .whileFalse (by simp only [hzero σ l hP]), hP⟩
    | succ n ihn =>
      obtain ⟨m, τ, hrun, hPτ⟩ := ih σ (l, n) hP
      obtain ⟨m', ρ, hrun', hP₀⟩ := ihn τ hPτ
      exact ⟨m + m', ρ, .whileTrue (by simp only [hsucc n σ l hP]) hrun hrun', hP₀⟩
  | consequence hpre hderiv hpost ih =>
    intro σ l hP
    obtain ⟨n, τ, hrun, hQ'⟩ := ih σ l (hpre σ l hP)
    exact ⟨n, τ, hrun, hpost τ l hQ'⟩

/-- A map that gives a point mass at every state is the point mass at the values of a map into
the values, as in the assignments and guards of the two calculi. -/
example {α β : Type*} (μ : α → PMF β) (h : ∀ a, ∃ b, μ a = PMF.pure b) :
    ∃ e : α → β, μ = fun a => PMF.pure (e a) := by
  obtain ⟨e, he⟩ := Classical.skolem.mp h
  exact ⟨e, funext he⟩

/-- Only deterministic programs occur in derivable correctness properties. -/
theorem isDeterministic_of_derivable {L : Type*} {P Q : (Var → Val) → L → Prop}
    {C : ProbabilisticProgram Var Val} {E : (Var → Val) → ℕ} (h : Derivable P C E Q) :
    C.IsDeterministic := by
  induction h with
  | skip => trivial
  | assign x e => exact fun σ => ⟨e σ, rfl⟩
  | seq _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | ite _ _ ih₁ ih₂ => exact ⟨fun _ => ⟨_, rfl⟩, ih₁, ih₂⟩
  | «while» _ _ _ ih => exact ⟨fun _ => ⟨_, rfl⟩, ih⟩
  | consequence _ _ _ _ ih => exact ih

/-- Only deterministic programs occur in derivable total-correctness properties. -/
theorem isDeterministic_of_totalDerivable {L : Type*} {P Q : (Var → Val) → L → Prop}
    {C : ProbabilisticProgram Var Val} (h : TotalDerivable P C Q) : C.IsDeterministic := by
  induction h with
  | skip => trivial
  | assign x e => exact fun σ => ⟨e σ, rfl⟩
  | seq _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | ite _ _ ih₁ ih₂ => exact ⟨fun _ => ⟨_, rfl⟩, ih₁, ih₂⟩
  | «while» _ _ _ ih => exact ⟨fun _ => ⟨_, rfl⟩, ih⟩
  | consequence _ _ _ ih => exact ih

end General

/-- The derived countdown property is valid, by the soundness check above. -/
example : Valid (L := Unit) (fun σ _ => ∃ n, σ () = n) countdown (fun σ => σ () + 1)
    (fun σ _ => σ () = 0) :=
  valid_of_derivable countdown_derivable

example : countdown.IsDeterministic :=
  isDeterministic_of_derivable countdown_derivable

example : Valid (L := ℕ) (fun σ l => σ () = l) (.assign () fun σ => PMF.pure (σ () + 1)) 1
    (fun σ l => σ () = l + 1) :=
  valid_of_derivable increment_derivable

example (σ : Unit → ℕ) : ∃ n τ, TimedBigStep countdown σ n τ ∧ τ () = 0 :=
  terminates_of_totalDerivable countdown_totalDerivable σ () ⟨_, rfl⟩

end Cslib.IMP.NielsonRunTimeCalculusTests
