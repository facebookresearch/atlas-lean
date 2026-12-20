/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Languages.IMP.BigStep
public import CSLibExt.Languages.IMP.Coincidence
public import Mathlib.Data.Set.Basic

/-!
# Auxiliary-variable erasure in parallel IMP

An auxiliary variable may occur only in an assignment whose target is itself auxiliary.
Apt and Olderog's deletion `S_A` removes those assignments, using `skip` where a statement
would otherwise be empty. Here `Program.erase` instead replaces each such assignment with
`skip` in place: it keeps both operands of every sequence, preserves all guards, and descends
into `await` bodies. For example, when only `x` is auxiliary, `x := 1; y := 2` erases to
`skip; y := 2` here, whereas deletion gives `y := 2`.

The erasure theorem identifies the criterion with absence of auxiliary variables from the
erased program. Erasure is also an idempotent projection and is the identity for an empty set
of auxiliaries.

We use IMP's natural-number variables and values. Binary parallel composition represents
finite compositions by trees and is allowed under other commands, including parallel
composition itself. The semantics result concerns just one atomic `await`, not interleavings,
a Hoare elimination rule, or termination of parallel programs.

## References

* Krzysztof R. Apt and Ernst-Rüdiger Olderog, *Fifty years of Hoare's logic*,
  Formal Aspects of Computing 31 (2019), 751–807,
  [DOI](https://doi.org/10.1007/s00165-019-00501-3), §8.1 of the
  [author version](https://arxiv.org/abs/1904.03917v1).
-/

public section

namespace Cslib.IMP.OwickiGries

/-- **Parallel IMP with atomic `await` bodies.** Skip, assignment, sequence and conditional
are available in both fragments. In `Program true` these are the only constructors. In
`Program false`, while loops, binary parallel composition and `await` are also available;
`await` takes a Boolean guard and a body of type `Program true`, which cannot contain
loops, parallel composition or further `await`s. Binary composition can be nested to
represent any nonempty finite collection of components (a singleton needs no composition). -/
inductive Program : Bool → Type where
  | skip {atomic : Bool} : Program atomic
  | assign {atomic : Bool} (name : Nat) (rhs : AExp) : Program atomic
  | seq {atomic : Bool} (first second : Program atomic) : Program atomic
  | ite {atomic : Bool} (guard : BExp) (yes no : Program atomic) : Program atomic
  | while (guard : BExp) (body : Program false) : Program false
  | await (guard : BExp) (body : Program true) : Program false
  | par (left right : Program false) : Program false

namespace Program

variable {atomic : Bool}

/-- **Occurrence in parallel IMP.** A variable occurs at an assignment target or in its
right-hand side, in a conditional, while or await guard, or in any subcommand. This is a
syntactic test, independent of which branches are taken or what the expressions evaluate to. -/
@[expose] def Occurs (x : Nat) : {atomic : Bool} → Program atomic → Prop
  | _, .skip => False
  | _, .assign y rhs => x = y ∨ rhs.Occurs x
  | _, .seq c d | _, .par c d => c.Occurs x ∨ d.Occurs x
  | _, .ite g c d => g.Occurs x ∨ c.Occurs x ∨ d.Occurs x
  | _, .while g c | _, .await g c => g.Occurs x ∨ c.Occurs x

/-- **Owicki–Gries auxiliary-variable criterion.** A set `A` is auxiliary for a program if its
variables occur only in assignments to targets in `A`. An assignment to a member of `A`
imposes no restriction on its right-hand side. Every other assignment's right-hand side
and every guard must have no occurrence of a variable from `A`; this applies recursively
through all branches, loops, await bodies and parallel components. -/
@[expose] def Auxiliary (A : Set Nat) : {atomic : Bool} → Program atomic → Prop
  | _, .skip => True
  | _, .assign x rhs => x ∈ A ∨ ∀ y ∈ A, ¬ rhs.Occurs y
  | _, .seq c d | _, .par c d => c.Auxiliary A ∧ d.Auxiliary A
  | _, .ite g c d => (∀ x ∈ A, ¬ g.Occurs x) ∧ c.Auxiliary A ∧ d.Auxiliary A
  | _, .while g c | _, .await g c => (∀ x ∈ A, ¬ g.Occurs x) ∧ c.Auxiliary A

/-- **Auxiliary-assignment erasure.** Given a set `A` with decidable membership, replace every
assignment whose target belongs to `A` by `skip`, leaving all other assignments and guards
unchanged, and recurse into every subcommand, including atomic await bodies. Unlike deletion
`S_A`, which uses `skip` only where a statement would otherwise be empty, this map keeps both
operands of every sequence. For example, if only `x` is auxiliary, `x := 1; y := 2` becomes
`skip; y := 2` rather than `y := 2`. The map is defined even when `A` is not auxiliary. -/
@[expose] def erase (A : Set Nat) [DecidablePred (· ∈ A)] :
    {atomic : Bool} → Program atomic → Program atomic
  | _, .skip => .skip
  | _, .assign x rhs => if x ∈ A then .skip else .assign x rhs
  | _, .seq c d => .seq (c.erase A) (d.erase A)
  | _, .ite g c d => .ite g (c.erase A) (d.erase A)
  | _, .while g c => .while g (c.erase A)
  | _, .await g c => .await g (c.erase A)
  | _, .par c d => .par (c.erase A) (d.erase A)

variable {A : Set Nat}

section

variable [DecidablePred (· ∈ A)]

/-- **Characterization of auxiliary variables by erasure.** The auxiliary criterion holds
exactly when the erased program has no read or write occurrence of any variable in `A`. -/
theorem auxiliary_iff_no_occurs_erase (c : Program atomic) :
    c.Auxiliary A ↔ ∀ x ∈ A, ¬ (c.erase A).Occurs x := by
  induction c with
  | assign x rhs =>
    by_cases hx : x ∈ A
    · simp [Auxiliary, erase, hx, Occurs]
    · simp only [Auxiliary, erase, hx, false_or, ite_false, Occurs, not_or]
      exact ⟨fun h y hy => ⟨fun he => hx (he ▸ hy), h y hy⟩, fun h y hy => (h y hy).2⟩
  | skip => simp [Auxiliary, erase, Occurs]
  | seq c d hc hd | par c d hc hd =>
    simp only [Auxiliary, erase, Occurs, not_or, forall_and, hc, hd]
  | ite g c d hc hd =>
    simp only [Auxiliary, erase, Occurs, not_or, forall_and, hc, hd]
  | «while» g c hc | await g c hc =>
    simp only [Auxiliary, erase, Occurs, not_or, forall_and, hc]

@[simp] theorem erase_idem (c : Program atomic) : (c.erase A).erase A = c.erase A := by
  induction c with
  | assign x rhs => by_cases hx : x ∈ A <;> simp [erase, hx]
  | skip => rfl
  | seq c d hc hd | ite _ c d hc hd | par c d hc hd => simp [erase, hc, hd]
  | «while» _ c hc | await _ c hc => simp [erase, hc]

-- Erasing preserves and reflects the criterion for the same set.
@[simp] theorem auxiliary_erase_iff (c : Program atomic) :
    (c.erase A).Auxiliary A ↔ c.Auxiliary A := by
  simp only [auxiliary_iff_no_occurs_erase, erase_idem]

end

-- The empty set is the identity case of erasure, independently of the membership decider.
@[simp] theorem erase_empty [DecidablePred (· ∈ (∅ : Set Nat))] (c : Program atomic) :
    c.erase ∅ = c := by
  induction c with
  | assign x rhs => simp [erase]
  | skip => rfl
  | seq c d hc hd | ite _ c d hc hd | par c d hc hd => simp [erase, hc, hd]
  | «while» _ c hc | await _ c hc => simp [erase, hc]

private def toCmdOf : {atomic : Bool} → Program atomic → atomic = true → Cmd
  | _, .skip, _ => .skip
  | _, .assign x rhs, _ => .assign x rhs
  | _, .seq c d, h => .seq (toCmdOf c h) (toCmdOf d h)
  | _, .ite g c d, h => .ite g (toCmdOf c h) (toCmdOf d h)
  | _, .while _ _, h | _, .await _ _, h | _, .par _ _, h => nomatch h

/-- **Sequential IMP translation of an atomic body.** Map `skip` to sequential IMP's `skip`
and an assignment to the same target and right-hand side. Map a sequence to the sequence
of the translated operands and a conditional to the conditional with the same guard and
the translated branches. `BigStep` on the result executes the body without interleaving. -/
def toCmd (c : Program true) : Cmd := toCmdOf c rfl

@[simp] theorem toCmd_skip : (skip (atomic := true)).toCmd = .skip := by rfl

@[simp] theorem toCmd_assign (x : Nat) (rhs : AExp) :
    (assign (atomic := true) x rhs).toCmd = .assign x rhs := by rfl

@[simp] theorem toCmd_seq (c d : Program true) : (c.seq d).toCmd = .seq c.toCmd d.toCmd := by rfl

@[simp] theorem toCmd_ite (g : BExp) (c d : Program true) :
    (ite g c d).toCmd = .ite g c.toCmd d.toCmd := by rfl

private theorem atomic_erase_runs [DecidablePred (· ∈ A)] (c : Program true)
    (h : c.Auxiliary A) {s t : State} (hst : ∀ x ∉ A, s x = t x) :
    ∃ u v, BigStep c.toCmd s u ∧ BigStep (c.erase A).toCmd t v ∧ ∀ x ∉ A, u x = v x := by
  match c with
  | .skip =>
    simp only [toCmd, erase]
    exact ⟨s, t, .skip _, .skip _, hst⟩
  | .assign y rhs =>
    by_cases hy : y ∈ A
    · simp only [erase, hy, ite_true, toCmd]
      refine ⟨_, t, .assign s y rhs, .skip _, fun x hx => ?_⟩
      have hxy : x ≠ y := fun hxy => hx (hxy.symm ▸ hy)
      simpa only [Function.update_of_ne hxy] using hst x hx
    · have hrhs := h.resolve_left hy
      have he := (eval_coincidence s t).1 rhs (fun x hx => hst x (fun hA => hrhs x hA hx))
      simp only [erase, hy, ite_false, toCmd]
      refine ⟨_, _, .assign s y rhs, .assign t y rhs, fun x hx => ?_⟩
      by_cases hxy : x = y
      · subst x
        simpa only [Function.update_self] using he
      · simpa only [Function.update_of_ne hxy] using hst x hx
  | .seq c d =>
    obtain ⟨u, v, hc, hc', huv⟩ := atomic_erase_runs c h.1 hst
    obtain ⟨u', v', hd, hd', huv'⟩ := atomic_erase_runs d h.2 huv
    simp only [erase, toCmd]
    exact ⟨u', v', .seq hc hd, .seq hc' hd', huv'⟩
  | .ite g c d =>
    have he := (eval_coincidence s t).2 g (fun x hx => hst x (fun hA => h.1 x hA hx))
    simp only [erase, toCmd]
    cases hs : g.eval s with
    | false =>
      obtain ⟨u, v, hd, hd', huv⟩ := atomic_erase_runs d h.2.2 hst
      exact ⟨u, v, .iteFalse hs hd, .iteFalse (he.symm.trans hs) hd', huv⟩
    | true =>
      obtain ⟨u, v, hc, hc', huv⟩ := atomic_erase_runs c h.2.1 hst
      exact ⟨u, v, .iteTrue hs hc, .iteTrue (he.symm.trans hs) hc', huv⟩

/-- **Visible outcomes of one `await` after auxiliary erasure.** Suppose `A` is auxiliary for
`await g c` and the two initial states `s` and `t` agree outside `A`. For any observation `o`,
`await g c` can run from `s` and finish in a state agreeing with `o` outside `A` if and only if
the erased await can do so from `t`. In either program a false guard gives no step; a true guard
runs the whole loop-free body as a single, uninterrupted `BigStep` execution. -/
theorem await_erase_iff [DecidablePred (· ∈ A)] {g : BExp} {c : Program true}
    (h : (Program.await g c).Auxiliary A) {s t o : State} (hst : ∀ x ∉ A, s x = t x) :
    (g.eval s = true ∧ ∃ u, BigStep c.toCmd s u ∧ ∀ x ∉ A, u x = o x) ↔
    (g.eval t = true ∧ ∃ v, BigStep (c.erase A).toCmd t v ∧ ∀ x ∉ A, v x = o x) := by
  have he := (eval_coincidence s t).2 g (fun x hx => hst x (fun hA => h.1 x hA hx))
  obtain ⟨u, v, hu, hv, huv⟩ := atomic_erase_runs c h.2 hst
  constructor
  · rintro ⟨hg, u', hu', ho⟩
    have := BigStep.deterministic hu' hu
    subst u'
    exact ⟨he.symm.trans hg, v, hv, fun x hx => (huv x hx).symm.trans (ho x hx)⟩
  · rintro ⟨hg, v', hv', ho⟩
    have := BigStep.deterministic hv' hv
    subst v'
    exact ⟨he.trans hg, u, hu, fun x hx => (huv x hx).trans (ho x hx)⟩

end Program

end Cslib.IMP.OwickiGries
