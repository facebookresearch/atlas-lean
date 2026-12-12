/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.PNat.Defs
public import Mathlib.Logic.Relation

/-!
# The Krivine machine and weak-head reduction

Krivine's call-by-name machine groups consecutive binders into one abstraction. A variable
records how many blocks to pass over and which argument of the selected block to use. A
closure holds an arbitrary term and the environment it was captured in. The stack holds
unevaluated argument closures, with the next argument first.

Decoding replaces free variables by the recursively decoded closures found in the environment,
using a fixed dummy constant on a miss. It preserves references to syntactically bound blocks,
even malformed slots. Grouped weak-head contraction replaces a malformed slot of the block
being eliminated by the same dummy constant. The machine itself stops on failed lookup.

`step_simulation` is the forward simulation of Theorem 3: pushing an argument and looking up a
variable leave the decoded state exactly unchanged, and consuming an abstraction's arguments
performs one grouped weak-head contraction. `trace_simulation` extends this to finite traces.

## Source and representation

We follow Krivine [Kri07, §2, author PDF pp. 5–8]. Slots are zero-based here, rather than
one-based. Positive arities are enforced by the syntax. The raw syntax also allows adjacent
abstraction blocks; these remain separate, with no regrouping in the theorem. A term is closed
if it has no free *variables*, regardless of constants or the validity of bound slots. The
reduction rule takes closed arguments, so inserting them under inner binders cannot capture a
variable. The decoding proof establishes this premise for every stack closure. The result
covers all machine states in this representation, not just states reached from compiled terms.
No compilation, converse simulation, or termination reflection is asserted.

## References

* [Kri07] J.-L. Krivine, [*A call-by-name lambda-calculus machine*](https://www.irif.fr/~krivine/articles/lazymach.pdf),
  Higher-Order and Symbolic Computation 20(3), 199–207, 2007, §2, Theorem 3.
-/

public section

namespace Cslib.Languages.LambdaCalculus.Krivine

/-- Grouped de Bruijn terms for the call-by-name Krivine machine: variables, named inert
constants, a distinct fixed dummy constant, positive-arity abstraction blocks, and applications.
A variable's depth counts the enclosing blocks it skips, and its zero-based slot selects a
binder of the block it reaches. Adjacent abstraction blocks remain separate. -/
inductive Term where
  /-- Pass over `depth` enclosing blocks, starting at the innermost, and select
  the zero-based `slot` of the block reached. -/
  | var (depth slot : ℕ)
  /-- An ordinary inert constant. -/
  | const (name : String)
  /-- The fixed dummy constant, distinct from ordinary constants. -/
  | dummy
  /-- Bind `arity` arguments in one block; the first argument has slot zero. -/
  | lam (arity : ℕ+) (body : Term)
  /-- Apply a function term to an argument term. -/
  | app (fn arg : Term)

/-- Every variable in a term refers to a block in scope, starting with `cutoff` enclosing
blocks. Slot bounds do not affect scope: a bad slot in an eliminated block denotes the dummy. -/
@[expose] def Term.Scoped (cutoff : ℕ) : Term → Prop
  | .var depth _ => depth < cutoff
  | .const _ | .dummy => True
  | .lam _ t => t.Scoped (cutoff + 1)
  | .app t u => t.Scoped cutoff ∧ u.Scoped cutoff

/-- A grouped term is closed if it has no free variable occurrences. -/
@[expose] def Term.Closed (t : Term) : Prop := t.Scoped 0

private theorem scoped_mono (t : Term) {k l : ℕ} (hkl : k ≤ l)
    (h : t.Scoped k) : t.Scoped l := by
  induction t generalizing k l with
  | var depth slot => exact Nat.lt_of_lt_of_le h hkl
  | const a => trivial
  | dummy => trivial
  | lam n t ih => exact ih (Nat.succ_le_succ hkl) h
  | app t u iht ihu => exact ⟨iht hkl h.1, ihu hkl h.2⟩

/-- Apply `args` in order to `t`, associating to the left. -/
@[expose] def Term.applyArgs (t : Term) (args : List Term) : Term := args.foldl .app t

/-- Eliminate the block `cutoff` blocks out, using `args` in slot order. Inner references
are unchanged, a missing slot of the eliminated block becomes the dummy constant, and
references further out lose one level. The arguments must be closed for this operation to be
capture-avoiding; `HeadStep` enforces that premise. -/
@[expose] def Term.eliminate (args : List Term) (cutoff : ℕ) : Term → Term
  | .var depth slot =>
    if depth < cutoff then .var depth slot
    else if depth = cutoff then args[slot]?.getD .dummy
    else .var (depth - 1) slot
  | .const a => .const a
  | .dummy => .dummy
  | .lam n t => .lam n (t.eliminate args (cutoff + 1))
  | .app t u => .app (t.eliminate args cutoff) (u.eliminate args cutoff)

/-- A grouped weak-head contraction with closed arguments in the consumed prefix. Contract the
head block only when its full arity is supplied, without reducing any argument or going under
a lambda; any surplus arguments are reapplied unchanged. -/
inductive HeadStep : Term → Term → Prop
  /-- Eliminate one head lambda block with its exact argument prefix. -/
  | beta {n : ℕ+} {t : Term} {args rest : List Term}
      (hlen : args.length = (n : ℕ)) (hclosed : ∀ a ∈ args, a.Closed) :
      HeadStep ((Term.lam n t).applyArgs (args ++ rest))
        ((t.eliminate args 0).applyArgs rest)

mutual

/-- A Krivine closure captures an arbitrary term together with its environment. -/
inductive Closure where
  /-- Capture a term with the environment in which it is to be evaluated. -/
  | mk (term : Term) (env : Env)

/-- A Krivine environment is a chain of frames, each containing closures in slot order. -/
inductive Env where
  /-- The empty environment, with no frame. -/
  | empty
  /-- Extend the parent environment with one frame. -/
  | frame (parent : Env) (args : List Closure)

end

/-- Follow `depth` parent links and fetch the zero-based `slot`, if present. -/
@[expose] def Env.lookup (depth slot : ℕ) : Env → Option Closure
  | .empty => none
  | .frame parent args =>
    match depth with
    | 0 => args[slot]?
    | d + 1 => parent.lookup d slot

/-- A Krivine machine state: the current term, its environment, and the argument stack
with the next argument first. -/
structure State where
  term : Term
  env : Env
  stack : List Closure

/-- One step of the grouped Krivine machine.

* An application continues with its function in the same environment and pushes the
  unevaluated argument together with the current environment onto the stack.
* An abstraction block of arity `n` with at least `n` stack entries continues with its body.
  The first `n` closures, in stack order, form a new frame with the old environment as
  parent. The remaining stack suffix is unchanged.
* A variable follows its depth's parent links and selects its slot. On a successful lookup,
  the machine continues with the selected closure's term and captured environment, leaving
  the stack unchanged.

Constants (including the dummy), abstraction blocks with too few arguments, and failed
variable lookups have no transition. -/
inductive Step : State → State → Prop
  /-- Push an unevaluated argument closure in the current environment. -/
  | app {t u : Term} {e : Env} {s : List Closure} :
      Step ⟨.app t u, e, s⟩ ⟨t, e, .mk u e :: s⟩
  /-- Consume exactly the arity of this block to form one environment frame. -/
  | lam {n : ℕ+} {t : Term} {e : Env} {s : List Closure} (h : (n : ℕ) ≤ s.length) :
      Step ⟨.lam n t, e, s⟩ ⟨t, .frame e (s.take n), s.drop n⟩
  /-- Continue with the selected closure's term and captured environment. -/
  | var {d i : ℕ} {t : Term} {e captured : Env} {s : List Closure}
      (h : e.lookup d i = some (.mk t captured)) : Step ⟨.var d i, e, s⟩ ⟨t, captured, s⟩

/-- The Krivine machine has at most one successor from any state. -/
theorem step_deterministic {s s₁ s₂ : State} (h₁ : Step s s₁) (h₂ : Step s s₂) :
    s₁ = s₂ := by
  cases h₁ <;> cases h₂ <;> simp_all

/-- Replace free references beyond `cutoff` using a resolver indexed relative to the cutoff. -/
private def closeWith (resolve : ℕ → ℕ → Term) (cutoff : ℕ) : Term → Term
  | .var depth slot => if depth < cutoff then .var depth slot else resolve (depth - cutoff) slot
  | .const a => .const a
  | .dummy => .dummy
  | .lam n t => .lam n (closeWith resolve (cutoff + 1) t)
  | .app t u => .app (closeWith resolve cutoff t) (closeWith resolve cutoff u)

mutual

/-- Decode a closure by recursively substituting the captured environment's values for its
term's free variables, using the dummy constant when a lookup would fail. -/
def Closure.decode : Closure → Term
  | .mk t e => closeWith (resolve e) 0 t
termination_by structural c => c

private def resolve : Env → ℕ → ℕ → Term
  | .empty, _, _ => .dummy
  | .frame _ args, 0, slot => resolveSlot args slot
  | .frame parent _, depth + 1, slot => resolve parent depth slot
termination_by structural e => e

private def resolveSlot : List Closure → ℕ → Term
  | [], _ => .dummy
  | c :: _, 0 => c.decode
  | _ :: cs, i + 1 => resolveSlot cs i
termination_by structural cs => cs

end

/-- Decode a term in an environment. Preserve a variable of depth `d` if `d < cutoff`;
otherwise take the value of the closure at depth `d - cutoff` and the variable's slot, or the
dummy constant if lookup fails. Each abstraction increases the cutoff by one; the default
cutoff `0` starts with no enclosing blocks in scope. -/
def Env.decode (e : Env) (t : Term) (cutoff : ℕ := 0) : Term :=
  closeWith (resolve e) cutoff t

/-- Decode a machine state by applying the value of its current closure to the decoded stack
in order, with the top of the stack as the first argument. -/
@[expose] def State.decode (s : State) : Term :=
  (s.env.decode s.term).applyArgs (s.stack.map Closure.decode)

private theorem resolveSlot_eq (args : List Closure) (i : ℕ) :
    resolveSlot args i = (args[i]?.map Closure.decode).getD .dummy := by
  induction args generalizing i with
  | nil => simp [resolveSlot]
  | cons c cs ih => cases i <;> simp [resolveSlot, ih]

private theorem resolve_eq_lookup (e : Env) (depth slot : ℕ) :
    resolve e depth slot = ((e.lookup depth slot).map Closure.decode).getD .dummy := by
  induction depth generalizing e with
  | zero => cases e <;> simp [resolve, Env.lookup, resolveSlot_eq]
  | succ depth ih => cases e <;> simp [resolve, Env.lookup, ih]

-- Public computation rules for the decoder. Plain imports can use `simp` with these
-- equations without unfolding the private structural traversal or frame resolver.
@[simp] theorem Closure.decode_mk (t : Term) (e : Env) :
    (Closure.mk t e).decode = e.decode t := by
  rfl

@[simp] theorem Env.decode_var (e : Env) (d i k : ℕ) :
    e.decode (.var d i) k =
      if d < k then .var d i else ((e.lookup (d - k) i).map Closure.decode).getD .dummy := by
  simp only [Env.decode, closeWith, resolve_eq_lookup]

@[simp] theorem Env.decode_const (e : Env) (a : String) (k : ℕ) :
    e.decode (.const a) k = .const a := by
  rfl

@[simp] theorem Env.decode_dummy (e : Env) (k : ℕ) :
    e.decode .dummy k = .dummy := by
  rfl

@[simp] theorem Env.decode_lam (e : Env) (n : ℕ+) (t : Term) (k : ℕ) :
    e.decode (.lam n t) k = .lam n (e.decode t (k + 1)) := by
  rfl

@[simp] theorem Env.decode_app (e : Env) (t u : Term) (k : ℕ) :
    e.decode (.app t u) k = .app (e.decode t k) (e.decode u k) := by
  rfl

private theorem closeWith_scoped (resolve : ℕ → ℕ → Term)
    (hresolve : ∀ d i, (resolve d i).Closed) (t : Term) (cutoff : ℕ) :
    (closeWith resolve cutoff t).Scoped cutoff := by
  induction t generalizing cutoff with
  | var depth slot =>
    by_cases h : depth < cutoff
    · simp [closeWith, h, Term.Scoped]
    · simpa [closeWith, h] using scoped_mono _ (Nat.zero_le cutoff) (hresolve _ slot)
  | const a => trivial
  | dummy => trivial
  | lam n t ih => exact ih (cutoff + 1)
  | app t u iht ihu => exact ⟨iht cutoff, ihu cutoff⟩

mutual

private theorem decode_closed_aux : ∀ c : Closure, c.decode.Closed
  | .mk t e => by
    rw [Closure.decode]
    exact closeWith_scoped (resolve e) (resolve_closed e) t 0
termination_by structural c => c

private theorem resolve_closed : ∀ (e : Env) (depth slot : ℕ), (resolve e depth slot).Closed
  | .empty, depth, slot => by rw [resolve]; trivial
  | .frame _ args, 0, slot => by rw [resolve]; exact resolveSlot_closed args slot
  | .frame parent _, depth + 1, slot => by rw [resolve]; exact resolve_closed parent depth slot
termination_by structural e => e

private theorem resolveSlot_closed : ∀ (args : List Closure) (slot : ℕ),
    (resolveSlot args slot).Closed
  | [], slot => by rw [resolveSlot]; trivial
  | c :: _, 0 => by rw [resolveSlot]; exact decode_closed_aux c
  | _ :: cs, i + 1 => by rw [resolveSlot]; exact resolveSlot_closed cs i
termination_by structural args => args

end

/-- Every closure decodes to a closed term, even if it contains unresolved references
or malformed slots. Being closed means only that no variable is free. -/
theorem Closure.decode_closed (c : Closure) : c.decode.Closed := decode_closed_aux c

private theorem eliminate_of_scoped (args : List Term) (t : Term) (cutoff : ℕ)
    (h : t.Scoped cutoff) : t.eliminate args cutoff = t := by
  induction t generalizing cutoff with
  | var depth slot => exact ite_eq_left h
  | const a => rfl
  | dummy => rfl
  | lam n t ih => simp only [Term.eliminate, ih (cutoff + 1) h]
  | app t u iht ihu => simp only [Term.eliminate, iht cutoff h.1, ihu cutoff h.2]

private def withFrame (resolve : ℕ → ℕ → Term) (args : List Term) : ℕ → ℕ → Term
  | 0, slot => args[slot]?.getD .dummy
  | depth + 1, slot => resolve depth slot

-- Inner references are preserved by both operations. The selected block is supplied by
-- `args`. Further-out references were already replaced by closed terms, so elimination
-- leaves those replacements alone.
private theorem eliminate_closeWith (resolve : ℕ → ℕ → Term)
    (hresolve : ∀ d i, (resolve d i).Closed) (args : List Term) (t : Term) (cutoff : ℕ) :
    (closeWith resolve (cutoff + 1) t).eliminate args cutoff =
      closeWith (withFrame resolve args) cutoff t := by
  induction t generalizing cutoff with
  | var depth slot =>
    rcases lt_trichotomy depth cutoff with h | h | h
    · have h' : depth < cutoff + 1 := by omega
      simp [closeWith, Term.eliminate, h, h']
    · subst depth
      simp [closeWith, Term.eliminate, withFrame]
    · have h' : ¬ depth < cutoff + 1 := by omega
      have h'' : ¬ depth < cutoff := by omega
      have hsub : depth - cutoff = (depth - (cutoff + 1)) + 1 := by omega
      simp only [closeWith, h', h'', ite_false, hsub, withFrame]
      exact eliminate_of_scoped _ _ _ (scoped_mono _ (Nat.zero_le _) (hresolve _ _))
  | const a => rfl
  | dummy => rfl
  | lam n t ih => simp only [closeWith, Term.eliminate, ih (cutoff + 1)]
  | app t u iht ihu => simp only [closeWith, Term.eliminate, iht cutoff, ihu cutoff]

private theorem resolve_frame (e : Env) (args : List Closure) :
    resolve (.frame e args) = withFrame (resolve e) (args.map Closure.decode) := by
  funext depth slot
  cases depth with
  | zero => simp [resolve, resolveSlot_eq, withFrame]
  | succ depth => rw [resolve, withFrame]

/-- Pushing an application argument does not change the decoded term. -/
theorem decode_app (t u : Term) (e : Env) (s : List Closure) :
    State.decode ⟨.app t u, e, s⟩ = State.decode ⟨t, e, .mk u e :: s⟩ := by
  rfl

/-- Looking up a variable leaves the decoded term unchanged: the decoded variable is exactly
the value of the selected closure, including that closure's captured environment. -/
theorem decode_var {e captured : Env} {d i : ℕ} {t : Term} (s : List Closure)
    (h : e.lookup d i = some (.mk t captured)) :
    State.decode ⟨.var d i, e, s⟩ = State.decode ⟨t, captured, s⟩ := by
  have hdecode : e.decode (.var d i) = (Closure.mk t captured).decode := by
    simp [h]
  exact congrArg (fun t => t.applyArgs (s.map Closure.decode)) hdecode

/-- Consuming a block's full arity simulates one grouped weak-head contraction, with every
surplus stack argument retained in order. -/
theorem decode_lam (n : ℕ+) (t : Term) (e : Env) (s : List Closure) (h : (n : ℕ) ≤ s.length) :
    HeadStep (State.decode ⟨.lam n t, e, s⟩)
      (State.decode ⟨t, .frame e (s.take n), s.drop n⟩) := by
  let args := (s.take n).map Closure.decode
  let rest := (s.drop n).map Closure.decode
  have hlen : args.length = (n : ℕ) := by simp [args, Nat.min_eq_left h]
  have hclosed : ∀ a ∈ args, Term.Closed a := by
    intro a ha
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp ha
    exact c.decode_closed
  have hsource :
      State.decode ⟨.lam n t, e, s⟩ = (Term.lam n (closeWith (resolve e) 1 t)).applyArgs
        (args ++ rest) := by
    change (Term.lam n (closeWith (resolve e) 1 t)).applyArgs (s.map Closure.decode) = _
    simp [args, rest]
  have htarget : State.decode ⟨t, .frame e (s.take n), s.drop n⟩ =
      ((closeWith (resolve e) 1 t).eliminate args 0).applyArgs rest := by
    change (closeWith (resolve (.frame e (s.take n))) 0 t).applyArgs rest = _
    rw [eliminate_closeWith (resolve e) (resolve_closed e), resolve_frame]
  rw [hsource, htarget]
  exact .beta hlen hclosed

/-- Krivine's Theorem 3, in its zero-or-one-step form: each machine transition preserves
its decoded term or induces one grouped weak-head contraction. -/
theorem step_simulation {s s' : State} (h : Step s s') :
    s.decode = s'.decode ∨ HeadStep s.decode s'.decode := by
  cases h with
  | app => exact Or.inl (decode_app _ _ _ _)
  | var h => exact Or.inl (decode_var _ h)
  | lam h => exact Or.inr (decode_lam _ _ _ _ h)

/-- Every finite Krivine machine trace projects to zero or more grouped weak-head
contractions between the decoded endpoints. -/
theorem trace_simulation {s s' : State} (h : Relation.ReflTransGen Step s s') :
    Relation.ReflTransGen HeadStep s.decode s'.decode := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    rcases step_simulation hstep with heq | hhead
    · simpa only [← heq] using ih
    · exact ih.tail hhead

end Cslib.Languages.LambdaCalculus.Krivine
