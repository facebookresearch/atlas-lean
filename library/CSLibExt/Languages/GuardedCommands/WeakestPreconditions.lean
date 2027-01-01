/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.GuardedCommands
public import Mathlib.Logic.Function.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite

/-!
# Weakest preconditions of guarded commands

We use the execution tree of a statement list, not just its possible final states. A Boolean
predicate $P$ is represented by its truth condition $P(s) = \mathrm{true}$, and conversely each
proposition on states has a classical Boolean characteristic function. Basic statements have a
finite list of possible next states at each state, a singleton for skip and assignment. This lets
us take a common bound on the number of outer selections across the branches of a properly
terminating repetition. Neither the state space nor the set of basic statements need be finite.

The clauses and four predicate-transformer laws are proved here from the operational rules.
The formulation follows the page *Weakest preconditions of guarded commands*, which credits
E. W. Dijkstra, *Guarded commands, nondeterminacy and formal derivation of programs*,
Communications of the ACM 18(8), 453–457 (1975), EWD472, §§3.1–3.3 (not read; unverified).
-/

@[expose] public section

namespace Cslib.Languages.GuardedCommands

variable {Basic Guard State : Type*}
variable (eval : Guard → State → Bool) (exec : Basic → State → List State)

/-- Proper termination with postcondition $R$ for a list of guarded statements, given a Boolean
interpretation of guards and a finite list of outcomes for each basic statement at each state.
An empty list must satisfy $R$ now. Otherwise the first statement must have a running successor,
and every such step must lead to proper termination with $R$ after the pending tail is appended.
This inductive condition rules out infinite runs; a stuck primitive or an aborting alternative
has no running successor. -/
inductive AllRuns (R : State → Prop) : List (Stmt Basic Guard) → State → Prop where
  | nil {s} (post : R s) : AllRuns R [] s
  | cons {x p s}
      (live : ∃ q t, Step eval (fun b u v => v ∈ exec b u) (.run [x] s) (.run q t))
      (next : ∀ q t, Step eval (fun b u v => v ∈ exec b u) (.run [x] s) (.run q t) →
        AllRuns R (q ++ p) t) : AllRuns R (x :: p) s

/-- **Weakest preconditions of guarded commands.** Given a Boolean guard evaluator and a finite
list of outcomes for each basic statement at each state, $\mathrm{wp}(S,R)$ holds at precisely
those initial states from which every execution of the statement list $S$ terminates normally
in a state satisfying $R$. A single statement is a singleton list. Predicates are given by their
truth conditions, so taking $R$ constantly true asks only for proper termination.

Source: E. W. Dijkstra, *Guarded commands, nondeterminacy and formal derivation of programs*,
Communications of the ACM 18(8), 453–457 (1975), author's manuscript EWD472, §§3.1–3.3
(not read; unverified). -/
def wp (S : List (Stmt Basic Guard)) (R : State → Prop) (s : State) : Prop :=
  AllRuns eval exec R S s

/-- For a Boolean guard evaluator, finite lists of basic outcomes and an integer-valued state
function $t$, the weakest precondition for the statement list $S$ to terminate properly on every
run with $t$ at least one less than its initial value.

Source: E. W. Dijkstra, *Guarded commands, nondeterminacy and formal derivation of programs*,
EWD472, §§3.1–3.3 (not read; unverified). -/
def wdec (S : List (Stmt Basic Guard)) (t : State → ℤ) (s : State) : Prop :=
  wp eval exec S (fun u => t u ≤ t s - 1) s

variable {eval exec} {S : List (Stmt Basic Guard)} {P Q R : State → Prop} {s : State}

private theorem wp_nil : wp eval exec [] R s ↔ R s :=
  ⟨fun h => by cases h; assumption, .nil⟩

/-- For any guarded statement list with Boolean guards and finitely many outcomes per basic
step, a pointwise implication $P \Rightarrow Q$ between postconditions also holds between
their weakest preconditions at every initial state. -/
theorem wp_mono (imp : ∀ u, P u → Q u) (h : wp eval exec S P s) : wp eval exec S Q s := by
  induction h with
  | nil hp => exact .nil (imp _ hp)
  | cons live _ ih => exact .cons live ih

/-- No guarded statement list with Boolean guards and finite lists of basic outcomes can
guarantee proper termination with a false postcondition, at any initial state. -/
theorem wp_false : ¬ wp eval exec S (fun _ => False) s := by
  intro h
  induction h with
  | nil hp => exact hp
  | cons live _ ih => obtain ⟨q, t, h⟩ := live; exact ih q t h

/-- For any guarded statement list with Boolean guards and finite lists of basic outcomes, at
each state the weakest precondition for a conjunction of two postconditions holds exactly when
both weakest preconditions hold. -/
theorem wp_and :
    wp eval exec S (fun u => P u ∧ Q u) s ↔ wp eval exec S P s ∧ wp eval exec S Q s := by
  refine ⟨fun h => ⟨wp_mono (fun _ h => h.1) h, wp_mono (fun _ h => h.2) h⟩, ?_⟩
  rintro ⟨hp, hq⟩
  induction hp with
  | nil hp => exact .nil ⟨hp, wp_nil.mp hq⟩
  | cons live _ ih =>
    cases hq with
    | cons _ next => exact .cons live fun q t step => ih q t step (next q t step)

/-- For any guarded statement list with Boolean guards and finite lists of basic outcomes,
if either of two weakest preconditions holds at a state, so does the weakest precondition for
the disjunction of their postconditions. -/
theorem wp_or (h : wp eval exec S P s ∨ wp eval exec S Q s) :
    wp eval exec S (fun u => P u ∨ Q u) s :=
  h.elim (wp_mono fun _ => Or.inl) (wp_mono fun _ => Or.inr)

/-- With Boolean guards and finite lists of basic outcomes, a sequence of two statement lists
guarantees proper termination with postcondition $R$ from a state exactly when the first list
guarantees proper termination there with the second list's weakest precondition for $R$. -/
theorem wp_append {T : List (Stmt Basic Guard)} :
    wp eval exec (S ++ T) R s ↔ wp eval exec S (wp eval exec T R) s := by
  constructor
  · intro h
    generalize he : S ++ T = L at h
    induction h generalizing S with
    | nil post =>
      cases S with
      | nil => simp only [List.nil_append] at he; subst T; exact .nil (.nil post)
      | cons => contradiction
    | cons live next ih =>
      cases S with
      | nil => simp only [List.nil_append] at he; subst T; exact .nil (.cons live next)
      | cons x p =>
        simp only [List.cons_append, List.cons.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact .cons live fun q t step => ih q t step (List.append_assoc q p T)
  · intro h
    induction h with
    | nil post => exact post
    | cons live _ ih =>
      exact .cons live fun q t step => by simpa only [List.append_assoc] using! ih q t step

/-- With Boolean guards and finite lists of basic outcomes, a single primitive guarantees $R$
from a state exactly when its outcome list there is nonempty and every member satisfies $R$. -/
theorem wp_basic {b : Basic} : wp eval exec [.basic b] R s ↔
    (∃ t, t ∈ exec b s) ∧ ∀ t ∈ exec b s, R t := by
  constructor
  · intro h
    cases h with
    | cons live next =>
      obtain ⟨q, t, u, hu, _⟩ := live
      exact ⟨⟨u, hu⟩, fun v hv => wp_nil.mp (next [] v ⟨v, hv, rfl⟩)⟩
  · rintro ⟨⟨u, hu⟩, all⟩
    refine .cons ⟨[], u, u, hu, rfl⟩ ?_
    rintro q t ⟨v, hv, eq⟩
    cases eq
    exact .nil (all _ hv)

/-- For any Boolean guard evaluator and postcondition, skip, represented by the identity state
update among deterministic updates, leaves that postcondition unchanged. -/
theorem wp_skip : wp eval (fun (f : State → State) u => [f u]) [.basic id] R = R := by
  funext u
  simp [wp_basic]

open scoped Classical in
/-- On stores assigning values to variables, with any Boolean guard evaluator, an assignment to
$x$ of the value of a total expression $E$ is a deterministic update. Its weakest precondition
for $R$ is $R$ evaluated in the store with just $x$ replaced by $E$ evaluated in the old store. -/
theorem wp_assign {Var Value : Type*} (g : Guard → (Var → Value) → Bool) (x : Var)
    (E : (Var → Value) → Value) (post : (Var → Value) → Prop) :
    wp g (fun (f : (Var → Value) → Var → Value) u => [f u])
      [.basic (fun u => Function.update u x (E u))] post =
      fun u => post (Function.update u x (E u)) := by
  funext u
  simp [wp_basic]

variable {a : Arm Guard (Stmt Basic Guard)} {as : List (Arm Guard (Stmt Basic Guard))}

/-- For a nonempty finite list of guarded arms with Boolean guard evaluation and finite lists
of basic outcomes, the alternative guarantees proper termination with $R$ from a state exactly
when some guard holds there and every enabled arm's body guarantees it from that state. -/
theorem wp_alternative : wp eval exec [.alternative a as] R s ↔
    (∃ b ∈ a :: as, eval b.guard s = true) ∧
    ∀ b ∈ a :: as, eval b.guard s = true → wp eval exec (b.head :: b.tail) R s := by
  constructor
  · intro h
    cases h with
    | cons live next =>
      obtain ⟨q, t, step⟩ := live
      rcases step with (⟨eq, _⟩ | ⟨b, mem, on, _⟩)
      · contradiction
      refine ⟨⟨b, mem, on⟩, fun c hc h => ?_⟩
      simpa [wp] using next _ s (Or.inr ⟨c, hc, h, rfl⟩)
  · rintro ⟨⟨b, hb, on⟩, all⟩
    refine .cons ⟨_, s, Or.inr ⟨b, hb, on, rfl⟩⟩ ?_
    rintro q t (⟨eq, _⟩ | ⟨c, hc, h, eq⟩)
    · contradiction
    cases eq
    simpa [wp] using all c hc h

variable (eval exec a as) in
/-- For a nonempty finite list of arms, Boolean guard evaluation, finite lists of basic outcomes
and a postcondition $R$, $H_k(R)$ requires proper termination in $R$ after at most $k$ outer
selections. At zero it requires $R$ with all guards false. At $k+1$ one may either already exit
in $R$ or run the alternative with postcondition $H_k(R)$. Selections inside a body do not count.

Source: E. W. Dijkstra, *Guarded commands, nondeterminacy and formal derivation of programs*,
EWD472, §§3.1–3.3 (not read; unverified). -/
def loopApprox (R : State → Prop) : ℕ → State → Prop
  | 0 => fun u => R u ∧ ¬ ∃ b ∈ a :: as, eval b.guard u = true
  | k + 1 => fun u => wp eval exec [.alternative a as] (loopApprox R k) u ∨
      (R u ∧ ¬ ∃ b ∈ a :: as, eval b.guard u = true)

open Filter

-- The bounds obtained on individual successors must work simultaneously, even inside a body.
private theorem eventually_step {x : Stmt Basic Guard}
    {F : List (Stmt Basic Guard) → State → ℕ → Prop}
    (h : ∀ q t, Step eval (fun b u v => v ∈ exec b u) (.run [x] s) (.run q t) →
      ∀ᶠ k in atTop, F q t k) :
    ∀ᶠ k in atTop, ∀ q t, Step eval (fun b u v => v ∈ exec b u) (.run [x] s) (.run q t) →
      F q t k := by
  let U := {z : List (Stmt Basic Guard) × State |
    Step eval (fun b u v => v ∈ exec b u) (.run [x] s) (.run z.1 z.2)}
  have fin : U.Finite := by
    unfold U
    cases x with
    | basic b =>
      apply ((exec b s).finite_toSet.image (fun t => ([], t))).subset
      rintro ⟨q, t⟩ ⟨v, hv, eq⟩
      cases eq
      exact ⟨_, hv, rfl⟩
    | alternative b bs =>
      apply ((b :: bs).finite_toSet.image (fun c => (c.head :: (c.tail ++ []), s))).subset
      rintro ⟨q, t⟩ (⟨eq, _⟩ | ⟨c, hc, _, eq⟩)
      · contradiction
      cases eq
      exact ⟨c, hc, rfl⟩
    | repetition b bs =>
      apply (((b :: bs).finite_toSet.image fun c =>
        (c.head :: (c.tail ++ [.repetition b bs]), s)).insert ([], s)).subset
      rintro ⟨q, t⟩ (⟨eq, _⟩ | ⟨c, hc, _, eq⟩)
      · cases eq; exact .inl rfl
      cases eq
      exact .inr ⟨c, hc, rfl⟩
  have all : ∀ᶠ k in atTop, ∀ z ∈ U, F z.1 z.2 k :=
    fin.eventually_all.mpr fun z hz => h _ _ hz
  exact all.mono fun _ hk q t step => hk (q, t) step

/-- For a repetition of a nonempty finite family of guarded arms, with Boolean guards and finite
lists of basic outcomes, the weakest precondition for $R$ holds at a state exactly when some
natural number bounds the outer selections needed to guarantee proper termination in $R$ there.
The same bound must work for every possible choice of enabled arms.

Source: E. W. Dijkstra, *Guarded commands, nondeterminacy and formal derivation of programs*,
EWD472, §§3.1–3.3 (not read; unverified). -/
theorem wp_repetition : wp eval exec [.repetition a as] R s ↔
    ∃ k, loopApprox eval exec a as R k s := by
  let D := Stmt.repetition a as
  let H := loopApprox eval exec a as R
  constructor
  · intro run
    -- The final occurrence of D marks the next outer guard test, even inside nested loops.
    have bound : ∀ {L u}, wp eval exec L R u → ∀ p, L = p ++ [D] →
        ∀ᶠ k in atTop, wp eval exec p (H k) u := by
      intro L u h
      induction h with
      | nil => simp
      | @cons x p u live next ih =>
        rintro (_ | ⟨y, r⟩) eq
        · simp only [List.nil_append, List.cons.injEq] at eq
          obtain ⟨rfl, rfl⟩ := eq
          by_cases on : ∃ b ∈ a :: as, eval b.guard u = true
          · have bodies : ∀ᶠ k in atTop, ∀ b ∈ a :: as, eval b.guard u = true →
                wp eval exec (b.head :: b.tail) (H k) u := by
              apply (a :: as).finite_toSet.eventually_all.mpr
              intro b hb
              apply eventually_imp_distrib_left.mpr
              intro hg
              exact ih _ u (Or.inr ⟨b, hb, hg, rfl⟩) _ (List.append_nil _)
            obtain ⟨n, hn⟩ := eventually_atTop.mp bodies
            refine eventually_atTop.mpr ⟨n + 1, ?_⟩
            rintro (_ | k) hk
            · contradiction
            exact .nil (Or.inl (wp_alternative.mpr ⟨on, hn k (Nat.le_of_succ_le_succ hk)⟩))
          · have off : ∀ b ∈ a :: as, eval b.guard u = false := fun b hb =>
              Bool.eq_false_iff.mpr fun hg => on ⟨b, hb, hg⟩
            have post := wp_nil.mp (next [] u (Or.inl ⟨rfl, off⟩))
            exact Eventually.of_forall fun k => by
              cases k
              · exact .nil ⟨post, on⟩
              · exact .nil (Or.inr ⟨post, on⟩)
        · simp only [List.cons_append, List.cons.injEq] at eq
          obtain ⟨rfl, rfl⟩ := eq
          have hs := eventually_step (eval := eval) (exec := exec) (x := x) (s := u)
            (F := fun q t k => wp eval exec (q ++ r) (H k) t)
            (fun q t step => ih q t step _ (List.append_assoc q r [D]).symm)
          exact hs.mono fun _ hk => .cons live hk
    obtain ⟨k, hk⟩ := (bound run [] rfl).exists
    exact ⟨k, wp_nil.mp hk⟩
  · rintro ⟨k, hk⟩
    have exit : ∀ u, H 0 u → wp eval exec [D] R u := by
      rintro u ⟨post, off⟩
      have disabled : ∀ b ∈ a :: as, eval b.guard u = false := fun b hb =>
        Bool.eq_false_iff.mpr fun hg => off ⟨b, hb, hg⟩
      refine .cons ⟨[], u, Or.inl ⟨rfl, disabled⟩⟩ ?_
      rintro q t (⟨eq, _⟩ | ⟨c, hc, hg, _⟩)
      · cases eq; exact .nil post
      · exact (off ⟨c, hc, hg⟩).elim
    induction k generalizing s with
    | zero => exact exit s hk
    | succ k ih =>
      rcases hk with choose | stop
      · obtain ⟨⟨b, hb, hg⟩, bodies⟩ := wp_alternative.mp choose
        refine .cons ⟨_, s, Or.inr ⟨b, hb, hg, rfl⟩⟩ ?_
        rintro q t (⟨_, off⟩ | ⟨c, hc, on, eq⟩)
        · exact absurd hg (by simp [off b hb])
        cases eq
        simpa only [List.cons_append, List.append_nil] using!
          (wp_append.mpr (wp_mono (fun _ => ih) (bodies c hc on)) :
            wp eval exec ((c.head :: c.tail) ++ [D]) R s)
      · exact exit s stop

/-- **Weakest preconditions need not determine possible final states.** On a Boolean state,
with constant Boolean guards and primitives that write a bit, there are two guarded statements,
indexed by a bit $b$. From every initial state both have false weakest precondition for every
postcondition: each can abort. Yet each can also terminate properly, with $b$ its only possible
final state, so their sets of possible final states differ.

Source: E. W. Dijkstra, *Guarded commands, nondeterminacy and formal derivation of programs*,
EWD472, §§3.1–3.3 (not read; unverified) for the distinction; the example is derived here. -/
theorem wp_not_determining_final_states :
    let guard := fun (b : Bool) (_ : Bool) => b
    let write := fun (b : Bool) (_ : Bool) => [b]
    let reach := Relation.ReflTransGen (Step guard (fun b u v => v ∈ write b u))
    ∃ S : Bool → Stmt Bool Bool, ∀ b s,
      (∀ R, ¬ wp guard write [S b] R s) ∧ reach (.run [S b] s) .abort ∧
      ∀ t, reach (.run [S b] s) (.done t) ↔ t = b := by
  intro guard write reach
  let fail : Stmt Bool Bool := .alternative ⟨false, .basic false, []⟩ []
  let bad : Arm Bool (Stmt Bool Bool) := ⟨true, fail, []⟩
  let good (b : Bool) : Arm Bool (Stmt Bool Bool) := ⟨true, .basic b, []⟩
  refine ⟨fun b => .alternative (good b) [bad], fun b s => ⟨?_, ?_, ?_⟩⟩
  · intro R h
    have hf : wp guard write [fail] R s := (wp_alternative.mp h).2 bad (by simp) rfl
    simp [fail, wp_alternative, guard] at hf
  · refine Relation.ReflTransGen.head (b := .run [fail] s) (Or.inr ⟨bad, by simp, rfl, rfl⟩) ?_
    apply Relation.ReflTransGen.single
    exact Or.inl ⟨rfl, by simp [guard]⟩
  · intro t
    have stop : ¬ reach .abort (.done t) := by
      unfold reach
      rw [Relation.reflTransGen_iff_eq (fun _ => id)]
      simp
    have failed : ¬ reach (.run [fail] s) (.done t) := by
      unfold reach at stop ⊢
      rw [Relation.ReflTransGen.cases_head_iff]
      simp [Step, fail, guard, stop]
    have finish : reach (.run [] b) (.done t) ↔ t = b := by
      unfold reach
      rw [Relation.ReflTransGen.cases_head_iff]
      simp only [Step, reduceCtorEq, false_or, exists_eq_left]
      rw [Relation.reflTransGen_iff_eq (fun _ => id), Config.done.injEq]
    have written : reach (.run [.basic b] s) (.done t) ↔ t = b := by
      unfold reach at finish ⊢
      rw [Relation.ReflTransGen.cases_head_iff]
      simpa [Step, write] using finish
    unfold reach at failed written ⊢
    rw [Relation.ReflTransGen.cases_head_iff]
    simpa [Step, good, bad, guard, failed] using written

end Cslib.Languages.GuardedCommands
