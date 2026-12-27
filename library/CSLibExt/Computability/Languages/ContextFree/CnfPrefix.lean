/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.ContextFree.ChomskyNormalForm
public import CSLibExt.Computability.Automata.PDA.Basic
public import Cslib.Foundations.Relation.RelatesInSteps

/-!
# Leftmost prefixes on a stack of grammar variables

Unlike a stack of arbitrary grammar symbols, this stack never holds an input letter: a terminal
production checks and consumes the letter immediately. We distinguish ordinary epsilon moves
from moves guarded by the textbook's endmarker. They need not agree on unfinished computations.

In normal form the stack-growing transitions are the binary expansions and the nonconsuming
stack-shrinking ones are the empty-rule pops, so the guards of `Guarded` are the book's
lookahead conditions. In a grammar permitting the empty start production, once a nonempty
expansion has taken place its descendants cannot use that production. The hypothesis `ha` of
`interior_iff` is needed because otherwise a run could ask for the empty start production
before the endmarker.
-/

@[expose] public section

namespace Cslib.Language.CnfPrefix

open Cslib.Automata Relation

variable {T : Type} (g : ContextFreeGrammar T)

/-- **One leftmost rewrite between arbitrary sentential forms.**
In a grammar with terminal alphabet $T$, apply a listed production after a prefix containing
only terminals, leaving the entire suffix unchanged. Neither endpoint has to be a terminal word.

Source: Anil Maheshwari and Michiel Smid, *Introduction to Theory of Computation*,
29 August 2024, §3.7, Claim 3.7.2, pp. 122–123,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The proof uses leftmost
rewrites, not arbitrary partial derivations. -/
inductive LeftStep : List (Symbol T g.NT) → List (Symbol T g.NT) → Prop
  | rule {r : ContextFreeRule T g.NT} (hr : r ∈ g.rules) (p : List T) (s : List (Symbol T g.NT)) :
      LeftStep (p.map Symbol.terminal ++ Symbol.nonterminal r.input :: s)
        (p.map Symbol.terminal ++ (r.output ++ s))

private def push [DecidableEq T] {N} : Option T → List (Symbol T N) → Option (List N)
  | none, [.nonterminal B, .nonterminal C] => some [B,C]
  | none, [] => some []
  | some a, [.terminal c] => if a = c then some [] else none
  | _, _ => none

/-- **A parser that never pushes terminals.**
Given a grammar with decidable terminal and variable equality, its one-state machine starts
with the start variable. A binary variable rule replaces the top by its two children in order;
a terminal rule checks the next input letter and pops in one step. An empty rule pops without
reading. Other rule shapes give no transitions. The underlying PDA permits input-free moves
at any cursor position, including the end.

Source: Maheshwari–Smid, *Introduction to Theory of Computation*, 29 August 2024, §3.7,
Claim 3.7.2, pp. 122–123, <https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
The book guards nonconsuming steps by the next symbol or the endmarker. This underlying
PDA with unrestricted input-free steps is defined here. -/
@[no_expose] def parser [DecidableEq T] [DecidableEq g.NT] : PDA T Unit g.NT where
  start := ()
  startStack := g.initial
  step _ o A := g.rules.biUnion fun r => if r.input = A then
    ((push o r.output).map (fun s => ((),s))).toFinset else ∅

variable [DecidableEq T] [DecidableEq g.NT]
private theorem mem_table {o A s} : ((),s) ∈ (parser g).step () o A ↔
    ∃ r ∈ g.rules, r.input = A ∧ push o r.output = some s := by
  simp only [parser, Finset.mem_biUnion]
  congr! 3 with r; by_cases h : r.input = A <;> simp [h, Option.map_eq_some_iff]

private abbrev form (p : List T) (s : List g.NT) :=
  p.map Symbol.terminal ++ s.map Symbol.nonterminal
private abbrev cfg (w : List T) (s : List g.NT) : PDA.Config T Unit g.NT := ⟨(),w,s⟩

-- Recover both sides of the terminal/nonterminal boundary without a disjointness hypothesis.
omit [DecidableEq T] in
private theorem peel {N} (p q : List T) (s : List N) (A : N) (y : List (Symbol T N))
    (h : p.map Symbol.terminal ++ s.map Symbol.nonterminal =
      q.map Symbol.terminal ++ Symbol.nonterminal A :: y) :
    ∃ u, p = q ∧ s = A::u ∧ y = u.map Symbol.nonterminal := by
  induction p generalizing q with
  | nil => cases q <;> cases s <;> simp_all
  | cons a p ih =>
    cases q with
    | nil => simp at h
    | cons b q =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq, Symbol.terminal.injEq] at h
      obtain ⟨u,rfl,hs,hy⟩ := ih _ h.2; exact ⟨u,by simp [h.1],hs,hy⟩

omit [DecidableEq T] [DecidableEq g.NT] in
private theorem uniqueForm {p q : List T} {s t : List g.NT} (h : form g p s = form g q t) :
    p = q ∧ s = t := by
  let term : Symbol T g.NT → Option T | .terminal a => some a | _ => none
  let nt : Symbol T g.NT → Option g.NT | .nonterminal a => some a | _ => none
  constructor
  · simpa [form, List.filterMap_map, term, Function.comp_def] using congrArg (List.filterMap term) h
  · simpa [form, List.filterMap_map, nt, Function.comp_def] using congrArg (List.filterMap nt) h

private theorem forward (cnf : IsChomskyNormalForm g) {z n}
    (h : RelatesInSteps (LeftStep g) [Symbol.nonterminal g.initial] z n) :
    ∃ p s, z = form g p s ∧ ∀ v, RelatesInSteps (parser g).Step
      ((parser g).initConfig (p++v)) (cfg g v s) n := by
  induction n generalizing z with
  | zero => obtain rfl := h.zero; exact ⟨[], [g.initial], rfl, fun _ => .refl _⟩
  | succ n ih =>
    obtain ⟨_,prev,step⟩ := h.succ
    obtain ⟨p,s,hz,run⟩ := ih prev
    cases step with
    | @rule r hr q rest =>
      obtain ⟨u,rfl,rfl,rfl⟩ := peel p q s r.input rest hz.symm
      rcases cnf.1 r hr with ⟨B,C,shape⟩ | ⟨a,shape⟩ | ⟨shape,_⟩
      · refine ⟨p,B::C::u,by simp [form,shape],fun v => ?_⟩
        exact (run v).tail _ _ _ _ (.epsilon (pushed := [B,C])
          ((mem_table g).mpr ⟨r,hr,rfl,by simp [shape,push]⟩))
      · refine ⟨p++[a],u,by simp [form,shape],fun v => ?_⟩
        simpa only [List.append_assoc, List.singleton_append, List.nil_append, cfg] using
          (run (a::v)).tail _ _ _ _ (PDA.Step.consume (pushed := []) (M := parser g)
            ((mem_table g).mpr ⟨r,hr,rfl,by simp [shape,push]⟩))
      · refine ⟨p,u,by simp [form,shape],fun v => ?_⟩
        exact (run v).tail _ _ _ _ (.epsilon (pushed := [])
          ((mem_table g).mpr ⟨r,hr,rfl,by simp [shape,push]⟩))

-- An inversion lemma retaining the actual production as well as the cursor displacement.
private inductive Kind : PDA.Config T Unit g.NT → PDA.Config T Unit g.NT → Prop where
  | grow {A B C} (r : ⟨A,[.nonterminal B,.nonterminal C]⟩ ∈ g.rules) (w s) :
      Kind (cfg g w (A::s)) (cfg g w (B::C::s))
  | read {A a} (r : ⟨A,[.terminal a]⟩ ∈ g.rules) (w s) : Kind (cfg g (a::w) (A::s)) (cfg g w s)
  | pop {A} (r : ⟨A, []⟩ ∈ g.rules) (w s) : Kind (cfg g w (A::s)) (cfg g w s)

private theorem kind (cnf : IsChomskyNormalForm g) {c d} (h : (parser g).Step c d) :
    Kind g c d := by
  cases h with
  | @epsilon q q' w A s ys hm =>
    obtain ⟨⟨A,out⟩,hr,rfl,eq⟩ := (mem_table g).mp hm
    rcases cnf.1 _ hr with ⟨B,C,rfl⟩ | ⟨a,rfl⟩ | ⟨rfl,_⟩ <;>
      simp only [push, Option.some.injEq, reduceCtorEq, List.nil_eq] at eq <;> subst ys
    · exact Kind.grow hr w s
    · exact Kind.pop hr w s
  | @consume q q' a w A s ys hm =>
    obtain ⟨⟨A,out⟩,hr,rfl,eq⟩ := (mem_table g).mp hm
    rcases cnf.1 _ hr with ⟨B,C,rfl⟩ | ⟨a',rfl⟩ | ⟨rfl,_⟩ <;>
      simp only [push, Option.ite_none_right_eq_some, Option.some.injEq, List.nil_eq, reduceCtorEq]
        at eq
    obtain ⟨rfl,rfl⟩ := eq; exact Kind.read hr w s

private theorem back1 (cnf : IsChomskyNormalForm g) {c d} (h : (parser g).Step c d) (p : List T) :
    ∃ w, c.input = w ++ d.input ∧ LeftStep g (form g p c.stack) (form g (p++w) d.stack) := by
  cases kind g cnf h with
  | grow hr v u =>
    exact ⟨[],rfl,by simpa [form] using LeftStep.rule hr p (u.map Symbol.nonterminal)⟩
  | read hr v u =>
    exact ⟨[_],rfl,by simpa [form] using LeftStep.rule hr p (u.map Symbol.nonterminal)⟩
  | pop hr v u => exact ⟨[],rfl,by simpa [form] using LeftStep.rule hr p (u.map Symbol.nonterminal)⟩

private theorem backward (cnf : IsChomskyNormalForm g) {c d n}
    (h : RelatesInSteps (parser g).Step c d n) (p : List T) : ∃ w, c.input = w ++ d.input ∧
      RelatesInSteps (LeftStep g) (form g p c.stack) (form g (p++w) d.stack) n := by
  induction h with
  | refl => exact ⟨[], rfl, by simp⟩
  | tail mid _ n _ step ih =>
    obtain ⟨x,hx,rx⟩ := ih
    obtain ⟨y,hy,ry⟩ := back1 g cnf step (p++x)
    exact ⟨x++y, by simp [hx,hy,List.append_assoc], by
      simpa [List.append_assoc] using rx.tail _ _ _ _ ry⟩

/-- **Partial leftmost derivations and variable-stack runs have the same clock.**
Let a grammar in Chomsky normal form have decidable symbol equality. Fix a terminal prefix $p$,
an unread suffix $v$, a list $s$ of variables with top first, and a step count $t$. The start
variable rewrites in $t$ leftmost productions to $p$ followed by $s$ exactly when the compiled
PDA runs for $t$ transitions on $pv$ to unread $v$ and stack $s$. Terminal checking uses no
extra transition. This statement uses unguarded epsilon moves, not arbitrary grammar rewrites.

Source: Maheshwari–Smid, *Introduction to Theory of Computation*, 29 August 2024, §3.7,
Claim 3.7.2, pp. 122–123, <https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
The book gives an unclocked correspondence using lookahead. The exact same-step identity for
the unguarded transition relation on arbitrary prefixes is proved here. -/
theorem prefix_iff (cnf : IsChomskyNormalForm g) (p v : List T) (s : List g.NT) (t : ℕ) :
    RelatesInSteps (LeftStep g) [.nonterminal g.initial]
      (p.map Symbol.terminal ++ s.map Symbol.nonterminal) t ↔
    RelatesInSteps (parser g).Step ((parser g).initConfig (p++v)) ⟨(),v,s⟩ t := by
  constructor
  · intro h; obtain ⟨q,u,eq,run⟩ := forward g cnf h
    obtain ⟨rfl,rfl⟩ := uniqueForm g eq; exact run v
  · intro h; obtain ⟨q,eq,path⟩ := backward g cnf h []
    change p++v = q++v at eq; have := List.append_cancel_right eq; subst q; exact path

/-- **Lookahead guards for variable-stack parsing.**
A guarded step is a step of the compiled one-state parser such that a step that lengthens the
stack has nonempty unread input, and a step that shortens the stack without consuming input has
empty unread input. Other steps are unrestricted. An empty unread suffix represents the
endmarker, which is never consumed.

Source: Maheshwari–Smid, *Introduction to Theory of Computation*, 29 August 2024, §3.7,
Claim 3.7.2, pp. 122–123, <https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
These are the lookahead conditions on the printed instruction table. -/
def Guarded (c d : PDA.Config T Unit g.NT) : Prop := (parser g).Step c d ∧
  (c.stack.length < d.stack.length → c.input ≠ []) ∧
  (d.stack.length < c.stack.length → c.input = d.input → c.input = [])

private abbrev strict := ∀ r ∈ g.rules, r.output ≠ []
private abbrev safe (s : List g.NT) := strict g ∨ g.initial ∉ s
omit [DecidableEq T] [DecidableEq g.NT] in
private theorem safe_next (cnf : IsChomskyNormalForm g) {c d} (h : Kind g c d)
    (ok : safe g c.stack ∨ c.stack = [g.initial]) : safe g d.stack := by
  by_cases hs : strict g
  · exact .inl hs
  right; have forbidden := cnf.2.resolve_right hs
  have tailSafe {A : g.NT} {s : List g.NT} (h : safe g (A::s) ∨ A::s = [g.initial]) :
      g.initial ∉ s := by
    rcases h with h | h
    · exact fun mem => h.resolve_left hs (List.mem_cons_of_mem _ mem)
    · have es := (List.cons.inj h).2; simp [es]
  cases h with
  | grow hr w s =>
    have hbc := forbidden _ hr
    have ht := tailSafe ok
    simp_all
  | read _ _ _ => exact tailSafe ok
  | pop _ _ _ => exact tailSafe ok
omit [DecidableEq T] [DecidableEq g.NT] in
private theorem noPop (cnf : IsChomskyNormalForm g) {A s} (ok : safe g (A::s))
    (hr : ⟨A, []⟩ ∈ g.rules) : False := by
  rcases ok with st | noinit
  · exact st _ hr rfl
  · rcases cnf.1 _ hr with ⟨_,_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩ <;> simp_all

private theorem dead {c d n} (h : RelatesInSteps (parser g).Step c d n) (hs : c.stack = []) :
    c = d := by
  cases n with
  | zero => exact h.zero
  | succ n => obtain ⟨_,h1,_⟩ := h.succ'; cases h1 <;> contradiction
private theorem live_at_end (cnf : IsChomskyNormalForm g) {n c d}
    (h : RelatesInSteps (parser g).Step c d n) (ok : safe g c.stack)
    (empty : c.input = []) (live : c.stack ≠ []) : d.stack ≠ [] := by
  induction n generalizing c with
  | zero => exact h.zero ▸ live
  | succ n ih =>
    obtain ⟨m,h1,path⟩ := h.succ'
    have k := kind g cnf h1; have ok' := safe_next g cnf k (.inl ok)
    cases k with
    | grow => exact ih path ok' empty (by simp)
    | read => contradiction
    | pop hr => exact (noPop g cnf ok hr).elim

private theorem guard_accept (cnf : IsChomskyNormalForm g) {n c}
    (h : RelatesInSteps (parser g).Step c (cfg g [] []) n)
    (ok : safe g c.stack ∨ c.stack = [g.initial]) :
    RelatesInSteps (Guarded g) c (cfg g [] []) n := by
  induction n generalizing c with
  | zero => cases h.zero; exact .refl _
  | succ n ih =>
    obtain ⟨m,h1,path⟩ := h.succ'
    have k := kind g cnf h1; have ok' := safe_next g cnf k ok
    apply RelatesInSteps.head _ _ _ _ _ (ih path (.inl ok'))
    refine ⟨h1,?_⟩; cases k with
    | grow =>
      refine ⟨fun _ empty => live_at_end g cnf path ok' empty (by simp) rfl, by simp⟩
    | read => simp
    | pop hr w s =>
      rcases ok with ok | eq
      · exact (noPop g cnf ok hr).elim
      · change _::s = [_] at eq; obtain ⟨_,rfl⟩ := List.cons.inj eq
        have hh := congrArg PDA.Config.input (dead g path rfl); simp_all [cfg]

omit [DecidableEq T] [DecidableEq g.NT] in
private theorem left_complete {u w} (h : Yields g u w) (p : List T) (s : List (Symbol T g.NT)) :
    ReflTransGen (LeftStep g) (p.map Symbol.terminal ++ (u ++ s))
      ((p++w).map Symbol.terminal ++ s) := by
  induction h generalizing p s with
  | nil => simp; rfl
  | terminal a _ ih => simpa [List.append_assoc] using ih (p++[a]) s
  | @nonterminal r hr u w₁ w₂ _ _ h1 h2 =>
    apply ReflTransGen.head (LeftStep.rule hr p (u++s))
    apply (h1 p (u++s)).trans
    simpa [List.append_assoc] using h2 (p++w₁) s

private theorem forget {a b i} (p : RelatesInSteps (Guarded g) a b i) :
    RelatesInSteps (parser g).Step a b i := by
  induction p with | refl => exact .refl _ | tail _ _ _ _ last ih => exact ih.tail _ _ _ _ last.1

/-- **The guarded variable-stack parser accepts the full grammar language.**
For every word over the grammar's terminals, generation in Chomsky normal form is equivalent to
an endmarker-guarded finite run from the start variable to exhausted input and empty stack.
This includes the optional empty start production.

Source: Maheshwari–Smid, *Introduction to Theory of Computation*, 29 August 2024, §3.7,
Claim 3.7.2 and its use on p. 123,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. Unlike a general
sentential-form stack, the stack here stores variables only. -/
theorem guarded_accepts (cnf : IsChomskyNormalForm g) (w : List T) : w ∈ g.language ↔
    ∃ n, RelatesInSteps (Guarded g) ((parser g).initConfig w) ⟨(),[],[]⟩ n := by
  constructor
  · intro hw
    have path := left_complete g (mem_language_iff_yields.mp hw) [] []
    obtain ⟨n,run⟩ := path.relatesInSteps
    apply Exists.intro n; apply guard_accept g cnf _ (.inr rfl)
    simpa using (prefix_iff g cnf w [] [] n).mp (by simpa using run)
  · rintro ⟨n,h⟩
    have grammar := (prefix_iff g cnf w [] [] n).mpr (by simpa using forget g h)
    apply (ContextFreeGrammar.mem_language_iff _ _).mpr
    have emit {a b i} (p : RelatesInSteps (LeftStep g) a b i) : g.Derives a b := by
      induction p with
      | refl => rfl
      | tail _ _ _ _ last ih => cases last with
        | rule hr p s => exact ih.tail ⟨_,hr,by simpa using
                              ContextFreeRule.rewrites_of_exists_parts _ (p.map Symbol.terminal) s⟩
    simpa using emit grammar

private theorem guard_until (cnf : IsChomskyNormalForm g) {n c d}
    (h : RelatesInSteps (parser g).Step c d n) (ok : safe g c.stack ∨ c.stack = [g.initial])
    (more : d.input ≠ []) (active : c.input ≠ d.input ∨ d.stack ≠ [] ∨ safe g c.stack) :
    RelatesInSteps (Guarded g) c d n := by
  induction n generalizing c with
  | zero => cases h.zero; exact .refl _
  | succ n ih =>
    obtain ⟨mid,first,rest⟩ := h.succ'
    have k := kind g cnf first; have saf := safe_next g cnf k ok
    apply RelatesInSteps.head _ _ _ _ _ (ih rest (.inl saf) (.inr (.inr saf)))
    obtain ⟨x,hx,_⟩ := backward g cnf h []
    refine ⟨first,fun _ => by rw [hx]; simp [more],?_⟩
    cases k with
    | grow => simp
    | read => simp
    | pop hr w s =>
      rcases ok with ok | eq
      · exact (noPop g cnf ok hr).elim
      · obtain ⟨_,rfl⟩ := List.cons.inj eq
        cases dead g rest rfl
        exact (noPop g cnf (by simpa using active) hr).elim

/-- **Clocked interior prefixes for the lookahead-guarded parser.**
For a Chomsky-normal grammar with decidable symbol equality, let $v$ be nonempty unread input,
$p$ the consumed prefix, $s$ the stack top first, and $t$ the step count. Provided $p$ or $s$
is nonempty, or the grammar has no empty rules, $t$ leftmost rewrites to $p$ followed by $s$
correspond exactly to $t$ guarded transitions. No continuation to an accepted word is required.

Source: Maheshwari–Smid, *Introduction to Theory of Computation*, 29 August 2024, §3.7,
Claim 3.7.2, pp. 122–123, <https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>.
The book states an unclocked correspondence. The clocked version with a nonempty suffix and
the additional empty-rule qualification is proved here for the guarded transitions. -/
theorem interior_iff (cnf : IsChomskyNormalForm g) (p v : List T) (hv : v ≠ []) (s : List g.NT)
    (ha : p ≠ [] ∨ s ≠ [] ∨ ∀ r ∈ g.rules, r.output ≠ []) (t : ℕ) :
    RelatesInSteps (LeftStep g) [.nonterminal g.initial]
      (p.map Symbol.terminal ++ s.map Symbol.nonterminal) t ↔
    RelatesInSteps (Guarded g) ((parser g).initConfig (p ++ v)) ⟨(), v, s⟩ t := by
  rw [prefix_iff g cnf p v s t]; refine ⟨fun h => guard_until g cnf h (.inr rfl) hv ?_, forget g⟩
  rcases ha with hp | hs | he
  · left; change p++v ≠ v; simp [hp]
  · exact .inr (.inl hs)
  · exact .inr (.inr (.inl he))

/-- **Exact transition count from the pending stack and consumed input.**
In a grammar in Chomsky normal form without empty productions, every run of the variable-stack
parser from its initial singleton to stack $s$ after consuming $p$ letters satisfies
$t+1=2|p|+|s|$. In particular an accepting computation on a nonempty word uses one fewer step
than twice the word length. Input-free expansions cost one step each, not zero.

Source: clock refinement of Maheshwari–Smid, *Introduction to Theory of Computation*,
29 August 2024, §3.7, Claim 3.7.2, pp. 122–123,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The source states an unclocked correspondence;
the exact count for empty-production-free grammars and arbitrary pending stacks is proved here. -/
theorem prefix_clock (cnf : IsChomskyNormalForm g) (hs : ∀ r ∈ g.rules, r.output ≠ [])
    {p v : List T} {s : List g.NT} {t : ℕ} (h : RelatesInSteps (parser g).Step
      ((parser g).initConfig (p ++ v)) ⟨(), v, s⟩ t) : t + 1 = 2 * p.length + s.length := by
  have balance {c d n} (run : RelatesInSteps (parser g).Step c d n) :
      n + c.stack.length + 2*d.input.length = d.stack.length + 2*c.input.length := by
    induction run with
    | refl => simp
    | tail a z n _ last ih =>
      cases kind g cnf last with
      | grow => simp only [List.length_cons] at *; omega
      | read => simp only [List.length_cons] at *; omega
      | pop hr => exact (hs _ hr rfl).elim
  have eq := balance h
  simp only [PDA.initConfig, List.length_singleton, List.length_append] at eq; omega

end Cslib.Language.CnfPrefix
