/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.TuringMachine.Program

/-!
# Statements that branch on stack symbols

Building blocks for hand-written `Turing.TM2` programs whose internal state is a single bit
(`Bool`), as in the components of `Cslib.Complexity.Host`. A machine of this kind cannot store a
symbol in its state, but a single statement may test the top of a stack several times and branch:
`caseTop a f` runs `f o`, where `o` is the top of stack `a` (or `none` when `a` is empty), by
testing the top against every symbol of the finite alphabet in turn. Together with pushing and
popping constant symbols (`pushS`, `popS`) and jumping with the state reset to `false` (`jump`)
this writes any finite decision tree on the stack tops as one statement, executed in one step.

Since the tests overwrite the state, the semantics is stated for every initial state: `Ind q S c`
says that executing `q` on the stacks `S` yields the configuration `c` whatever the state.

`drain a body self next` is the loop that pops stack `a` symbol by symbol and runs `body x` on
each popped symbol `x`; `drain_run` gives its exact run and `drainF_apply`, `drainF_self` the
resulting stacks when every body pushes a fixed list onto each stack.

## Main definitions

- `Cslib.Turing.MultiTapeTM.ToTM2.jump`, `pushS`, `pushN`, `popS`, `caseTop`, `drain`.
- `Cslib.Turing.MultiTapeTM.ToTM2.Ind`: state-independent execution of a statement.

## Main results

- `Ind.caseTop`, `Ind.push`, `Ind.pop`, `ind_jump`: the semantics of the building blocks.
- `drain_run`, `drainF_apply`, `drainF_self`: the drain loop; `drain1_run`, `drain2_run`: drain
  loops that push onto one or two other stacks.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Turing.MultiTapeTM.ToTM2

open _root_.Turing Function MetaMathlibExt.TM2Program

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ : Type}

/-- **Jump with a reset state.** The statement that sets the state to false and goes to the
label $l$. -/
def jump (l : Λ) : TM2.Stmt Γ Λ Bool := .load (fun _ => false) (.goto fun _ => l)

/-- **Push a constant symbol.** The statement that pushes the symbol $x$ onto the stack $a$ and
continues with $q$. -/
def pushS (a : K) (x : Γ a) (q : TM2.Stmt Γ Λ Bool) : TM2.Stmt Γ Λ Bool :=
  .push a (fun _ => x) q

/-- **Pop a symbol.** The statement that removes the top of the stack $a$, if any, and continues
with $q$, leaving the state unchanged. -/
def popS (a : K) (q : TM2.Stmt Γ Λ Bool) : TM2.Stmt Γ Λ Bool :=
  .pop a (fun v _ => v) q

/-- **Case analysis on a list of symbols.** For a stack $a$, a list $x_1, \dots, x_n$ of symbols
of $a$ and statements $f(o)$ for each optional symbol $o$, the statement that tests whether the
top of $a$ is $x_1$, then $x_2$, and so on, running $f(x_i)$ at the first match and $f$ of no
symbol when nothing matches. -/
def caseList (a : K) [DecidableEq (Γ a)] :
    List (Γ a) → (Option (Γ a) → TM2.Stmt Γ Λ Bool) → TM2.Stmt Γ Λ Bool
  | [], f => f none
  | x :: xs, f =>
    .peek a (fun _ o => decide (o = some x)) (.branch id (f (some x)) (caseList a xs f))

/-- **Case analysis on the top of a stack.** For a stack $a$ with a finite alphabet and
statements $f(o)$ for each optional symbol $o$, the statement that runs $f(o)$ where $o$ is the
top of $a$, or no symbol when $a$ is empty. -/
noncomputable def caseTop (a : K) [DecidableEq (Γ a)] [Fintype (Γ a)]
    (f : Option (Γ a) → TM2.Stmt Γ Λ Bool) : TM2.Stmt Γ Λ Bool :=
  caseList a (Finset.univ : Finset (Γ a)).toList f

/-- **State-independent execution.** A statement $q$ executed on the stacks $S$ yields the
configuration $c$ whatever the internal state it starts in. -/
def Ind (q : TM2.Stmt Γ Λ Bool) (S : ∀ k, List (Γ k)) (c : TM2.Cfg Γ Λ Bool) : Prop :=
  ∀ v, TM2.stepAux q v S = c

/-- **Jumps run independently of the state.** Jumping to the label $l$ on the stacks $S$ yields the
configuration at $l$ with stacks $S$. -/
theorem ind_jump (l : Λ) (S : ∀ k, List (Γ k)) : Ind (jump l) S ⟨some l, false, S⟩ :=
  fun _ => rfl

/-- **Pushing.** If $q$ yields $c$ after pushing $x$ on stack $a$, then `pushS a x q` yields $c$. -/
theorem Ind.push {a : K} {x : Γ a} {q : TM2.Stmt Γ Λ Bool} {S : ∀ k, List (Γ k)}
    {c : TM2.Cfg Γ Λ Bool} (h : Ind q (update S a (x :: S a)) c) : Ind (pushS a x q) S c :=
  fun v => h v

/-- **Popping.** If $q$ yields $c$ after removing the top of stack $a$, then `popS a q` yields $c$.
-/
theorem Ind.pop {a : K} {q : TM2.Stmt Γ Λ Bool} {S : ∀ k, List (Γ k)}
    {c : TM2.Cfg Γ Λ Bool} (h : Ind q (update S a (S a).tail) c) : Ind (popS a q) S c :=
  fun v => h v

/-- **Branching on the top of a stack over a list.** If the top of stack $a$, when present, is one
of the symbols $xs$ and $f$ applied to the top yields $c$, then `caseList a xs f` yields $c$. -/
theorem Ind.caseList {a : K} [DecidableEq (Γ a)] {f : Option (Γ a) → TM2.Stmt Γ Λ Bool}
    {S : ∀ k, List (Γ k)} {c : TM2.Cfg Γ Λ Bool} (h : Ind (f (S a).head?) S c) :
    ∀ (xs : List (Γ a)), (∀ y, (S a).head? = some y → y ∈ xs) →
      Ind (ToTM2.caseList a xs f) S c
  | [], hmem => by
    cases hS : (S a).head? with
    | none => rw [hS] at h; exact h
    | some y => exact absurd (hmem y hS) List.not_mem_nil
  | x :: xs, hmem => by
    intro v
    by_cases hx : (S a).head? = some x
    · rw [hx] at h
      simp only [ToTM2.caseList, TM2.stepAux, hx, decide_true, id, Bool.cond_true]
      exact h _
    · have ih := Ind.caseList h xs fun y hy =>
        (List.mem_cons.1 (hmem y hy)).resolve_left fun e => hx (e ▸ hy)
      simp only [ToTM2.caseList, TM2.stepAux, hx, decide_false, id, Bool.cond_false]
      exact ih _

/-- **Branching on the top of a stack.** If $f$ applied to the top of stack $a$ (or to `none` for an
empty stack) yields $c$, then `caseTop a f` yields $c$. -/
theorem Ind.caseTop {a : K} [DecidableEq (Γ a)] [Fintype (Γ a)]
    {f : Option (Γ a) → TM2.Stmt Γ Λ Bool} {S : ∀ k, List (Γ k)} {c : TM2.Cfg Γ Λ Bool}
    (h : Ind (f (S a).head?) S c) : Ind (ToTM2.caseTop a f) S c :=
  Ind.caseList h _ fun y _ => Finset.mem_toList.2 (Finset.mem_univ y)

/-- **Branching on a known top.** If the top of stack $a$ is $o$ and $f(o)$ yields $c$, then
`caseTop a f` yields $c$. -/
theorem Ind.caseTop_of {a : K} [DecidableEq (Γ a)] [Fintype (Γ a)]
    {f : Option (Γ a) → TM2.Stmt Γ Λ Bool} {S : ∀ k, List (Γ k)} {c : TM2.Cfg Γ Λ Bool}
    {o : Option (Γ a)} (hh : (S a).head? = o) (h : Ind (f o) S c) :
    Ind (ToTM2.caseTop a f) S c :=
  Ind.caseTop (by rw [hh]; exact h)

/-- **One step.** If the statement of $M$ at the label $l$, executed on the stacks $S$, yields
$c$ whatever the state, then $M$ goes from label $l$ with any state and stacks $S$ to $c$ in one
step. -/
theorem Ind.run {M : Λ → TM2.Stmt Γ Λ Bool} {l : Λ} {S : ∀ k, List (Γ k)}
    {c : TM2.Cfg Γ Λ Bool} (h : Ind (M l) S c) (v : Bool) : Run M 1 ⟨some l, v, S⟩ c :=
  Run.single (h v)

/-! ### Draining a stack -/

/-- **Drain loop.** For a stack $a$ with a finite alphabet, statements $\mathrm{body}(x, q)$ for
each symbol $x$ of $a$ continuing with $q$, and labels $\mathit{self}$ and $\mathit{next}$: if $a$
is empty, jump to $\mathit{next}$; otherwise pop its top $x$, run $\mathrm{body}(x)$ and jump back
to $\mathit{self}$. -/
noncomputable def drain (a : K) [DecidableEq (Γ a)] [Fintype (Γ a)]
    (body : Γ a → TM2.Stmt Γ Λ Bool → TM2.Stmt Γ Λ Bool) (self next : Λ) :
    TM2.Stmt Γ Λ Bool :=
  ToTM2.caseTop a fun o => match o with
    | none => jump next
    | some x => popS a (body x (jump self))

/-- **Stacks after a drain loop.** The stacks after draining the symbols $x_1, \dots, x_n$ of the
stack $a$, where `eff x` gives the stacks after the body for $x$. -/
def drainF (a : K) (eff : Γ a → (∀ k, List (Γ k)) → ∀ k, List (Γ k)) :
    List (Γ a) → (∀ k, List (Γ k)) → ∀ k, List (Γ k)
  | [], S => S
  | x :: xs, S => drainF a eff xs (eff x (update S a xs))

private theorem drain_run {M : Λ → TM2.Stmt Γ Λ Bool} {a : K} [DecidableEq (Γ a)] [Fintype (Γ a)]
    {body : Γ a → TM2.Stmt Γ Λ Bool → TM2.Stmt Γ Λ Bool} {self next : Λ}
    (hM : M self = drain a body self next)
    (eff : Γ a → (∀ k, List (Γ k)) → ∀ k, List (Γ k))
    (heff : ∀ x S, Ind (body x (jump self)) S ⟨some self, false, eff x S⟩)
    (hffa : ∀ x S, eff x S a = S a) :
    ∀ (xs : List (Γ a)) (S : ∀ k, List (Γ k)) (v : Bool), S a = xs →
      Run M (xs.length + 1) ⟨some self, v, S⟩ ⟨some next, false, drainF a eff xs S⟩
  | [], S, v, hS => by
    refine Ind.run ?_ v
    rw [hM]
    refine Ind.caseTop ?_
    rw [hS]
    exact ind_jump next S
  | x :: xs, S, v, hS => by
    have h1 : Run M 1 ⟨some self, v, S⟩ ⟨some self, false, eff x (update S a xs)⟩ := by
      refine Ind.run ?_ v
      rw [hM]
      refine Ind.caseTop ?_
      rw [hS]
      refine Ind.pop ?_
      rw [hS]
      exact heff x _
    have h2 := drain_run hM eff heff hffa xs (eff x (update S a xs)) false
      (by rw [hffa, update_self])
    exact (h1.trans h2).of_eq (by simp [Nat.add_comm])

private theorem drainF_apply {a : K} (eff : Γ a → (∀ k, List (Γ k)) → ∀ k, List (Γ k)) {k : K}
    (hk : k ≠ a) (pk : Γ a → List (Γ k)) (hpk : ∀ x S, eff x S k = pk x ++ S k) :
    ∀ (xs : List (Γ a)) (S : ∀ k, List (Γ k)),
      drainF a eff xs S k = xs.reverse.flatMap pk ++ S k
  | [], S => by simp [drainF]
  | x :: xs, S => by
    rw [drainF, drainF_apply eff hk pk hpk xs, hpk, update_of_ne hk]
    simp

private theorem drainF_self {a : K} (eff : Γ a → (∀ k, List (Γ k)) → ∀ k, List (Γ k))
    (hffa : ∀ x S, eff x S a = S a) :
    ∀ (xs : List (Γ a)) (S : ∀ k, List (Γ k)), S a = xs → drainF a eff xs S a = []
  | [], S, hS => by simpa [drainF] using hS
  | x :: xs, S, _ => by
    rw [drainF]
    exact drainF_self eff hffa xs _ (by rw [hffa, update_self])

/-! ### Pushing a block of equal symbols -/

/-- **Push a block.** The statement that pushes $n$ copies of the symbol $x$ onto the stack $a$
and continues with $q$. -/
def pushN (a : K) (x : Γ a) : ℕ → TM2.Stmt Γ Λ Bool → TM2.Stmt Γ Λ Bool
  | 0, q => q
  | n + 1, q => pushS a x (pushN a x n q)

/-- **Pushing copies.** If $q$ yields $c$ after pushing $n$ copies of $x$ on stack $a$, then
`pushN a x n q` yields $c$. -/
theorem Ind.pushN {a : K} {x : Γ a} {q : TM2.Stmt Γ Λ Bool} {c : TM2.Cfg Γ Λ Bool} :
    ∀ (n : ℕ) (S : ∀ k, List (Γ k)), Ind q (update S a (List.replicate n x ++ S a)) c →
      Ind (ToTM2.pushN a x n q) S c
  | 0, S, h => by simpa [ToTM2.pushN] using h
  | n + 1, S, h => by
    refine Ind.push (Ind.pushN n _ ?_)
    rw [update_idem, update_self]
    rwa [List.replicate_succ', List.append_assoc] at h

/-! ### Drain loops with fixed pushes -/

private theorem flatMap_singleton_eq_map {α β : Type} (g : α → β) :
    ∀ l : List α, l.flatMap (fun x => [g x]) = l.map g
  | [] => rfl
  | x :: l => by simp [flatMap_singleton_eq_map g l]

/-- **Draining onto one stack.** Let $M$ run at $\mathit{self}$ the drain loop of the stack $a$
whose body pushes $g(x)$ onto the stack $b \ne a$. Then from $\mathit{self}$, with any state and
stacks $S$, $M$ reaches $\mathit{next}$ in $|S_a| + 1$ steps, with state false, $a$ empty, the
images under $g$ of the symbols of $a$ pushed onto $b$ in order (so reversed), and every other
stack unchanged. -/
theorem drain1_run {M : Λ → TM2.Stmt Γ Λ Bool} {a b : K} [DecidableEq (Γ a)] [Fintype (Γ a)]
    (hab : a ≠ b) {self next : Λ} (g : Γ a → Γ b)
    (hM : M self = drain a (fun x q => pushS b (g x) q) self next) (S : ∀ k, List (Γ k))
    (v : Bool) :
    ∃ S' : ∀ k, List (Γ k), Run M ((S a).length + 1) ⟨some self, v, S⟩ ⟨some next, false, S'⟩ ∧
      S' a = [] ∧ S' b = ((S a).map g).reverse ++ S b ∧ ∀ k, k ≠ a → k ≠ b → S' k = S k := by
  let eff : Γ a → (∀ k, List (Γ k)) → ∀ k, List (Γ k) := fun x S => update S b (g x :: S b)
  have hffa : ∀ x S, eff x S a = S a := fun x S => update_of_ne hab _ _
  refine ⟨drainF a eff (S a) S, drain_run hM eff (fun x S => Ind.push (ind_jump _ _)) hffa
    (S a) S v rfl, drainF_self eff hffa _ S rfl, ?_, fun k hka hkb => ?_⟩
  · rw [drainF_apply eff hab.symm (fun x => [g x]) (fun x S => by simp [eff]),
      flatMap_singleton_eq_map, List.map_reverse]
  · rw [drainF_apply eff hka (fun _ => []) (fun x S => by simp [eff, update_of_ne hkb])]
    simp

/-- **Draining onto two stacks.** Let $M$ run at $\mathit{self}$ the drain loop of the stack $a$
whose body pushes $g(x)$ onto the stack $b$ and then $h(x)$ onto the stack $b'$, with $a$, $b$,
$b'$ distinct. Then from $\mathit{self}$, with any state and stacks $S$, $M$ reaches
$\mathit{next}$ in $|S_a| + 1$ steps, with state false, $a$ empty, the images of the symbols of $a$
pushed in order onto $b$ and $b'$, and every other stack unchanged. -/
theorem drain2_run {M : Λ → TM2.Stmt Γ Λ Bool} {a b b' : K} [DecidableEq (Γ a)] [Fintype (Γ a)]
    (hab : a ≠ b) (hab' : a ≠ b') (hbb' : b ≠ b') {self next : Λ} (g : Γ a → Γ b)
    (h : Γ a → Γ b')
    (hM : M self = drain a (fun x q => pushS b (g x) (pushS b' (h x) q)) self next)
    (S : ∀ k, List (Γ k)) (v : Bool) :
    ∃ S' : ∀ k, List (Γ k), Run M ((S a).length + 1) ⟨some self, v, S⟩ ⟨some next, false, S'⟩ ∧
      S' a = [] ∧ S' b = ((S a).map g).reverse ++ S b ∧
      S' b' = ((S a).map h).reverse ++ S b' ∧
      ∀ k, k ≠ a → k ≠ b → k ≠ b' → S' k = S k := by
  let eff : Γ a → (∀ k, List (Γ k)) → ∀ k, List (Γ k) := fun x S =>
    update (update S b (g x :: S b)) b' (h x :: update S b (g x :: S b) b')
  have hffa : ∀ x S, eff x S a = S a := fun x S => by
    simp only [eff]; rw [update_of_ne hab', update_of_ne hab]
  refine ⟨drainF a eff (S a) S, drain_run hM eff (fun x S => Ind.push (Ind.push (ind_jump _ _)))
    hffa (S a) S v rfl, drainF_self eff hffa _ S rfl, ?_, ?_, fun k hka hkb hkb' => ?_⟩
  · rw [drainF_apply eff hab.symm (fun x => [g x]) (fun x S => by
      simp only [eff]; rw [update_of_ne hbb', update_self]; rfl),
      flatMap_singleton_eq_map, List.map_reverse]
  · rw [drainF_apply eff hab'.symm (fun x => [h x]) (fun x S => by
      simp only [eff]; rw [update_self, update_of_ne hbb'.symm]; rfl),
      flatMap_singleton_eq_map, List.map_reverse]
  · rw [drainF_apply eff hka (fun _ => []) (fun x S => by
      simp only [eff]; rw [update_of_ne hkb', update_of_ne hkb]; rfl)]
    simp

end Cslib.Turing.MultiTapeTM.ToTM2
