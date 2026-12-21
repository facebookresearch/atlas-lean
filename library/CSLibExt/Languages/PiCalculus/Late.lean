/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Finite.Range
public import Mathlib.Order.WellFounded

/-!
# Late transitions of the π-calculus

Unlike the de Bruijn reduction semantics in `PiCalculus.Basic`, these rules inspect the
actual names written at binders. The well-order on the infinite name type gives the fixed
order in which to look for a fresh name. An input action introduces a placeholder; only a
communication with a free output substitutes the transmitted value for that placeholder.

## References

* [R. Milner, J. Parrow and D. Walker, *A calculus of mobile processes, II*
  (§§1.1–1.3, Definitions 1–8 and Tables 1–2) (not read; unverified)][milner1992mobileii].
-/

@[expose] public section

noncomputable section

namespace Cslib.PiCalculus.Late

variable {N : Type*} {I : Type*} {arity : I → ℕ}

/-- Raw agents with names in `N` and identifiers in `I`. Only `inp` and `nu` bind a name,
and only in their continuation. Calls carry exactly as many arguments as the arity specifies. -/
inductive Agent (N : Type*) {I : Type*} (arity : I → ℕ) where
  | nil
  | out (x y : N) (p : Agent N arity)
  | inp (x y : N) (p : Agent N arity)
  | tau (p : Agent N arity)
  | nu (y : N) (p : Agent N arity)
  | guard (x y : N) (p : Agent N arity)
  | par (p q : Agent N arity)
  | sum (p q : Agent N arity)
  | call (a : I) (args : Fin (arity a) → N)

/-- Free names, counting the actual arguments of a call without unfolding its body. -/
def Agent.fn : Agent N arity → Set N
  | .nil => ∅
  | .out x y p | .guard x y p => insert x (insert y p.fn)
  | .inp x y p => insert x (p.fn \ {y})
  | .nu y p => p.fn \ {y}
  | .tau p => p.fn
  | .par p q | .sum p q => p.fn ∪ q.fn
  | .call _ args => Set.range args

/-- Every agent has finitely many free names, even with recursive calls. -/
theorem Agent.finite_fn (p : Agent N arity) : p.fn.Finite := by
  induction p <;> simp_all [fn, Set.finite_range]

/-- A bound name has a finite witness: follow subagents and unfold calls until reaching
an input or restriction bearing that name. This also handles mutually recursive equations. -/
inductive Bound (body : I → Agent N arity) (z : N) : Agent N arity → Prop where
  | inp {x : N} {p : Agent N arity} : Bound body z (.inp x z p)
  | nu {p : Agent N arity} : Bound body z (.nu z p)
  | inInp {x y : N} {p : Agent N arity} : Bound body z p → Bound body z (.inp x y p)
  | inNu {y : N} {p : Agent N arity} : Bound body z p → Bound body z (.nu y p)
  | out {x y : N} {p : Agent N arity} : Bound body z p → Bound body z (.out x y p)
  | tau {p : Agent N arity} : Bound body z p → Bound body z (.tau p)
  | guard {x y : N} {p : Agent N arity} : Bound body z p → Bound body z (.guard x y p)
  | parL {p q : Agent N arity} : Bound body z p → Bound body z (.par p q)
  | parR {p q : Agent N arity} : Bound body z q → Bound body z (.par p q)
  | sumL {p q : Agent N arity} : Bound body z p → Bound body z (.sum p q)
  | sumR {p q : Agent N arity} : Bound body z q → Bound body z (.sum p q)
  | call {a : I} {args : Fin (arity a) → N} : Bound body z (body a) → Bound body z (.call a args)

/-- One equation per identifier, with distinct formal names covering the free names of
the body and only finitely many bound names reachable from it. -/
structure Equations (N : Type*) {I : Type*} (arity : I → ℕ) where
  params : (a : I) → Fin (arity a) → N
  body : I → Agent N arity
  distinct (a : I) : Function.Injective (params a)
  closed (a : I) : (body a).fn ⊆ Set.range (params a)
  finite (a : I) : {z | Bound body z (body a)}.Finite

/-- Bound names of an agent relative to the defining equations. -/
def Agent.bn (p : Agent N arity) (e : Equations N arity) : Set N := {z | Bound e.body z p}

/-- A call inherits exactly the bound names of its defining body. -/
theorem Agent.bn_call (e : Equations N arity) (a : I) (args : Fin (arity a) → N) :
    (call a args).bn e = (e.body a).bn e := by
  ext z
  constructor
  · intro h
    cases h with | call h => exact h
  · exact Bound.call

/-- All names of an agent; for multiple agents take the union of these sets. -/
def Agent.names (p : Agent N arity) (e : Equations N arity) : Set N := p.fn ∪ p.bn e

/-- A simultaneous substitution need not be injective but must fix all but finitely many names. -/
structure Substitution (N : Type*) where
  apply : N → N
  finite : {x | apply x ≠ x}.Finite

namespace Substitution

instance instCoeFun : CoeFun (Substitution N) (fun _ => N → N) := ⟨apply⟩

/-- Replace `x` by `y`, leaving all other names alone. -/
def single [DecidableEq N] (x y : N) : Substitution N where
  apply z := if z = x then y else z
  finite := (Set.finite_singleton x).subset fun z hz => by
    by_contra h
    exact hz (ite_eq_right h)

/-- Simultaneously replace the formal parameters by the actual arguments of a call. -/
def actuals (e : Equations N arity) (a : I) (args : Fin (arity a) → N) : Substitution N where
  apply := Function.extend (e.params a) args id
  finite := (Set.finite_range (e.params a)).subset fun z hz => by
    by_contra h
    exact hz (Function.extend_apply' args id z h)

/-- Every formal parameter is sent to the corresponding argument, even for repeated values. -/
@[simp] theorem actuals_param (e : Equations N arity) (a : I) (args : Fin (arity a) → N)
    (i : Fin (arity a)) : actuals e a args (e.params a i) = args i :=
  (e.distinct a).extend_apply args id i

variable [Infinite N] [LinearOrder N] [WellFoundedLT N]

/-- First name outside `s` fixed by `σ`, in the chosen enumeration order. -/
def fresh (σ : Substitution N) (s : Set N) (hs : s.Finite) : N :=
  WellFoundedLT.min (s ∪ {z | σ z ≠ z})ᶜ (hs.union σ.finite).exists_notMem

/-- The fresh name is eligible and no earlier name is eligible. -/
theorem fresh_spec (σ : Substitution N) (s : Set N) (hs : s.Finite) :
    IsLeast {z | z ∉ s ∧ σ z = z} (σ.fresh s hs) := by
  have he : {z | z ∉ s ∧ σ z = z} = (s ∪ {z | σ z ≠ z})ᶜ := by ext; simp
  rw [he]
  exact ⟨wellFounded_lt.min_mem (s ∪ {z | σ z ≠ z})ᶜ (hs.union σ.finite).exists_notMem,
    fun _ hx => WellFoundedLT.min_le hx⟩

end Substitution

namespace Agent

/-- Syntax tree height, taking both calls and the inactive agent as leaves. -/
def depth : Agent N arity → ℕ
  | .nil | .call .. => 0
  | .out _ _ p | .inp _ _ p | .tau p | .nu _ p | .guard _ _ p => p.depth + 1
  | .par p q | .sum p q => max p.depth q.depth + 1

private theorem depth_lt_succ {p : Agent N arity} (r : {q : Agent N arity // q.depth = p.depth}) :
    r.val.depth < p.depth + 1 := Nat.lt_succ_of_le r.property.le

variable [Infinite N] [LinearOrder N] [WellFoundedLT N]

/-- Binder chosen for `y` with original body `p` and substituted body `q`. Exclude the
free names of `(y)p` and of `q`, as well as the names moved by `σ`. -/
def binder (p q : Agent N arity) (y : N) (σ : Substitution N) : N :=
  σ.fresh ((p.fn \ {y}) ∪ q.fn) (p.finite_fn.sdiff.union q.finite_fn)

/-- Substitution paired with its depth invariant. The second substitution below a binder
acts on a renamed body, which is smaller than the enclosing agent by this invariant. -/
def substAux (p : Agent N arity) (σ : Substitution N) : {q : Agent N arity //
    q.depth = p.depth} :=
  match p with
  | .nil => ⟨.nil, rfl⟩
  | .call a args => ⟨.call a (σ ∘ args), rfl⟩
  | .out x y p =>
    let q := substAux p σ
    ⟨.out (σ x) (σ y) q.val, congrArg Nat.succ q.property⟩
  | .guard x y p =>
    let q := substAux p σ
    ⟨.guard (σ x) (σ y) q.val, congrArg Nat.succ q.property⟩
  | .tau p =>
    let q := substAux p σ
    ⟨.tau q.val, congrArg Nat.succ q.property⟩
  | .par p q =>
    let r := substAux p σ
    let s := substAux q σ
    ⟨.par r.val s.val, by simp only [depth, r.property, s.property]⟩
  | .sum p q =>
    let r := substAux p σ
    let s := substAux q σ
    ⟨.sum r.val s.val, by simp only [depth, r.property, s.property]⟩
  | .inp x y p =>
    let w := p.binder (substAux p σ).val y σ
    let r := substAux p (.single y w)
    have hr : r.val.depth = p.depth := r.property
    let q := substAux r.val σ
    ⟨.inp (σ x) w q.val, congrArg Nat.succ (q.property.trans hr)⟩
  | .nu y p =>
    let w := p.binder (substAux p σ).val y σ
    let r := substAux p (.single y w)
    have hr : r.val.depth = p.depth := r.property
    let q := substAux r.val σ
    ⟨.nu w q.val, congrArg Nat.succ (q.property.trans hr)⟩
termination_by p.depth
decreasing_by
  all_goals simp only [depth]
  all_goals first | apply depth_lt_succ | omega

/-- Capture-avoiding substitution on raw agents. At each binder first compute the fresh
name using the substituted body, then rename the binder in the original body before applying
`σ`. This order matters for nested binders because agents retain their literal spelling.

Source: [R. Milner, J. Parrow and D. Walker, *A calculus of mobile processes, II*
(§1.1, Definitions 1–7) (not read; unverified)][milner1992mobileii]. -/
def subst (p : Agent N arity) (σ : Substitution N) : Agent N arity := (substAux p σ).val

variable (σ : Substitution N) (x y : N) (p q : Agent N arity)

@[simp] theorem subst_nil : (nil : Agent N arity).subst σ = nil := by
  rw [subst, substAux]

@[simp] theorem subst_out : (out x y p).subst σ = out (σ x) (σ y) (p.subst σ) := by
  rw [subst, substAux]; rfl

@[simp] theorem subst_guard : (guard x y p).subst σ = guard (σ x) (σ y) (p.subst σ) := by
  rw [subst, substAux]; rfl

@[simp] theorem subst_tau : (tau p).subst σ = tau (p.subst σ) := by
  rw [subst, substAux]; rfl

@[simp] theorem subst_par : (par p q).subst σ = par (p.subst σ) (q.subst σ) := by
  rw [subst, substAux]; rfl

@[simp] theorem subst_sum : (sum p q).subst σ = sum (p.subst σ) (q.subst σ) := by
  rw [subst, substAux]; rfl

@[simp] theorem subst_call (a : I) (args : Fin (arity a) → N) :
    (call a args : Agent N arity).subst σ = call a (σ ∘ args) := by
  rw [subst, substAux]

/-- Substitution changes the subject of an input outside the scope of its binder. -/
theorem subst_inp : (inp x y p).subst σ =
    let w := p.binder (p.subst σ) y σ
    inp (σ x) w ((p.subst (.single y w)).subst σ) := by
  rw [subst, substAux]; rfl

/-- Substitution under restriction first renames the restricted name throughout the body. -/
theorem subst_nu : (nu y p).subst σ =
    let w := p.binder (p.subst σ) y σ
    nu w ((p.subst (.single y w)).subst σ) := by
  rw [subst, substAux]; rfl

end Agent

/-- Late labels: silence, free output, input and bound output. -/
inductive Action (N : Type*) where
  | tau
  | out (x y : N)
  | inp (x y : N)
  | boundOut (x y : N)

/-- Only inputs and bound outputs bind their object name. -/
def Action.bn : Action N → Set N
  | .tau | .out .. => ∅
  | .inp _ y | .boundOut _ y => {y}

/-- All names in a label, including bound ones. -/
def Action.names : Action N → Set N
  | .tau => ∅
  | .out x y | .inp x y | .boundOut x y => {x, y}

/-- Late labelled transitions of raw π-agents over an infinite well-ordered name type.
The least relation generated by these rules unfolds calls using `e`, allows independent
parallel steps only when the label binds no free name of the other agent, and delays
instantiation of an input until communication. Closing a bound output restricts the
shared name around both derivatives. There is no rule for α-conversion or congruence.

Source: [R. Milner, J. Parrow and D. Walker, *A calculus of mobile processes, II*
(§§1.2–1.3, Definition 8 and Tables 1–2) (not read; unverified)][milner1992mobileii]. -/
inductive Step [Infinite N] [LinearOrder N] [WellFoundedLT N] (e : Equations N arity) :
    Agent N arity → Action N → Agent N arity → Prop where
  | tau {p : Agent N arity} : Step e (.tau p) .tau p
  | out {x y : N} {p : Agent N arity} : Step e (.out x y p) (.out x y) p
  | inp {x z w : N} {p : Agent N arity} :
      w ∉ (Agent.nu z p).fn → Step e (.inp x z p) (.inp x w) (p.subst (.single z w))
  | sumL {p p' q : Agent N arity} {α : Action N} :
      Step e p α p' → Step e (.sum p q) α p'
  | sumR {p q q' : Agent N arity} {α : Action N} :
      Step e q α q' → Step e (.sum p q) α q'
  | guard {x : N} {p p' : Agent N arity} {α : Action N} :
      Step e p α p' → Step e (.guard x x p) α p'
  | call {a : I} {args : Fin (arity a) → N} {p' : Agent N arity} {α : Action N} :
      Step e ((e.body a).subst (.actuals e a args)) α p' → Step e (.call a args) α p'
  | parL {p p' q : Agent N arity} {α : Action N} :
      Step e p α p' → Disjoint α.bn q.fn → Step e (.par p q) α (.par p' q)
  | parR {p q q' : Agent N arity} {α : Action N} :
      Step e q α q' → Disjoint α.bn p.fn → Step e (.par p q) α (.par p q')
  | commL {x y z : N} {p p' q q' : Agent N arity} :
      Step e p (.out x y) p' → Step e q (.inp x z) q' →
      Step e (.par p q) .tau (.par p' (q'.subst (.single z y)))
  | commR {x y z : N} {p p' q q' : Agent N arity} :
      Step e p (.inp x z) p' → Step e q (.out x y) q' →
      Step e (.par p q) .tau (.par (p'.subst (.single z y)) q')
  | closeL {x w : N} {p p' q q' : Agent N arity} :
      Step e p (.boundOut x w) p' → Step e q (.inp x w) q' →
      Step e (.par p q) .tau (.nu w (.par p' q'))
  | closeR {x w : N} {p p' q q' : Agent N arity} :
      Step e p (.inp x w) p' → Step e q (.boundOut x w) q' →
      Step e (.par p q) .tau (.nu w (.par p' q'))
  | nu {y : N} {p p' : Agent N arity} {α : Action N} :
      Step e p α p' → y ∉ α.names → Step e (.nu y p) α (.nu y p')
  | openOut {x y w : N} {p p' : Agent N arity} :
      Step e p (.out x y) p' → y ≠ x → w ∉ (Agent.nu y p').fn →
      Step e (.nu y p) (.boundOut x w) (p'.subst (.single y w))

end Cslib.PiCalculus.Late
