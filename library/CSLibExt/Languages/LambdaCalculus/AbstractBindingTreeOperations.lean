/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LambdaCalculus.AbstractBindingTree
public import Cslib.Foundations.Syntax.HasAlphaEquiv
public import Cslib.Foundations.Syntax.HasSubstitution
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Set.Finite.Basic

/-!
# Operations on abstract binding trees

Name resolution maps a named tree to its binding positions. Its kernel at the empty scope
is α-equivalence: variables agree if they are the same free name or point to corresponding
binders, and applications agree for the same operator with equivalent bodies in every argument.
Free names and capture-avoiding substitution can then be computed on the canonical trees.

## References

* Robert Harper, *Practical Foundations for Programming Languages*, 2nd ed., Cambridge University
  Press, 2016, §1.2 “Abstract Binding Trees” (free variables, α-equivalence and substitution).
-/

public section

universe u v

namespace Cslib.Languages.AbstractBindingTree

variable {Op : Type u} {arity : Op → ℕ} {binds : (o : Op) → Fin (arity o) → ℕ}
  {Name : Type v} {n m : ℕ}

/-- **Named representatives of abstract binding trees.** A representative is a variable name
or an application of an operator `o`. The `i`th argument pairs an ordered tuple of `binds o i`
distinct binder names with a body. These names scope only over that body.
Representative equality retains the binder names. -/
inductive NamedTree {Op : Type u} (arity : Op → ℕ)
    (binds : (o : Op) → Fin (arity o) → ℕ) (Name : Type v) : Type (max u v) where
  /-- An occurrence of the name `x`, interpreted in its enclosing scope. -/
  | var (x : Name)
  /-- An application of `o`, with a distinct name at each binder position of each argument. -/
  | op (o : Op) (names : (i : Fin (arity o)) → Fin (binds o i) ↪ Name)
      (args : Fin (arity o) → NamedTree arity binds Name)

namespace NamedTree

/-- **Name resolution.** For names with decidable equality, an occurrence refers to the first
slot in `env` carrying its name, or stays free if there is no such slot. Each argument adds its
binder names in order before the surrounding scope, allowing inner names to shadow outer ones.
At the root, pass `Fin.elim0` to resolve in the empty surrounding scope. -/
def resolve [DecidableEq Name] : {n : ℕ} → (Fin n → Name) → NamedTree arity binds Name →
    AbstractBindingTree arity binds Name n
  | _, env, .var x => match Fin.find? (fun i => decide (env i = x)) with
    | some i => .bvar i
    | none => .fvar x
  | _, env, .op o names args => .op o fun i => (args i).resolve (Fin.append (names i) env)
termination_by structural _ _ t => t

/-- **Resolution of an unbound occurrence.** If no slot of `env` carries `x`, resolution of
`var x` leaves `x` free. -/
theorem resolve_var_free [DecidableEq Name] (env : Fin n → Name) (x : Name)
    (h : ∀ i, env i ≠ x) :
    (var x : NamedTree arity binds Name).resolve env = .fvar x := by
  simp [resolve, Fin.find?_decide_eq_dite, not_exists.mpr h]

/-- **Resolution of a bound occurrence.** If `env i = x` and no earlier slot carries `x`,
resolution of `var x` refers to slot `i`. -/
theorem resolve_var_bound [DecidableEq Name] (env : Fin n → Name) (x : Name) (i : Fin n)
    (h : env i = x) (hfirst : ∀ j, j < i → env j ≠ x) :
    (var x : NamedTree arity binds Name).resolve env = .bvar i := by
  have hi : i ∈ Fin.find? (fun j => decide (env j = x)) :=
    Fin.mem_find?_iff.mpr (by simpa only [decide_eq_true_eq] using And.intro h hfirst)
  simp [resolve, show Fin.find? (fun j => decide (env j = x)) = some i from hi]

/-- **Resolution under an operator.** Resolve each body after prepending just that argument's
binder names to the scope, in binder order. -/
theorem resolve_op [DecidableEq Name] (env : Fin n → Name) (o : Op)
    (names : (i : Fin (arity o)) → Fin (binds o i) ↪ Name)
    (args : Fin (arity o) → NamedTree arity binds Name) :
    (op o names args).resolve env =
      .op o (fun i => (args i).resolve (Fin.append (names i) env)) := by
  rfl

/-- **α-equivalence in paired scopes.** Compare named trees with their enclosing slots
paired by position: variables are related if they are the same unbound name or refer to the
same first matching slot on their respective sides. Applications are related if they have
one operator and pointwise related bodies, pairing the new binder slots within each argument
by position. These are the generating clauses; no bound name itself must agree. -/
inductive AlphaAt : {n : ℕ} → (Fin n → Name) → (Fin n → Name) →
    NamedTree arity binds Name → NamedTree arity binds Name → Prop where
  /-- Two occurrences of a single name not in either enclosing scope. -/
  | free {n : ℕ} {left right : Fin n → Name} {x : Name}
      (hl : ∀ i, left i ≠ x) (hr : ∀ i, right i ≠ x) : AlphaAt left right (.var x) (.var x)
  /-- Two occurrences whose innermost binders are paired at slot `i`. -/
  | bound {n : ℕ} {left right : Fin n → Name} {x y : Name} {i : Fin n}
      (hl : left i = x) (hr : right i = y) (hl' : ∀ j, j < i → left j ≠ x)
      (hr' : ∀ j, j < i → right j ≠ y) : AlphaAt left right (.var x) (.var y)
  /-- Applications of the same operator with α-equivalent bodies in the extended scopes. -/
  | op {n : ℕ} {left right : Fin n → Name} (o : Op)
      {xs ys : (i : Fin (arity o)) → Fin (binds o i) ↪ Name}
      {as bs : Fin (arity o) → NamedTree arity binds Name}
      (h : ∀ i, AlphaAt (Fin.append (xs i) left) (Fin.append (ys i) right) (as i) (bs i)) :
      AlphaAt left right (.op o xs as) (.op o ys bs)

/-- **α-equivalence of named representatives.** Compare their binding references by `AlphaAt`
starting with no paired surrounding slots. -/
instance : HasAlphaEquiv (NamedTree arity binds Name) where
  AlphaEquiv := AlphaAt Fin.elim0 Fin.elim0

-- Soundness in a pair of scopes is the forward half of the root characterization.
private theorem AlphaAt.resolve_eq [DecidableEq Name] {left right : Fin n → Name}
    {s t : NamedTree arity binds Name} (h : AlphaAt left right s t) :
    s.resolve left = t.resolve right := by
  induction h with
  | free hl hr => rw [resolve_var_free _ _ hl, resolve_var_free _ _ hr]
  | bound hl hr hl' hr' => rw [resolve_var_bound _ _ _ hl hl', resolve_var_bound _ _ _ hr hr']
  | op o _ ih => rw [resolve_op, resolve_op, funext ih]

-- Completeness in a pair of scopes is the reverse half of the root characterization.
private theorem alphaAt_of_resolve_eq [DecidableEq Name] {left right : Fin n → Name}
    {s t : NamedTree arity binds Name} (h : s.resolve left = t.resolve right) :
    AlphaAt left right s t := by
  induction s generalizing n t with
  | var x =>
    cases t with
    | var y =>
      simp only [resolve] at h
      cases hl : Fin.find? (fun j => decide (left j = x)) <;>
        cases hr : Fin.find? (fun j => decide (right j = y)) <;>
          simp only [hl, hr, AbstractBindingTree.fvar.injEq, AbstractBindingTree.bvar.injEq,
            reduceCtorEq] at h
      · subst y
        exact .free (by simpa [Fin.find?_decide_eq_dite] using hl)
          (by simpa [Fin.find?_decide_eq_dite] using hr)
      · subst_vars
        have hl' := Fin.mem_find?_iff.mp hl
        have hr' := Fin.mem_find?_iff.mp hr
        exact .bound (by simpa using hl'.1) (by simpa using hr'.1)
          (by simpa using hl'.2) (by simpa using hr'.2)
    | op p ys bs =>
      simp only [resolve] at h
      split at h <;> contradiction
  | op o xs as ih =>
    cases t with
    | var y =>
      simp only [resolve] at h
      split at h <;> contradiction
    | op p ys bs =>
      rw [resolve_op, resolve_op] at h
      obtain ⟨hop, hab⟩ := AbstractBindingTree.op.inj h
      subst p
      exact .op o fun i => ih i (congrFun (eq_of_heq hab) i)

/-- **Canonical equality characterizes α-equivalence.** For names with decidable equality,
two named representatives are α-equivalent exactly when their resolutions at the empty scope
are equal. Free names must agree, and each bound occurrence must keep its binding position. -/
theorem alphaEquiv_iff_resolve_eq [DecidableEq Name] (s t : NamedTree arity binds Name) :
    s =α t ↔ s.resolve Fin.elim0 = t.resolve Fin.elim0 :=
  ⟨AlphaAt.resolve_eq, alphaAt_of_resolve_eq⟩

end NamedTree

/-- **Free variables of an abstract binding tree.** With decidable equality on names, a free
leaf contributes its name, a bound leaf contributes nothing, and an operator contributes the
finite union from all its argument bodies. A nullary application has no free names. -/
def freeVars [DecidableEq Name] : {n : ℕ} → AbstractBindingTree arity binds Name n → Finset Name
  | _, .fvar x => {x}
  | _, .bvar _ => ∅
  | _, .op _ args => Finset.univ.biUnion fun i => (args i).freeVars
termination_by structural _ t => t

/-- **Free-variable leaf.** Its set of free names is the singleton containing that name. -/
@[simp] theorem freeVars_fvar [DecidableEq Name] (x : Name) :
    (fvar x : AbstractBindingTree arity binds Name n).freeVars = {x} := by rfl

/-- **Bound-variable leaf.** Its set of free names is empty. -/
@[simp] theorem freeVars_bvar [DecidableEq Name] (i : Fin n) :
    (bvar i : AbstractBindingTree arity binds Name n).freeVars = ∅ := by rfl

/-- **Free names in an application.** A name is free precisely when it is free in at least one
argument body. -/
@[simp] theorem mem_freeVars_op [DecidableEq Name] (x : Name) (o : Op)
    (args : (i : Fin (arity o)) → AbstractBindingTree arity binds Name (binds o i + n)) :
    x ∈ (op o args).freeVars ↔ ∃ i, x ∈ (args i).freeVars := by
  simp [freeVars]

-- Reify in an injective scope disjoint from the free names of the tree.
private theorem exists_resolve_eq_in_scope [DecidableEq Name] [Infinite Name]
    (t : AbstractBindingTree arity binds Name n) (env : Fin n → Name)
    (hinj : Function.Injective env) (hf : ∀ j, env j ∉ t.freeVars) :
    ∃ s : NamedTree arity binds Name, s.resolve env = t := by
  induction t with
  | fvar x =>
    refine ⟨.var x, NamedTree.resolve_var_free _ _ fun j hj => hf j ?_⟩
    rw [freeVars_fvar, hj]
    exact Finset.mem_singleton_self _
  | bvar i =>
    exact ⟨.var (env i), NamedTree.resolve_var_bound _ _ _ rfl
      (fun j hj h => (ne_of_lt hj) (hinj h))⟩
  | op o args ih =>
    have hex (i : Fin (arity o)) : ∃ xs : Fin (binds o i) ↪ Name,
        ∃ s : NamedTree arity binds Name, s.resolve (Fin.append xs env) = args i := by
      let forbidden : Finset Name := Finset.univ.image env ∪ (args i).freeVars
      let fresh : ℕ ↪ ((↑forbidden : Set Name)ᶜ : Set Name) :=
        forbidden.finite_toSet.infinite_compl.natEmbedding _
      let xs : Fin (binds o i) ↪ Name :=
        ⟨fun j => (fresh j.val).val, fun _ _ h => Fin.ext (fresh.injective (Subtype.ext h))⟩
      have hx (j : Fin (binds o i)) : xs j ∉ forbidden := (fresh j.val).property
      have hd (j : Fin (binds o i)) (k : Fin _) : xs j ≠ env k := by
        intro h
        apply hx j
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, h.symm⟩)
      refine ⟨xs, ih i (Fin.append xs env)
        (Fin.append_injective_iff.mpr ⟨xs.injective, hinj, hd⟩) ?_⟩
      intro j
      cases j using Fin.addCases with
      | left j =>
        rw [Fin.append_left]
        exact fun h => hx j (Finset.mem_union_right _ h)
      | right j =>
        rw [Fin.append_right]
        exact fun h => hf j ((mem_freeVars_op _ _ _).2 ⟨i, h⟩)
    choose xs ss hs using hex
    exact ⟨.op o xs ss, (NamedTree.resolve_op _ _ _ _).trans (congrArg (op o) (funext hs))⟩

/-- **Every canonical tree has a named representative.** With infinitely many names and
 decidable equality, every tree at depth zero is the resolution of some named tree in the
 empty scope. Local binders can be named without capturing any free name. -/
theorem exists_named_resolve_eq [DecidableEq Name] [Infinite Name]
    (t : AbstractBindingTree arity binds Name 0) :
    ∃ s : NamedTree arity binds Name, s.resolve Fin.elim0 = t :=
  exists_resolve_eq_in_scope t Fin.elim0 (fun i => i.elim0) (fun i => i.elim0)

/-- **Renaming surrounding slots.** Apply `f` to references to the surrounding scope. Leave
free names and locally introduced slots unchanged, lifting `f` past the slots of each argument. -/
@[expose] def renameBound : {n m : ℕ} → (Fin n → Fin m) →
    AbstractBindingTree arity binds Name n → AbstractBindingTree arity binds Name m
  | _, _, _, .fvar x => .fvar x
  | _, _, f, .bvar i => .bvar (f i)
  | _, m, f, .op o args => .op o fun i => (args i).renameBound
      (Fin.append (Fin.castAdd m) (fun j => Fin.natAdd (binds o i) (f j)))
termination_by structural _ _ _ t => t

/-- **Renaming bound slots leaves free leaves free.** The same name is free in the target scope. -/
@[simp] theorem renameBound_fvar (f : Fin n → Fin m) (x : Name) :
    (fvar x : AbstractBindingTree arity binds Name n).renameBound f = .fvar x := by rfl

/-- **Renaming a bound leaf.** Its target slot is `f i`. -/
@[simp] theorem renameBound_bvar (f : Fin n → Fin m) (i : Fin n) :
    (bvar i : AbstractBindingTree arity binds Name n).renameBound f = .bvar (f i) := by rfl

/-- **Capture-avoiding substitution on canonical trees.** For names with decidable equality,
replace free occurrences of `x` by the tree `s` at the same ambient depth. In an argument, shift
the surrounding references of `s` past that argument's new slots. Free names in `s` stay free. -/
protected def subst [DecidableEq Name] (x : Name) : {n : ℕ} →
    AbstractBindingTree arity binds Name n → AbstractBindingTree arity binds Name n →
      AbstractBindingTree arity binds Name n
  | _, s, .fvar y => if y = x then s else .fvar y
  | _, _, .bvar i => .bvar i
  | _, s, .op o args => .op o fun i => AbstractBindingTree.subst x
      (s.renameBound (Fin.natAdd (binds o i))) (args i)
termination_by structural _ _ t => t

/-- **Substitution notation for trees.** `t[x := s]` uses capture-avoiding substitution at the
common depth of `s` and `t`. -/
instance [DecidableEq Name] : HasSubstitution (AbstractBindingTree arity binds Name n) Name
    (AbstractBindingTree arity binds Name n) where
  subst t x s := AbstractBindingTree.subst x s t

/-- **Substitution at a free leaf.** Replace `y` by `s` if `y = x`; otherwise keep the leaf. -/
@[simp] theorem subst_fvar [DecidableEq Name] (x y : Name)
    (s : AbstractBindingTree arity binds Name n) :
    (fvar y)[x := s] = if y = x then s else .fvar y := by rfl

/-- **Substitution at a bound leaf.** The referenced slot is unchanged. -/
@[simp] theorem subst_bvar [DecidableEq Name] (x : Name) (i : Fin n)
    (s : AbstractBindingTree arity binds Name n) :
    (bvar i : AbstractBindingTree arity binds Name n)[x := s] = bvar i := by rfl

/-- **Substitution in an application.** Substitute separately in each argument, shifting the
replacement's surrounding slots by the number of binders local to that argument. -/
theorem subst_op [DecidableEq Name] (x : Name) (s : AbstractBindingTree arity binds Name n)
    (o : Op) (args : (i : Fin (arity o)) → AbstractBindingTree arity binds Name (binds o i + n)) :
    (op o args)[x := s] =
      op o (fun i => (args i)[x := s.renameBound (Fin.natAdd (binds o i))]) := by
  rfl

end Cslib.Languages.AbstractBindingTree
