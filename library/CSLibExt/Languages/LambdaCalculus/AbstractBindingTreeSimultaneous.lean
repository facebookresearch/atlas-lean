/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LambdaCalculus.AbstractBindingTreeOperations

/-!
# Abstraction and simultaneous substitution on abstract binding trees

For distinct names `x₁, …, xₖ`, a tree `t` has an abstraction `x₁ … xₖ. t`, in which the free
occurrences of these names refer to `k` new binder slots, and a simultaneous substitution
`t[a₁, …, aₖ / x₁, …, xₖ]`. Filling the new slots of the abstraction with `a₁, …, aₖ` gives this
substitution. Bound names can be changed to fresh ones, and substitution goes under an
abstraction whose names are not substituted for and are not free in the replacements.

The names are a map `xs : Fin k ↪ Name`, so they are distinct, and `Fin.find?` looks up the
position of a name among them.

## References

* [The Univalent Foundations Program, *Homotopy Type Theory: Univalent Foundations of
  Mathematics* (§1.2, pp. 22–23; Appendix A, Preliminaries, p. 429)][ufp2013hott] (abstraction,
  change of bound names, single and simultaneous substitution).
* Robert Harper, *Practical Foundations for Programming Languages*, 2nd ed., Cambridge University
  Press, 2016, §1.2 “Abstract Binding Trees”.
-/

@[expose] public section

universe u v

namespace Cslib.Languages.AbstractBindingTree

variable {Op : Type u} {arity : Op → ℕ} {binds : (o : Op) → Fin (arity o) → ℕ}
  {Name : Type v} {n m l k : ℕ}

/-- **Parallel substitution.** Replace each free name `y` of a tree by the tree `σ y` and each
surrounding slot `i` by the tree `τ i`. An argument of an operator keeps its own slots; there, the
surrounding slots of all replacements are shifted past the new ones, so none is captured. -/
def parallelSubst : {n m : ℕ} → (Name → AbstractBindingTree arity binds Name m) →
    (Fin n → AbstractBindingTree arity binds Name m) →
      AbstractBindingTree arity binds Name n → AbstractBindingTree arity binds Name m
  | _, _, σ, _, .fvar y => σ y
  | _, _, _, τ, .bvar i => τ i
  | _, m, σ, τ, .op o args => .op o fun i => (args i).parallelSubst
      (fun y => (σ y).renameBound (Fin.natAdd (binds o i)))
      (Fin.append (fun j => .bvar (Fin.castAdd m j))
        (fun j => (τ j).renameBound (Fin.natAdd (binds o i))))
termination_by structural _ _ _ _ t => t

@[simp] private theorem parallelSubst_fvar (σ : Name → AbstractBindingTree arity binds Name m)
    (τ : Fin n → AbstractBindingTree arity binds Name m) (y : Name) :
    (fvar y).parallelSubst σ τ = σ y := rfl

@[simp] private theorem parallelSubst_bvar (σ : Name → AbstractBindingTree arity binds Name m)
    (τ : Fin n → AbstractBindingTree arity binds Name m) (i : Fin n) :
    (bvar i).parallelSubst σ τ = τ i := rfl

private theorem parallelSubst_op (σ : Name → AbstractBindingTree arity binds Name m)
    (τ : Fin n → AbstractBindingTree arity binds Name m) (o : Op)
    (args : (i : Fin (arity o)) → AbstractBindingTree arity binds Name (binds o i + n)) :
    (op o args).parallelSubst σ τ = op o fun i => (args i).parallelSubst
      (fun y => (σ y).renameBound (Fin.natAdd (binds o i)))
      (Fin.append (fun j => .bvar (Fin.castAdd m j))
        (fun j => (τ j).renameBound (Fin.natAdd (binds o i)))) := rfl

private theorem renameBound_op (f : Fin n → Fin m) (o : Op)
    (args : (i : Fin (arity o)) → AbstractBindingTree arity binds Name (binds o i + n)) :
    (op o args).renameBound f = op o fun i => (args i).renameBound
      (Fin.append (Fin.castAdd m) (fun j => Fin.natAdd (binds o i) (f j))) := rfl

-- Only the replacements of the free names of a tree matter.
private theorem parallelSubst_congr [DecidableEq Name]
    {σ σ' : Name → AbstractBindingTree arity binds Name m}
    (τ : Fin n → AbstractBindingTree arity binds Name m)
    (t : AbstractBindingTree arity binds Name n)
    (h : ∀ y ∈ t.freeVars, σ y = σ' y) : t.parallelSubst σ τ = t.parallelSubst σ' τ := by
  induction t generalizing m with
  | fvar y => exact h y (by simp)
  | bvar i => rfl
  | op o args ih =>
    rw [parallelSubst_op, parallelSubst_op]
    congr 1
    funext i
    exact ih i _ fun y hy => by rw [h y ((mem_freeVars_op _ _ _).2 ⟨i, hy⟩)]

private theorem renameBound_eq_parallelSubst (f : Fin n → Fin m)
    (t : AbstractBindingTree arity binds Name n) :
    t.renameBound f = t.parallelSubst .fvar (fun i => .bvar (f i)) := by
  induction t generalizing m with
  | fvar y => simp
  | bvar i => simp
  | op o args ih =>
    rw [parallelSubst_op, renameBound_op]
    congr 1
    funext i
    rw [ih]
    congr 1
    funext j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp

@[simp] private theorem parallelSubst_renameBound (f : Fin n → Fin m)
    (σ : Name → AbstractBindingTree arity binds Name l)
    (τ : Fin m → AbstractBindingTree arity binds Name l)
    (t : AbstractBindingTree arity binds Name n) :
    (t.renameBound f).parallelSubst σ τ = t.parallelSubst σ (fun i => τ (f i)) := by
  induction t generalizing m l with
  | fvar y => simp
  | bvar i => simp
  | op o args ih =>
    rw [parallelSubst_op, renameBound_op, parallelSubst_op]
    congr 1
    funext i
    rw [ih]
    congr 1
    funext j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp

private theorem renameBound_parallelSubst (f : Fin m → Fin l)
    (σ : Name → AbstractBindingTree arity binds Name m)
    (τ : Fin n → AbstractBindingTree arity binds Name m)
    (t : AbstractBindingTree arity binds Name n) :
    (t.parallelSubst σ τ).renameBound f =
      t.parallelSubst (fun y => (σ y).renameBound f) (fun i => (τ i).renameBound f) := by
  have hr {a b c : ℕ} (g : Fin a → Fin b) (h : Fin b → Fin c)
      (s : AbstractBindingTree arity binds Name a) :
      (s.renameBound g).renameBound h = s.renameBound (fun i => h (g i)) := by
    rw [renameBound_eq_parallelSubst h, parallelSubst_renameBound, ← renameBound_eq_parallelSubst]
  induction t generalizing m l with
  | fvar y => simp
  | bvar i => simp
  | op o args ih =>
    rw [parallelSubst_op, renameBound_op, parallelSubst_op]
    congr 1
    funext i
    rw [ih]
    congr 1
    · funext y
      simp [hr]
    · funext j
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp [hr]

/-- **Fusion of parallel substitutions.** Substituting by `σ, τ` and then by `σ', τ'` is a single
parallel substitution, whose replacements are those of `σ` and `τ` after substitution by
`σ', τ'`. -/
theorem parallelSubst_parallelSubst (σ : Name → AbstractBindingTree arity binds Name m)
    (τ : Fin n → AbstractBindingTree arity binds Name m)
    (σ' : Name → AbstractBindingTree arity binds Name l)
    (τ' : Fin m → AbstractBindingTree arity binds Name l)
    (t : AbstractBindingTree arity binds Name n) :
    (t.parallelSubst σ τ).parallelSubst σ' τ' =
      t.parallelSubst (fun y => (σ y).parallelSubst σ' τ')
        (fun i => (τ i).parallelSubst σ' τ') := by
  induction t generalizing m l with
  | fvar y => simp
  | bvar i => simp
  | op o args ih =>
    simp only [parallelSubst_op]
    congr 1
    funext i
    rw [ih]
    congr 1
    · funext y
      simp [renameBound_parallelSubst]
    · funext j
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp [renameBound_parallelSubst]

private theorem parallelSubst_self (t : AbstractBindingTree arity binds Name n) :
    t.parallelSubst .fvar .bvar = t := by
  induction t with
  | fvar y => rfl
  | bvar i => rfl
  | op o args ih =>
    rw [parallelSubst_op]
    congr 1
    funext i
    refine Eq.trans ?_ (ih i)
    congr 1
    funext j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp

/-- **Renaming every slot to itself** changes nothing. -/
theorem renameBound_self (t : AbstractBindingTree arity binds Name n) :
    t.renameBound (fun i => i) = t :=
  (renameBound_eq_parallelSubst _ t).trans (parallelSubst_self t)

/-- **The one-element list of names.** The name `x`, as a tuple of one name. -/
def singleName (x : Name) : Fin 1 ↪ Name := ⟨fun _ => x, Function.injective_of_subsingleton _⟩

variable [DecidableEq Name]

/-- **Simultaneous capture-avoiding substitution** `t[a₁, …, aₖ / x₁, …, xₖ]`. For distinct names
`xs`, replace every free occurrence of `xs i` in `t` by `as i`, all at once: the names `xs` that
are free in the replacements are not substituted for again. Other free names and all slots
stay. The trees `t` and `as i` have the same surrounding slots.

Source: [The Univalent Foundations Program, *Homotopy Type Theory: Univalent Foundations of
Mathematics* (Appendix A, Preliminaries, p. 429)][ufp2013hott]. -/
def substNames (xs : Fin k ↪ Name) (as : Fin k → AbstractBindingTree arity binds Name n)
    (t : AbstractBindingTree arity binds Name n) : AbstractBindingTree arity binds Name n :=
  t.parallelSubst (fun y => (Fin.find? fun i => decide (xs i = y)).elim (.fvar y) as) .bvar

/-- **Abstraction** `x₁ … xₖ. t`. For distinct names `xs`, make every free occurrence of `xs i` in
`t` refer to the new slot `i`. The new slots come before the surrounding slots of `t`; other free
names stay.

Source: [The Univalent Foundations Program, *Homotopy Type Theory: Univalent Foundations of
Mathematics* (Appendix A, Preliminaries, p. 429)][ufp2013hott]. -/
def abstractNames (xs : Fin k ↪ Name) (t : AbstractBindingTree arity binds Name n) :
    AbstractBindingTree arity binds Name (k + n) :=
  t.parallelSubst
    (fun y => (Fin.find? fun i => decide (xs i = y)).elim (.fvar y)
      fun i => .bvar (Fin.castAdd n i))
    (fun j => .bvar (Fin.natAdd k j))

/-- **Instantiation of an abstraction.** Fill the first `k` slots of `t` with the trees `as`,
which have the remaining slots of `t` as surrounding slots. -/
def instantiate (t : AbstractBindingTree arity binds Name (k + n))
    (as : Fin k → AbstractBindingTree arity binds Name n) :
    AbstractBindingTree arity binds Name n :=
  t.parallelSubst .fvar (Fin.append as .bvar)

-- Looking up the `i`th of distinct names finds `i`.
private theorem elim_find {α : Type*} (xs : Fin k ↪ Name) (d : α)
    (as : Fin k → α) (i : Fin k) : (Fin.find? fun j => decide (xs j = xs i)).elim d as = as i := by
  have h : i ∈ Fin.find? fun j => decide (xs j = xs i) :=
    Fin.mem_find?_iff.mpr ⟨by simp, fun j hj => by simpa using hj.ne⟩
  rw [show (Fin.find? fun j => decide (xs j = xs i)) = some i from h, Option.elim_some]

-- Looking up a name that does not occur finds nothing.
private theorem elim_find_none {α : Type*} {xs : Fin k → Name} {y : Name} (h : ∀ i, xs i ≠ y)
    (d : α) (as : Fin k → α) : (Fin.find? fun j => decide (xs j = y)).elim d as = d := by
  rw [Fin.find?_eq_none_iff.mpr fun i => by simpa using h i, Option.elim_none]

/-- **Substitution at a substituted name.** The free name `xs i` becomes `as i`. -/
@[simp] theorem substNames_fvar_self (xs : Fin k ↪ Name)
    (as : Fin k → AbstractBindingTree arity binds Name n) (i : Fin k) :
    substNames xs as (fvar (xs i)) = as i := elim_find ..

/-- **Substitution at another name.** A free name not among `xs` stays. -/
theorem substNames_fvar_of_ne {xs : Fin k ↪ Name} {y : Name} (h : ∀ i, xs i ≠ y)
    (as : Fin k → AbstractBindingTree arity binds Name n) :
    substNames xs as (fvar y) = fvar y := elim_find_none h ..

/-- **Simultaneous substitution in an application.** Substitute in each argument, shifting the
surrounding slots of the replacements past the slots of that argument. -/
theorem substNames_op (xs : Fin k ↪ Name) (as : Fin k → AbstractBindingTree arity binds Name n)
    (o : Op) (args : (i : Fin (arity o)) → AbstractBindingTree arity binds Name (binds o i + n)) :
    substNames xs as (op o args) = op o fun i =>
      substNames xs (fun j => (as j).renameBound (Fin.natAdd (binds o i))) (args i) := by
  rw [substNames, parallelSubst_op]
  congr 1
  funext i
  rw [substNames]
  congr 1
  · funext y
    cases Fin.find? fun i => decide (xs i = y) <;> simp
  · funext j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp

/-- **Single substitution is simultaneous substitution for one name.** -/
theorem subst_eq_substNames (x : Name) (s t : AbstractBindingTree arity binds Name n) :
    t[x := s] = substNames (singleName x) (fun _ => s) t := by
  induction t with
  | fvar y =>
    rw [subst_fvar]
    split
    · subst y
      exact (substNames_fvar_self (singleName x) (fun _ => s) 0).symm
    · rename_i h
      exact (substNames_fvar_of_ne (fun _ hi => h hi.symm) _).symm
  | bvar i => rw [subst_bvar]; rfl
  | op o args ih =>
    rw [subst_op, substNames_op]
    congr 1
    funext i
    exact ih i _

/-- **Instantiating an abstraction is substitution.** Filling the slots of `x₁ … xₖ. t` with
`a₁, …, aₖ` gives `t[a₁, …, aₖ / x₁, …, xₖ]`.

Source: [The Univalent Foundations Program, *Homotopy Type Theory: Univalent Foundations of
Mathematics* (Appendix A, Preliminaries, p. 429)][ufp2013hott]. -/
theorem instantiate_abstractNames (xs : Fin k ↪ Name)
    (as : Fin k → AbstractBindingTree arity binds Name n)
    (t : AbstractBindingTree arity binds Name n) :
    (abstractNames xs t).instantiate as = substNames xs as t := by
  rw [abstractNames, instantiate, parallelSubst_parallelSubst, substNames]
  congr 1
  · funext y
    cases Fin.find? fun i => decide (xs i = y) <;> simp
  · funext j
    simp

/-- **Change of bound names.** If no name `ys i` is free in `t`, then renaming the `xs i` to the
`ys i` in `t` and abstracting the `ys i` gives the same abstraction as `x₁ … xₖ. t`.

Source: [The Univalent Foundations Program, *Homotopy Type Theory: Univalent Foundations of
Mathematics* (§1.2, p. 23; Appendix A, Preliminaries, p. 429)][ufp2013hott]. -/
theorem abstractNames_substNames {xs ys : Fin k ↪ Name} {t : AbstractBindingTree arity binds Name n}
    (h : ∀ i, ys i ∉ t.freeVars) :
    abstractNames ys (substNames xs (fun i => fvar (ys i)) t) = abstractNames xs t := by
  rw [abstractNames, substNames, parallelSubst_parallelSubst, abstractNames]
  refine (parallelSubst_congr _ _ fun y hy => ?_).trans rfl
  cases Fin.find? fun i => decide (xs i = y) with
  | none =>
    simp only [Option.elim_none, parallelSubst_fvar]
    exact elim_find_none (fun i (hi : ys i = y) => h i (by rwa [hi])) ..
  | some i =>
    simp only [Option.elim_some, parallelSubst_fvar]
    exact elim_find ..

/-- **Vacuous abstraction.** If no name `xs i` is free in `t`, then `x₁ … xₖ. t` is `t` with its
surrounding slots shifted past the `k` new ones, which are not used. -/
theorem abstractNames_eq_renameBound {xs : Fin k ↪ Name}
    {t : AbstractBindingTree arity binds Name n} (h : ∀ i, xs i ∉ t.freeVars) :
    abstractNames xs t = t.renameBound (Fin.natAdd k) := by
  rw [renameBound_eq_parallelSubst]
  exact parallelSubst_congr _ _ fun y hy =>
    elim_find_none (fun i (hi : xs i = y) => h i (by rwa [hi])) ..

/-- **Substitution under an abstraction.** Suppose that the bound names `xs` are different from
all substituted names `ys` and are not free in any replacement `as j`. Then substituting in
`x₁ … xₗ. t` is the same as substituting in `t` and then abstracting. The replacements are shifted
past the `l` new slots. -/
theorem substNames_abstractNames {xs : Fin l ↪ Name} {ys : Fin k ↪ Name}
    (hxy : ∀ i j, xs i ≠ ys j) {as : Fin k → AbstractBindingTree arity binds Name n}
    (ha : ∀ i j, xs i ∉ (as j).freeVars) (t : AbstractBindingTree arity binds Name n) :
    substNames ys (fun j => (as j).renameBound (Fin.natAdd l)) (abstractNames xs t) =
      abstractNames xs (substNames ys as t) := by
  rw [abstractNames, substNames, parallelSubst_parallelSubst, abstractNames, substNames,
    parallelSubst_parallelSubst]
  congr 1
  funext y
  by_cases hx : ∃ i, xs i = y
  · obtain ⟨i, rfl⟩ := hx
    rw [elim_find, elim_find_none (fun j => (hxy i j).symm), parallelSubst_bvar,
      parallelSubst_fvar, elim_find]
  · push Not at hx
    rw [elim_find_none hx, parallelSubst_fvar]
    cases Fin.find? fun i => decide (ys i = y) with
    | none =>
      simp only [Option.elim_none, parallelSubst_fvar]
      exact (elim_find_none hx ..).symm
    | some j =>
      exact (abstractNames_eq_renameBound fun i => ha i j).symm

/-- **Naming the slots of an abstraction.** If no name `xs i` is free in `t`, filling the first
`k` slots of `t` with these names and abstracting them again gives `t`. -/
theorem abstractNames_instantiate {xs : Fin k ↪ Name}
    {t : AbstractBindingTree arity binds Name (k + n)} (h : ∀ i, xs i ∉ t.freeVars) :
    abstractNames xs (t.instantiate fun i => fvar (xs i)) = t := by
  rw [abstractNames, instantiate, parallelSubst_parallelSubst]
  refine Eq.trans ?_ (parallelSubst_self t)
  refine (parallelSubst_congr (σ' := .fvar) _ _ fun y hy => elim_find_none
    (fun i (hi : xs i = y) => h i (by rwa [hi])) ..).trans ?_
  congr 1
  funext j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · rw [Fin.append_left, parallelSubst_fvar, elim_find]
  · simp

/-- **Every tree with `k` more slots is an abstraction.** With infinitely many names, a tree whose
first `k` slots are singled out has the form `x₁ … xₖ. s` for some distinct names and some tree
`s` with the remaining slots. -/
theorem exists_abstractNames_eq [Infinite Name] (t : AbstractBindingTree arity binds Name (k + n)) :
    ∃ (xs : Fin k ↪ Name) (s : AbstractBindingTree arity binds Name n), abstractNames xs s = t :=
  let fresh := t.freeVars.finite_toSet.infinite_compl.natEmbedding
  ⟨Fin.valEmbedding.trans (fresh.trans (Function.Embedding.subtype _)), _,
    abstractNames_instantiate fun i => (fresh i).property⟩

namespace NamedTree

-- The first slot of a scope that carries a name, for a scope extended by inner names.
private theorem find_append (xs : Fin k → Name) (env : Fin n → Name) (y : Name) :
    (Fin.find? fun j => decide (Fin.append xs env j = y)) =
      ((Fin.find? fun i => decide (xs i = y)).map (Fin.castAdd n)).or
        ((Fin.find? fun i => decide (env i = y)).map (Fin.natAdd k)) := by
  cases hx : Fin.find? fun i => decide (xs i = y) with
  | some i =>
    obtain ⟨hi, hlt⟩ := Fin.mem_find?_iff.mp hx
    refine Fin.mem_find?_iff.mpr ⟨by simpa using hi, fun j => ?_⟩
    refine Fin.addCases (fun j hj => ?_) (fun j hj => ?_) j
    · simpa using show ¬decide (xs j = y) = true from hlt j hj
    · have := i.isLt
      simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] at hj
      lia
  | none =>
    cases he : Fin.find? fun i => decide (env i = y) with
    | some i =>
      obtain ⟨hi, hlt⟩ := Fin.mem_find?_iff.mp he
      refine Fin.mem_find?_iff.mpr ⟨by simpa using hi, fun j => ?_⟩
      refine Fin.addCases (fun j _ => ?_) (fun j hj => ?_) j
      · simpa using Fin.find?_eq_none_iff.mp hx j
      · simpa using hlt j (by simpa using hj)
    | none =>
      refine Fin.find?_eq_none_iff.mpr fun j => ?_
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simpa using Fin.find?_eq_none_iff.mp hx j
      · simpa using Fin.find?_eq_none_iff.mp he j

-- Resolution in any scope is resolution in the empty scope followed by capture of its names.
private theorem resolve_eq_parallelSubst (env : Fin n → Name) (t : NamedTree arity binds Name) :
    t.resolve env = (t.resolve Fin.elim0).parallelSubst
      (fun y => (Fin.find? fun i => decide (env i = y)).elim (.fvar y) .bvar) Fin.elim0 := by
  induction t generalizing n with
  | var x =>
    rw [resolve_var_free Fin.elim0 x fun i => i.elim0, parallelSubst_fvar]
    cases h : Fin.find? fun i => decide (env i = x) with
    | none => exact resolve_var_free _ _ (by simpa using h)
    | some i =>
      obtain ⟨hi, hj⟩ := Fin.mem_find?_iff.mp h
      exact resolve_var_bound _ _ _ (by simpa using hi) (by simpa using hj)
  | op o names args ih =>
    rw [resolve_op, resolve_op, parallelSubst_op]
    congr 1
    funext i
    rw [ih, ih i (Fin.append (names i) Fin.elim0), parallelSubst_parallelSubst]
    congr 1
    · funext y
      rw [find_append, find_append]
      cases Fin.find? fun j => decide (names i j = y) with
      | some j =>
        simp only [Option.map_some, Option.some_or, Option.elim_some, parallelSubst_bvar]
        exact (Fin.append_left (fun j => bvar (Fin.castAdd n j)) _ j).symm
      | none => cases h : Fin.find? fun j => decide (env j = y) <;> simp [h]
    · funext j
      exact j.elim0

/-- **Resolution under binders is abstraction.** Resolving a named tree in the scope of binders
`xs` gives the abstraction of the names `xs` in its resolution in the empty scope. -/
theorem resolve_append_elim0 (xs : Fin k ↪ Name) (t : NamedTree arity binds Name) :
    t.resolve (Fin.append xs Fin.elim0) = abstractNames xs (t.resolve Fin.elim0) := by
  rw [resolve_eq_parallelSubst, abstractNames]
  congr 1
  · funext y
    rw [find_append]
    cases Fin.find? fun j => decide (xs j = y) <;> simp
  · funext j
    exact j.elim0

end NamedTree

end Cslib.Languages.AbstractBindingTree
