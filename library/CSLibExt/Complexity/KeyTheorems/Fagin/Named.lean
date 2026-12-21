/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.Fagin.Defs

/-!
# First-order formulas with named variables

`FaginFO` uses de Bruijn indices. Formulas that quantify over tuples are easier to write with
named variables: `NFO` has the same connectives, but `NFO.ex x φ` binds the variable named `x`.
Its semantics `NFO.Eval` is over an arbitrary domain, with an assignment `ℕ → α` that a binder
updates with `Function.update`. `NFO.toFO` compiles a named formula to a `FaginFO` formula, and
`NFO.faginEval_toFO` says the compiled formula means the same thing.

## Main declarations

* `NFO`, `NFO.Eval`, `NFO.free`, `NFO.toFO`.
* Derived connectives `NFO.tt`, `NFO.ff`, `NFO.imp`, `NFO.iff`, `NFO.all`, `NFO.conj`,
  `NFO.disj`, `NFO.exs`, `NFO.alls`, with their evaluation lemmas.
* `NFO.faginEval_toFO`, `NFO.faginESOSat_toFO`: compilation is correct.
* `NFO.eval_congr`, `NFO.eval_equiv`: relevance of the free variables and transport along a
  bijection of domains.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.Fagin

/-- **First-order formulas with named variables.** Variables and relation symbols are natural
numbers. Formulas are built from equations between variables, atomic formulas applying a relation
symbol to a list of variables, negation, conjunction, disjunction, and existential quantification
$\exists x\, \varphi$ binding the variable named $x$. -/
inductive NFO where
  | eq : ℕ → ℕ → NFO
  | rel : ℕ → List ℕ → NFO
  | not : NFO → NFO
  | and : NFO → NFO → NFO
  | or : NFO → NFO → NFO
  | ex : ℕ → NFO → NFO

namespace NFO

variable {α β : Type*}

/-- **Truth of a named formula.** For a domain $\alpha$, relations $S_i$ on lists of elements of
$\alpha$ and an assignment $\rho$ of an element to each variable name: $x_a = x_b$ holds when
$\rho(a) = \rho(b)$; relation symbol $i$ applied to $x_{a_1}, \dots, x_{a_m}$ holds when $S_i$
holds of $[\rho(a_1), \dots, \rho(a_m)]$; the connectives are interpreted as usual; and
$\exists x\, \varphi$ holds when $\varphi$ holds for the assignment that sends $x$ to some element
$a$ and agrees with $\rho$ elsewhere. -/
def Eval (S : ℕ → List α → Prop) : NFO → (ℕ → α) → Prop
  | eq a b, ρ => ρ a = ρ b
  | rel i xs, ρ => S i (xs.map ρ)
  | not φ, ρ => ¬ Eval S φ ρ
  | and φ ψ, ρ => Eval S φ ρ ∧ Eval S ψ ρ
  | or φ ψ, ρ => Eval S φ ρ ∨ Eval S ψ ρ
  | ex x φ, ρ => ∃ a, Eval S φ (Function.update ρ x a)

/-- **Free variables of a named formula.** The names occurring in $\varphi$ outside the scope of
a binder of the same name. -/
def free : NFO → Finset ℕ
  | eq a b => {a, b}
  | rel _ xs => xs.toFinset
  | not φ => φ.free
  | and φ ψ => φ.free ∪ ψ.free
  | or φ ψ => φ.free ∪ ψ.free
  | ex x φ => φ.free.erase x

/-- **Truth.** The sentence $\forall x_0\, (x_0 = x_0)$. -/
def tt : NFO := not (ex 0 (not (eq 0 0)))

/-- **Falsity.** The sentence $\exists x_0\, \lnot(x_0 = x_0)$. -/
def ff : NFO := ex 0 (not (eq 0 0))

/-- **Implication.** For formulas $\varphi$ and $\psi$, the formula $\lnot \varphi \lor \psi$. -/
def imp (φ ψ : NFO) : NFO := or (not φ) ψ

/-- **Equivalence.** For formulas $\varphi$ and $\psi$, the formula
$(\lnot \varphi \lor \psi) \land (\lnot \psi \lor \varphi)$. -/
def iff (φ ψ : NFO) : NFO := and (imp φ ψ) (imp ψ φ)

/-- **Universal quantification.** For a name $x$ and a formula $\varphi$, the formula
$\lnot \exists x\, \lnot \varphi$. -/
def all (x : ℕ) (φ : NFO) : NFO := not (ex x (not φ))

/-- **Conjunction of a list of formulas.** The conjunction $\varphi_1 \land (\varphi_2 \land \dots)$
of a list of named formulas, the true sentence for the empty list. -/
def conj : List NFO → NFO
  | [] => tt
  | φ :: l => and φ (conj l)

/-- **Disjunction of a list of formulas.** The disjunction $\varphi_1 \lor (\varphi_2 \lor \dots)$
of a list of named formulas, the false sentence for the empty list. -/
def disj : List NFO → NFO
  | [] => ff
  | φ :: l => or φ (disj l)

/-- **Existential quantification over a list of names.** For names $x_1, \dots, x_m$ and a formula
$\varphi$, the formula $\exists x_1 \dots \exists x_m\, \varphi$, the first name outermost. -/
def exs : List ℕ → NFO → NFO
  | [], φ => φ
  | x :: xs, φ => ex x (exs xs φ)

/-- **Universal quantification over a list of names.** For names $x_1, \dots, x_m$ and a formula
$\varphi$, the formula $\forall x_1 \dots \forall x_m\, \varphi$, each $\forall x$ written as
$\lnot \exists x\, \lnot$, the first name outermost. -/
def alls : List ℕ → NFO → NFO
  | [], φ => φ
  | x :: xs, φ => all x (alls xs φ)

/-- **Updating an assignment along lists.** For an assignment $\rho$, names $x_1, \dots, x_m$ and
values $a_1, \dots, a_m$, the assignment that sends $x_i$ to $a_i$ (a later name winning if names
repeat) and agrees with $\rho$ elsewhere; names or values beyond the shorter list are ignored. -/
def upds (ρ : ℕ → α) : List ℕ → List α → ℕ → α
  | x :: xs, a :: as => upds (Function.update ρ x a) xs as
  | _, _ => ρ

-- De Bruijn index of a name. In a context `ctx` of bound names (innermost first), a bound name
-- is sent to the position of its innermost binder, and a free name `x` to `ctx.length + x`.
def varIdx (ctx : List ℕ) (x : ℕ) : ℕ :=
  if x ∈ ctx then ctx.idxOf x else ctx.length + x

/-- **Compilation to de Bruijn formulas.** For a context of bound names (innermost first), the
first-order formula with de Bruijn indices obtained by sending each bound name to the position of
its innermost binder in the context, each free name $x$ to $x$ plus the length of the context, and
each named binder to an existential quantifier. -/
def toFO : List ℕ → NFO → FaginFO
  | ctx, eq a b => .eq (varIdx ctx a) (varIdx ctx b)
  | ctx, rel i xs => .rel i (xs.map (varIdx ctx))
  | ctx, not φ => .not (toFO ctx φ)
  | ctx, and φ ψ => .and (toFO ctx φ) (toFO ctx ψ)
  | ctx, or φ ψ => .or (toFO ctx φ) (toFO ctx ψ)
  | ctx, ex x φ => .exists (toFO (x :: ctx) φ)

variable {S : ℕ → List α → Prop}

@[simp] theorem upds_nil (ρ : ℕ → α) (v : List α) : upds ρ [] v = ρ := by
  cases v <;> rfl

@[simp] theorem upds_cons_nil (ρ : ℕ → α) (x : ℕ) (xs : List ℕ) : upds ρ (x :: xs) [] = ρ := rfl

@[simp] theorem upds_cons_cons (ρ : ℕ → α) (x : ℕ) (xs : List ℕ) (a : α) (v : List α) :
    upds ρ (x :: xs) (a :: v) = upds (Function.update ρ x a) xs v := rfl

@[simp] theorem eval_tt (ρ : ℕ → α) : Eval S tt ρ := by
  simp [tt, Eval]

@[simp] theorem eval_ff (ρ : ℕ → α) : ¬ Eval S ff ρ := by
  simp [ff, Eval]

@[simp] theorem eval_imp (φ ψ : NFO) (ρ : ℕ → α) :
    Eval S (imp φ ψ) ρ ↔ (Eval S φ ρ → Eval S ψ ρ) := by
  simp only [imp, Eval]
  tauto

@[simp] theorem eval_iff (φ ψ : NFO) (ρ : ℕ → α) :
    Eval S (iff φ ψ) ρ ↔ (Eval S φ ρ ↔ Eval S ψ ρ) := by
  simp only [iff, Eval, eval_imp]
  tauto

@[simp] theorem eval_all (x : ℕ) (φ : NFO) (ρ : ℕ → α) :
    Eval S (all x φ) ρ ↔ ∀ a, Eval S φ (Function.update ρ x a) := by
  simp [all, Eval]

@[simp] theorem eval_conj (l : List NFO) (ρ : ℕ → α) :
    Eval S (conj l) ρ ↔ ∀ φ ∈ l, Eval S φ ρ := by
  induction l with
  | nil => simp [conj]
  | cons φ l ih => simp [conj, Eval, ih]

@[simp] theorem eval_disj (l : List NFO) (ρ : ℕ → α) :
    Eval S (disj l) ρ ↔ ∃ φ ∈ l, Eval S φ ρ := by
  induction l with
  | nil => simp [disj]
  | cons φ l ih => simp [disj, Eval, ih]

theorem eval_exs (xs : List ℕ) (φ : NFO) (ρ : ℕ → α) :
    Eval S (exs xs φ) ρ ↔ ∃ v : List α, v.length = xs.length ∧ Eval S φ (upds ρ xs v) := by
  induction xs generalizing ρ with
  | nil =>
    simp only [exs, upds_nil, List.length_nil, List.length_eq_zero_iff]
    exact ⟨fun h => ⟨[], rfl, h⟩, fun ⟨_, _, h⟩ => h⟩
  | cons x xs ih =>
    simp only [exs, Eval, ih]
    constructor
    · rintro ⟨a, v, hv, h⟩
      exact ⟨a :: v, by simp [hv], by simpa using h⟩
    · rintro ⟨v, hv, h⟩
      cases v with
      | nil => simp at hv
      | cons a v => exact ⟨a, v, by simpa using hv, by simpa using h⟩

theorem eval_alls (xs : List ℕ) (φ : NFO) (ρ : ℕ → α) :
    Eval S (alls xs φ) ρ ↔ ∀ v : List α, v.length = xs.length → Eval S φ (upds ρ xs v) := by
  induction xs generalizing ρ with
  | nil =>
    simp only [alls, upds_nil]
    exact ⟨fun h _ _ => h, fun h => h [] rfl⟩
  | cons x xs ih =>
    simp only [alls, eval_all, ih]
    constructor
    · intro h v hv
      cases v with
      | nil => simp at hv
      | cons a v => simpa using h a v (by simpa using hv)
    · intro h a v hv
      simpa using h (a :: v) (by simp [hv])

theorem upds_of_not_mem (ρ : ℕ → α) (xs : List ℕ) (v : List α) {y : ℕ} (hy : y ∉ xs) :
    upds ρ xs v y = ρ y := by
  induction xs generalizing ρ v with
  | nil => simp
  | cons x xs ih =>
    cases v with
    | nil => rfl
    | cons a v =>
      rw [upds_cons_cons, ih _ _ (fun h => hy (List.mem_cons_of_mem _ h)),
        Function.update_of_ne (fun h => hy (by rw [h]; exact List.mem_cons_self))]

-- On distinct names, `upds` sends the `i`-th name to the `i`-th value.
theorem upds_getElem (ρ : ℕ → α) {xs : List ℕ} (hxs : xs.Nodup) {v : List α}
    (hv : v.length = xs.length) (i : ℕ) (hi : i < xs.length) :
    upds ρ xs v xs[i] = v[i] := by
  induction xs generalizing ρ v i with
  | nil => simp at hi
  | cons x xs ih =>
    cases v with
    | nil => simp at hv
    | cons a v =>
      rw [List.nodup_cons] at hxs
      cases i with
      | zero => simp [upds_of_not_mem _ _ _ hxs.1]
      | succ i =>
        simp only [List.getElem_cons_succ, upds_cons_cons]
        exact ih _ hxs.2 (by simpa using hv) i (by simpa using hi)

-- On distinct names, `upds` reads back the values.
theorem map_upds (ρ : ℕ → α) {xs : List ℕ} (hxs : xs.Nodup) {v : List α}
    (hv : v.length = xs.length) : xs.map (upds ρ xs v) = v := by
  apply List.ext_getElem (by simp [hv])
  intro i h₁ _
  simp only [List.getElem_map]
  exact upds_getElem ρ hxs hv i (by simpa using h₁)

@[simp] theorem free_tt : tt.free = ∅ := by
  simp [tt, free]

@[simp] theorem free_ff : ff.free = ∅ := by
  simp [ff, free]

theorem free_conj (l : List NFO) (x : ℕ) : x ∈ (conj l).free ↔ ∃ φ ∈ l, x ∈ φ.free := by
  induction l with
  | nil => simp [conj]
  | cons φ l ih => simp [conj, free, ih]

theorem free_disj (l : List NFO) (x : ℕ) : x ∈ (disj l).free ↔ ∃ φ ∈ l, x ∈ φ.free := by
  induction l with
  | nil => simp [disj]
  | cons φ l ih => simp [disj, free, ih]

theorem free_exs (xs : List ℕ) (φ : NFO) (x : ℕ) :
    x ∈ (exs xs φ).free ↔ x ∈ φ.free ∧ x ∉ xs := by
  induction xs with
  | nil => simp [exs]
  | cons y xs ih =>
    simp only [exs, free, Finset.mem_erase, ih, List.mem_cons]
    tauto

theorem free_alls (xs : List ℕ) (φ : NFO) (x : ℕ) :
    x ∈ (alls xs φ).free ↔ x ∈ φ.free ∧ x ∉ xs := by
  induction xs with
  | nil => simp [alls]
  | cons y xs ih =>
    simp only [alls, all, free, Finset.mem_erase, ih, List.mem_cons]
    tauto

/-- **Truth depends only on the free variables.** For an interpretation $S$ of the relation symbols,
a named formula $\varphi$ and assignments $\rho$, $\rho'$ that agree on the free variables of
$\varphi$, the formula $\varphi$ holds under $\rho$ if and only if it holds under $\rho'$. -/
theorem eval_congr (φ : NFO) {ρ ρ' : ℕ → α} (h : ∀ x ∈ φ.free, ρ x = ρ' x) :
    Eval S φ ρ ↔ Eval S φ ρ' := by
  induction φ generalizing ρ ρ' with
  | eq a b =>
    simp only [free, Finset.mem_insert, Finset.mem_singleton] at h
    simp only [Eval, h a (Or.inl rfl), h b (Or.inr rfl)]
  | rel i xs =>
    simp only [Eval]
    rw [List.map_congr_left (fun x hx => h x (by simpa [free] using hx))]
  | not φ ih =>
    simp only [Eval]
    rw [ih h]
  | and φ ψ ihφ ihψ =>
    simp only [Eval]
    rw [ihφ (fun x hx => h x (Finset.mem_union_left _ hx)),
      ihψ (fun x hx => h x (Finset.mem_union_right _ hx))]
  | or φ ψ ihφ ihψ =>
    simp only [Eval]
    rw [ihφ (fun x hx => h x (Finset.mem_union_left _ hx)),
      ihψ (fun x hx => h x (Finset.mem_union_right _ hx))]
  | ex y φ ih =>
    simp only [Eval]
    refine exists_congr fun a => ih fun x hx => ?_
    by_cases hxy : x = y
    · subst hxy
      simp
    · simp only [Function.update_of_ne hxy]
      exact h x (Finset.mem_erase.2 ⟨hxy, hx⟩)

/-- **Transport along a bijection of domains.** For a bijection $e$ from a domain $\alpha$ to a
domain $\beta$, an interpretation $S$ of the relation symbols on $\alpha$, a named formula $\varphi$
and an assignment $\rho$ in $\alpha$, the formula $\varphi$ holds in $\alpha$ under $S$ and $\rho$
if and only if it holds in $\beta$ under the relations of $S$ carried along $e$ and the assignment
$e \circ \rho$. -/
theorem eval_equiv (e : α ≃ β) (φ : NFO) (ρ : ℕ → α) :
    Eval S φ ρ ↔ Eval (fun i l => S i (l.map e.symm)) φ (e ∘ ρ) := by
  induction φ generalizing ρ with
  | eq a b => simp [Eval]
  | rel i xs => simp [Eval, List.map_map, Function.comp_def]
  | not φ ih =>
    simp only [Eval]
    rw [ih]
  | and φ ψ ihφ ihψ =>
    simp only [Eval]
    rw [ihφ, ihψ]
  | or φ ψ ihφ ihψ =>
    simp only [Eval]
    rw [ihφ, ihψ]
  | ex x φ ih =>
    simp only [Eval]
    constructor
    · rintro ⟨a, h⟩
      refine ⟨e a, ?_⟩
      rw [← Function.comp_update]
      exact (ih _).1 h
    · rintro ⟨b, h⟩
      refine ⟨e.symm b, (ih _).2 ?_⟩
      rw [Function.comp_update, Equiv.apply_symm_apply]
      exact h

/-- The de Bruijn index of a name under one more binder. -/
private theorem varIdx_cons (x : ℕ) (ctx : List ℕ) (y : ℕ) :
    varIdx (x :: ctx) y = if y = x then 0 else varIdx ctx y + 1 := by
  unfold varIdx
  by_cases hyx : y = x
  · subst hyx
    simp
  · by_cases hy : y ∈ ctx
    · simp [hyx, hy, List.idxOf_cons_ne _ (Ne.symm hyx)]
    · simp [hyx, hy]
      omega

/-- **Compilation is correct.** Let $G$ be a graph, $S$ an interpretation of the relation symbols,
$\varphi$ a named formula, $c$ a context of bound names (innermost first), $\rho$ an assignment of
named variables and $\rho'$ an assignment of de Bruijn indices such that
$\rho'(\mathrm{idx}(x)) = \rho(x)$ for every name $x$, where $\mathrm{idx}(x)$ is the position of
the innermost binder of $x$ in $c$ if $x$ occurs in $c$, and $|c| + x$ if $x$ is free. Then the
compiled formula holds under $\rho'$ if and only if $\varphi$ holds under $\rho$. -/
theorem faginEval_toFO (G : FaginGraph) (S : ℕ → List (Fin G.1) → Prop) (φ : NFO) :
    ∀ (ctx : List ℕ) (ρ' ρ : ℕ → Fin G.1), (∀ x, ρ' (varIdx ctx x) = ρ x) →
      (faginEval G ρ' S (toFO ctx φ) ↔ Eval S φ ρ) := by
  induction φ with
  | eq a b =>
    intro ctx ρ' ρ h
    simp only [toFO, faginEval, Eval, h]
  | rel i xs =>
    intro ctx ρ' ρ h
    have h' : ρ' ∘ varIdx ctx = ρ := funext h
    simp only [toFO, faginEval, Eval, List.map_map, h']
  | not φ ih =>
    intro ctx ρ' ρ h
    simp only [toFO, faginEval, Eval, ih ctx ρ' ρ h]
  | and φ ψ ihφ ihψ =>
    intro ctx ρ' ρ h
    simp only [toFO, faginEval, Eval, ihφ ctx ρ' ρ h, ihψ ctx ρ' ρ h]
  | or φ ψ ihφ ihψ =>
    intro ctx ρ' ρ h
    simp only [toFO, faginEval, Eval, ihφ ctx ρ' ρ h, ihψ ctx ρ' ρ h]
  | ex x φ ih =>
    intro ctx ρ' ρ h
    simp only [toFO, faginEval, Eval]
    refine exists_congr fun a => ih (x :: ctx) _ _ fun y => ?_
    rw [varIdx_cons]
    by_cases hyx : y = x
    · subst hyx
      simp
    · simp [hyx, h y]

/-- **Existential second-order satisfaction of a compiled sentence.** For a graph $G$ with at least
one vertex, a number $k$ and a named formula $\varphi$, $G$ satisfies the existential second-order
sentence $k$ with the compiled formula of $\varphi$ (empty context) if and only if there are
relations $R_0, \dots, R_{k-1}$ on lists of vertices such that $\varphi$ holds when relation symbol
$0$ is the edge relation, symbol $j + 1$ is $R_j$ for $j < k$, higher symbols are empty, and every
name denotes vertex $0$. -/
theorem faginESOSat_toFO (G : FaginGraph) (h : 0 < G.1) (k : ℕ) (φ : NFO) :
    faginESOSat G h k (toFO [] φ) ↔ ∃ R : (j : Fin k) → List (Fin G.1) → Prop,
      Eval (faginBase G (fun j => if h' : j < k then R ⟨j, h'⟩ else fun _ => False)) φ
        (fun _ => ⟨0, h⟩) :=
  exists_congr fun _ => faginEval_toFO G _ φ [] _ _ fun _ => rfl

end NFO

end MetaMathlibExt.Complexity.KeyTheorems.Fagin
