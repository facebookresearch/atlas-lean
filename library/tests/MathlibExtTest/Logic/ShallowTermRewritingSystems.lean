/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Logic.ShallowTermRewritingSystems

/-!
# Tests for shallow term rewriting systems
-/

@[expose] public section

namespace MathlibExtTest.Logic.ShallowTermRewritingSystems

open FirstOrder.Language FirstOrder.Language.Term FirstOrder.Language.TermRewritingWanted

universe u v w

section General

variable {L : FirstOrder.Language.{u, v}} {V : Type w}

/-- The subterm of a term at the empty position is the term itself. -/
private theorem eq_of_subtermAt_nil {t s : L.Term V} (h : t.SubtermAt [] s) : s = t := by
  cases h
  rfl

/-- The only position of a variable is the empty one, and it holds the variable. -/
private theorem subtermAt_var {x : V} {p : List ℕ} {s : L.Term V}
    (h : (var x : L.Term V).SubtermAt p s) : p = [] ∧ s = var x := by
  cases h
  exact ⟨rfl, rfl⟩

/-- A term has at most one subterm at each position. -/
example {t s s' : L.Term V} {p : List ℕ} (h : t.SubtermAt p s) (h' : t.SubtermAt p s') :
    s = s' := by
  induction h generalizing s' with
  | root t => exact (eq_of_subtermAt_nil h').symm
  | arg f ts i _ ih =>
    generalize hj : (i : ℕ) + 1 = j at h'
    cases h' with
    | arg _ _ i' h'' =>
      obtain rfl : i = i' := Fin.ext (by omega)
      exact ih h''

/-- The argument positions of `f(t₁, …, tₘ)` are numbered from `1` to `m`. -/
example {m : ℕ} (f : L.Functions m) (ts : Fin m → L.Term V) (i : Fin m) :
    (func f ts).SubtermAt [(i : ℕ) + 1] (ts i) :=
  .arg f ts i (.root (ts i))

/-- Every entry of a position is a positive integer. -/
example {t s : L.Term V} {p : List ℕ} (h : t.SubtermAt p s) : ∀ j ∈ p, 1 ≤ j := by
  induction h with
  | root => simp
  | arg _ _ _ _ ih =>
    intro j hj
    rcases List.mem_cons.1 hj with rfl | hj
    · omega
    · exact ih j hj

/-- A variable is a shallow term. -/
private theorem var_isShallow (x : V) : (var x : L.Term V).IsShallow := by
  intro p y h
  obtain ⟨rfl, -⟩ := subtermAt_var h
  simp

/-- A term `f(t₁, …, tₘ)` is shallow exactly when each argument is a variable or has no variable
occurrence. -/
private theorem isShallow_func_iff {m : ℕ} (f : L.Functions m) (ts : Fin m → L.Term V) :
    (func f ts).IsShallow ↔
      ∀ i, (∃ x, ts i = var x) ∨ ∀ (p : List ℕ) (x : V), ¬ (ts i).SubtermAt p (var x) := by
  constructor
  · intro h i
    cases hti : ts i with
    | var x => exact Or.inl ⟨x, rfl⟩
    | func g us =>
      refine Or.inr fun p x hp => ?_
      have hlen := h _ x (.arg f ts i (by rw [hti]; exact hp))
      have hp0 : p = [] := by simpa using hlen
      subst hp0
      cases eq_of_subtermAt_nil hp
  · intro h p x hp
    cases hp with
    | arg _ _ i hi =>
      rcases h i with ⟨y, hy⟩ | hnone
      · rw [hy] at hi
        obtain ⟨rfl, -⟩ := subtermAt_var hi
        simp
      · exact absurd hi (hnone _ _)

/-- The empty set of rules is a shallow term rewriting system over every finite signature. -/
example [Finite ((n : ℕ) × L.Functions n)] :
    IsShallowSystem (∅ : Set (L.Term V × L.Term V)) where
  isSystem :=
    ((termRewritingSemantics L V).isSystem_iff ∅).2 fun _ _ h => absurd h (Set.notMem_empty _)
  finite := Set.finite_empty
  shallow := fun _ _ h => absurd h (Set.notMem_empty _)

end General

section Example

/-- The function symbols of a small signature: a constant `c`, a unary `g` and a binary `f`. -/
inductive Sym : ℕ → Type
  | c : Sym 0
  | g : Sym 1
  | f : Sym 2

/-- The language whose function symbols are those of `Sym`, with no relation symbols. -/
abbrev lang : FirstOrder.Language.{0, 0} := ⟨Sym, fun _ => Empty⟩

/-- The three function symbols of `lang`. -/
private def symbol : Fin 3 → (n : ℕ) × lang.Functions n
  | 0 => ⟨0, Sym.c⟩
  | 1 => ⟨1, Sym.g⟩
  | 2 => ⟨2, Sym.f⟩

/-- The signature of `lang` is finite. -/
instance instFiniteSymbols : Finite ((n : ℕ) × lang.Functions n) :=
  Finite.of_surjective symbol (by
    rintro ⟨n, s⟩
    cases s
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩])

/-- The constant `c` has no variable occurrence. -/
private theorem not_subtermAt_c_var (p : List ℕ) (x : ℕ) :
    ¬ (func Sym.c ![] : lang.Term ℕ).SubtermAt p (var x) := by
  intro h
  cases h with
  | arg _ _ i _ => exact i.elim0

/-- The term `f(x₀, c)` is shallow. -/
private theorem isShallow_f_var_c :
    (func Sym.f ![var 0, func Sym.c ![]] : lang.Term ℕ).IsShallow :=
  (isShallow_func_iff _ _).2 (Fin.forall_fin_two.2 ⟨Or.inl ⟨0, rfl⟩, Or.inr not_subtermAt_c_var⟩)

/-- The term `f(g(x₀), c)` is not shallow: `x₀` occurs in it at the position `[1, 1]`, of depth
`2`. -/
private theorem not_isShallow_f_g_c :
    ¬ (func Sym.f ![func Sym.g ![var 0], func Sym.c ![]] : lang.Term ℕ).IsShallow := by
  intro h
  have h1 : (func Sym.g ![var 0] : lang.Term ℕ).SubtermAt [(↑(0 : Fin 1) : ℕ) + 1] (var 0) :=
    .arg _ _ 0 (.root _)
  have hpos : (func Sym.f ![func Sym.g ![var 0], func Sym.c ![]] : lang.Term ℕ).SubtermAt
      [(↑(0 : Fin 2) : ℕ) + 1, (↑(0 : Fin 1) : ℕ) + 1] (var 0) :=
    .arg _ _ 0 h1
  simpa using h _ _ hpos

/-- The one-rule system `f(x₀, c) → x₀` is a shallow term rewriting system. -/
example : IsShallowSystem
    ({(func Sym.f ![var 0, func Sym.c ![]], var 0)} : Set (lang.Term ℕ × lang.Term ℕ)) where
  isSystem := by
    refine ((termRewritingSemantics lang ℕ).isSystem_iff _).2 fun l r h => ?_
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.1 h)
    refine ⟨(fun _ hx => nomatch hx), ?_⟩
    simp [variablesContained, Term.varFinset, Fin.exists_fin_two]
  finite := Set.finite_singleton _
  shallow := by
    intro l r h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.1 h)
    exact ⟨isShallow_f_var_c, var_isShallow 0⟩

/-- The one-rule system `f(g(x₀), c) → x₀` is not shallow. -/
example : ¬ IsShallowSystem
    ({(func Sym.f ![func Sym.g ![var 0], func Sym.c ![]], var 0)} :
      Set (lang.Term ℕ × lang.Term ℕ)) :=
  fun h => not_isShallow_f_g_c (h.shallow rfl).1

end Example

end MathlibExtTest.Logic.ShallowTermRewritingSystems
