/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.IntensionalTypeTheory.Syntax
import Mathlib.Tactic.FinCases

/-!
# Tests for the raw syntax of intensional type theory

The variables are natural numbers. The tests check which arguments each former binds, that bound
names do not matter, that substitution avoids capture, and the operations on contexts.
-/

namespace Cslib.Languages.IntensionalTypeTheory.Tests

open AbstractBindingTree RawExpr

private abbrev E := RawExpr ℕ

-- Compare two applications of one former argument by argument.
local macro "args" : tactic =>
  `(tactic| (refine congrArg (op _) (funext fun i => ?_); fin_cases i))

-- Compute both sides, comparing the arguments of a former where needed.
local syntax "compute" : tactic
local macro_rules
  | `(tactic| compute) => `(tactic| first
    | rfl
    | exact congrArg (op _) (funext fun i => Fin.elim0 i)
    | (args <;> compute))

-- The binder slot that a tree refers to, if it is one.
private def slot {n : ℕ} : AbstractBindingTree Former.arity Former.binds ℕ n → Option ℕ
  | .bvar i => some i
  | _ => none

-- An argument without binders adds no slots to shift past.
private theorem shift_zero (a : E) : a.renameBound (Fin.natAdd 0) = a :=
  (congrArg (fun f => a.renameBound f) (funext fun i => Fin.elim0 i)).trans (renameBound_self a)

private def two (x y : ℕ) (h : x ≠ y := by decide) : Fin 2 ↪ ℕ :=
  ⟨![x, y], fun i j => by fin_cases i <;> fin_cases j <;> simp [h, h.symm]⟩

private def three : Fin 3 ↪ ℕ := Fin.valEmbedding

/-! ### Bound names -/

example : pi 0 (univ 0) (var 0) = pi 1 (univ 0) (var 1) := by compute

-- Consistent renaming to any variable that is not free in the body.
example {x y : ℕ} (A : E) {B : E} (h : y ∉ B.freeVars) : pi x A B = pi y A (B[x := var y]) := by
  rw [subst_eq_substNames]
  args
  · rfl
  · exact (abstractNames_substNames (xs := singleName x) (ys := singleName y) fun _ => h).symm

-- With one name at two nested binders, the variable belongs to the inner one.
example : lam 0 (univ 0) (lam 0 (univ 1) (var 0)) = lam 1 (univ 0) (lam 2 (univ 1) (var 2)) := by
  compute

example : lam 0 (univ 0) (lam 0 (univ 1) (var 0)) ≠ lam 1 (univ 0) (lam 2 (univ 1) (var 1)) := by
  intro h
  have h₁ := congrFun (eq_of_heq (op.inj h).2) (1 : Fin 2)
  have h₂ := congrFun (eq_of_heq (op.inj h₁).2) (1 : Fin 2)
  exact absurd (bvar.inj h₂) (by decide)

-- A named syntactic form with a binder resolves to the corresponding expression.
example (x : ℕ) (names : (i : Fin 2) → Fin (Former.lam.binds i) ↪ ℕ) (h : names 1 = singleName x)
    (A b : NamedTree Former.arity Former.binds ℕ) :
    (NamedTree.op (binds := Former.binds) .lam names fun | (0 : Fin 2) => A | 1 => b).resolve Fin.elim0 =
      lam x (A.resolve Fin.elim0) (b.resolve Fin.elim0) := by
  rw [NamedTree.resolve_op]
  args
  · exact congrArg (fun env => A.resolve env) (funext fun j => Fin.elim0 j)
  · exact (NamedTree.resolve_append_elim0 (names 1) b).trans
      (congrArg (fun xs => abstractNames xs (b.resolve Fin.elim0)) h)

/-! ### Which arguments are bound -/

-- The annotation is outside the scope of the binder.
example : (pi 0 (var 0) (var 0) : E)[0 := (univ 3 : E)] = pi 0 (univ 3) (var 0) := by
  rw [subst_eq_substNames]
  compute

example : (0 : ℕ) ∈ (pi 0 (var 0) (var 0) : E).freeVars :=
  (mem_freeVars_op ..).2 ⟨(0 : Fin 2), by change 0 ∈ (fvar 0 : E).freeVars; simp⟩

example : (0 : ℕ) ∉ (pi 0 (univ 0) (var 0) : E).freeVars := by
  intro h
  obtain ⟨i, hi⟩ := (mem_freeVars_op ..).1 h
  fin_cases i
  · obtain ⟨j, -⟩ := (mem_freeVars_op ..).1 hi
    exact Fin.elim0 j
  · change 0 ∈ (bvar 0 : AbstractBindingTree Former.arity Former.binds ℕ 1).freeVars at hi
    simp at hi

-- The pair eliminator binds `x` in `B`, `z` in `C` and two variables in `g`, none in `A` and `p`.
example : (indSigma 0 (var 0) (var 0) 0 (var 0) (two 0 1) (app (var 0) (var 1)) (var 0) : E)[
    0 := (univ 3 : E)] =
      indSigma 5 (univ 3) (var 5) 6 (var 6) (two 7 8) (app (var 7) (var 8)) (univ 3) := by
  rw [subst_eq_substNames]
  compute

-- The identity eliminator binds three variables in `C` and one in `c`.
example : (indId (var 0) three (idType (var 0) (var 1) (var 2)) 0 (refl (var 0)) (var 0) (var 0)
    (var 0) : E)[0 := (univ 3 : E)] =
      indId (univ 3) three (idType (var 0) (var 1) (var 2)) 9 (refl (var 9)) (univ 3) (univ 3)
        (univ 3) := by
  rw [subst_eq_substNames]
  compute

/-! ### Substitution -/

-- The binder is renamed, so the substituted variable `1` stays free.
example : (lam 1 (univ 0) (var 0) : E)[0 := var 1] = lam 2 (univ 0) (var 1) := by
  rw [subst_eq_substNames]
  compute

example : (lam 1 (univ 0) (var 0) : E)[0 := var 1] ≠ lam 1 (univ 0) (var 1) := by
  rw [subst_eq_substNames]
  intro h
  have h₁ := congrFun (eq_of_heq (op.inj h).2) (1 : Fin 2)
  exact nomatch show none = some 0 from congrArg slot h₁

-- If the bound variable is not substituted for and not free in `a`, substitute in both arguments.
example {x y : ℕ} (hxy : x ≠ y) (A B : E) {a : E} (ha : x ∉ a.freeVars) :
    (pi x A B)[y := a] = pi x (A[y := a]) (B[y := a]) := by
  simp only [subst_eq_substNames]
  refine (substNames_op ..).trans ?_
  args
  · exact congrArg (fun s => substNames (singleName y) (fun _ => s) A) (shift_zero a)
  · exact substNames_abstractNames (xs := singleName x) (ys := singleName y) (fun _ _ => hxy)
      (fun _ _ => ha) B

-- Simultaneous substitution can swap two variables, which successive substitutions do not do.
example : substNames (two 0 1) ![var 1, var 0] (app (var 0) (var 1) : E) =
    app (var 1) (var 0) := by compute

example : (app (var 0) (var 1) : E)[0 := var 1][1 := var 0] = app (var 0) (var 0) := by
  simp only [subst_eq_substNames]
  compute

-- Substituting for no variable changes nothing.
example (xs : Fin 0 ↪ ℕ) (as : Fin 0 → E) :
    substNames xs as (pi 0 (var 1) (app (var 0) (var 1)) : E) =
      pi 0 (var 1) (app (var 0) (var 1)) := by compute

/-! ### Non-dependent types and universes -/

example : arrow (univ 0) (var 1) = pi 0 (univ 0) (var 1 : E) := arrow_eq_pi _ (by simp [var])

example : arrow (univ 0) (var 0) ≠ pi 0 (univ 0) (var 0 : E) := by
  intro h
  have h₁ := congrFun (eq_of_heq (op.inj h).2) (1 : Fin 2)
  exact nomatch show none = some 0 from congrArg slot h₁

example : prod (univ 0) (var 1) = sigma 0 (univ 0) (var 1 : E) := prod_eq_sigma _ (by simp [var])

example {i j : ℕ} (h : (univ i : E) = univ j) : i = j := Former.univ.inj (op.inj h).1

/-! ### Contexts and judgments -/

private def Γ : RawContext ℕ := RawContext.empty.extend 0 (univ 0) (by decide)

private def Δ : RawContext ℕ := ⟨[(2, var 1), (3, var 2)], by decide⟩

example : (RawContext.empty : RawContext ℕ).vars = [] := rfl

example : ((Γ.extend 1 (var 0) (by decide)).append Δ (List.disjoint_left.mpr (by decide))).vars = [0, 1, 2, 3] := rfl

example : Δ[1 := var 0].entries = [(2, var 0), (3, var 2)] := by
  change [(2, (fvar 1 : E)[1 := var 0]), (3, (fvar 2 : E)[1 := var 0])] = _
  rw [subst_fvar, subst_fvar]
  rfl

example : (Γ.append (Δ[1 := var 0]) (by
    rw [RawContext.vars_subst]; exact List.disjoint_left.mpr (by decide))).vars = [0, 2, 3] := by
  refine (List.map_append ..).trans ?_
  exact congrArg ([0] ++ ·) (RawContext.vars_subst Δ 1 (var 0))

example (A B : E) : RawJudgment.typing Γ A B ≠ .eq Γ A A B := nofun

example : (RawJudgment.typing RawContext.empty (lam 0 (univ 0) (var 0)) (arrow (univ 0) (univ 0)) :
    RawJudgment ℕ) = .typing RawContext.empty (lam 1 (univ 0) (var 1))
      (pi 5 (univ 0) (univ 0)) := by
  congr 1
  compute

end Cslib.Languages.IntensionalTypeTheory.Tests
