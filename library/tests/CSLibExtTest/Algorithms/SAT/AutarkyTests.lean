/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.SAT.Autarky
import Mathlib.Data.Fintype.Powerset

/-!
# Tests for autarkies

The examples apply the pure literal rule to $x$ in $(x \vee y) \wedge (\lnot y \vee z) \wedge
(x \vee \lnot z)$, with $x, y, z$ the variables $0, 1, 2$; remove the clauses touched by the autarky
$\{y, z\}$ of $(y \vee \lnot z) \wedge (\lnot y \vee z) \wedge (x \vee w)$, in which neither $y$
nor $z$ is a pure literal; and show that every autarky of $x \wedge \lnot x$ avoids $x$. No example
assumes a hypothesis.
-/

namespace Cslib.Algorithms.SAT.Autarky

open Cslib.Logic.LegacyPL Finset

-- The formula `(x ∨ y) ∧ (¬y ∨ z) ∧ (x ∨ ¬z)`.
private def pureEx : CNF :=
  [[(0, true), (1, true)], [(1, false), (2, true)], [(0, true), (2, false)]]

/-- In $(x \vee y) \wedge (\lnot y \vee z) \wedge (x \vee \lnot z)$ the literal $\lnot x$ occurs
nowhere, so the formula is satisfiable exactly when $\lnot y \vee z$ is. -/
example : CNFSat pureEx ↔ CNFSat [[(1, false), (2, true)]] := by
  have h := cnfSat_iff_pure (φ := pureEx) (x := 0) (b := true) (by decide)
  rwa [show (pureEx.filter fun C => (0, true) ∉ C) = [[(1, false), (2, true)]] by decide] at h

-- The formula `(y ∨ ¬z) ∧ (¬y ∨ z) ∧ (x ∨ w)`.
private def pairEx : CNF :=
  [[(1, true), (2, false)], [(1, false), (2, true)], [(0, true), (3, true)]]

/-- In $(y \vee \lnot z) \wedge (\lnot y \vee z) \wedge (x \vee w)$ both signs of $y$ and of $z$
occur, so neither is a pure literal, and $\{y, z\}$ is an autarky: the formula is satisfiable
exactly when $x \vee w$ is. -/
example : (∀ b : Bool, (∃ C ∈ pairEx, (1, b) ∈ C) ∧ ∃ C ∈ pairEx, (2, b) ∈ C) ∧
    (CNFSat pairEx ↔ CNFSat [[(0, true), (3, true)]]) := by
  refine ⟨by decide, ?_⟩
  have ha : IsAutarky {(1, true), (2, true)} pairEx := ⟨fun x hx => by simp at hx, by decide⟩
  have h := cnfSat_iff ha
  rwa [show (pairEx.filter fun C => Disjoint C.vars (({(1, true), (2, true)} :
    Finset (ℕ × Bool)).image Prod.fst)) = [[(0, true), (3, true)]] by decide] at h

-- The formula `x ∧ ¬x`.
private def contra : CNF := [[(0, true)], [(0, false)]]

/-- Every autarky of the minimally unsatisfiable formula $x \wedge \lnot x$ avoids $x$. -/
example : ∀ α : Finset (ℕ × Bool), IsAutarky α contra → (0, true) ∉ α ∧ (0, false) ∉ α := by
  intro α h
  have hd := disjoint_vars_of_isAutarky (φ := contra) ?_ ?_ h [(0, true)] (by simp [contra])
  · have h0 : (0 : ℕ) ∉ α.image Prod.fst :=
      disjoint_left.1 hd (CNFClause.mem_vars.2 ⟨true, by simp⟩)
    exact ⟨fun h' => h0 (mem_image.2 ⟨_, h', rfl⟩), fun h' => h0 (mem_image.2 ⟨_, h', rfl⟩)⟩
  · rintro ⟨v, hv⟩
    obtain ⟨x, b, h1, h1'⟩ := hv [(0, true)] (by simp [contra])
    obtain ⟨y, c, h2, h2'⟩ := hv [(0, false)] (by simp [contra])
    simp only [List.mem_singleton, Prod.mk.injEq] at h1 h2
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl⟩ := h2
    rw [h1'] at h2'
    exact Bool.noConfusion h2'
  · intro S hS
    have : ∃ b : Bool, ∀ j ∈ S, ∃ l ∈ contra.get j, l.2 = b := by
      revert S
      decide
    obtain ⟨b, hb⟩ := this
    refine ⟨fun _ => b, fun j hj => ?_⟩
    obtain ⟨⟨x, c⟩, hl, hc⟩ := hb j hj
    exact ⟨x, c, hl, hc.symm⟩

end Cslib.Algorithms.SAT.Autarky
