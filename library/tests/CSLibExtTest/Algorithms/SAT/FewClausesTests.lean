/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.SAT.FewClauses

/-!
# Tests for the least number of clauses of an unsatisfiable formula

The examples take the variables $x$ and $y$ as $0$ and $1$ and $k = 2$. The $4$ clauses
$x \vee y$, $x \vee \lnot y$, $\lnot x \vee y$ and $\lnot x \vee \lnot y$ have no common model,
while any $3$ clauses with $2$ distinct variables each are satisfiable. No example assumes a
hypothesis.
-/

namespace Cslib.Algorithms.SAT.FewClauses

open Cslib.Logic.LegacyPL

/-- The $4$ clauses on $x$ and $y$ have no common model. -/
example : ¬ CNFSat [[(0, true), (1, true)], [(0, true), (1, false)], [(0, false), (1, true)],
    [(0, false), (1, false)]] := by
  rintro ⟨v, hv⟩
  obtain ⟨x₁, b₁, m₁, e₁⟩ := hv [(0, true), (1, true)] (by simp)
  obtain ⟨x₂, b₂, m₂, e₂⟩ := hv [(0, true), (1, false)] (by simp)
  obtain ⟨x₃, b₃, m₃, e₃⟩ := hv [(0, false), (1, true)] (by simp)
  obtain ⟨x₄, b₄, m₄, e₄⟩ := hv [(0, false), (1, false)] (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at m₁ m₂ m₃ m₄
  rcases m₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases m₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases m₃ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases m₄ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp_all

/-- Three of these clauses are satisfiable. -/
example : CNFSat [[(0, true), (1, true)], [(0, true), (1, false)], [(0, false), (1, true)]] :=
  cnfSat_of_length_lt (k := 2) (by decide) (by decide)

end Cslib.Algorithms.SAT.FewClauses
