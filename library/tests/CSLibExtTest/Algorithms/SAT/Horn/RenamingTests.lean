/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.SAT.Horn.Renaming

/-!
# Tests for renaming a CNF formula into a Horn formula

The examples take the variables $x, y, z$ as $0, 1, 2$. Switching $y$ makes
$(x \vee y) \wedge (\lnot x \vee \lnot y)$ Horn, and switching $x$ makes $x \vee x \vee y$ Horn,
whose two copies of $x$ give no pair with each other; no switching makes
$(x \vee y \vee z) \wedge (\lnot x \vee \lnot y \vee \lnot z)$ Horn. No example assumes a
hypothesis.
-/

namespace Cslib.Algorithms.SAT.Horn.Renaming

open Cslib.Logic.LegacyPL Cslib.Algorithms.SAT.Horn
open MetaMathlibExt.Complexity.NPComplete.RenamableHornSubformula

/-- Switching $y$ makes $(x \vee y) \wedge (\lnot x \vee \lnot y)$ a Horn formula. -/
example : IsHorn (switch (fun v => decide (v = 1))
    [[(0, true), (1, true)], [(0, false), (1, false)]]) := by
  decide

/-- Switching $x$ makes $x \vee x \vee y$ a Horn formula; the repeated literal $x$ gives no pair
$x \vee x$, and the pairs of the clause are $x \vee y$ and $y \vee x$, each once for each copy of
$x$. -/
example : IsHorn (switch (fun v => decide (v = 0)) [[(0, true), (0, true), (1, true)]]) ∧
    pairs [[(0, true), (0, true), (1, true)]] =
      [[(0, true), (1, true)], [(0, true), (1, true)], [(1, true), (0, true)],
        [(1, true), (0, true)]] := by
  decide

-- The formula `(x ∨ y ∨ z) ∧ (¬x ∨ ¬y ∨ ¬z)`.
private def allSigns : CNF :=
  [[(0, true), (1, true), (2, true)], [(0, false), (1, false), (2, false)]]

/-- No switching makes $(x \vee y \vee z) \wedge (\lnot x \vee \lnot y \vee \lnot z)$ a Horn
formula. -/
example (S : ℕ → Bool) : ¬ IsHorn (switch S allSigns) := by
  rw [isHorn_switch_iff]
  intro h
  have h01 := h [(0, true), (1, true)] (by decide)
  have h02 := h [(0, true), (2, true)] (by decide)
  have h12 := h [(1, true), (2, true)] (by decide)
  have n01 := h [(0, false), (1, false)] (by decide)
  have n02 := h [(0, false), (2, false)] (by decide)
  have n12 := h [(1, false), (2, false)] (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h01 h02 h12 n01 n02 n12
  cases h0 : S 0 <;> cases h1 : S 1 <;> cases h2 : S 2 <;> grind

end Cslib.Algorithms.SAT.Horn.Renaming
