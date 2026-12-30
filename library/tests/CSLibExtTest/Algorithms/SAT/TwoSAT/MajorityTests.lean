/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.SAT.TwoSAT.Majority

/-!
# Tests for the majority closure of 2-CNF models

The examples take the variables $x, y, z$ as $0, 1, 2$. The models of $(x \vee y) \wedge \lnot z$
are closed under majority. The models of $x \oplus y \oplus z = 0$, which are $000$, $011$, $101$
and $110$, are not: the majority of $011$, $101$ and $110$ is $111$, so no formula with at most two
literals per clause has exactly these models. The
first example is stated for any three models; the two others have no hypothesis.
-/

namespace Cslib.Algorithms.SAT.TwoSAT.Majority

open Cslib.Logic.LegacyPL
open CSLibExt.Combinatorics.RandomThreeSat (extendAssign)
open BinaryDescendant (majority)

/-- The models of $(x \vee y) \wedge \lnot z$ are closed under majority. -/
example (a b c : Fin 3 → Bool)
    (ha : CNF.Satisfies (extendAssign a) [[(0, true), (1, true)], [(2, false)]])
    (hb : CNF.Satisfies (extendAssign b) [[(0, true), (1, true)], [(2, false)]])
    (hc : CNF.Satisfies (extendAssign c) [[(0, true), (1, true)], [(2, false)]]) :
    CNF.Satisfies (extendAssign (majority id a b c)) [[(0, true), (1, true)], [(2, false)]] :=
  satisfies_majority (by decide) ha hb hc

/-- The majority of $011$, $101$ and $110$ is $111$. -/
example : majority id ![false, true, true] ![true, false, true] ![true, true, false] =
    ![true, true, true] := by
  decide

/-- No formula with at most two literals per clause has exactly the models of
$x \oplus y \oplus z = 0$. -/
example : ¬ ∃ φ : CNF, IsTwoCNF φ ∧
    ∀ x : Fin 3 → Bool, CNF.Satisfies (extendAssign x) φ ↔ (x 0 ^^ x 1 ^^ x 2) = false := by
  rintro ⟨φ, h2, hφ⟩
  have h := satisfies_majority h2 ((hφ ![false, true, true]).2 (by decide))
    ((hφ ![true, false, true]).2 (by decide)) ((hφ ![true, true, false]).2 (by decide))
  have h111 : majority id ![false, true, true] ![true, false, true] ![true, true, false] =
      ![true, true, true] := by
    decide
  rw [h111] at h
  exact absurd ((hφ _).1 h) (by decide)

end Cslib.Algorithms.SAT.TwoSAT.Majority
