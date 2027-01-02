/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.RankMaxima

/-!
# Tests for the maxima of Kendall's tau and Spearman's footrule

The examples take rankings of $3$ and $4$ items. A ranking of $3$ items and its reverse order
all $3$ pairs differently and have footrule $4 = \lfloor{9/2}\rfloor$. The places $(2, 0, 1)$
against $(0, 1, 2)$ also have footrule $4$, but Kendall's tau $2$: the footrule maximum is
attained by other pairs too. A ranking of $4$ items and its reverse have footrule $8$. No example
assumes a hypothesis.
-/

@[expose] public section

open MetaMathlibExt

namespace MetaMathlibExt.Test.RankMaxima

/-- A ranking of $3$ items and its reverse order all $3$ pairs differently. -/
example : kendallTau ((1 : Equiv.Perm (Fin 3)).trans Fin.revPerm) 1 = 3 :=
  (kendallTau_eq_choose_two_iff _ _).2 fun _ => rfl

/-- A ranking of $3$ items and its reverse have footrule $4$. -/
example : spearmanFootrule ((1 : Equiv.Perm (Fin 3)).trans Fin.revPerm) 1 = 4 :=
  spearmanFootrule_rev 1

/-- The places $(2, 0, 1)$ against $(0, 1, 2)$ have footrule $4$ and Kendall's tau $2$. -/
example : spearmanFootrule (finRotate 3).symm 1 = 4 ∧ kendallTau (finRotate 3).symm 1 = 2 := by
  decide

/-- A ranking of $4$ items and its reverse have footrule $8$. -/
example : spearmanFootrule ((1 : Equiv.Perm (Fin 4)).trans Fin.revPerm) 1 = 8 :=
  spearmanFootrule_rev 1

end MetaMathlibExt.Test.RankMaxima
