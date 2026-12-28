/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ACMatchingMemNP

/-! # Tests for the AC-MATCHING certificate -/

namespace MetaMathlibExt.Complexity.NPComplete.ACMatching

-- Symbols f, a, b. The two occurrences of x both denote a.
private def x : Entry := ([(0, 0)], 1, 1, [])
private def a : Entry := ([(1, 1)], 1, 1, [])
private def b : Entry := ([(1, 2)], 2, 2, [])
private def bin (l r : Entry) (k : ℕ) (args : List ℕ) : Entry :=
  ((1, 0) :: (l.1 ++ r.1), k, 0, args)

private def xb := bin x b 3 [1, 2]
private def aa := bin a a 4 [1, 1]
private def pat := bin x xb 5 [1, 1, 2]
private def subj := bin b aa 5 [1, 1, 2]
private def problem : ACMatchingInstance := ([2, 0, 0], [0], 1, pat.1, subj.1)
private def cert : Table := [(x, []), (a, []), (b, []), (xb, [x, b]), (aa, [a, a]),
  (pat, [x, xb]), (subj, [b, aa])]

-- f(x, f(x, b)) matches f(b, f(a, a)) by both AC laws.
private theorem ok : Valid problem cert := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, (pat, [x, xb]), by decide,
    (subj, [b, aa]), by decide, rfl, rfl, rfl⟩
  · unfold Local Node
    decide
  · decide

example : ACMatchingFeasible problem := (sound ok).2

-- Dropping a repeated argument or using an argument's own number must fail.
example : ¬ Node [2, 0, 0] [0] (5, 0, [1, 2]) [x.2, xb.2] := by
  unfold Node
  decide

example : ¬ Local problem cert ((x.1, 1, 0, [1]), []) := by
  unfold Local Node
  decide

-- The same variable cannot acquire a second value elsewhere in the table.
example : ¬ Valid problem (((x.1, b.2), []) :: cert) := by
  intro h
  have bad := (h.2.2.2.2.1 _ List.mem_cons_self (x, []) (by simp [cert])).2 (0, 0)
    (by simp [x]) rfl rfl
  exact absurd bad (by decide)

end MetaMathlibExt.Complexity.NPComplete.ACMatching
