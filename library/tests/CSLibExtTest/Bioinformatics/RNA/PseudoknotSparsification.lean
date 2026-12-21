/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.RNA.PseudoknotSparsification

set_option autoImplicit false

/-!
# Checks for candidate sparsification of canonical pseudoknots

A toy model over `WithTop ℤ`:
- the fragment energy `W(x, z)`, minus the number of positions `x, …, z` (`-(z + 1 - x)` with
  subtraction truncated at `0`), which satisfies the concatenation inequality and is `0` on the
  empty range;
- the stacking length `1` for helices whose outer pair ends at `3`, and `0` otherwise;
- the pseudoknot energy `5` when the first helix has stacking length `1`, and `1` otherwise.

The tests check:
- for `i = 0`, `j' = 1` and `b = 0`: the scores with right end `3` at the positions `2` and `3`
  are `-3` and `3`; `2` dominates `3`; `2` is a candidate and `3` is not;
- on positions `0` to `5`: the six index pairs, the four of them that the candidates keep, and
  both minima, `-5`;
- on positions `0` to `2`: the minimum `⊤`;
- the lemma for `i = 0`, `j' = 1` and the right end `5`, and the restriction to candidates on the
  toy model.
-/

open Cslib.Bioinformatics.RNA.PseudoknotSparsification

namespace CSLibExtTest.Bioinformatics.RNA.PseudoknotSparsification

/-- The fragment energy: minus the number of positions `x, …, z`. -/
def toyW (x z : ℕ) : WithTop ℤ := ((-((z + 1 - x : ℕ) : ℤ) : ℤ) : WithTop ℤ)

/-- Stacking length `1` for helices whose outer pair ends at `3`, and `0` otherwise. -/
def toyD (_ y : ℕ) : ℕ := if y = 3 then 1 else 0

/-- Pseudoknot energy `5` when the first helix has stacking length `1`, and `1` otherwise. -/
def toyPKE (_ a _ _ : ℕ) : WithTop ℤ := if a = 1 then 5 else 1

/-- For `i = 0`, `j' = 1` and `b = 0`, the scores with free right end `3` at the positions `2` and
`3` are `-3` and `3`. -/
example : pkScoreC toyW toyD toyPKE 0 1 0 2 3 = ((-3 : ℤ) : WithTop ℤ) ∧
    pkScoreC toyW toyD toyPKE 0 1 0 3 3 = ((3 : ℤ) : WithTop ℤ) := by
  decide

/-- `2` dominates `3` with respect to `(0, 1, 0)`. -/
example : Dominates toyW toyD toyPKE 0 1 0 2 3 := by decide

/-- `2` is a candidate with respect to `(0, 1, 0)`, and `3` is not. -/
example : IsCandidate toyW toyD toyPKE 0 1 0 2 ∧ ¬ IsCandidate toyW toyD toyPKE 0 1 0 3 := by
  decide

/-- The six index pairs on positions `0` to `5`. -/
example : knotPairs toyD 0 5 = {(1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)} := by decide

/-- On positions `0` to `5`, both minima are `-5`, and the candidates keep the index pairs other
than `(1, 3)` and `(1, 4)`. -/
example : knot toyW toyD toyPKE 0 5 = ((-5 : ℤ) : WithTop ℤ) ∧
    sparseKnot toyW toyD toyPKE 0 5 = ((-5 : ℤ) : WithTop ℤ) ∧
    (knotPairs toyD 0 5).filter (fun p => IsCandidate toyW toyD toyPKE 0 p.1 (toyD p.1 5) p.2) =
      {(1, 2), (2, 3), (2, 4), (3, 4)} := by
  decide

/-- The minimum on positions `0` to `2` is `⊤`. -/
example : knot toyW toyD toyPKE 0 2 = ⊤ := by decide

/-- The toy energy satisfies the concatenation inequality. -/
theorem toyW_concat (x y z : ℕ) (hxy : x ≤ y) (hyz : y < z) :
    toyW x z ≤ toyW x y + toyW (y + 1) z := by
  unfold toyW
  rw [← WithTop.coe_add, WithTop.coe_le_coe]
  omega

/-- The toy energy is `0` on the empty range. -/
theorem toyW_empty (x : ℕ) : toyW (x + 1) x = 0 := by
  simp [toyW]

/-- The lemma on the toy model, for `i = 0` and `j' = 1`: for the right end `5`, whose helix has
stacking length `0`, the position `2` scores no worse than `3`. -/
example : pkScore toyW toyD toyPKE 0 1 2 5 ≤ pkScore toyW toyD toyPKE 0 1 3 5 :=
  pkScore_le_of_dominates toyW_concat toyW_empty (b := 0) (by decide) (by decide) (by decide)

/-- The candidate restriction on the toy model, at every pair of positions. -/
example (i j : ℕ) : sparseKnot toyW toyD toyPKE i j = knot toyW toyD toyPKE i j :=
  sparseKnot_eq_knot toyW_concat toyW_empty i j

end CSLibExtTest.Bioinformatics.RNA.PseudoknotSparsification
