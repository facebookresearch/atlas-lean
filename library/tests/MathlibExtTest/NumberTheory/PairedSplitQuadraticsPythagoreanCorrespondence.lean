/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PairedSplitQuadraticsPythagoreanCorrespondence
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open MetaMathlibExt Polynomial

example : ∃ u v : ℤ, X^2 + C (29:ℤ)*X + C 210 = (X+C u)*(X+C v) := by
  obtain ⟨e,h,-⟩ := paired_split_quadratics_pythagorean_correspondence
  let t : {z : ℤ × ℤ × ℤ // 0 < z.1 ∧ z.1 < z.2.1 ∧ z.2.1 < z.2.2 ∧
      z.1^2+z.2.1^2=z.2.2^2} := ⟨(20,21,29),by decide⟩
  have H := (e t).property.2.2.1; rw [h] at H; exact H

private abbrev Triples := {t : ℤ × ℤ × ℤ // 0 < t.1 ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧
  t.1 ^ 2 + t.2.1 ^ 2 = t.2.2 ^ 2}
private abbrev Pairs := {s : ℤ × ℤ // 0 < s.1 ∧ 0 < s.2 ∧
  (∃ u v : ℤ, X ^ 2 + C s.1 * X + C s.2 = (X + C u) * (X + C v)) ∧
  ∃ u v : ℤ, X ^ 2 + C s.1 * X + C (-s.2) = (X + C u) * (X + C v)}

-- `(m, n) = (10, 24)` with the factorizations `(X + 4)(X + 6)` and `(X - 2)(X + 12)`, supplied
-- directly; the inverse returns the nonprimitive triple `(6, 8, 10)`.
private def tenTwentyFour : Pairs :=
  ⟨(10, 24), by norm_num, by norm_num,
    ⟨4, 6, by
      rw [show (X + C (4 : ℤ)) * (X + C 6) = X ^ 2 + (C 4 + C 6) * X + C 4 * C 6 by ring,
        ← C_add, ← C_mul]; norm_num⟩,
    ⟨-2, 12, by
      rw [show (X + C (-2 : ℤ)) * (X + C 12) = X ^ 2 + (C (-2) + C 12) * X + C (-2) * C 12 by
        ring, ← C_add, ← C_mul]; norm_num⟩⟩

example : ∃ e : Triples ≃ Pairs, (e.symm tenTwentyFour).val = (6, 8, 10) := by
  obtain ⟨e, -, inv⟩ := paired_split_quadratics_pythagorean_correspondence
  refine ⟨e, ?_⟩
  rw [inv tenTwentyFour 2 14 (by norm_num) (by norm_num)
    (by show (2 : ℤ) ^ 2 = 10 ^ 2 - 4 * 24; norm_num)
    (by show (14 : ℤ) ^ 2 = 10 ^ 2 + 4 * 24; norm_num)]
  rfl
