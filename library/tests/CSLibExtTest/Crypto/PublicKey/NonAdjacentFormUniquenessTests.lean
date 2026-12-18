/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.PublicKey.NonAdjacentFormUniqueness

/-!
# Tests for the uniqueness of the non-adjacent form

* For Galbraith's worked example $a = 91$, the NAF $(-1, 0, -1, 0, 0, -1, 0, 1)$, least
  significant digit first, is the only NAF of $91$ with a nonzero last digit, and it is the output
  of the right-to-left algorithm.
* For $a = 3$, the NAF $(-1, 0, 1)$ is the only one with a nonzero last digit, while the binary
  expansion $(1, 1)$ is not a NAF.
* The condition on the last digit matters: $(1, 0, 0)$ is also a NAF of $1$.
* The condition $a \ge 1$ matters: no NAF of $0$ has a nonzero last digit.
-/

namespace Cslib.Crypto.PublicKey.NonAdjacentForm

/-- Any NAF of $91$ with a nonzero last digit is Galbraith's expansion. -/
example (ds : List ℤ) (hd : IsNAF 91 ds) (hl : ∃ h : ds ≠ [], ds.getLast h ≠ 0) :
    ds = [-1, 0, -1, 0, 0, -1, 0, 1] :=
  (existsUnique_isNAF (by norm_num)).1 ds _ hd (by decide) hl ⟨by simp, by simp⟩

/-- The right-to-left algorithm computes Galbraith's expansion of $91$. -/
example : naf 91 = [-1, 0, -1, 0, 0, -1, 0, 1] := by
  obtain ⟨hn, hl⟩ := isNAF_naf 91
  have hne : naf 91 ≠ [] := by
    rw [naf_of_ne_zero (by norm_num)]
    exact List.cons_ne_nil _ _
  exact (existsUnique_isNAF (by norm_num)).1 _ _ hn (by decide) ⟨hne, hl hne⟩ ⟨by simp, by simp⟩

/-- The NAF $(-1, 0, 1)$ of $3$ is the only one with a nonzero last digit. -/
example : ∃! ds : List ℤ, IsNAF 3 ds ∧ ∃ h : ds ≠ [], ds.getLast h ≠ 0 :=
  (existsUnique_isNAF (by norm_num)).2

example (ds : List ℤ) (hd : IsNAF 3 ds) (hl : ∃ h : ds ≠ [], ds.getLast h ≠ 0) :
    ds = [-1, 0, 1] :=
  (existsUnique_isNAF (by norm_num)).1 ds _ hd (by decide) hl ⟨by simp, by simp⟩

/-- The binary expansion $(1, 1)$ of $3$ is not a NAF. -/
example : ¬IsNAF 3 [1, 1] := by decide

/-- Trailing zeros give other NAFs, so the condition on the last digit is needed. -/
example : IsNAF 1 [1, 0, 0] ∧ IsNAF 1 [1] ∧ ([1, 0, 0] : List ℤ) ≠ [1] := by decide

/-- No NAF of $0$ has a nonzero last digit, so the condition $a \ge 1$ is needed for
existence. -/
example : ¬∃ ds : List ℤ, IsNAF 0 ds ∧ ∃ h : ds ≠ [], ds.getLast h ≠ 0 := by
  rintro ⟨ds, hd, h, hl⟩
  exact h (eq_of_isNAF hd (by decide : IsNAF 0 []) (fun h' => hl) fun h' => absurd rfl h')

end Cslib.Crypto.PublicKey.NonAdjacentForm
