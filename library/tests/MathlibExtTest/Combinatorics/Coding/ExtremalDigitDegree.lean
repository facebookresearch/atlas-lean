/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Coding.ExtremalDigitDegree

/-! # Attainment and boundary tests for the digit-sum degree bound -/

namespace Polynomial.ExtremalDigitDegreeTests

-- For any admissible parameters the monomial with the stated exponent is a polynomial witness.
example {R : Type*} [Semiring R] [Nontrivial R] {q m s t : ℕ} (hq : 1 < q) (ht : t < q-1)
    (hr : s*(q-1)+t < m*(q-1)) :
    let B := q^m - (q-t)*q^(m-s-1)
    ∃ p : R[X], p.natDegree < q^m ∧ (∀ e ∈ p.support, (q.digits e).sum = s*(q-1)+t) ∧
      p.natDegree = B := by
  intro B
  obtain ⟨h, hw, _⟩ := greatest_exponent_of_digitSum_le hq ht hr
  refine ⟨X ^ B, by simpa only [natDegree_X_pow] using h.1.1, ?_, natDegree_X_pow B⟩
  intro e he
  rw [support_X_pow, Finset.mem_singleton] at he
  exact he ▸ hw

-- At t=0 the two largest digits absorb the whole budget: 4400 in base five is 600.
example {p : ℤ[X]} (hp : p.natDegree < 625) (hw : ∀ e ∈ p.support, ((5 : ℕ).digits e).sum ≤ 8) :
    p.natDegree ≤ 600 :=
  natDegree_le_of_support_digitSum_le (q := 5) (m := 4) (s := 2) (t := 0) p
    (by decide) (by decide) (by decide) hp hw

example : Nat.digitsAppend 5 4 600 = [0, 0, 4, 4] :=
  (greatest_exponent_of_digitSum_le (q := 5) (m := 4) (s := 2) (t := 0)
    (by decide) (by decide) (by decide)).2.2

-- At the last permitted budget, 4443 is allowed but 4444 is not.
example : IsGreatest {e : ℕ | e < 625 ∧ ((5 : ℕ).digits e).sum ≤ 15} 623 ∧
    Nat.digitsAppend 5 4 623 = [3, 4, 4, 4] ∧ ¬ (((5 : ℕ).digits 624).sum ≤ 15) := by
  obtain ⟨hg, _, hd⟩ := greatest_exponent_of_digitSum_le (q := 5) (m := 4) (s := 3) (t := 3)
    (by decide) (by decide) (by decide)
  exact ⟨hg, hd, by decide⟩

-- Zero budget still has a maximizer even though its unpadded list of digits is empty.
example : Nat.digitsAppend 3 4 0 = [0, 0, 0, 0] :=
  (greatest_exponent_of_digitSum_le (q := 3) (m := 4) (s := 0) (t := 0)
    (by decide) (by decide) (by decide)).2.2

end Polynomial.ExtremalDigitDegreeTests
