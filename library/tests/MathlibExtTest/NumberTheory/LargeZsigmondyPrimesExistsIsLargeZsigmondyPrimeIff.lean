/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LargeZsigmondyPrimesExistsIsLargeZsigmondyPrimeIff

/-! # Tests for `MathlibExt.NumberTheory.LargeZsigmondyPrimesExistsIsLargeZsigmondyPrimeIff` -/

namespace MathlibExtTest.NumberTheory.LargeZsigmondyPrimesExistsIsLargeZsigmondyPrimeIff

open MetaMathlibExt

-- `n = 2`, `a + b = 2 ^ 3`: no large Zsigmondy prime for `(5, 3, 2)`.
example : ¬ ∃ p, IsLargeZsigmondyPrime 5 3 2 p := fun h =>
  (exists_isLargeZsigmondyPrime_iff (by norm_num) (by norm_num) (by decide) (by norm_num)).mp h
    (Or.inl ⟨rfl, 3, Or.inl (by norm_num)⟩)

-- `n = 2`, `a + b = 3 * 2 ^ 2`: no large Zsigmondy prime for `(7, 5, 2)`.
example : ¬ ∃ p, IsLargeZsigmondyPrime 7 5 2 p := fun h =>
  (exists_isLargeZsigmondyPrime_iff (by norm_num) (by norm_num) (by decide) (by norm_num)).mp h
    (Or.inl ⟨rfl, 2, Or.inr (by norm_num)⟩)

-- `n = 2`, `a + b = 5` is neither `2 ^ s` nor `3 * 2 ^ s`: `(4, 1, 2)` has a large
-- Zsigmondy prime.
example : ∃ p, IsLargeZsigmondyPrime 4 1 2 p := by
  rw [exists_isLargeZsigmondyPrime_iff (by norm_num) (by norm_num) (by decide) (by norm_num)]
  rintro (⟨-, s, h | h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩)
  · rcases s with _ | s
    · norm_num at h
    · rw [pow_succ] at h
      omega
  · omega
  all_goals omega

-- `n = 4`: `(3, 1)` is an exception, while `(3, 2)` has a large Zsigmondy prime.
example : ¬ ∃ p, IsLargeZsigmondyPrime 3 1 4 p := fun h =>
  (exists_isLargeZsigmondyPrime_iff (by norm_num) (by norm_num) (by decide) (by norm_num)).mp h
    (by simp)

example : ∃ p, IsLargeZsigmondyPrime 3 2 4 p :=
  (exists_isLargeZsigmondyPrime_iff (by norm_num) (by norm_num) (by decide) (by norm_num)).mpr
    (by simp)

-- `n = 6`: `(5, 4)` is an exception, while `(4, 1)` has a large Zsigmondy prime.
example : ¬ ∃ p, IsLargeZsigmondyPrime 5 4 6 p := fun h =>
  (exists_isLargeZsigmondyPrime_iff (by norm_num) (by norm_num) (by decide) (by norm_num)).mp h
    (by simp)

example : ∃ p, IsLargeZsigmondyPrime 4 1 6 p :=
  (exists_isLargeZsigmondyPrime_iff (by norm_num) (by norm_num) (by decide) (by norm_num)).mpr
    (by simp)

-- `n = 10`: `(3, 2)` is an exception, while `(3, 1)` has a large Zsigmondy prime.
example : ¬ ∃ p, IsLargeZsigmondyPrime 3 2 10 p := fun h =>
  (exists_isLargeZsigmondyPrime_iff (by norm_num) (by norm_num) (by decide) (by norm_num)).mp h
    (by simp)

example : ∃ p, IsLargeZsigmondyPrime 3 1 10 p :=
  (exists_isLargeZsigmondyPrime_iff (by norm_num) (by norm_num) (by decide) (by norm_num)).mpr
    (by simp)

-- `n = 12`: `(2, 1)` is an exception, while `(3, 2)` has a large Zsigmondy prime.
example : ¬ ∃ p, IsLargeZsigmondyPrime 2 1 12 p := fun h =>
  (exists_isLargeZsigmondyPrime_iff (by norm_num) (by norm_num) (by decide) (by norm_num)).mp h
    (by simp)

example : ∃ p, IsLargeZsigmondyPrime 3 2 12 p :=
  (exists_isLargeZsigmondyPrime_iff (by norm_num) (by norm_num) (by decide) (by norm_num)).mpr
    (by simp)

-- `n = 18`: `(2, 1)` is an exception, while `(3, 1)` has a large Zsigmondy prime.
example : ¬ ∃ p, IsLargeZsigmondyPrime 2 1 18 p := fun h =>
  (exists_isLargeZsigmondyPrime_iff (by norm_num) (by norm_num) (by decide) (by norm_num)).mp h
    (by simp)

example : ∃ p, IsLargeZsigmondyPrime 3 1 18 p :=
  (exists_isLargeZsigmondyPrime_iff (by norm_num) (by norm_num) (by decide) (by norm_num)).mpr
    (by simp)

-- Corollary (Avcı, Lemma 8): for `n > 1` outside `{2, 4, 6, 10, 12, 18}` a large Zsigmondy
-- prime always exists.
example {a b n : ℕ} (hb : 0 < b) (hba : b < a) (hcop : a.Coprime b) (hn : 1 < n)
    (hn' : n ∉ ({2, 4, 6, 10, 12, 18} : Finset ℕ)) : ∃ p, IsLargeZsigmondyPrime a b n p := by
  rw [exists_isLargeZsigmondyPrime_iff hb hba hcop hn]
  rintro (⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩) <;> simp at hn'

end MathlibExtTest.NumberTheory.LargeZsigmondyPrimesExistsIsLargeZsigmondyPrimeIff
