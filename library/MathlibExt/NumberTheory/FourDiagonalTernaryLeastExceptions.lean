/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# First omissions of four diagonal ternary quadratic forms

## References
* P. L. Clark, [*Number Theory: A Contemporary Introduction*](https://web.archive.org/web/20210407160157id_/http://alpha.math.uga.edu/~pete/4400FULL2018.pdf),
  Chapter 19, §4, p. 245.
-/

namespace MetaMathlibExt

private def b : Fin 4 → ℤ := ![1, 2, 2, 2]
private def c : Fin 4 → ℤ := ![3, 3, 4, 5]
private def m : Fin 4 → ℕ := ![6, 10, 14, 10]

private lemma small (z : ℤ) (hz : z ^ 2 ≤ 14) : ∃ i : Fin 7, z = (i.val : ℤ) - 3 := by
  have lo : -3 ≤ z := by by_contra! h; nlinarith [show z ≤ -4 by omega]
  have hi : z ≤ 3 := by by_contra! h; nlinarith [show 4 ≤ z by omega]
  exact ⟨⟨(z + 3).toNat, by omega⟩, by change z = ((z + 3).toNat : ℤ) - 3; omega⟩

/-- **The first omissions of four diagonal ternary forms are 6, 10, 14 and 10.**
For the coefficient triples $(1,1,3)$, $(1,2,3)$, $(1,2,4)$ and $(1,2,5)$ respectively,
the indicated integer is not represented by the form over $\mathbb Z$, whereas every
smaller positive integer is represented.

Source: P. L. Clark, [*Number Theory: A Contemporary Introduction*](https://web.archive.org/web/20210407160157id_/http://alpha.math.uga.edu/~pete/4400FULL2018.pdf),
Chapter 19, §4, p. 245, lists these least exceptions. -/
public theorem four_diagonal_ternary_least_exceptions (i : Fin 4) :
    IsLeast {n : ℕ | 0 < n ∧ ¬ ∃ x y z : ℤ,
      x ^ 2 + ![1, 2, 2, 2] i * y ^ 2 + ![3, 3, 4, 5] i * z ^ 2 = n}
      (![6, 10, 14, 10] i) := by
  have upper : ∀ j : Fin 4, m j ≤ 14 := by decide +kernel
  have lower : ∀ (j : Fin 4) (k : Fin 15), 0 < k.val → k.val < m j →
      ∃ x y z : Fin 4, (x.val : ℤ)^2 + b j * (y.val : ℤ)^2 + c j * (z.val : ℤ)^2 = k.val := by
    decide +kernel
  have no : ∀ (j : Fin 4) (x y z : Fin 7), ((x.val : ℤ)-3)^2 + b j * ((y.val : ℤ)-3)^2 +
      c j * ((z.val : ℤ)-3)^2 ≠ (m j : ℤ) := by decide +kernel
  change IsLeast {n : ℕ | 0 < n ∧ ¬ ∃ x y z : ℤ, x^2+b i*y^2+c i*z^2=n} (m i)
  constructor
  · refine ⟨(show ∀ j : Fin 4, 0 < m j by decide +kernel) i, ?_⟩
    rintro ⟨x,y,z,h⟩
    have hm : (m i : ℤ) ≤ 14 := by exact_mod_cast upper i
    have hb := (show ∀ j : Fin 4, 1 ≤ b j by decide +kernel) i
    have hc := (show ∀ j : Fin 4, 1 ≤ c j by decide +kernel) i
    have ey := mul_le_mul_of_nonneg_right hb (sq_nonneg y)
    have ez := mul_le_mul_of_nonneg_right hc (sq_nonneg z)
    obtain ⟨x',rfl⟩ := small x (by nlinarith [sq_nonneg y,sq_nonneg z])
    obtain ⟨y',rfl⟩ := small y (by nlinarith [sq_nonneg ((x'.val:ℤ)-3),sq_nonneg z])
    obtain ⟨z',rfl⟩ := small z (by nlinarith [sq_nonneg ((x'.val:ℤ)-3),sq_nonneg ((y'.val:ℤ)-3)])
    exact no i x' y' z' h
  · rintro k ⟨hk,hn⟩; by_contra! h
    obtain ⟨x,y,z,e⟩ := lower i ⟨k, by have := upper i; omega⟩ hk h
    exact hn ⟨x.val,y.val,z.val,e⟩

end MetaMathlibExt
