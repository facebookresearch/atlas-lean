/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import
  MathlibExt.NumberTheory.LocallyNilpotentPolynomialsLinearWeaklyLocallyNilpotentNotNilpotentAtOne
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.NumberTheory
namespace LocallyNilpotentPolynomialsLinearWeaklyLocallyNilpotentNotNilpotentAtOne

open MetaMathlibExt Polynomial

example {u : ℤ[X]}
    (hu : u = X + C 3 ∨ u = X - C 3 ∨ u = C 3 * X + 1 ∨
      u = C (-3) * X + 1 ∨ u = -2 * X - 1) :
    IsWeaklyLocallyNilpotentAt u 1 (↑({2, 3} : Finset ℕ)) ∧ ¬ IsNilpotentAt u 1 := by
  have h : u ∈ {v : ℤ[X] | v.natDegree = 1 ∧
      IsWeaklyLocallyNilpotentAt v 1 (↑({2, 3} : Finset ℕ)) ∧ ¬ IsNilpotentAt v 1} := by
    rw [linear_weaklyLocallyNilpotent_not_nilpotentAt_one {2, 3} (by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> decide)]
    have hthree : 0 < (3 : ℤ) ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ 3 → p ∈ ({2, 3} : Finset ℕ) := by
      refine ⟨by decide, fun p hp hd => ?_⟩
      have hd' : p ∣ 3 := by exact_mod_cast hd
      have he := ((Nat.dvd_prime Nat.prime_three).mp hd').resolve_left hp.ne_one
      simp [he]
    rcases hu with h | h | h | h | h
    · exact Or.inl (Or.inl (Or.inl ⟨3, hthree, h⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨3, hthree, by decide, h⟩))
    · exact Or.inl (Or.inr ⟨3, 1, hthree, by decide, Or.inl rfl, by simpa using h⟩)
    · exact Or.inl (Or.inr ⟨3, -1, hthree, by decide, Or.inr rfl, by simpa using h⟩)
    · exact Or.inr ⟨by simp, h⟩
  exact h.2

example {A : Finset ℕ} (hA : ∀ p ∈ A, p.Prime)
    (hw : IsWeaklyLocallyNilpotentAt (-2 * X - 1) 1 ↑A)
    (hn : ¬ IsNilpotentAt (-2 * X - 1) 1) : 2 ∈ A := by
  have h : (-2 * X - 1 : ℤ[X]) ∈ {v : ℤ[X] | v.natDegree = 1 ∧
      IsWeaklyLocallyNilpotentAt v 1 ↑A ∧ ¬ IsNilpotentAt v 1} := by
    refine ⟨?_, hw, hn⟩
    rw [show (-2 * X - 1 : ℤ[X]) = C (-2) * X + C (-1) by simp [sub_eq_add_neg]]
    exact natDegree_linear (by decide)
  rw [linear_weaklyLocallyNilpotent_not_nilpotentAt_one A hA] at h
  rcases h with (((⟨c, _, he⟩ | ⟨c, _, _, he⟩) | ⟨c, ε, _, _, _, he⟩) | ⟨h2, _⟩)
  · have hs := congrArg (fun v : ℤ[X] => v.eval 1 - v.eval 0) he
    norm_num at hs
  · have hs := congrArg (fun v : ℤ[X] => v.eval 1 - v.eval 0) he
    norm_num at hs
  · have hc := congrArg (eval (0 : ℤ)) he
    norm_num at hc
  · exact h2

end LocallyNilpotentPolynomialsLinearWeaklyLocallyNilpotentNotNilpotentAtOne
end MathlibExtTest.NumberTheory
