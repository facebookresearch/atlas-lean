/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.StarkHeegner.PrimeReduction

/-!
# The finite part of the class-number-one classification

Reduced forms verify the nine positive cases. For the converse up to $163$, congruences and
primality leave only a small finite table, without having to enumerate all the reduced forms.
-/

namespace MetaMathlibExt.StarkHeegner

open NumberField

variable {K : Type*} [Field K] [NumberField K] {d : ℕ}

/-- **Classification through 163.** For $0<d\le163$ squarefree and $K$ a quadratic field
containing $\sqrt{-d}$, the class number of $K$ is one exactly for
$d\in\{1,2,3,7,11,19,43,67,163\}$.

Source: [J. Booher, *Modular curves and the class number one problem* (§1, Theorem 1 and
Proposition 2)][booher2014classone]. -/
public theorem classNumber_one_iff_of_le (hd : 0 < d) (hs : Squarefree d) (hle : d ≤ 163)
    (hdeg : Module.finrank ℚ K = 2) {x : K} (hx : x ^ 2 = -(d : K)) :
    classNumber K = 1 ↔ d ∈ ({1, 2, 3, 7, 11, 19, 43, 67, 163} : Finset ℕ) := by
  have hcount := classNumber_eq_reduced_count hd hs hdeg hx
  constructor
  · intro hc
    by_cases hsmall : d ≤ 11
    · have ht : ∀ i : Fin 12, Squarefree i.val →
          gaussClassNumber (if i.val % 4 = 3 then -(i.val : ℤ) else -4 * (i.val : ℤ)) = 1 →
          i.val ∈ ({1, 2, 3, 7, 11, 19, 43, 67, 163} : Finset ℕ) := by decide +kernel
      exact ht ⟨d, by omega⟩ hs (hcount.symm.trans hc)
    · obtain ⟨hp, hmod, hp'⟩ := prime_and_residue (by omega) hs hdeg hx hc
      have ht : ∀ i : Fin 164, i.val.Prime → i.val % 24 = 19 → ((i.val + 1) / 4).Prime →
          i.val ∈ ({1, 2, 3, 7, 11, 19, 43, 67, 163} : Finset ℕ) := by decide +kernel
      exact ht ⟨d, by omega⟩ hp hmod hp'
  · intro hm
    rw [hcount]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end MetaMathlibExt.StarkHeegner
