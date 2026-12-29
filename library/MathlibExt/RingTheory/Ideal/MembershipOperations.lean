/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.BigOperators.Fin

/-!
# Membership in the sum, intersection and product of two ideals
-/

public section

/-- **Sum, intersection and product of two ideals.** Let $I$ and $J$ be ideals of a
commutative ring $R$ with identity, possibly the zero ring. For $x \in R$:

* $x \in I + J$ exactly when $x = a + b$ for some $a \in I$ and $b \in J$;
* $x \in I \cap J$ exactly when $x$ belongs to both ideals;
* $x \in IJ$ exactly when $x$ is a finite sum of products $a_i b_i$ with $a_i \in I$
  and $b_i \in J$, allowing the empty sum $0$.

Source: [Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, 13Ed1
(§1, (1.4), p. 3; conventions (1.1), p. 1)][altmanKleiman2013term] (not read; unverified). -/
theorem Ideal.mem_add_inf_mul_iff {R : Type*} [CommRing R] (I J : Ideal R) (x : R) :
    (x ∈ I + J ↔ ∃ a ∈ I, ∃ b ∈ J, a + b = x) ∧
    (x ∈ I ⊓ J ↔ x ∈ I ∧ x ∈ J) ∧
    (x ∈ I * J ↔ ∃ (n : ℕ) (a : Fin n → I) (b : Fin n → J),
      ∑ i, (a i : R) * (b i : R) = x) := by
  refine ⟨Submodule.mem_sup, Ideal.mem_inf, ?_, ?_⟩
  · intro hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      exact ⟨1, fun _ => ⟨a, ha⟩, fun _ => ⟨b, hb⟩, by simp⟩
    · intro x y hx hy
      obtain ⟨m, a, b, rfl⟩ := hx
      obtain ⟨n, c, d, rfl⟩ := hy
      refine ⟨m + n, Fin.addCases a c, Fin.addCases b d, ?_⟩
      simp only [Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right]
  · rintro ⟨n, a, b, rfl⟩
    exact sum_mem fun i _ => Ideal.mul_mem_mul (a i).property (b i).property
