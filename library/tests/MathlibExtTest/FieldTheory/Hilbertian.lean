/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.FieldTheory.Hilbertian.ThinSet
import MathlibExt.FieldTheory.Hilbertian.Resolvent
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Tests for rational Hilbert irreducibility

Check which variable is specialized, rule out finite fields using a linear polynomial,
and test simultaneous specialization and the exclusion of finitely many parameters.
-/

open Polynomial MathlibExt

namespace MathlibExtTest.Hilbertian

example (k : Type*) [Field k] [Finite k] : ¬ MathlibExt.Hilbertian k := by
  intro h
  have hi := h X irreducible_X (by simp)
  exact hi (Set.toFinite _)

example (P : ℚ[X][X]) (hp : Irreducible P) (hd : 0 < P.natDegree) :
    {a : ℚ | Irreducible (P.map (evalRingHom a))}.Infinite :=
  hilbertian_rat P hp hd

example (P Q : ℚ[X][X]) (hp : Irreducible P) (hq : Irreducible Q)
    (dp : 0 < P.natDegree) (dq : 0 < Q.natDegree) :
    ∃ c : ℕ, Irreducible (P.map (evalRingHom (c : ℚ))) ∧
      (Q.map (evalRingHom (c : ℚ))).natDegree = Q.natDegree := by
  classical
  have h := infinite_irreducible_specializations_rat {P, Q} (by
    rw [Finset.forall_mem_insert]
    exact ⟨⟨hp, dp⟩, by simpa using And.intro hq dq⟩)
  obtain ⟨c, hc⟩ := h.nonempty
  exact ⟨c, (hc P (by simp)).1, (hc Q (by simp)).2⟩

example (P : ℚ[X][X]) (hp : Irreducible P) (hd : 2 ≤ P.natDegree) (E : Finset ℚ) :
    ∃ a : ℚ, a ∉ E ∧ ∀ x : ℚ, (P.map (evalRingHom a)).eval x ≠ 0 := by
  obtain ⟨a, ha, h⟩ := isHilbertian_rat {P} (by simpa using And.intro hp hd) E
  exact ⟨a, ha, h P (Finset.mem_singleton_self _)⟩

example (lam : ℤ) (a : ℚ) :
    (MathlibExt.Hilbertian.Internal.resolventOf 1 1 lam (X - C a)).IsRoot (-a) := by
  have h : (X - C a).natDegree = 1 := natDegree_X_sub_C a
  simpa using MathlibExt.Hilbertian.Internal.resolventOf_isRoot_of_dvd lam
    (monic_X_sub_C a) h (monic_X_sub_C a) h (dvd_refl _)

end MathlibExtTest.Hilbertian
