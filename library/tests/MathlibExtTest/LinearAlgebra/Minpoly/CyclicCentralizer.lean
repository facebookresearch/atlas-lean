/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Minpoly.CyclicCentralizer
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.FieldTheory.Minpoly.Field

open Module Polynomial Submodule

namespace MathlibExtTest.LinearAlgebra.Minpoly.CyclicCentralizer

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : End K V) (v : V) (hv : span K (Set.range fun n : ℕ ↦ (T ^ n) v) = ⊤)

-- In finite dimension one can choose a representative of degree below the minimal polynomial.
example [FiniteDimensional K V] (S : End K V) (h : Commute T S) :
    ∃ p : K[X], aeval T p = S ∧ p.degree < (minpoly K T).degree := by
  have hS : S ∈ Algebra.adjoin K {T} := by
    rw [← T.centralizer_eq_adjoin_of_span_pow_apply_eq_top v hv]
    simpa only [Subalgebra.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq] using h.eq
  obtain ⟨q, hq⟩ := Algebra.adjoin_eq_exists_aeval K T ⟨S, hS⟩
  exact ⟨q %ₘ minpoly K T, (minpoly.aeval_modByMonic_minpoly q T).trans hq,
    degree_modByMonic_lt q (minpoly.monic (LinearMap.isIntegral T))⟩

-- Axler's dimension formula itself does not need the cyclic-vector assumption.
private theorem polynomialAlgebra_finrank :
    finrank K (Algebra.adjoin K {T}) = (minpoly K T).natDegree := by
  rw [Algebra.adjoin_singleton_eq_range_aeval,
    ← (Ideal.quotientKerEquivRange (aeval (R := K) T)).toLinearEquiv.finrank_eq]
  let e := Ideal.quotientEquivAlgOfEq K (minpoly.ker_aeval_eq_span_minpoly K T)
  exact e.toLinearEquiv.finrank_eq.trans finrank_quotient_span_eq_natDegree

-- With a cyclic vector the same dimension formula applies to the whole centralizer.
example : finrank K (Subalgebra.centralizer K {T}) = (minpoly K T).natDegree := by
  rw [T.centralizer_eq_adjoin_of_span_pow_apply_eq_top v hv, polynomialAlgebra_finrank]

end MathlibExtTest.LinearAlgebra.Minpoly.CyclicCentralizer
