/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.GolodGroupQuotientResiduallyFiniteKourovka12Problem102

open MathlibExt.GroupTheory.GolodGroupQuotientResiduallyFiniteKourovka12Problem102Wanted

-- The refutation in positive form: an element outside `K` that no finite quotient detects.
example : ∃ (k : Type) (_ : Field k) (p : ℕ) (_ : CharP k p) (N : Type) (_ : NonUnitalRing N)
    (_ : Module k N) (_ : IsScalarTower k N N) (_ : SMulCommClass k N N) (r : ℕ) (y : Fin r → N),
    p.Prime ∧ 2 ≤ r ∧ NonUnitalAlgebra.adjoin k (Set.range y) = ⊤ ∧
    (∀ a : N, IsNilpotent (a : Unitization k N)) ∧
    (∀ n : ℕ, ∃ z : Fin n → N, (List.ofFn fun i => (z i : Unitization k N)).prod ≠ 0) ∧
    ∃ K : Subgroup (golodGroup k N y), K.Normal ∧ K ≠ ⊥ ∧ ∃ x ∉ K,
      ∀ M : Subgroup (golodGroup k N y), M.Normal → M.FiniteIndex → K ≤ M → x ∈ M := by
  by_contra h
  refine golodProperQuotientResiduallyFinite_refuted ?_
  intro k _ p _ hp N _ _ _ _ r y hr hy hn hz K hK hK1 x hx
  by_contra hM
  exact h ⟨k, inferInstance, p, inferInstance, N, inferInstance, inferInstance, inferInstance,
    inferInstance, r, y, hp, hr, hy, hn, hz, K, hK, hK1, x, hx,
    fun M h1 h2 h3 => by_contra fun h4 => hM ⟨M, h1, h2, h3, h4⟩⟩

-- The Golod group of a counterexample is infinite: in a finite group `K` itself has finite index.
example : ∃ (k : Type) (_ : Field k) (N : Type) (_ : NonUnitalRing N) (_ : Module k N)
    (_ : IsScalarTower k N N) (_ : SMulCommClass k N N) (r : ℕ) (y : Fin r → N),
    (∀ a : N, IsNilpotent (a : Unitization k N)) ∧ Infinite (golodGroup k N y) := by
  by_contra h
  refine golodProperQuotientResiduallyFinite_refuted ?_
  intro k _ p _ _ N _ _ _ _ r y _ _ hn _ K hK _ x hx
  have : Finite (golodGroup k N y) := not_infinite_iff_finite.1 fun hi =>
    h ⟨k, inferInstance, N, inferInstance, inferInstance, inferInstance, inferInstance, r, y, hn,
      hi⟩
  exact ⟨K, hK, inferInstance, le_rfl, hx⟩

section
variable {k N : Type*} [Field k] [NonUnitalRing N] [Module k N] [IsScalarTower k N N]
  [SMulCommClass k N N]

-- Without generators the group is trivial.
example (y : Fin 0 → N) : golodGroup k N y = ⊥ := by simp [golodGroup]

-- Each invertible `1 + y i` lies in the group.
example {r : ℕ} (y : Fin r → N) (i : Fin r) (u : (Unitization k N)ˣ)
    (hu : (u : Unitization k N) = 1 + (y i : Unitization k N)) : u ∈ golodGroup k N y :=
  Subgroup.subset_closure ⟨i, hu⟩

end
