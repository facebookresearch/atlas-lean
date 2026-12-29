/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.Lattice.Full
public import Mathlib.NumberTheory.Padics.PadicIntegers

/-!
# Full lattices in p-adic vector spaces

We relate the common-basis definition to Mathlib's `Submodule.IsFullLattice`.
-/

@[expose] public section

namespace Submodule

/-- For a prime $p$ and a finite-dimensional $\mathbb Q_p$-vector space $V$, a
$\mathbb Z_p$-submodule $L$ of $V$ is a full lattice if some basis of $V$ over
$\mathbb Q_p$ is also a basis of $L$ over $\mathbb Z_p$. The action on $V$ is by restriction
of scalars. In dimension zero the common basis is empty.

Source: ATLAS roadmap, *Full lattice in a p-adic vector space* (`af_be2d971cf7bece6831740e91`),
opening definition. The page attributes this definition to [J.-M. Fontaine and Y. Ouyang,
*Theory of p-adic Galois Representations*, draft of 2022-05-26 (§2.1.1, paragraph immediately
before Lemma 2.7, p. 48)][fontaineOuyang2022padic] (not read; unverified). -/
def HasFullPadicBasis {p : ℕ} [Fact p.Prime]
    {V : Type*} [AddCommGroup V] [Module ℚ_[p] V] [FiniteDimensional ℚ_[p] V]
    [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V] (L : Submodule ℤ_[p] V) : Prop :=
  ∃ (v : Module.Basis (Fin (Module.finrank ℚ_[p] V)) ℚ_[p] V)
    (b : Module.Basis (Fin (Module.finrank ℚ_[p] V)) ℤ_[p] L), ∀ i, v i = (b i : V)

-- Source: derived here from the common-basis definition above and Mathlib's
-- `Submodule.IsFullLattice.finrank_eq`, `Module.Basis.extendOfIsFullLattice` and
-- `Submodule.IsLattice.of_fg`.
theorem isFullLattice_iff_hasFullPadicBasis {p : ℕ} [Fact p.Prime]
    {V : Type*} [AddCommGroup V] [Module ℚ_[p] V] [FiniteDimensional ℚ_[p] V]
    [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V] (L : Submodule ℤ_[p] V) :
    IsFullLattice ℚ_[p] L ↔ L.HasFullPadicBasis := by
  constructor
  · intro hL
    have := IsLattice.free ℚ_[p] L
    have := IsLattice.finite ℚ_[p] L
    let b := Module.finBasisOfFinrankEq ℤ_[p] L (IsFullLattice.finrank_eq ℚ_[p] L)
    exact ⟨b.extendOfIsFullLattice ℚ_[p], b, b.extendOfIsFullLattice_apply ℚ_[p]⟩
  · rintro ⟨v, b, hv⟩
    have := IsLattice.of_fg ℚ_[p] (M := L) (Module.Finite.iff_fg.mp (Module.Finite.of_basis b))
    refine ⟨?_⟩
    rw [eq_top_iff, ← v.span_eq, span_le]
    rintro _ ⟨i, rfl⟩
    rw [hv i]
    exact subset_span (b i).property

end Submodule
