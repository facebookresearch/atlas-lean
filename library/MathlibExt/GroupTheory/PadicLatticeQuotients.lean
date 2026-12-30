/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Quotient.Basic
public import MathlibExt.NumberTheory.Padics.FullLattice

/-!
# Rescaling quotients of a $p$-adic lattice

We restrict scalar multiplication to the lattices before passing to their additive quotients.
-/

open scoped Pointwise

namespace Submodule.HasFullPadicBasis

variable {p : ℕ} [hp : Fact p.Prime] {V : Type*} [AddCommGroup V] [Module ℚ_[p] V]
  [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V] {L : Submodule ℤ_[p] V}

local notation "π" => (p : ℚ_[p])

private theorem prime_ne_zero : π ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero

private noncomputable def scaleEquiv (L : Submodule ℤ_[p] V) (n : ℤ) :
    L ≃ₗ[ℤ_[p]] ↥(π ^ n • L) :=
  let u := Units.mk0 (π ^ n) (zpow_ne_zero n prime_ne_zero)
  (DistribMulAction.toLinearEquiv ℤ_[p] V u).submoduleMap L

variable [FiniteDimensional ℚ_[p] V]

/-- **Rescaling quotients of a $p$-adic lattice.** Let $L$ be a full lattice in a
finite-dimensional $\mathbb Q_p$-vector space. For $n\in\mathbb Z$ and $r\in\mathbb N$,
the additive isomorphism $p^n L/p^{n+r}L \to L/p^rL$ takes $[x]$ to $[p^{-n}x]$.
Fullness is part of the lattice hypothesis, but scalar multiplication needs no choice of basis.

Source: The ATLAS roadmap credits [J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois
Representations* (§1.4.1, proof of Proposition 1.91, second arrow of (1.65),
p. 35)][fontaineOuyang2022padic] (not read; unverified). -/
public noncomputable def rescaleQuotient (_hL : L.HasFullPadicBasis) (n : ℤ) (r : ℕ) :
    (↥(π ^ n • L) ⧸ (π ^ (n + r) • L).submoduleOf (π ^ n • L)) ≃+
      (L ⧸ (π ^ r • L).submoduleOf L) := by
  refine (Quotient.equiv _ _ (scaleEquiv L n).symm ?_).toAddEquiv
  ext y
  rw [mem_map_equiv]
  change π ^ n • (y : V) ∈ π ^ (n + (r : ℤ)) • L ↔ (y : V) ∈ π ^ r • L
  rw [zpow_add₀ prime_ne_zero, zpow_natCast, mul_smul]
  exact Set.smul_mem_smul_set_iff₀ (zpow_ne_zero n prime_ne_zero) _ _

/-- **Rescaling quotients of a $p$-adic lattice.** For a full lattice $L$ in a finite-dimensional
$\mathbb Q_p$-vector space, $n\in\mathbb Z$ and $r\in\mathbb N$, the class of $x\in p^n L$
modulo $p^{n+r}L$ maps to the class of $p^{-n}x$ modulo $p^rL$.

Source: The ATLAS roadmap credits [J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois
Representations* (§1.4.1, proof of Proposition 1.91, (1.65), p. 35)][fontaineOuyang2022padic]
(not read; unverified). -/
@[simp] public theorem rescaleQuotient_mk (hL : L.HasFullPadicBasis) (n : ℤ) (r : ℕ)
    (x : ↥(π ^ n • L)) :
    hL.rescaleQuotient n r (Quotient.mk x) = Quotient.mk (⟨π ^ (-n) • (x : V), by
      rw [zpow_neg]
      exact (Set.mem_smul_set_iff_inv_smul_mem₀
        (zpow_ne_zero n prime_ne_zero) _ _).mp x.2⟩ : L) := by
  apply congrArg (Quotient.mk (p := (π ^ r • L).submoduleOf L))
  apply Subtype.ext
  change (π ^ n)⁻¹ • (x : V) = π ^ (-n) • (x : V)
  rw [zpow_neg]

end Submodule.HasFullPadicBasis
