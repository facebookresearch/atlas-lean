/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Definitions/Def_FLTPrelim_Modularity.lean`,
`Definitions/Def_FLTPrelim_ModularRep.lean`,
`Definitions/Def_WeierstrassCurve_Mlc1RowStatement.lean`,
`Definitions/Def_WeierstrassCurve_ModularityLiftingConductor.lean`,
`Theorems/Thm_WeierstrassCurve_IsModularModelOfExactConductorLevel_
isModularModelOfConductorLevel.lean`,
`P2M/Sol/S_WeierstrassCurve_IsModularModelOfExactConductorLevel_
isModularModelOfConductorLevel.lean`
(https://github.com/anthropics/fermats-last-theorem):
Compared with the source files at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2`.
Copyright 2026 Anthropic, PBC
Licensed under the Apache License, Version 2.0
(https://www.apache.org/licenses/LICENSE-2.0).
The upstream NOTICE also credits:
Mathlib — https://github.com/leanprover-community/mathlib4
Copyright (c) the respective Mathlib authors, as recorded in the headers of the
Mathlib source files.
Released under the Apache License, Version 2.0.
The source is machine-generated proof code built around a proof-extraction
framework; the statements and proofs are reused here with that machinery
removed and the names restated in Mathlib style.
-/

module

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import MathlibExt.AlgebraicGeometry.EllipticCurve.ResidualModularity
public import MathlibExt.AlgebraicGeometry.EllipticCurve.SemistableModel
public import MathlibExt.NumberTheory.ModularForms.CuspFormConj
import Mathlib.Data.Nat.Squarefree

@[expose] public section

namespace WeierstrassCurve

/-- **Modular model of level $N$.** An integral Weierstrass curve is a
modular model of level `N` when some normalized eigenform of weight `2`
on `Γ₀ N` has `q`-coefficients agreeing with its Frobenius traces at good
primes outside `N`. -/
def IsModularModelOfLevel (W : WeierstrassCurve ℤ) (N : ℕ) : Prop :=
  ∃ f : CuspForm (CongruenceSubgroup.Gamma0 N) 2, f.IsNormalizedEigenform ∧
    ∀ p : ℕ, ∀ hp : p.Prime, W.IsGoodPrimeFor p → ¬ p ∣ N →
      ModularFormClass.qCoeff f p = (W.apOfModel p (hp := ⟨hp⟩) : ℂ)

/-- An integral Weierstrass equation is modular at a positive squarefree level whose
prime divisors are exactly the primes dividing the discriminant of this equation. -/
def IsModularModelOfSquarefreeDiscriminantLevel (W : WeierstrassCurve ℤ) : Prop :=
  ∃ N : ℕ, 0 < N ∧ Squarefree N ∧
    (∀ q : ℕ, q.Prime → (q ∣ N ↔ (q : ℤ) ∣ W.Δ)) ∧
    W.IsModularModelOfLevel N

/-- For a nonzero discriminant, the squarefree level in the definition is precisely
`W.conductorLevel`, the radical of the absolute discriminant of the given equation. -/
theorem isModularModelOfSquarefreeDiscriminantLevel_iff {W : WeierstrassCurve ℤ}
    (hΔ : W.Δ ≠ 0) :
    W.IsModularModelOfSquarefreeDiscriminantLevel ↔ W.IsModularModelOfLevel W.conductorLevel := by
  have hs : Squarefree W.conductorLevel := UniqueFactorizationMonoid.squarefree_radical
  constructor
  · rintro ⟨N, hN, hsq, hiff, hmod⟩
    have hp : N.primeFactors = W.conductorLevel.primeFactors := by
      ext q
      rw [Nat.mem_primeFactors_of_ne_zero hN.ne', Nat.mem_primeFactors_of_ne_zero (NeZero.ne _)]
      exact and_congr_right fun hq =>
        (hiff q hq).trans (W.prime_dvd_conductorLevel_iff hΔ hq).symm
    have heq : N = W.conductorLevel := by
      rw [← Nat.prod_primeFactors_of_squarefree hsq, hp, Nat.prod_primeFactors_of_squarefree hs]
    rwa [← heq]
  · exact fun hmod => ⟨W.conductorLevel, Nat.pos_of_ne_zero (NeZero.ne _), hs,
      fun _ hq => W.prime_dvd_conductorLevel_iff hΔ hq, hmod⟩

/-- **Squarefree discriminant level (legacy name).**
`IsModularModelOfExactConductorLevel` abbreviates `IsModularModelOfSquarefreeDiscriminantLevel`.
It requires modularity at a positive squarefree level with the same prime divisors as the
model discriminant. Identifying that level with the arithmetic conductor requires a separate
argument. -/
abbrev IsModularModelOfExactConductorLevel (W : WeierstrassCurve ℤ) : Prop :=
  W.IsModularModelOfSquarefreeDiscriminantLevel

/-- **Modular level divisible by all discriminant primes.**
An integral Weierstrass model is modular at some positive level divisible by every prime
dividing its discriminant. This condition alone does not determine the arithmetic conductor. -/
def IsModularModelOfConductorLevel (W : WeierstrassCurve ℤ) : Prop :=
  ∃ N : ℕ, 0 < N ∧ W.IsModularModelOfLevel N ∧
    ∀ ℓ : ℕ, ℓ.Prime → (ℓ : ℤ) ∣ W.Δ → ℓ ∣ N

/-- A squarefree discriminant level is divisible by every discriminant prime. -/
theorem IsModularModelOfSquarefreeDiscriminantLevel.isModularModelOfConductorLevel
    {W : WeierstrassCurve ℤ} (h : W.IsModularModelOfSquarefreeDiscriminantLevel) :
    W.IsModularModelOfConductorLevel := by
  obtain ⟨N, hN, -, hiff, hmod⟩ := h
  exact ⟨N, hN, hmod, fun ℓ hℓ hdvd => (hiff ℓ hℓ).mpr hdvd⟩

/-- **Forgetting squarefreeness and reverse divisibility.**
A squarefree modular level with the same prime divisors as the model discriminant is in
particular a positive modular level divisible by all discriminant primes. -/
theorem IsModularModelOfExactConductorLevel.isModularModelOfConductorLevel
    {W : WeierstrassCurve ℤ}
    (h : W.IsModularModelOfExactConductorLevel) :
    W.IsModularModelOfConductorLevel :=
  IsModularModelOfSquarefreeDiscriminantLevel.isModularModelOfConductorLevel h

end WeierstrassCurve
