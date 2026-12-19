/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.WeierstrassParametrizationGroupIsomorphism
import Mathlib.Tactic.Ring

/-!
# Tests for the Weierstrass parametrization group isomorphism

On the square lattice `Λ = ℤ + ℤ i`, these tests exercise distinct half-period
images, their affine sum and the `2`-torsion of the first, chord addition at `1/3` and
`i/3`, and non-2-torsion doubling at `1/3`. The coordinate, lattice membership,
addition and quotient representative clauses constrain the same witnesses.
-/

namespace MathlibExtTest.Analysis.WeierstrassParametrizationGroupIsomorphism

open MathlibExt.Analysis.WeierstrassParametrizationGroupIsomorphismWanted

open scoped PeriodPair

/-- The square lattice period pair `Λ = ℤ + ℤ i`. -/
noncomputable def squarePair : PeriodPair where
  ω₁ := 1
  ω₂ := Complex.I
  indep := by
    have h := Complex.basisOneI.linearIndependent
    rwa [Complex.coe_basisOneI] at h

private theorem squarePair_notMem (a b : ℚ) (h : a.den ≠ 1 ∨ b.den ≠ 1) :
    (a : ℂ) + (b : ℂ) * Complex.I ∉ squarePair.lattice := by
  simpa [squarePair] using
    (PeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice
      (L := squarePair) (α := a) (β := b)).not.mpr (by tauto)

/-- The square-lattice Weierstrass curve is elliptic. -/
example : squarePair.weierstrassCurve.IsElliptic :=
  (weierstrass_parametrization_group_isomorphism squarePair).1

/-- Distinct half-period images have an affine sum, and the first is `2`-torsion. -/
example : ∃ Φ : ℂ → squarePair.weierstrassCurve.toAffine.Point,
    ∃ e : (ℂ ⧸ squarePair.lattice) ≃+ squarePair.weierstrassCurve.toAffine.Point,
    (∀ z : ℂ, e (Submodule.Quotient.mk z) = Φ z) ∧
    (∃ h : squarePair.weierstrassCurve.toAffine.Nonsingular
      (℘[squarePair] (squarePair.ω₁ / 2)) (℘'[squarePair] (squarePair.ω₁ / 2) / 2),
      Φ (squarePair.ω₁ / 2) = WeierstrassCurve.Affine.Point.some _ _ h) ∧
    (∃ h : squarePair.weierstrassCurve.toAffine.Nonsingular
      (℘[squarePair] (squarePair.ω₂ / 2)) (℘'[squarePair] (squarePair.ω₂ / 2) / 2),
      Φ (squarePair.ω₂ / 2) = WeierstrassCurve.Affine.Point.some _ _ h) ∧
    Φ (squarePair.ω₁ / 2) + Φ (squarePair.ω₂ / 2) =
      Φ ((squarePair.ω₁ + squarePair.ω₂) / 2) ∧
    (∃ h : squarePair.weierstrassCurve.toAffine.Nonsingular
      (℘[squarePair] ((squarePair.ω₁ + squarePair.ω₂) / 2))
      (℘'[squarePair] ((squarePair.ω₁ + squarePair.ω₂) / 2) / 2),
      Φ (squarePair.ω₁ / 2) + Φ (squarePair.ω₂ / 2) =
        WeierstrassCurve.Affine.Point.some _ _ h) ∧
    Φ (squarePair.ω₁ / 2) ≠ Φ (squarePair.ω₂ / 2) ∧
    Φ (squarePair.ω₁ / 2) + Φ (squarePair.ω₁ / 2) = 0 := by
  obtain ⟨-, Φ, h0, hsome, hadd, e, he⟩ :=
    weierstrass_parametrization_group_isomorphism squarePair
  have hsum : (squarePair.ω₁ + squarePair.ω₂) / 2 ∉ squarePair.lattice := by
    convert squarePair_notMem (1 / 2) (1 / 2) (by norm_num) using 1
    norm_num [squarePair]
    ring_nf
  have hdiff : squarePair.ω₁ / 2 - squarePair.ω₂ / 2 ∉ squarePair.lattice := by
    convert squarePair_notMem (1 / 2) (-1 / 2) (by norm_num) using 1
    norm_num [squarePair]
    ring_nf
  have hsum_eq : Φ (squarePair.ω₁ / 2) + Φ (squarePair.ω₂ / 2) =
      Φ ((squarePair.ω₁ + squarePair.ω₂) / 2) := by
    rw [← hadd]
    congr 1
    ring
  refine ⟨Φ, e, he, hsome _ squarePair.ω₁_div_two_notMem_lattice,
    hsome _ squarePair.ω₂_div_two_notMem_lattice, hsum_eq, ?_, ?_, ?_⟩
  · obtain ⟨h, hh⟩ := hsome _ hsum
    exact ⟨h, hsum_eq.trans hh⟩
  · intro h
    have hq := e.injective ((he _).trans (h.trans (he _).symm))
    exact hdiff ((Submodule.Quotient.eq squarePair.lattice).mp hq)
  · rw [← hadd, show squarePair.ω₁ / 2 + squarePair.ω₁ / 2 = squarePair.ω₁ by ring]
    exact h0 _ squarePair.ω₁_mem_lattice

/-- The chord operands, sum and difference stay off the square lattice. -/
example : (1 / 3 : ℂ) ∉ squarePair.lattice ∧
    Complex.I / 3 ∉ squarePair.lattice ∧
    (1 / 3 : ℂ) + Complex.I / 3 ∉ squarePair.lattice ∧
    (1 / 3 : ℂ) - Complex.I / 3 ∉ squarePair.lattice ∧
    ∃ Φ : ℂ → squarePair.weierstrassCurve.toAffine.Point,
    (∃ h : squarePair.weierstrassCurve.toAffine.Nonsingular
      (℘[squarePair] (1 / 3)) (℘'[squarePair] (1 / 3) / 2),
      Φ (1 / 3) = WeierstrassCurve.Affine.Point.some _ _ h) ∧
    (∃ h : squarePair.weierstrassCurve.toAffine.Nonsingular
      (℘[squarePair] (Complex.I / 3)) (℘'[squarePair] (Complex.I / 3) / 2),
      Φ (Complex.I / 3) = WeierstrassCurve.Affine.Point.some _ _ h) ∧
    Φ (1 / 3) + Φ (Complex.I / 3) = Φ ((1 / 3) + Complex.I / 3) ∧
    (∃ h : squarePair.weierstrassCurve.toAffine.Nonsingular
      (℘[squarePair] ((1 / 3) + Complex.I / 3))
      (℘'[squarePair] ((1 / 3) + Complex.I / 3) / 2),
      Φ (1 / 3) + Φ (Complex.I / 3) = WeierstrassCurve.Affine.Point.some _ _ h) := by
  have hz : (1 / 3 : ℂ) ∉ squarePair.lattice := by
    simpa using squarePair_notMem (1 / 3) 0 (by norm_num)
  have hw : Complex.I / 3 ∉ squarePair.lattice := by
    convert squarePair_notMem 0 (1 / 3) (by norm_num) using 1
    norm_num
    ring_nf
  have hsum : (1 / 3 : ℂ) + Complex.I / 3 ∉ squarePair.lattice := by
    convert squarePair_notMem (1 / 3) (1 / 3) (by norm_num) using 1
    norm_num
    ring_nf
  have hdiff : (1 / 3 : ℂ) - Complex.I / 3 ∉ squarePair.lattice := by
    convert squarePair_notMem (1 / 3) (-1 / 3) (by norm_num) using 1
    norm_num
    ring_nf
  obtain ⟨-, Φ, -, hsome, hadd, -, -⟩ :=
    weierstrass_parametrization_group_isomorphism squarePair
  have heq := (hadd (1 / 3) (Complex.I / 3)).symm
  obtain ⟨h, hh⟩ := hsome _ hsum
  exact ⟨hz, hw, hsum, hdiff, Φ, hsome _ hz, hsome _ hw, heq, h, heq.trans hh⟩

/-- Doubling `1/3` uses a non-2-torsion affine operand and has an affine result. -/
example : (1 / 3 : ℂ) ∉ squarePair.lattice ∧
    (1 / 3 : ℂ) + 1 / 3 ∉ squarePair.lattice ∧
    ∃ Φ : ℂ → squarePair.weierstrassCurve.toAffine.Point,
    (∃ h : squarePair.weierstrassCurve.toAffine.Nonsingular
      (℘[squarePair] (1 / 3)) (℘'[squarePair] (1 / 3) / 2),
      Φ (1 / 3) = WeierstrassCurve.Affine.Point.some _ _ h) ∧
    Φ (1 / 3) + Φ (1 / 3) = Φ ((1 / 3) + 1 / 3) ∧
    (∃ h : squarePair.weierstrassCurve.toAffine.Nonsingular
      (℘[squarePair] ((1 / 3) + 1 / 3)) (℘'[squarePair] ((1 / 3) + 1 / 3) / 2),
      Φ (1 / 3) + Φ (1 / 3) = WeierstrassCurve.Affine.Point.some _ _ h) := by
  have hz : (1 / 3 : ℂ) ∉ squarePair.lattice := by
    simpa using squarePair_notMem (1 / 3) 0 (by norm_num)
  have hsum : (1 / 3 : ℂ) + 1 / 3 ∉ squarePair.lattice := by
    convert squarePair_notMem (2 / 3) 0 (by norm_num) using 1
    norm_num
  obtain ⟨-, Φ, -, hsome, hadd, -, -⟩ :=
    weierstrass_parametrization_group_isomorphism squarePair
  have heq := (hadd (1 / 3) (1 / 3)).symm
  obtain ⟨h, hh⟩ := hsome _ hsum
  exact ⟨hz, hsum, Φ, hsome _ hz, heq, h, heq.trans hh⟩

end MathlibExtTest.Analysis.WeierstrassParametrizationGroupIsomorphism
