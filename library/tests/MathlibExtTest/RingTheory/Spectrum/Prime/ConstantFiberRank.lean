/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.Spectrum.Prime.ConstantFiberRank
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.LocallyConstant.Basic

@[expose] public section

open TensorProduct

/-- Source-faithful consumer of the local case, with the source's binders. -/
example {A : Type*} [CommRing A] [IsLocalRing A] [IsReduced A]
    {N : Type*} [AddCommGroup N] [Module A N] [Module.Finite A N]
    (h : ∀ (Q : Ideal A) [Q.IsPrime], Module.finrank Q.ResidueField (Q.ResidueField ⊗[A] N) =
      Module.finrank (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A ⊗[A] N)) :
    Module.Free A N :=
  Module.free_of_isReduced_of_finrank_fiber_eq h

/-- Source-faithful consumer of the stalk statement: the source assumed one fibre dimension `r`
at every prime, which gives the weaker hypothesis on the primes contained in `p`. -/
example {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    [IsReduced R] [Module.Finite R M] (r : ℕ)
    (h : ∀ (p : Ideal R) [p.IsPrime], Module.finrank p.ResidueField (p.Fiber M) = r)
    (p : Ideal R) [p.IsPrime] :
    Module.Free (Localization.AtPrime p) (Localization.AtPrime p ⊗[R] M) :=
  Module.free_localization_of_isReduced_of_finrank_fiber_eq p fun q _ _ =>
    (h q).trans (h p).symm

/-- Source-faithful consumer of the main statement, with the source's hypothesis
`IsNoetherianRing R`, which the statement no longer needs. -/
example {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    [IsReduced R] [IsNoetherianRing R] [Module.Finite R M] (r : ℕ)
    (h : ∀ (p : Ideal R) [p.IsPrime], Module.finrank p.ResidueField (p.Fiber M) = r) :
    Module.Projective R M :=
  Module.projective_of_isReduced_of_finrank_fiber_constant r h

/-- The docstring's claim that a locally constant fibre dimension meets the hypothesis of the
stalk statement: every open set containing `x` contains every prime `q ≤ x`. -/
example {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    [IsReduced R] [Module.Finite R M]
    (h : IsLocallyConstant fun x : PrimeSpectrum R =>
      Module.finrank x.asIdeal.ResidueField (x.asIdeal.Fiber M))
    (x : PrimeSpectrum R) :
    Module.Free (Localization.AtPrime x.asIdeal) (Localization.AtPrime x.asIdeal ⊗[R] M) :=
  Module.free_localization_of_isReduced_of_finrank_fiber_eq x.asIdeal fun q hq hle =>
    ((PrimeSpectrum.le_iff_specializes ⟨q, hq⟩ x).1 hle).mem_open (h.isOpen_fiber _) rfl

/-- The conclusion feeds Mathlib's API: such a module is flat and finitely presented, with no
Noetherian hypothesis on `R`. -/
example {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    [IsReduced R] [Module.Finite R M] (r : ℕ)
    (h : ∀ (p : Ideal R) [p.IsPrime], Module.finrank p.ResidueField (p.Fiber M) = r) :
    Module.Flat R M ∧ Module.FinitePresentation R M := by
  have := Module.projective_of_isReduced_of_finrank_fiber_constant r h
  exact ⟨inferInstance, Module.finitePresentation_of_projective R M⟩

/-- A concrete instance over `ℤ`: every fibre of `ℤ × ℤ` has dimension `2`. -/
example : Module.Projective ℤ (ℤ × ℤ) :=
  Module.projective_of_isReduced_of_finrank_fiber_constant 2 fun p _ => by
    rw [Ideal.finrank_fiber_eq_finrank, Module.finrank_prod, Module.finrank_self]

/-- The boundary value `r = 0`: the zero module, whose fibres are all zero. -/
example {R : Type*} [CommRing R] [IsReduced R] : Module.Projective R PUnit :=
  Module.projective_of_isReduced_of_finrank_fiber_constant 0 fun _ _ =>
    Module.finrank_zero_of_subsingleton
