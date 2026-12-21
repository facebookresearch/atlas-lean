/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import MathlibExt.NumberTheory.ModularForms.TypeKEpsilon

import Mathlib.Data.Nat.Prime.Infinite
import MathlibExt.NumberTheory.ModularForms.CuspFormDecayAtCusps
import MathlibExt.NumberTheory.ModularForms.HeckeTypeStableCoefficients

/-!
# Hecke operators on modular forms of type `(k, ε)`

The modular forms of weight `k` on `Γ₁(N)` that have type `(k, ε)` on `Γ₀(N)`
(`ModularForm.HasNebentypus ε`) form the complex subspace `ModularForm.typeSubmodule N k ε`.
For a prime `p ∤ N`, the double coset operator `T_p` of `Γ₁(N)` (`ModularForm.heckeTGamma1`)
maps that subspace to itself (`ModularForm.HasNebentypus.heckeTGamma1`), and its `q`-expansion
coefficients are the values of `ModularForm.heckeTypeCoefficient`
(`ModularForm.qCoeff_heckeTGamma1`). Its restriction to the subspace is a complex-linear
endomorphism, whose eigenvectors are the nonzero forms satisfying the eigenvalue equation
coefficient by coefficient.

## Main declarations

* `ModularForm.heckeTypeCoefficient`: the value `c_(pn) + ε(p) p^(k-1) c_(n/p)` built from the
  period-one expansion coefficients `c_j` of a function.
* `ModularForm.exists_heckeOperators_of_typeKEpsilon`: the period-one expansion of a modular form
  on `Γ₁(N)` and the expansions of its integral slash translates, the vanishing of a form whose
  character has the wrong parity, the subspace of type `(k, ε)` with its cusp-form criterion by
  constant terms, and endomorphisms `T_p` of that subspace, for the primes `p ∤ N`, with their
  coefficients and eigenvectors.
-/

@[expose] public section

open CongruenceSubgroup UpperHalfPlane Matrix.SpecialLinearGroup
open scoped MatrixGroups ModularForm

namespace ModularForm

/-- For a function `f` with period-one expansion coefficients `c_j = [q^j] f`, natural numbers
`p` and `n`, and an integer `k`, the value `c_(pn) + ε(p) p^(k-1) c_(n/p)`, with `c_(n/p) = 0`
when `p ∤ n`. For a form of type `(k, ε)` and a prime `p ∤ N`, this is the coefficient of `qⁿ`
in `T_p f` in Deligne–Serre's formula (1.6.1) (not read; unverified). -/
public noncomputable def heckeTypeCoefficient (N : ℕ) (k : ℤ)
    (ε : DirichletCharacter ℂ N) (f : UpperHalfPlane → ℂ) (p n : ℕ) : ℂ :=
  (qExpansion 1 f).coeff (p * n) + ε (p : ZMod N) * (p : ℂ) ^ (k - 1) *
    (if p ∣ n then (qExpansion 1 f).coeff (n / p) else 0)

section Helpers

variable {N : ℕ} {k : ℤ}

-- `1` is a strict period of `Γ₁(N)`.
private theorem gammaOnePeriod :
    (1 : ℝ) ∈ (Gamma1 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  simp [strictPeriods_Gamma1]

-- The expansion of an integral slash translate `f ∣[k] σ` in powers of `exp(2πiz/N)`.
private theorem hasSum_translate [NeZero N] (f : ModularForm (Gamma1 N) k)
    (σ : SL(2, ℤ)) (z : ℍ) :
    HasSum (fun n : ℕ ↦ (qExpansion (N : ℝ) ((f : ℍ → ℂ) ∣[k] σ)).coeff n *
      Function.Periodic.qParam (N : ℝ) (z : ℂ) ^ n) (((f : ℍ → ℂ) ∣[k] σ) z) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hper := CuspForm.natCast_mem_strictPeriods_conj N σ
  have := Fact.mk (Subgroup.isCusp_of_mem_strictPeriods hN hper)
  exact ModularForm.hasSum_qExpansion (f := ModularForm.translate f (mapGL ℝ σ)) hN hper z

-- A modular form on `Γ₁(N)` is a cusp form exactly when the constant coefficient of each of its
-- integral slash translates vanishes.
private theorem exists_cuspForm_iff [NeZero N] (f : ModularForm (Gamma1 N) k) :
    (∃ g : CuspForm (Gamma1 N) k, (g : ℍ → ℂ) = (f : ℍ → ℂ)) ↔
      ∀ σ : SL(2, ℤ), (qExpansion (N : ℝ) ((f : ℍ → ℂ) ∣[k] σ)).coeff 0 = 0 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hlim (σ : SL(2, ℤ)) := tendsto_atImInfty_of_hasSum_qExpansion hN
    (fun z ↦ by simpa only [smul_eq_mul] using hasSum_translate f σ z)
  constructor
  · rintro ⟨g, hg⟩ σ
    have hc : IsCusp (mapGL ℝ σ • OnePoint.infty) (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) := by
      rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z, isCusp_SL2Z_iff']
      exact ⟨σ, rfl⟩
    have hz := g.zero_at_cusps' hc (mapGL ℝ σ) rfl
    change Filter.Tendsto ((g : ℍ → ℂ) ∣[k] σ) atImInfty (nhds 0) at hz
    rw [hg] at hz
    exact tendsto_nhds_unique (hlim σ) hz
  · intro h
    refine ⟨{ f with zero_at_cusps' := ?_ }, rfl⟩
    intro c hc
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
    intro σ _
    change Filter.Tendsto ((f : ℍ → ℂ) ∣[k] σ) atImInfty (nhds 0)
    simpa only [h σ] using hlim σ

-- Modular forms on `Γ₁(N)` with equal period-one expansion coefficients are equal.
private theorem eq_of_periodOne_coefficients {f g : ModularForm (Gamma1 N) k}
    (h : ∀ n : ℕ, (qExpansion 1 f).coeff n = (qExpansion 1 g).coeff n) : f = g :=
  ModularForm.qExpansion_injective one_pos (gammaOnePeriod (N := N))
    (PowerSeries.ext h)

private theorem periodOne_coeff_add (f g : ModularForm (Gamma1 N) k) (n : ℕ) :
    (qExpansion 1 (↑(f + g) : ℍ → ℂ)).coeff n =
      (qExpansion 1 f).coeff n + (qExpansion 1 g).coeff n := by
  rw [FunLike.coe_add, ModularForm.qExpansion_add one_pos (gammaOnePeriod (N := N)),
    map_add]

private theorem periodOne_coeff_smul (c : ℂ) (f : ModularForm (Gamma1 N) k) (n : ℕ) :
    (qExpansion 1 (↑(c • f) : ℍ → ℂ)).coeff n = c * (qExpansion 1 f).coeff n := by
  rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos (gammaOnePeriod (N := N)),
    map_smul, smul_eq_mul]

variable [NeZero N] {ε : DirichletCharacter ℂ N} {p : ℕ}

-- `T_p` restricted to the forms of type `(k, ε)`, for a prime `p ∤ N`.
private noncomputable def heckeOnType (hp : p.Prime) (hpN : ¬ p ∣ N) :
    Module.End ℂ (typeSubmodule N k ε) where
  toFun f := ⟨heckeTGamma1 hp f.1, f.2.heckeTGamma1 hp hpN⟩
  map_add' f g := by
    apply Subtype.ext
    apply eq_of_periodOne_coefficients
    intro n
    have hfg : HasNebentypus ε (f.1 + g.1) := (f + g).2
    change (qExpansion 1 (heckeTGamma1 hp (f.1 + g.1))).coeff n =
      (qExpansion 1 (↑(heckeTGamma1 hp f.1 + heckeTGamma1 hp g.1) : ℍ → ℂ)).coeff n
    rw [periodOne_coeff_add]
    simp only [← ModularFormClass.qCoeff_eq]
    rw [qCoeff_heckeTGamma1 hp hpN hfg, qCoeff_heckeTGamma1 hp hpN f.2,
      qCoeff_heckeTGamma1 hp hpN g.2]
    simp only [ModularFormClass.qCoeff_eq, periodOne_coeff_add]
    split_ifs <;> ring
  map_smul' c f := by
    apply Subtype.ext
    apply eq_of_periodOne_coefficients
    intro n
    have hcf : HasNebentypus ε (c • f.1) := (c • f).2
    change (qExpansion 1 (heckeTGamma1 hp (c • f.1))).coeff n =
      (qExpansion 1 (↑(c • heckeTGamma1 hp f.1) : ℍ → ℂ)).coeff n
    rw [periodOne_coeff_smul]
    simp only [← ModularFormClass.qCoeff_eq]
    rw [qCoeff_heckeTGamma1 hp hpN hcf, qCoeff_heckeTGamma1 hp hpN f.2]
    simp only [ModularFormClass.qCoeff_eq, periodOne_coeff_smul]
    split_ifs <;> ring

private theorem heckeOnType_coeff (hp : p.Prime) (hpN : ¬ p ∣ N)
    (f : typeSubmodule N k ε) (n : ℕ) :
    (qExpansion 1 ((heckeOnType hp hpN f).1 : ℍ → ℂ)).coeff n =
      heckeTypeCoefficient N k ε f.1 p n :=
  qCoeff_heckeTGamma1 hp hpN f.2 n

private theorem heckeOnType_hasEigenvector (hp : p.Prime) (hpN : ¬ p ∣ N)
    (f : typeSubmodule N k ε) (a : ℂ) :
    Module.End.HasEigenvector (heckeOnType hp hpN) a f ↔
      f ≠ 0 ∧ ∀ n : ℕ, heckeTypeCoefficient N k ε f.1 p n = a * (qExpansion 1 f.1).coeff n := by
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff, and_comm]
  refine and_congr_right fun _ ↦ ⟨fun h n ↦ ?_, fun h ↦ ?_⟩
  · rw [← heckeOnType_coeff hp hpN, h]
    exact periodOne_coeff_smul a f.1 n
  · apply Subtype.ext
    apply eq_of_periodOne_coefficients
    intro n
    exact (heckeOnType_coeff hp hpN f n).trans ((h n).trans (periodOne_coeff_smul a f.1 n).symm)

end Helpers

/-- **Modular forms of type `(k, ε)` on `Γ₀(N)` and their Hecke eigenvectors.**
For a positive level `N`, integer weight `k`, and Dirichlet character `ε` with
`ε(-1) = (-1)^k`, the forms are the complex subspace `S` of modular forms on `Γ₁(N)`
satisfying `ModularForm.HasNebentypus ε`. The underlying `ModularForm` requires holomorphy on the
upper half-plane, slash invariance under `Γ₁(N)`, and holomorphy at every cusp.
Its integral slash translates have expansions in `exp(2πiz/N)` with nonnegative powers.
It is periodic with period one, and its expansion at infinity is in `q = exp(2πiz)`.
The cusp forms of this type are exactly those represented by a `CuspForm (Gamma1 N) k`,
equivalently those whose constant coefficient vanishes at every integral slash translate.
The transformation law with incompatible parity forces the zero form.

For every prime `p ∤ N` there is a complex-linear endomorphism `T_p` of `S` with expansion
`∑ c_{pn} qⁿ + ε(p) p^(k-1) ∑ c_n q^(pn)`. Thus its coefficient at `n`, including `n = 0`,
is `heckeTypeCoefficient N k ε f p n`, with `c_{n/p} = 0` when `p ∤ n`.
For an independently supplied eigenvalue `a`, `Module.End.HasEigenvector T_p a f` is
 equivalent to `f ≠ 0` and this coefficient being `a c_n` for every `n`.
The simultaneous condition uses the same nonzero form at all primes away from `N`.
No normalization or cuspidality is imposed on an eigenvector.

`DirichletCharacter ℂ N` is the units-group character extended by zero on nonunits;
for a matrix in `Γ₀(N)`, its lower-right entry is a unit modulo `N`.

Source: P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm.
Sup. (4) 7 (1974), 507–530, [§§1.1–1.6, pp. 507–509](https://doi.org/10.24033/asens.1277),
especially §1.5 and formula (1.6.1). The nonzero eigenvector convention also appears in
Théorème 4.1 (p. 513) and Proposition 5.1 (p. 518) (not read; unverified). -/
public theorem exists_heckeOperators_of_typeKEpsilon
    (N : ℕ) [NeZero N] (k : ℤ) (ε : DirichletCharacter ℂ N)
    (hε : ε (-1) = (-1 : ℂ) ^ k) :
    (∀ f : ModularForm (Gamma1 N) k,
      Function.Periodic (f ∘ UpperHalfPlane.ofComplex) 1 ∧
      (∀ z : UpperHalfPlane,
        HasSum (fun n : ℕ ↦ (qExpansion 1 f).coeff n *
          Function.Periodic.qParam 1 (z : ℂ) ^ n) (f z)) ∧
      ∀ σ : SL(2, ℤ), ∀ z : UpperHalfPlane,
        HasSum (fun n : ℕ ↦ (qExpansion (N : ℝ) ((f : UpperHalfPlane → ℂ) ∣[k] σ)).coeff n *
          Function.Periodic.qParam (N : ℝ) (z : ℂ) ^ n)
          (((f : UpperHalfPlane → ℂ) ∣[k] σ) z)) ∧
    (∀ ε' : DirichletCharacter ℂ N, ∀ f : ModularForm (Gamma1 N) k,
      ε' (-1) ≠ (-1 : ℂ) ^ k → HasNebentypus ε' f → f = 0) ∧
    ∃ S : Submodule ℂ (ModularForm (Gamma1 N) k),
      (∀ f : ModularForm (Gamma1 N) k, f ∈ S ↔ HasNebentypus ε f) ∧
      (∀ f : S,
        (∃ g : CuspForm (Gamma1 N) k, (g : UpperHalfPlane → ℂ) = (f.1 : UpperHalfPlane → ℂ)) ↔
          ∀ σ : SL(2, ℤ),
            (qExpansion (N : ℝ) ((f.1 : UpperHalfPlane → ℂ) ∣[k] σ)).coeff 0 = 0) ∧
      ∃ T : (p : ℕ) → p.Prime → ¬ p ∣ N → Module.End ℂ S,
        (∀ (p : ℕ) (hp : p.Prime) (hpN : ¬ p ∣ N) (f : S) (n : ℕ),
          (qExpansion 1 ((T p hp hpN f).1 : UpperHalfPlane → ℂ)).coeff n =
            heckeTypeCoefficient N k ε f.1 p n) ∧
        (∀ (p : ℕ) (hp : p.Prime) (hpN : ¬ p ∣ N) (f : S) (a : ℂ),
          Module.End.HasEigenvector (T p hp hpN) a f ↔
            f ≠ 0 ∧ ∀ n : ℕ,
              heckeTypeCoefficient N k ε f.1 p n = a * (qExpansion 1 f.1).coeff n) ∧
        (∀ (f : S) (a : ℕ → ℂ),
          (∀ (p : ℕ) (hp : p.Prime) (hpN : ¬ p ∣ N),
            Module.End.HasEigenvector (T p hp hpN) (a p) f) ↔
          f ≠ 0 ∧ ∀ (p : ℕ), p.Prime → ¬ p ∣ N → ∀ n : ℕ,
            heckeTypeCoefficient N k ε f.1 p n = a p * (qExpansion 1 f.1).coeff n)
    := by
  -- The parity hypothesis is part of the definition of the forms of type `(k, ε)`; the
  -- operators and the coefficient identities below hold for every character.
  have _ := hε
  refine ⟨?_, fun _ _ hpar hf ↦ hf.eq_zero_of_ne hpar,
    typeSubmodule N k ε, fun _ ↦ mem_typeSubmodule, fun f ↦ exists_cuspForm_iff f.1,
    fun _ hp hpN ↦ heckeOnType hp hpN, fun _ ↦ heckeOnType_coeff,
    fun _ ↦ heckeOnType_hasEigenvector, ?_⟩
  · intro f
    have hper := gammaOnePeriod (N := N)
    have := Fact.mk (Subgroup.isCusp_of_mem_strictPeriods one_pos hper)
    exact ⟨SlashInvariantFormClass.periodic_comp_ofComplex f hper,
      ModularForm.hasSum_qExpansion (f := f) one_pos hper, hasSum_translate f⟩
  · intro f a
    constructor
    · intro h
      obtain ⟨p, hpgt, hp⟩ := Nat.exists_infinite_primes (N + 1)
      have hpN : ¬ p ∣ N := fun hd ↦
        (Nat.not_lt_of_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) hd)) hpgt
      exact ⟨(heckeOnType_hasEigenvector hp hpN f (a p)).mp (h p hp hpN) |>.1,
        fun q hq hqN ↦ ((heckeOnType_hasEigenvector hq hqN f (a q)).mp (h q hq hqN)).2⟩
    · rintro ⟨hf, h⟩ p hp hpN
      exact (heckeOnType_hasEigenvector hp hpN f (a p)).mpr ⟨hf, h p hp hpN⟩

end ModularForm
