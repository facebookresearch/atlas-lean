/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import PhyslibExt.Chemistry.FiniteEnsembles

/-!

# Microcanonical law on a finite energy shell

The uniform law on an exact energy shell of a finite microstate space, and its entropy.

## i. Overview

For a finite state space with an energy function and an attained energy `u`, the
microcanonical law `WantedExt.StatisticalMechanics.microcanonicalLaw` is the uniform probability
mass function on the shell `energyShell E u`, bundled with its masses and its Shannon entropy
`log g`, where `g` is the shell's multiplicity. The declarations keep the full names under which
they were stated with the wanted definition, so their pages stay linked.

## ii. Key results

- `WantedExt.StatisticalMechanics.microcanonicalLaw` : the microcanonical law.

## iii. Table of contents

- A. The energy shell and the microcanonical law

## iv. References

- David Tong, *Statistical Physics*, §§1.2, 1.2.1 and 1.3.3.

-/

public section

open scoped ENNReal

namespace WantedExt.StatisticalMechanics

/-!

## A. The energy shell and the microcanonical law

-/

open Classical in
/-- For a finite state space $X$, an energy function $E : X \to \mathbb{R}$ and any
$u \in \mathbb{R}$, the exact shell is $\{x \in X : E(x) = u\}$. -/
@[expose] noncomputable def energyShell {X : Type*} [Fintype X] (E : X → ℝ) (u : ℝ) : Finset X :=
  Finset.univ.filter (fun x => E x = u)

open Classical in
/-- For an attained energy `u`, the microcanonical law is a probability mass function on the
original finite microstate space `X`. Its exact shell `A = {x | E x = u}` has positive
multiplicity `g = A.card`; each shell member has mass `1 / g` and every other state has mass zero.
The attainment hypothesis excludes empty shells. Its Shannon entropy, using the finite-ensemble
prerequisite with real weights, is `log g` in nats.

Sources: David Tong, *Statistical Physics*, §§1.2, 1.2.1 and 1.3.3, equations (1.1), (1.2) and
(1.30), https://www.damtp.cam.ac.uk/user/tong/statphys/statmechhtml/S1.html;
Mathlib's `MeasureTheory.Measure.uniformOfFinset_apply_singleton`, for the uniform shell masses. -/
noncomputable def microcanonicalLaw (X : Type*) [Fintype X] (E : X → ℝ) (u : ℝ)
    (hu : ∃ x : X, E x = u) :
    let A := energyShell E u
    let g := A.card
    { μ : PMF X //
      0 < g ∧
      (∀ x : X, μ x = if x ∈ A then 1 / (g : ℝ≥0∞) else 0) ∧
      Chemistry.FiniteEnsembles.shannonEntropy (fun x => (μ x).toReal) = Real.log (g : ℝ) } :=
  have hA : (energyShell E u).Nonempty := by
    obtain ⟨x, hx⟩ := hu
    exact ⟨x, by simp [energyShell, hx]⟩
  have hpos : 0 < (energyShell E u).card := Finset.card_pos.mpr hA
  have hsum :
      ∑ x, (if x ∈ energyShell E u then ((energyShell E u).card : ℝ≥0∞)⁻¹ else 0) = 1 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hpos.ne') (ENNReal.natCast_ne_top _)
  ⟨PMF.ofFintype _ hsum, by
    have hg : (0 : ℝ) < (energyShell E u).card := by exact_mod_cast hpos
    refine ⟨hpos, fun x => by rw [PMF.ofFintype_apply, one_div], ?_⟩
    have h1 : ∀ x, ((PMF.ofFintype _ hsum) x).toReal *
        Real.log ((PMF.ofFintype _ hsum) x).toReal =
        if x ∈ energyShell E u then
          ((energyShell E u).card : ℝ)⁻¹ * Real.log ((energyShell E u).card : ℝ)⁻¹
        else 0 := by
      intro x
      rw [PMF.ofFintype_apply]
      split_ifs <;> simp
    rw [Chemistry.FiniteEnsembles.shannonEntropy, Finset.sum_congr rfl (fun x _ => h1 x),
      Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, Real.log_inv]
    field_simp⟩

end WantedExt.StatisticalMechanics
