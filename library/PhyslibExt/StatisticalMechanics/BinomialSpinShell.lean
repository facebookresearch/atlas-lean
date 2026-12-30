/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.StatisticalMechanics.MicrocanonicalLaw
public import PhyslibExt.StatisticalMechanics.TwoLevelSitesEnergyShellCounts

/-!
# Multiplicity of a two-level energy shell

## i. Overview

A configuration of `N` labeled sites assigns each site energy `0` or `ε > 0`.
The shell of energy `r * ε` carries a microcanonical law exactly when `r ≤ N`.

## ii. Key results

* `StatisticalMechanics.binomialSpinShell` gives the multiplicity, masses and Gibbs entropy.

## iii. Table of contents

* A. Counting configurations
* B. The microcanonical law and its entropy
-/

open Finset Chemistry.FiniteEnsembles WantedExt.StatisticalMechanics
open scoped ENNReal

namespace StatisticalMechanics

/-! ## A. Counting configurations -/

private lemma card_spinShell {N r : ℕ} (A : Finset (Fin N → Fin 2))
    (hA : ∀ x, x ∈ A ↔ numExcitedSites x = r) : A.card = N.choose r := by
  let excited (x : Fin N → Fin 2) := univ.filter fun i => x i = 1
  calc
    A.card = ((univ : Finset (Fin N)).powersetCard r).card := by
      refine card_bij (fun x _ => excited x) (fun x hx =>
        mem_powersetCard.mpr ⟨subset_univ _, (hA x).mp hx⟩) ?_ ?_
      · intro x _ y _ h
        funext i
        have hin : x i = 1 ↔ y i = 1 := by
          simpa [excited] using (show i ∈ excited x ↔ i ∈ excited y by rw [h])
        exact (by decide : ∀ a b : Fin 2, (a = 1 ↔ b = 1) → a = b) _ _ hin
      · intro s hs
        let x : Fin N → Fin 2 := fun i => if i ∈ s then 1 else 0
        have hx : excited x = s := by ext i; simp [excited, x]
        exact ⟨x, (hA x).mpr (congrArg card hx |>.trans (mem_powersetCard.mp hs).2), hx⟩
    _ = N.choose r := by
      simpa [-card_powersetCard] using
        card_filter_powersetCard_inter_eq_choose (subset_univ (∅ : Finset (Fin N)))
          (Nat.zero_le r)

/-! ## B. The microcanonical law and its entropy -/

/-- For `N ≥ 1` labeled sites with energies `0` and `ε > 0`, the total energy is the number
of excited sites times `ε`. For each natural number `r`, the shell at `r * ε` consists of the
configurations with exactly `r` excited sites and has size `N.choose r`. For `r ≤ N` the
energy is attained. Its microcanonical law gives each such configuration mass
`1 / (N.choose r)` and all others zero.
The Gibbs entropy for `kB > 0` is `kB * log (N.choose r)` with natural logarithm and
`0 log 0 = 0`. At `r = 0` or `r = N` the shell is a singleton with entropy zero. For `r > N`
the shell is empty, the energy is unattained and no probability mass function is supported
on the shell. The lower bounds on `N` and `kB` specify the physical setting; neither is
needed for the identities.

Sources:
* David Tong, *Statistical Physics*, §1.2 and §1.2.1, equations (1.1)–(1.2): the postulate,
  multiplicity and Boltzmann entropy.
* Tong, §1.2.3, “An Example: The Two State System”: fixed sites, additive excitation energy
  and the binomial count; §1.3.3, equation (1.30): Gibbs entropy and the uniform-shell case. -/
public theorem binomialSpinShell (N r : ℕ) (_hN : 1 ≤ N) (ε kB : ℝ) (hε : 0 < ε)
    (_hkB : 0 < kB) :
    let E := totalEnergySites (N := N) ε
    let u := (r : ℝ) * ε
    let A := energyShell E u
    (∀ x : Fin N → Fin 2, ∑ i, twoLevelEnergy ε (x i) = (numExcitedSites x : ℝ) * ε) ∧
    (∀ x, x ∈ A ↔ numExcitedSites x = r) ∧
    A.card = N.choose r ∧
    (r ≤ N → ∃ hu : ∃ x, E x = u,
      let μ := (microcanonicalLaw _ E u hu).1
      let S := kB * shannonEntropy (fun x => (μ x).toReal)
      (∀ x, μ x = if numExcitedSites x = r then 1 / (N.choose r : ℝ≥0∞) else 0) ∧
      S = kB * Real.log (N.choose r : ℝ) ∧
      (r = 0 ∨ r = N → A.card = 1 ∧ S = 0)) ∧
    (N < r → A = ∅ ∧ ¬ (∃ x, E x = u) ∧ ¬ ∃ μ : PMF (Fin N → Fin 2), μ.support ⊆ ↑A) := by
  classical
  intro E u A
  have hE := (twoLevelSites_energyShell_counts N ε hε).1
  have hA (x) : x ∈ A ↔ numExcitedSites x = r := by
    simp only [A, energyShell, mem_filter, mem_univ, true_and, E, u, hE,
      mul_left_inj' hε.ne', Nat.cast_inj]
  have hcard := card_spinShell A hA
  refine ⟨hE, hA, hcard, fun hr => ?_, fun hr => ?_⟩
  · have hpos : 0 < A.card := hcard.symm ▸ Nat.choose_pos hr
    obtain ⟨x, hx⟩ := card_pos.mp hpos
    have hu : ∃ x, E x = u := ⟨x, (mem_filter.mp hx).2⟩
    let μ := (microcanonicalLaw _ E u hu).1
    have hmass (x) : μ x = if numExcitedSites x = r then 1 / (N.choose r : ℝ≥0∞) else 0 := by
      rw [(microcanonicalLaw _ E u hu).2.2.1 x, hcard]
      split
      next h => exact (ite_eq_left ((hA x).mp h)).symm
      next h => exact (ite_eq_right (mt (hA x).mpr h)).symm
    have hterm (x) : (μ x).toReal * Real.log (μ x).toReal =
        (μ x).toReal * -Real.log (N.choose r : ℝ) := by
      rw [hmass]
      split <;> simp [one_div, Real.log_inv]
    have hsum : ∑ x, (μ x).toReal = 1 := by
      have hμ := μ.tsum_coe
      rw [tsum_fintype] at hμ
      rw [← ENNReal.toReal_sum (fun x _ => μ.apply_ne_top x), hμ, ENNReal.toReal_one]
    have hS : shannonEntropy (fun x => (μ x).toReal) = Real.log (N.choose r : ℝ) := by
      rw [shannonEntropy, sum_congr rfl (fun x _ => hterm x), ← sum_mul, hsum, one_mul, neg_neg]
    refine ⟨hu, hmass, congrArg (kB * ·) hS, fun hend => ?_⟩
    have hone : N.choose r = 1 := by rcases hend with rfl | rfl <;> simp
    exact ⟨hcard.trans hone, by rw [hS, hone, Nat.cast_one, Real.log_one, mul_zero]⟩
  · have hempty : A = ∅ := card_eq_zero.mp (hcard.trans (Nat.choose_eq_zero_of_lt hr))
    refine ⟨hempty, ?_, ?_⟩
    · rintro ⟨x, hx⟩
      have hxA : x ∈ A := mem_filter.mpr ⟨mem_univ _, hx⟩
      simp [hempty] at hxA
    · rintro ⟨μ, hμ⟩
      simpa [hempty] using μ.support_nonempty.mono hμ

end StatisticalMechanics
