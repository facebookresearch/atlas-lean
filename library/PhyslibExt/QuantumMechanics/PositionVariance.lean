/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Physlib.QuantumMechanics.HilbertSpaces.SpaceD.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Linarith

/-!
# Positive position variance of a normalized wavefunction

A normalized state of finite second position moment cannot concentrate at one point.

## i. Overview

At a fixed time the position density is the squared norm of the wavefunction.
An integrable second moment makes the vector mean and the centered second moment
well defined. If the latter vanished, the density would vanish almost everywhere
outside a singleton, contradicting normalization.

## ii. Key results

`position_variance_pos` proves strict positivity of the total mean-square deviation
for each normalized state in three dimensions with finite second moment.

## iii. Table of contents

- A. Position variance in three dimensions

## iv. References

- [G. Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to
  Schrödinger Operators* (2nd ed., §2.1, pp. 63–64, (2.1)–(2.4), (2.6))][teschl2014mathematical].
- Physlib, `QuantumMechanics.HilbertSpaces.SpaceD.Basic`, for `SpaceDHilbertSpace`.
-/

namespace QuantumMechanics.SpaceDHilbertSpace

open MeasureTheory

/-! ## A. Position variance in three dimensions -/

/-- For a wavefunction $\psi \in L^2(\mathbb R^3;\mathbb C)$ set $\rho(x)=|\psi(x)|^2$.
Assume $\int\rho(x)\,dx=1$ and $\int |x|^2\rho(x)\,dx<\infty$. Then $x\rho(x)$ is
integrable. With $m=\int x\rho(x)\,dx$, the total position variance satisfies
$0<\int |x-m|^2\rho(x)\,dx<\infty$. This is a statement about each individual state.

Source: [G. Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to
Schrödinger Operators* (2nd ed., §2.1, p. 63, (2.1)–(2.4), p. 64, opening paragraph and
(2.6))][teschl2014mathematical]. We derive the integrability claims and the centered
integral formulation under the explicit finite-second-moment hypothesis. -/
public lemma position_variance_pos (ψ : SpaceDHilbertSpace 3)
    (hψ : ∫ x, ‖ψ x‖ ^ 2 = 1)
    (h₂ : Integrable (fun x => ‖x‖ ^ 2 * ‖ψ x‖ ^ 2)) :
    Integrable (fun x => ‖ψ x‖ ^ 2 • x) ∧
      let m := ∫ x, ‖ψ x‖ ^ 2 • x
      Integrable (fun x => ‖x - m‖ ^ 2 * ‖ψ x‖ ^ 2) ∧
        0 < ∫ x, ‖x - m‖ ^ 2 * ‖ψ x‖ ^ 2 := by
  have hρ := (memHS_iff.mp (memHS_coe ψ)).2
  have hm : Integrable (fun x => ‖ψ x‖ ^ 2 • x) := by
    refine (h₂.add hρ).mono' (hρ.aestronglyMeasurable.smul aestronglyMeasurable_id) ?_
    filter_upwards with x
    change ‖‖ψ x‖ ^ 2 • x‖ ≤ ‖x‖ ^ 2 * ‖ψ x‖ ^ 2 + ‖ψ x‖ ^ 2
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _), mul_comm (‖ψ x‖ ^ 2), ← add_one_mul]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (‖x‖ - 1 / 2)]) (sq_nonneg _)
  let m := ∫ x, ‖ψ x‖ ^ 2 • x
  have hn : 0 ≤ fun x => ‖x - m‖ ^ 2 * ‖ψ x‖ ^ 2 :=
    fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hc : Integrable (fun x => ‖x - m‖ ^ 2 * ‖ψ x‖ ^ 2) := by
    have hdist : Continuous (fun x => ‖x - m‖ ^ 2) := by fun_prop
    refine ((h₂.add (hρ.const_mul (‖m‖ ^ 2))).const_mul 2).mono_nonneg
      (hdist.aestronglyMeasurable.mul hρ.aestronglyMeasurable) (ae_of_all _ hn) ?_
    filter_upwards with x
    calc
      ‖x - m‖ ^ 2 * ‖ψ x‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖m‖ ^ 2) * ‖ψ x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right
          ((pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x m) 2).trans add_sq_le) (sq_nonneg _)
      _ = 2 * (‖x‖ ^ 2 * ‖ψ x‖ ^ 2 + ‖m‖ ^ 2 * ‖ψ x‖ ^ 2) := by rw [mul_assoc, add_mul]
  refine ⟨hm, hc, lt_of_le_of_ne (integral_nonneg hn) ?_⟩
  intro hzero
  have hvanish := (integral_eq_zero_iff_of_nonneg hn hc).mp hzero.symm
  have hmass : ∫ x, ‖ψ x‖ ^ 2 = 0 := by
    apply (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hρ).mpr
    filter_upwards [hvanish, Measure.ae_ne volume m] with x h hx
    exact (mul_eq_zero.mp h).resolve_left
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)))
  exact one_ne_zero (hψ.symm.trans hmass)

end QuantumMechanics.SpaceDHilbertSpace
