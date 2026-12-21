/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Tactic.Ring

/-!
# The reduced Coulomb Hamiltonian

Define the reduced radial Coulomb operator on the positive half-line and identify its graph.

## i. Overview

The radial factor in three dimensions uses the measure `r² dr`. Multiplying it by `r`
gives the reduced wave function, for which the measure is `dr` on the positive half-line.

We specify the graph using representatives. The two derivative relations hold almost
everywhere, whereas the limit at the origin uses the locally absolutely continuous
representatives themselves. The graph identity below verifies single-valuedness on L².

## ii. Key results

* `reducedRadialProfile` multiplies a radial factor by the radius.
* `radialCoulombGraph` specifies the action and the domain, including the condition at the
  origin for orbital index zero.
* `reducedRadialCoulombOperator` is a partial complex linear map on L².
* `reducedRadialCoulombOperator_graph` proves that its graph is exactly `radialCoulombGraph`.

## iii. Table of contents

* A. Radial profile and graph
* B. Partial linear operator

## iv. References

* [G. Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger
  Operators* (2nd ed., §10.4, pp. 265–267, (10.45), (10.48)–(10.51),
  (10.58))][teschl2014mathematical]
-/

@[expose] public section

noncomputable section

namespace QuantumMechanics.HydrogenAtom

open MeasureTheory Set Filter Topology

local notation "μ₊" => volume.restrict (Ioi (0 : ℝ))
local notation "ℋ" => Lp ℂ 2 μ₊

/-!
## A. Radial profile and graph
-/

/-- Convert a three-dimensional radial factor `R` to the reduced profile `u(r) = r R(r)`.
Only values at positive radii are used in the half-line problem.

Source: [G. Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to
Schrödinger Operators* (2nd ed., §10.4, pp. 265–266, (10.45), (10.49))][teschl2014mathematical]. -/
def reducedRadialProfile (R : ℝ → ℂ) (r : ℝ) : ℂ := r * R r

/-- Graph of the reduced radial Coulomb expression for positive coupling `γ` and orbital
index `ℓ : ℕ`. Both entries are complex L² classes for `dr` on `(0, ∞)`. The first has a
representative `u` with first derivative `v`, both absolutely continuous on each compact
subinterval of `(0, ∞)`. Almost everywhere, `w` is the derivative of `v` and the second
entry is `-w + (ℓ(ℓ+1)/r² - γ/r)u`. Only when `ℓ = 0` must `u(r) - r v(r)` tend to zero
as `r` tends to zero from the right.

Source: [G. Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to
Schrödinger Operators* (2nd ed., §10.4, pp. 266–267, (10.50)–(10.51), Theorem 10.9,
(10.58); §2.7, p. 95, (2.117))][teschl2014mathematical]. -/
def radialCoulombGraph (γ : {x : ℝ // 0 < x}) (ℓ : ℕ) : Submodule ℂ (ℋ × ℋ) where
  carrier := {x | ∃ u v w : ℝ → ℂ, x.1 =ᵐ[μ₊] u ∧
    (∀ a b, 0 < a → a < b → AbsolutelyContinuousOnInterval u a b ∧
      AbsolutelyContinuousOnInterval v a b) ∧
    (∀ᵐ r ∂μ₊, HasDerivAt u (v r) r ∧ HasDerivAt v (w r) r ∧
      x.2 r = -w r + ((ℓ : ℂ) * (ℓ + 1) / (r : ℂ) ^ 2 - γ.val / (r : ℂ)) * u r) ∧
    (ℓ = 0 → Tendsto (fun r => u r - r * v r) (𝓝[>] 0) (𝓝 0))}
  zero_mem' := by
    refine ⟨0, 0, 0, Lp.coeFn_zero ℂ 2 μ₊, ?_, ?_, ?_⟩
    · intro a b _ _
      have h : AbsolutelyContinuousOnInterval (fun _ : ℝ => (0 : ℂ)) a b :=
        (LipschitzWith.const (0 : ℂ)).lipschitzOnWith.absolutelyContinuousOnInterval
      exact ⟨h, h⟩
    · filter_upwards [Lp.coeFn_zero ℂ 2 μ₊] with r hr
      exact ⟨hasDerivAt_const r 0, hasDerivAt_const r 0, by simpa using hr⟩
    · intro _
      simp
  add_mem' := by
    rintro ⟨f, g⟩ ⟨f', g'⟩ ⟨u, v, w, hf, hac, hd, hlim⟩ ⟨u', v', w', hf', hac', hd', hlim'⟩
    refine ⟨u + u', v + v', w + w', (Lp.coeFn_add f f').trans (hf.add hf'), ?_, ?_, ?_⟩
    · intro a b ha hb
      exact ⟨(hac a b ha hb).1.add (hac' a b ha hb).1,
        (hac a b ha hb).2.add (hac' a b ha hb).2⟩
    · filter_upwards [hd, hd', Lp.coeFn_add g g'] with r h h' hg
      refine ⟨h.1.add h'.1, h.2.1.add h'.2.1, ?_⟩
      simp only [Prod.snd_add, hg, Pi.add_apply, h.2.2, h'.2.2]
      ring
    · intro h
      simpa only [Pi.add_apply, mul_add, add_sub_add_comm, add_zero] using
        (hlim h).add (hlim' h)
  smul_mem' := by
    rintro z ⟨f, g⟩ ⟨u, v, w, hf, hac, hd, hlim⟩
    refine ⟨z • u, z • v, z • w, (Lp.coeFn_smul z f).trans (hf.const_smul z), ?_, ?_, ?_⟩
    · intro a b ha hb
      exact ⟨(hac a b ha hb).1.const_smul z, (hac a b ha hb).2.const_smul z⟩
    · filter_upwards [hd, Lp.coeFn_smul z g] with r h hg
      refine ⟨h.1.const_smul z, h.2.1.const_smul z, ?_⟩
      simp only [Prod.smul_snd, hg, Pi.smul_apply, smul_eq_mul, h.2.2]
      ring
    · intro h
      simpa only [Pi.smul_apply, smul_eq_mul, mul_sub, mul_left_comm (z : ℂ), mul_zero] using
        (hlim h).const_mul z

/-!
## B. Partial linear operator
-/

/-- The reduced radial Coulomb operator with coupling `γ > 0` and orbital index `ℓ : ℕ`
on complex L² of the positive half-line with measure `dr`. For `u = r R`, its action is
`-u'' + (ℓ(ℓ+1)/r² - γ/r)u` almost everywhere. The domain requires locally absolutely
continuous representatives of `u` and `u'`, square integrability of the result, and, for
`ℓ = 0` only, the right limit `u(r) - r u'(r) → 0` at zero.

Source: [G. Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to
Schrödinger Operators* (2nd ed., §10.4, pp. 265–267, (10.45), (10.48)–(10.51), Theorem 10.9,
(10.58); §2.7, p. 95, (2.117))][teschl2014mathematical]. -/
def reducedRadialCoulombOperator (γ : {x : ℝ // 0 < x}) (ℓ : ℕ) : ℋ →ₗ.[ℂ] ℋ :=
  (radialCoulombGraph γ ℓ).toLinearPMap

/-- The partial linear map has exactly the prescribed graph: the differential expression
determines a unique output class independently of the representatives.

Source: [G. Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to
Schrödinger Operators* (2nd ed., §10.4, p. 266, (10.50)–(10.51))][teschl2014mathematical]
for the domain and action; the graph identity is derived here. -/
lemma reducedRadialCoulombOperator_graph (γ : {x : ℝ // 0 < x}) (ℓ : ℕ) :
    (reducedRadialCoulombOperator γ ℓ).graph = radialCoulombGraph γ ℓ := by
  apply Submodule.toLinearPMap_graph_eq
  rintro ⟨f, g⟩ ⟨u, v, w, hf, hac, hd, -⟩ (h : f = 0)
  subst f
  have continuous (F : ℝ → ℂ) (hF : ∀ a b, 0 < a → a < b → AbsolutelyContinuousOnInterval F a b) :
      ContinuousOn F (Ioi 0) := by
    intro r hr
    obtain ⟨a, ha, har⟩ := exists_between (show 0 < r from hr)
    obtain ⟨b, hrb⟩ := exists_gt r
    have hc := (hF a b ha (har.trans hrb)).continuousOn
    rw [uIcc_of_le (har.trans hrb).le] at hc
    exact (hc.continuousAt (Icc_mem_nhds har hrb)).continuousWithinAt
  have zeroDeriv {F : ℝ → ℂ} (hF : EqOn F 0 (Ioi 0)) {r : ℝ} (hr : 0 < r) :
      HasDerivAt F 0 r := by
    apply (hasDerivAt_const r 0).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hr] with x hx
    exact hF hx
  have hu : EqOn u 0 (Ioi 0) := Measure.eqOn_open_of_ae_eq
    (hf.symm.trans (Lp.coeFn_zero ℂ 2 μ₊)) isOpen_Ioi
    (continuous u fun a b ha hb => (hac a b ha hb).1) continuousOn_const
  have hv : EqOn v 0 (Ioi 0) := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isOpen_Ioi
      (continuous v fun a b ha hb => (hac a b ha hb).2) continuousOn_const
    filter_upwards [hd, ae_restrict_mem measurableSet_Ioi] with r h hr
    exact h.1.unique (zeroDeriv hu hr)
  apply Lp.ext
  refine EventuallyEq.trans ?_ (Lp.coeFn_zero ℂ 2 μ₊).symm
  filter_upwards [hd, ae_restrict_mem measurableSet_Ioi] with r h hr
  have hw := h.2.1.unique (zeroDeriv hv hr)
  simpa [hu hr, hw] using h.2.2

end QuantumMechanics.HydrogenAtom
