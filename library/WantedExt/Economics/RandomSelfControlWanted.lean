/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Economics.Temptation.RandomSelfControl
public import Domains.Economics.ExpectedUtility.VonNeumannMorgenstern
public import Domains.Economics.Preference.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Topology
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.Sets.Compacts

set_option autoImplicit false

@[expose] public section

noncomputable section

open MeasureTheory
open Domains.Economics.Temptation (randomStrotzValue randomGPValue)
open MathlibExt.Economics
open MathlibExt.Economics.ExpectedUtility (expectedUtility)

namespace WantedExt.Economics.RandomSelfControlWanted

abbrev Lottery (Z : Type*) := Convexity.StdSimplex ℝ Z

abbrev Menu (Z : Type*) := TopologicalSpace.NonemptyCompacts (Lottery Z)

def TrivialUtility {Z : Type*} (w : Z → ℝ) : Prop :=
  ∃ c : ℝ, ∀ z : Z, w z = c

def IsNontrivialMeasure {Z : Type*} (μ : ProbabilityMeasure (Z → ℝ)) : Prop :=
  (μ : Measure (Z → ℝ)) {w | TrivialUtility w} = 0

def bestSet {Z : Type*} [Fintype Z] (w : Z → ℝ) (x : Menu Z) : Set (Lottery Z) :=
  PreferenceRelation.choice
    (fun β α => expectedUtility w α ≤ expectedUtility w β) (x : Set (Lottery Z))

def menuMaximum {Z : Type*} (f : Lottery Z → ℝ) (x : Menu Z) : ℝ :=
  sSup (f '' (x : Set (Lottery Z)))

def strotzPayoff {Z : Type*} [Fintype Z] (u w : Z → ℝ) (x : Menu Z) : ℝ :=
  sSup (expectedUtility u '' bestSet w x)

def gpPayoff {Z : Type*} [Fintype Z] (u v : Z → ℝ) (x : Menu Z) : ℝ :=
  menuMaximum (fun α => expectedUtility u α + expectedUtility v α) x -
    menuMaximum (expectedUtility v) x

def IsRandomStrotzRepresentation {Z : Type*} [Fintype Z] (P : Preference (Menu Z))
    (u : Z → ℝ) (μ : ProbabilityMeasure (Z → ℝ)) : Prop :=
  ¬ TrivialUtility u ∧ IsNontrivialMeasure μ ∧
    (∀ x : Menu Z, Integrable (fun w => strotzPayoff u w x) (μ : Measure (Z → ℝ))) ∧
    ∀ x y : Menu Z, P.R x y ↔
      randomStrotzValue u (μ : Measure (Z → ℝ))
        ((fun a : Lottery Z => ⇑a.weights) '' (y : Set (Lottery Z))) ≤
      randomStrotzValue u (μ : Measure (Z → ℝ))
        ((fun a : Lottery Z => ⇑a.weights) '' (x : Set (Lottery Z)))

def IsRandomGPRepresentation {Z : Type*} [Fintype Z] (P : Preference (Menu Z))
    (u : Z → ℝ) (ν : ProbabilityMeasure (Z → ℝ)) : Prop :=
  ¬ TrivialUtility u ∧ IsNontrivialMeasure ν ∧
    (∀ x : Menu Z, Integrable (fun v => gpPayoff u v x) (ν : Measure (Z → ℝ))) ∧
    ∀ x y : Menu Z, P.R x y ↔
      randomGPValue u (ν : Measure (Z → ℝ))
        ((fun a : Lottery Z => ⇑a.weights) '' (y : Set (Lottery Z))) ≤
      randomGPValue u (ν : Measure (Z → ℝ))
        ((fun a : Lottery Z => ⇑a.weights) '' (x : Set (Lottery Z)))

/-- **Every random self-control preference is a random Strotz preference.** On all nonempty
compact menus of lotteries over a finite nonempty prize type, a complete transitive preference
with a strictly preferred pair that admits a random GP representation admits a random Strotz
representation. Utilities are expected-utility vectors, nontrivial utilities are nonconstant,
and nontrivial Borel probability measures give the constant vectors measure zero. The Strotz
payoff maximizes the commitment utility over all maximizers of the sampled utility, including
ties. Each representation uses the equivalence `P.R x y ↔ V y ≤ V x`. Integrability of each
menu's payoff is included to make the expectations genuine Bochner integrals; this includes
measurability up to null sets, and the GP payoff is integrated as a difference.

Source: E. Dekel and B. L. Lipman, "Costly self-control and random self-indulgence",
Econometrica 80(3) (2012), 1271–1302, Section 2, Definitions 1–2, and Section 3, Theorem 1,
pp. 1275–1277, https://doi.org/10.3982/ECTA9280. -/
theorem_wanted randomGP_implies_randomStrotz
    {Z : Type*} [Fintype Z] [Nonempty Z] (P : Preference (Menu Z))
    (hstrict : ∃ x y : Menu Z, P.StrictPref x y)
    (hGP : ∃ (u : Z → ℝ) (ν : ProbabilityMeasure (Z → ℝ)),
      IsRandomGPRepresentation P u ν) :
    ∃ (u : Z → ℝ) (μ : ProbabilityMeasure (Z → ℝ)),
      IsRandomStrotzRepresentation P u μ

end WantedExt.Economics.RandomSelfControlWanted
