/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Semigroup
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.Order.Cadlag

/-!
# Moran model with successive neutral mutations
-/

@[expose] public section

namespace WantedExt.Biology.SuccessiveNeutralMutationMoranWanted

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- The types of the `N` labelled individuals, with types ranging from `0` to `m`. -/
abbrev Population (N m : ℕ) := Fin N → Fin (m + 1)

/-- Càdlàg population trajectories, with the measurable structure induced by evaluations. -/
abbrev Trajectory (N m : ℕ) := {p : ℝ≥0 → Population N m // IsCadlag p}

/-- The generator of neutral reproduction and successive mutations.
Every ordered replacement-parent pair, including self-parenting, has rate `1 / N`.
For `j : Fin m`, the rate `u j` takes type `j.val` to type `j.val + 1`.
Events that leave the population unchanged cancel against their diagonal contribution. -/
noncomputable def moranGenerator (N m : ℕ) (u : Fin m → ℝ) :
    Matrix (Population N m) (Population N m) ℝ := by
  classical
  exact fun x y =>
    (∑ i : Fin N, ∑ parent : Fin N,
      ((if Function.update x i (x parent) = y then 1 else 0) -
        (if x = y then 1 else 0)) / (N : ℝ)) +
    ∑ i : Fin N, ∑ j : Fin m,
      if x i = j.castSucc then
        u j * ((if Function.update x i j.succ = y then 1 else 0) -
          (if x = y then 1 else 0))
      else 0

/-- The number `X_j(t)` of individuals of type `j` at time `t`. -/
def typeCount (N m : ℕ) (p : Trajectory N m) (j : Fin (m + 1)) (t : ℝ≥0) : ℕ :=
  (Finset.univ.filter fun i => p.val t i = j).card

/-- The first appearance time `τ_m = inf {t ≥ 0 : X_m(t) > 0}`.
The infimum is taken in nonnegative extended time, so an empty hitting set gives infinity. -/
noncomputable def waitingTime (N m : ℕ) (p : Trajectory N m) : ℝ≥0∞ :=
  sInf ((fun t : ℝ≥0 => (t : ℝ≥0∞)) ''
    {t | 0 < typeCount N m p ⟨m, Nat.lt_succ_self m⟩ t})

/-- A probability law on trajectories starting from the all-zero population, with every
finite-dimensional distribution given by the transition semigroup of `moranGenerator`. -/
def IsMoranLaw (N m : ℕ) (u : Fin m → ℝ) (μ : Measure (Trajectory N m)) : Prop :=
  IsProbabilityMeasure μ ∧
    (∀ᵐ p ∂μ, p.val 0 = fun _ => 0) ∧
    ∀ (k : ℕ) (t : Fin (k + 1) → ℝ≥0), Monotone t →
      ∀ x : Fin (k + 1) → Population N m,
        μ {p | ∀ i, p.val (t i) = x i} =
          ENNReal.ofReal (ctmcTransition (moranGenerator N m u) (t 0)
            (fun _ => 0) (x 0)) *
          ∏ i : Fin k, ENNReal.ofReal
            (ctmcTransition (moranGenerator N m u)
              ((t i.succ : ℝ) - (t i.castSucc : ℝ)) (x i.castSucc) (x i.succ))

/-- Construct the continuous-time Moran population with successive neutral mutations:
`N ≥ 1` individuals, mutation depth `m ≥ 1`, and strictly positive rates `u_1, …, u_m`,
where `u j` denotes `u_{j.val + 1}`. Initially every individual has type zero.
Each individual's independent exponential replacement clock has mean one; its parent is
uniform among all `N` individuals, including itself, and the offspring inherits that parent's
type. During an individual's lifetime, type `j.val` mutates to `j.val + 1` at rate `u j`.
These event rules are encoded by `moranGenerator`, and `IsMoranLaw` specifies their joint
trajectory law. `typeCount` and `waitingTime` give `X_j(t)` and `τ_m` on this same sample space.
The finite-state continuous-time chain is represented by càdlàg paths, the standard
right-continuous version of the source's population process; this excludes path modifications
that preserve fixed-time marginals but alter first appearance times.

Source: R. Durrett, D. Schmidt and J. Schweinsberg, "A waiting time problem arising from the
study of multi-stage carcinogenesis", Ann. Appl. Probab. 19 (2009), 676–718,
https://doi.org/10.1214/08-AAP559, Section 1 (electronic reprint arXiv:0707.2057v3).
Equal-rate special case: J. Schweinsberg, "The waiting time for m mutations",
Electron. J. Probab. 13 (2008), paper 52, 1442–1478,
https://doi.org/10.1214/EJP.v13-540, Section 1, pp. 1443–1444. -/
public def_wanted successiveNeutralMutationMoran (N m : ℕ) (u : Fin m → ℝ)
    (hN : 1 ≤ N) (hm : 1 ≤ m) (hu : ∀ j, 0 < u j) :
    {μ : Measure (Trajectory N m) // IsMoranLaw N m u μ}

end WantedExt.Biology.SuccessiveNeutralMutationMoranWanted
