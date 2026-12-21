/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Economics.Producer.ConstantReturns
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.Process.Adapted

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace WantedExt.Economics.RecursiveEquilibriumWanted

structure MarkovianProductionEconomy where
  Z : Type
  [metric : MetricSpace Z]
  [complete : CompleteSpace Z]
  [secondCountable : SecondCountableTopology Z]
  [measurable : MeasurableSpace Z]
  [borel : BorelSpace Z]
  H : ℕ
  L : ℕ
  J : ℕ
  households_pos : 0 < H
  commodities_pos : 0 < L
  transition : Kernel Z Z
  [markov : IsMarkovKernel transition]
  discount : ℝ
  discount_pos : 0 < discount
  discount_lt_one : discount < 1
  endowment : Fin H → Z → Fin L → ℝ
  endowment_measurable : ∀ h, Measurable (endowment h)
  endowment_nonneg : ∀ h z l, 0 ≤ endowment h z l
  utility : Fin H → Z → (Fin L → ℝ) → ℝ
  utility_measurable : ∀ h, Measurable (fun q : Z × (Fin L → ℝ) => utility h q.1 q.2)
  production : Z → Set (Fin L → ℝ)
  production_measurable : ∀ V : Set (Fin L → ℝ), IsOpen V →
    MeasurableSet {z | (production z ∩ V).Nonempty}
  constantReturns : ∀ z, MathlibExt.Economics.Producer.HasConstantReturns (production z)
  input : Fin H → Z → Matrix (Fin L) (Fin J) ℝ
  output : Fin H → Z → Matrix (Fin L) (Fin J) ℝ
  input_measurable : ∀ h l j, Measurable (fun z => input h z l j)
  output_measurable : ∀ h l j, Measurable (fun z => output h z l j)
  input_nonneg : ∀ h z l j, 0 ≤ input h z l j
  output_nonneg : ∀ h z l j, 0 ≤ output h z l j

attribute [instance] MarkovianProductionEconomy.metric MarkovianProductionEconomy.complete
  MarkovianProductionEconomy.secondCountable MarkovianProductionEconomy.measurable
  MarkovianProductionEconomy.borel MarkovianProductionEconomy.markov

def capitalGoods (E : MarkovianProductionEconomy) : Set (Fin E.L) :=
  {l | ∃ z, 0 < ∑ h : Fin E.H, ∑ j : Fin E.J, E.output h z l j}

def universalCapital (E : MarkovianProductionEconomy) : Set (Fin E.H → Fin E.L → ℝ) :=
  {k | (∀ h l, 0 ≤ k h l) ∧ ∀ h l, l ∉ capitalGoods E → k h l = 0}

noncomputable def capitalEndowment (E : MarkovianProductionEconomy) (h : Fin E.H)
    (z : E.Z) : Fin E.L → ℝ := by
  classical
  exact fun l => if l ∈ capitalGoods E then E.endowment h z l else 0

noncomputable def shockLaw (E : MarkovianProductionEconomy) (z₀ : E.Z) :
    Measure (ℕ → E.Z) :=
  Kernel.traj (X := fun _ => E.Z)
    (fun n => E.transition.comap (fun w : Finset.Iic n → E.Z => w ⟨n, Finset.mem_Iic.mpr le_rfl⟩)
    (measurable_pi_apply _)) 0 (fun _ => z₀)

noncomputable def shockFiltration (E : MarkovianProductionEconomy) :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → E.Z)) :=
  Filtration.natural (fun t w => w t) (fun t => (measurable_pi_apply t).stronglyMeasurable)

def admissibleConsumption (E : MarkovianProductionEconomy) (z₀ : E.Z)
    (x : ℕ → (ℕ → E.Z) → Fin E.L → ℝ) : Prop :=
  Adapted (shockFiltration E) x ∧
  (∀ t w l, w 0 = z₀ → 0 ≤ x t w l) ∧
  ∃ B : ℝ, 0 ≤ B ∧ ∀ᵐ w ∂shockLaw E z₀, ∀ t l, |x t w l| ≤ B

noncomputable def expectedUtility (E : MarkovianProductionEconomy) (z₀ : E.Z)
    (h : Fin E.H) (x : ℕ → (ℕ → E.Z) → Fin E.L → ℝ) : ℝ :=
  ∫ w, ∑' t : ℕ, E.discount ^ t * E.utility h (w t) (x t w) ∂shockLaw E z₀

def utilityWellDefined (E : MarkovianProductionEconomy) : Prop :=
  ∀ z₀ h x, admissibleConsumption E z₀ x →
    (∀ᵐ w ∂shockLaw E z₀,
      Summable (fun t : ℕ => E.discount ^ t * E.utility h (w t) (x t w))) ∧
    Integrable (fun w => ∑' t : ℕ, E.discount ^ t * E.utility h (w t) (x t w))
      (shockLaw E z₀)

noncomputable def inheritedOutput (E : MarkovianProductionEconomy)
    (k₀ : Fin E.H → Fin E.L → ℝ)
    (h : Fin E.H) (a : ℕ → (ℕ → E.Z) → Fin E.J → ℝ) :
    ℕ → (ℕ → E.Z) → Fin E.L → ℝ
  | 0, w => k₀ h - capitalEndowment E h (w 0)
  | t + 1, w => Matrix.mulVec (E.output h (w (t + 1))) (a t w)

noncomputable def netDemand (E : MarkovianProductionEconomy)
    (k₀ : Fin E.H → Fin E.L → ℝ)
    (h : Fin E.H) (x : ℕ → (ℕ → E.Z) → Fin E.L → ℝ)
    (a : ℕ → (ℕ → E.Z) → Fin E.J → ℝ) (t : ℕ) (w : ℕ → E.Z) : Fin E.L → ℝ :=
  x t w + Matrix.mulVec (E.input h (w t)) (a t w) - E.endowment h (w t) -
    inheritedOutput E k₀ h a t w

def admissiblePlan (E : MarkovianProductionEconomy) (z₀ : E.Z)
    (k₀ : Fin E.H → Fin E.L → ℝ) (p : ℕ → (ℕ → E.Z) → Fin E.L → ℝ)
    (h : Fin E.H) (x : ℕ → (ℕ → E.Z) → Fin E.L → ℝ)
    (a : ℕ → (ℕ → E.Z) → Fin E.J → ℝ) : Prop :=
  admissibleConsumption E z₀ x ∧ Adapted (shockFiltration E) a ∧
  (∀ t w j, w 0 = z₀ → 0 ≤ a t w j) ∧
  ∀ t w, w 0 = z₀ → p t w ⬝ᵥ netDemand E k₀ h x a t w ≤ 0

def sequentialCompetitiveEquilibrium (E : MarkovianProductionEconomy) (z₀ : E.Z)
    (k₀ : Fin E.H → Fin E.L → ℝ) (p : ℕ → (ℕ → E.Z) → Fin E.L → ℝ)
    (x : ℕ → (ℕ → E.Z) → Fin E.H → Fin E.L → ℝ)
    (a : ℕ → (ℕ → E.Z) → Fin E.H → Fin E.J → ℝ)
    (y : ℕ → (ℕ → E.Z) → Fin E.L → ℝ) : Prop :=
  k₀ ∈ universalCapital E ∧ Adapted (shockFiltration E) p ∧
  Adapted (shockFiltration E) x ∧ Adapted (shockFiltration E) a ∧
  Adapted (shockFiltration E) y ∧
  (∀ t w, w 0 = z₀ → (∑ h : Fin E.H,
    netDemand E k₀ h (fun t w => x t w h) (fun t w => a t w h) t w) = y t w) ∧
  (∀ t w, w 0 = z₀ →
    MathlibExt.Economics.Producer.IsProfitMax (E.production (w t)) (p t w) (y t w)) ∧
  ∀ h, admissiblePlan E z₀ k₀ p h (fun t w => x t w h) (fun t w => a t w h) ∧
    ∀ x' a', admissiblePlan E z₀ k₀ p h x' a' →
      expectedUtility E z₀ h x' ≤ expectedUtility E z₀ h (fun t w => x t w h)

noncomputable def capitalState (E : MarkovianProductionEconomy) (k₀ : Fin E.H → Fin E.L → ℝ)
    (a : ℕ → (ℕ → E.Z) → Fin E.H → Fin E.J → ℝ) (t : ℕ) (w : ℕ → E.Z) :
    Fin E.H → Fin E.L → ℝ :=
  fun h => inheritedOutput E k₀ h (fun t w => a t w h) t w + capitalEndowment E h (w t)

structure RecursivePolicies (E : MarkovianProductionEconomy)
    (K : Set (Fin E.H → Fin E.L → ℝ)) where
  storage : E.Z × K → {a : Fin E.H → Fin E.J → ℝ // ∀ h j, 0 ≤ a h j}
  consumption : E.Z × K → {x : Fin E.H → Fin E.L → ℝ // ∀ h l, 0 ≤ x h l}
  price : E.Z × K → Convexity.StdSimplex ℝ (Fin E.L)

def isRecursiveEquilibrium (E : MarkovianProductionEconomy)
    (K : Set (Fin E.H → Fin E.L → ℝ)) (F : RecursivePolicies E K) : Prop :=
  ∀ z₀ (k₀ : K),
    ∃ (p : ℕ → (ℕ → E.Z) → Fin E.L → ℝ)
      (x : ℕ → (ℕ → E.Z) → Fin E.H → Fin E.L → ℝ)
      (a : ℕ → (ℕ → E.Z) → Fin E.H → Fin E.J → ℝ)
      (y : ℕ → (ℕ → E.Z) → Fin E.L → ℝ),
      sequentialCompetitiveEquilibrium E z₀ k₀ p x a y ∧
      ∀ t w, w 0 = z₀ →
        ∃ hk : capitalState E k₀ a t w ∈ K,
          let s : E.Z × K := (w t, ⟨capitalState E k₀ a t w, hk⟩)
          p t w = (F.price s).weights ∧ x t w = (F.consumption s).val ∧
            a t w = (F.storage s).val

/-- **Recursive equilibrium with finite expected utility on every admissible consumption stream.**

For a complete separable metric Borel shock space with a Markov transition kernel,
finitely many nonempty household types and commodities, measurable nonnegative
endowments and linear storage matrices, and a measurable constant-returns production
correspondence, let `K` be any subset of the nonnegative capital holdings supported
on goods with positive aggregate storage output somewhere. Prices are in the standard
simplex; consumption and storage policies are nonnegative functions on `Z × K`.

For each household, Bernoulli utility is jointly measurable in the current shock and the
consumption bundle.

The recursive-equilibrium type is
`{F : RecursivePolicies E K // isRecursiveEquilibrium E K F}`: the same policies
must generate a sequential competitive equilibrium for every initial shock and every
initial holding in `K`. At every date event, markets clear, production maximizes
current-price profit, and each household's admissible plan maximizes expected discounted
utility over all adapted nonnegative consumption/storage plans satisfying every
date-event budget inequality. Consumption has one almost-sure bound uniform over time
and commodities. The discount factor lies in `(0, 1)`; `hUtility` states explicitly
that discounted utility is almost surely summable and its sum integrable for every
admissible consumption process, so the objective is the finite expectation of that sum.
Measurability of a production correspondence means measurability of its hitting sets
for open sets. Processes are defined on shock paths, with eventwise conditions imposed
on every path starting at the given initial shock.

The endogenous capital state remains in `K` and equals inherited storage output plus
the capital-good part of endowments. At time zero inherited output is `k₀ - f(z₀)`,
so the initial capital state is exactly `k₀`. The wanted data specify this type by
equality; they do not require an inhabitant of the equilibrium type.

Source: J. Brumm, D. Kryczka and F. Kubler, "Recursive equilibria in dynamic economies
with stochastic production", Econometrica 85(5):1467–1499, 2017,
https://doi.org/10.3982/ECTA13047, Sections 2.1–2.2. -/
def_wanted RecursiveEquilibrium (E : MarkovianProductionEconomy)
    (K : Set (Fin E.H → Fin E.L → ℝ)) (hK : K ⊆ universalCapital E)
    (hUtility : utilityWellDefined E) :
    {T : Type // T = {F : RecursivePolicies E K // isRecursiveEquilibrium E K F}}

end WantedExt.Economics.RecursiveEquilibriumWanted
