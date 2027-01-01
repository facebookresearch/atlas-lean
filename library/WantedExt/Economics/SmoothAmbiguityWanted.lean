/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Economics.Preference.UtilityRepresentation
public import MathlibExt.Probability.Quantile
public import Mathlib.Analysis.BoxIntegral.Basic

/-!
# Smooth ambiguity representation
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace WantedExt.Economics.SmoothAmbiguity

abbrev Randomization := Ioc (0 : ℝ) 1

abbrev State (Ω : Type*) := Ω × Randomization

noncomputable def randomizationMeasure : Measure Randomization :=
  Measure.comap Subtype.val volume

abbrev constantAct {Ω : Type*} {C : Set ℝ} (x : C) : State Ω → C := Function.const (State Ω) x

def Acts (Ω : Type*) [MeasurableSpace Ω] (C : Set ℝ)
    (P : MathlibExt.Economics.Preference (State Ω → C)) :=
  {f : State Ω → C // Measurable f ∧
    (∀ x : C, MeasurableSet {s | P.R (constantAct (f s)) (constantAct x)}) ∧
    ∃ a b : C, P.R (constantAct a) f ∧ P.R f (constantAct b)}

def actPreference {Ω : Type*} [MeasurableSpace Ω] {C : Set ℝ}
    (P : MathlibExt.Economics.Preference (State Ω → C)) :
    MathlibExt.Economics.Preference (Acts Ω C P) where
  R f g := P.R f.val g.val
  complete f g := P.complete f.val g.val
  trans hfg hgh := P.trans hfg hgh

def randomizationBox : BoxIntegral.Box (Fin 1) :=
  ⟨fun _ => 0, fun _ => 1, fun _ => zero_lt_one⟩

def Lotteries (C : Set ℝ) :=
  {l : Randomization → C // Measurable l ∧ ∃ g : ℝ → ℝ,
    (∀ r : Randomization, g r = (l r : ℝ)) ∧
    BoxIntegral.Integrable randomizationBox BoxIntegral.IntegrationParams.Riemann
      (fun t => g (t 0)) (volume : Measure (Fin 1 → ℝ)).toBoxAdditive.toSMul}

def lotteryAct {Ω : Type*} {C : Set ℝ} (l : Lotteries C) : State Ω → C :=
  fun s => l.val s.2

def lotteryPreference {Ω : Type*} {C : Set ℝ}
    (P : MathlibExt.Economics.Preference (State Ω → C)) :
    MathlibExt.Economics.Preference (Lotteries C) where
  R l k := P.R (lotteryAct l) (lotteryAct k)
  complete l k := P.complete (lotteryAct l) (lotteryAct k)
  trans hkl hlm := P.trans hkl hlm

def Priors (Ω : Type*) [MeasurableSpace Ω] :=
  {π : ProbabilityMeasure (State Ω) //
    ∀ A : Set Ω, MeasurableSet A → ∀ B : Set Randomization, MeasurableSet B →
      (π : Measure (State Ω)) (A ×ˢ B) =
        (π : Measure (State Ω)) (A ×ˢ univ) * randomizationMeasure B}

instance priorsTopology (Ω : Type*) [MeasurableSpace Ω] [TopologicalSpace Ω]
    [OpensMeasurableSpace Ω] : TopologicalSpace (Priors Ω) :=
  TopologicalSpace.induced Subtype.val
    (inferInstance : TopologicalSpace (ProbabilityMeasure (State Ω)))

instance priorsMeasurableSpace (Ω : Type*) [MeasurableSpace Ω] [TopologicalSpace Ω]
    [OpensMeasurableSpace Ω] : MeasurableSpace (Priors Ω) := borel (Priors Ω)

def SecondOrderActs (Ω : Type*) [MeasurableSpace Ω] [TopologicalSpace Ω]
    [OpensMeasurableSpace Ω] (C : Set ℝ) :=
  {f : Priors Ω → C // Measurable f ∧ ∃ M : ℝ, ∀ π, |(f π : ℝ)| ≤ M}

def LotteryRepresentation {Ω : Type*} {C : Set ℝ}
    (P : MathlibExt.Economics.Preference (State Ω → C)) (u : C → ℝ) : Prop :=
  Continuous u ∧ StrictMono u ∧
    (∀ c : C, (c : ℝ) = 0 → u c = 0) ∧
    (∀ c : C, (c : ℝ) = 1 → u c = 1) ∧
    (∀ l : Lotteries C, Integrable (fun r => u (l.val r)) randomizationMeasure) ∧
    (lotteryPreference P).Represents
      (fun l => ∫ r, u (l.val r) ∂randomizationMeasure)

def SecondOrderRepresentation {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    [OpensMeasurableSpace Ω] {C : Set ℝ}
    (P₂ : MathlibExt.Economics.Preference (SecondOrderActs Ω C))
    (μ : ProbabilityMeasure (Priors Ω)) (v : C → ℝ) : Prop :=
  Continuous v ∧ StrictMono v ∧
    (∀ f : SecondOrderActs Ω C, Integrable (fun π => v (f.val π)) (μ : Measure _)) ∧
    P₂.Represents (fun f => ∫ π, v (f.val π) ∂(μ : Measure _))

def SmoothRepresentation {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    [OpensMeasurableSpace Ω] {C : Set ℝ}
    (P : MathlibExt.Economics.Preference (State Ω → C))
    (μ : ProbabilityMeasure (Priors Ω)) (u : C → ℝ) (φ : range u → ℝ) : Prop :=
  Continuous φ ∧ StrictMono φ ∧
    ∃ E : Acts Ω C P → Priors Ω → range u,
      (∀ (f : Acts Ω C P) (π : Priors Ω),
        Integrable (fun s => u (f.val s)) (π.val : Measure _)) ∧
      (∀ f : Acts Ω C P, Measurable (E f)) ∧
      (∀ (f : Acts Ω C P) (π : Priors Ω),
        (E f π : ℝ) = ∫ s, u (f.val s) ∂(π.val : Measure _)) ∧
      (∀ f : Acts Ω C P, Integrable (fun π => φ (E f π)) (μ : Measure _)) ∧
      (actPreference P).Represents (fun f => ∫ π, φ (E f π) ∂(μ : Measure _))

/-- **Smooth ambiguity representation theorem.** Under the normalized lottery expected-utility
representation, the nondegenerate second-order expected-utility representation and the
certainty-equivalent consistency assumption, preferences on measurable preference-bounded acts
have a continuous strictly increasing aggregator on `u(C)`. Its iterated expected-utility
formula represents the preference, and its composition with `u` represents the second-order
preference with the given `μ`. An aggregator with both properties is unique up to a positive
affine change for fixed `u` and `μ`, and a positive affine change of `u` admits the stated
inverse change of the aggregator. The first property alone does not determine the aggregator:
when only lotteries are preference-bounded, the inner expectation of an act is the same under
every prior, and every continuous strictly increasing function on `u(C)` represents the
preference on acts.

The randomization interval is `(0, 1]`; Riemann integrability means that the lottery has an
extension to `[0, 1]` with a Riemann integral, with its value at zero immaterial. Priors carry
the subtype topology of weak convergence of probability measures, characterized by bounded
continuous test-function integrals, and its Borel σ-algebra. Second-order boundedness is
boundedness of the real consequence values. Expected-utility representations explicitly
require integrability. The conclusion supplies measurable inner expectations in `u(C)` and
integrable inner and outer functions, so every displayed integral is well defined.

Source: P. Klibanoff, M. Marinacci and S. Mukerji, "A smooth model of decision making under
ambiguity", Econometrica 73(6) (2005), 1849–1892,
https://doi.org/10.1111/j.1468-0262.2005.00640.x, Sections 2.1–2.3, Theorem 1, equation (2).
Inverse transform sampling is provided by
`ProbabilityTheory.map_cdfQuantile_restrict_Icc`; `(0, 1]` and `[0, 1]` differ by a null set. -/
theorem_wanted smoothAmbiguityRepresentation
    (Ω : Type*) [MetricSpace Ω] [TopologicalSpace.SeparableSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω]
    (C : Set ℝ) (hC_interval : OrdConnected C) (hC_contains : Icc (-1 : ℝ) 1 ⊆ C)
    (P : MathlibExt.Economics.Preference (State Ω → C))
    (P₂ : MathlibExt.Economics.Preference (SecondOrderActs Ω C))
    (u v : C → ℝ) (μ : ProbabilityMeasure (Priors Ω))
    (h₁ : LotteryRepresentation P u)
    (h₁_unique : ∀ u' : C → ℝ, LotteryRepresentation P u' → u' = u)
    (h₂ : SecondOrderRepresentation P₂ μ v)
    (h₂_nontrivial : ∃ J : Set (Priors Ω), MeasurableSet J ∧
      0 < (μ : Measure _) J ∧ (μ : Measure _) J < 1)
    (h₂_unique : ∀ (μ' : ProbabilityMeasure (Priors Ω)) (v' : C → ℝ),
      SecondOrderRepresentation P₂ μ' v' →
        μ' = μ ∧ ∃ a b : ℝ, 0 < a ∧ ∀ c, v' c = a * v c + b)
    (ce : Acts Ω C P → SecondOrderActs Ω C)
    (hce : ∀ (f : Acts Ω C P) (π : Priors Ω), ∃ l : Lotteries C,
      Measure.map (fun r => (l.val r : ℝ)) randomizationMeasure =
        Measure.map (fun s => (f.val s : ℝ)) (π.val : Measure _) ∧
      P.Indiff (lotteryAct l) (constantAct ((ce f).val π)))
    (h₃ : ∀ f g : Acts Ω C P, P.R f.val g.val ↔ P₂.R (ce f) (ce g)) :
    ∃ φ : range u → ℝ,
      SmoothRepresentation P μ u φ ∧
      SecondOrderRepresentation P₂ μ (φ ∘ rangeFactorization u) ∧
      (∀ ψ : range u → ℝ, SmoothRepresentation P μ u ψ →
        SecondOrderRepresentation P₂ μ (ψ ∘ rangeFactorization u) →
        ∃ a b : ℝ, 0 < a ∧ ∀ y, ψ y = a * φ y + b) ∧
      (∀ α β : ℝ, 0 < α →
        ∃ φ' : range (fun c => α * u c + β) → ℝ,
          SmoothRepresentation P μ (fun c => α * u c + β) φ' ∧
          ∀ y : range u,
            φ' ⟨α * (y : ℝ) + β, by
              obtain ⟨c, hc⟩ := y.property
              exact ⟨c, congrArg (fun z => α * z + β) hc⟩⟩ = φ y)

end WantedExt.Economics.SmoothAmbiguity
