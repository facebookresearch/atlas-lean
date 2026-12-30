/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Update
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Pi

open MeasureTheory
open scoped BigOperators

namespace WantedExt.Probability.FunctionalANOVA

@[expose] public noncomputable def integrateComplement {α : Type*} [MeasurableSpace α] {d : ℕ}
    (ν : Fin d → Measure α) (u : Finset (Fin d)) (f : (Fin d → α) → ℝ)
    (x : Fin d → α) : ℝ :=
  ∫ y : (j : ↥(uᶜ)) → α, f (Function.updateFinset x uᶜ y)
    ∂Measure.pi (fun j : ↥(uᶜ) => ν j)

/-- Functional ANOVA for a square-integrable real function of finitely many independent inputs.
The effects are characterized by their inclusion-recursive partial integrals; when the residual
on a fixed slice is not integrable, its integral in this recursion is taken to be zero. They
depend only on coordinates in their index set, reconstruct the function almost everywhere, have
zero integral in each participating coordinate for almost every choice of the other coordinates,
and are square integrable and pairwise orthogonal. Their nonempty second moments sum to the
variance. The mean plus the singleton effects minimizes squared error
among all square-integrable additive functions.

Independence is encoded by the product of the coordinate probability measures `ν`. Taking
`α = unitInterval` and every `ν j = volume` gives independent uniform inputs on `[0,1]^d`;
arbitrary coordinate probability measures give the tensor-product extension. `MemLp f 2`
includes almost-everywhere strong measurability; no pointwise slice integrability is assumed.

Sources: A. B. Owen, *Variance components and generalized Sobol' indices*, SIAM/ASA Journal on
Uncertainty Quantification 1 (2013), 19–41, §2, https://arxiv.org/abs/1205.1774v1;
M. Stein, *Large sample properties of simulations using Latin hypercube sampling*, Technometrics
29 (1987), 143–151, equation (5), p. 145 and Appendix B, p. 151,
https://www.stat.cmu.edu/technometrics/80-89/VOL-29-02/v2902143.pdf. -/
public theorem_wanted functionalANOVA {α : Type*} [MeasurableSpace α] (d : ℕ)
    (hd : 1 ≤ d) (ν : Fin d → Measure α) [∀ j, IsProbabilityMeasure (ν j)]
    (f : (Fin d → α) → ℝ) (hf₂ : MemLp f 2 (Measure.pi ν)) :
    let P := Measure.pi ν
    let μ := ∫ x, f x ∂P
    let σ₂ := ∫ x, (f x - μ) ^ 2 ∂P
    ∃ effects : Finset (Fin d) → (Fin d → α) → ℝ,
      effects ∅ = (fun _ => μ) ∧
      (∀ u, u ≠ ∅ → effects u = integrateComplement ν u
        (fun x => f x - ∑ v ∈ u.powerset.erase u, effects v x)) ∧
      (∀ u, DependsOn (effects u) (u : Set (Fin d))) ∧
      (f =ᵐ[P] fun x => ∑ u : Finset (Fin d), effects u x) ∧
      (∀ u, u ≠ ∅ → ∀ j ∈ u,
        ∀ᵐ y : (i : ↥(({j} : Finset (Fin d))ᶜ)) → α
          ∂Measure.pi (fun i : ↥(({j} : Finset (Fin d))ᶜ) => ν i),
          (∫ t, effects u (Function.updateFinset (fun _ => t)
            ({j} : Finset (Fin d))ᶜ y) ∂ν j) = 0) ∧
      (∀ u, MemLp (effects u) 2 P) ∧
      (∀ u v, u ≠ v → (∫ x, effects u x * effects v x ∂P) = 0) ∧
      (σ₂ = ∑ u ∈ (Finset.univ : Finset (Finset (Fin d))).erase ∅,
        ∫ x, (effects u x) ^ 2 ∂P) ∧
      (let fAdd : (Fin d → α) → ℝ := fun x => μ + ∑ j, effects {j} x
       ∀ (g₀ : ℝ) (g : Fin d → α → ℝ),
         let gAdd : (Fin d → α) → ℝ := fun x => g₀ + ∑ j, g j (x j)
         MemLp gAdd 2 P →
           (∫ x, (fAdd x - f x) ^ 2 ∂P) ≤ ∫ x, (gAdd x - f x) ^ 2 ∂P)

end WantedExt.Probability.FunctionalANOVA
