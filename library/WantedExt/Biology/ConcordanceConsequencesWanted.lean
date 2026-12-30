/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.Concordance
public import Mathlib.Analysis.ODE.Basic
public import MathlibExt.Dynamics.PolynomialNetworks.RealExponent

/-!
# Boundary behaviour, eigenvalues and instability for reaction networks

We use the real-exponent reaction graph for weak reversibility: the complexes in the
concordance criterion have nonnegative real, not necessarily integral, coordinates.
-/

@[expose] public section

namespace WantedExt.Biology.ConcordanceWanted

open MathlibExt.Biology.Dynamics
open scoped NNReal

variable {Species Reaction : Type*} [Fintype Species] [Fintype Reaction]
    (src prod : Reaction → Species → ℝ≥0)

open Classical in
/-- A finite network satisfies this predicate if adjoining `0 → s` and `s → 0` for every
species `s` gives a concordant network. Each ordered pair of complexes is counted only once.
The source's fully open extension adds only the outflows `s → 0`; adding the inflows `0 → s`
as well leaves concordance unchanged, an equivalence the source does not state.

Source: [G. Shinar and M. Feinberg, *Concordant chemical reaction networks*
(arXiv:1109.2923v1, §7, equation (23))][shinar2012concordant] (not read; unverified). -/
def IsFullyOpenExtensionConcordant : Prop :=
  let unit := fun s : Species => (Pi.single s 1 : Species → ℝ≥0)
  let edges := (Finset.univ.image fun r => (src r, prod r)) ∪
    (Finset.univ.image fun s => (0, unit s)) ∪ (Finset.univ.image fun s => (unit s, 0))
  IsConcordant (fun e : edges => e.val.1) (fun e : edges => e.val.2)

/-- A finite network is normal if some strictly positive species weights `q` and reaction
weights `η` make the following map nonsingular on the stoichiometric subspace: send `σ` to
the sum of the reaction vectors with coefficients `η r * ∑ s, q s * src r s * σ s`.

Source: [G. Shinar and M. Feinberg, *Concordant chemical reaction networks*
(arXiv:1109.2923v1, Definition 7.2)][shinar2012concordant] (not read; unverified). -/
def IsNormalNetwork : Prop :=
  ∃ (q : Species → ℝ) (η : Reaction → ℝ), (∀ s, 0 < q s) ∧ (∀ r, 0 < η r) ∧
    ∀ σ ∈ stoichiometricSubspace src prod,
      coefficientMap src prod (fun r => η r * ∑ s, q s * (src r s : ℝ) * σ s) = 0 → σ = 0

open Classical in
/-- `K` is a kinetics whose rates are differentiable at `c` with strictly positive partials
for reactant species and zero partials for all other species. Rates are extended to real inputs
by truncating each coordinate below at zero. For finitely many species and a strictly positive
`c`, this truncation is locally the identity.

Source: [G. Shinar and M. Feinberg, *Concordant chemical reaction networks*
(arXiv:1109.2923v1, Definition 7.5)][shinar2012concordant] (not read; unverified). -/
def IsDifferentiablyMonotonicAt (K : Reaction → (Species → ℝ≥0) → ℝ≥0)
    (c : Species → ℝ≥0) : Prop :=
  IsKinetics src K ∧ ∀ r,
    let rate := fun x : Species → ℝ => (K r (Real.toNNReal ∘ x) : ℝ)
    let x := NNReal.toReal ∘ c
    DifferentiableAt ℝ rate x ∧ ∀ s,
      let partialRate := fderiv ℝ rate x (Pi.single s 1)
      (s ∈ Function.support (src r) → 0 < partialRate) ∧
      (s ∉ Function.support (src r) → partialRate = 0)

/-- Lyapunov instability within the stoichiometric compatibility class of `c` for a finite
network: some `ε > 0` admits solution segments of the species formation rate equation starting
arbitrarily close to `c` and reaching distance at least `ε` in finite positive time. The segments
stay nonnegative and in the class. The equilibrium condition is imposed separately. -/
def IsUnstableInClass (K : Reaction → (Species → ℝ≥0) → ℝ≥0) (c : Species → ℝ≥0) : Prop :=
  let x := NNReal.toReal ∘ c
  ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → ∃ T : ℝ, 0 < T ∧ ∃ γ : ℝ → Species → ℝ,
    dist (γ 0) x < δ ∧ ε ≤ dist (γ T) x ∧
    (∀ t ∈ Set.Icc 0 T, 0 ≤ γ t ∧ γ t - x ∈ stoichiometricSubspace src prod) ∧
    IsIntegralCurveOn γ (fun _ y => speciesFormationRate src prod K (Real.toNNReal ∘ y))
      (Set.Icc 0 T)

/-- **Consequences of concordance and discordance.** Consider finitely many species and
reactions between distinct nonnegative real complexes, without repeated ordered pairs. Write
`S` for the span of the reaction vectors and `f` for their sum weighted by the rates. A rate is
nonnegative and is positive exactly when all its reactants are present. A nontrivial class is
the nonnegative part of a translate of `S` through a strictly positive composition.

* If every reaction lies on a directed cycle and the network is concordant, then at every
  boundary point of such a class some absent species has positive net production, so the point
  is not an equilibrium. If in addition a strictly positive vector is orthogonal to `S` and all
  rates are continuous, each such class has a positive equilibrium. Under weak monotonicity it
  is the only equilibrium in the class, including its boundary.
* At any positive composition where each rate is differentiable with positive partials for
  reactants and zero partials otherwise, concordance makes the derivative of `f` nonsingular
  on `S`. Concordance after adjoining both flow directions between zero and every unit complex
  excludes positive real eigenvalues on `S`. For a normal network it also forces all real
  eigenvalues there to be negative and implies concordance of the original network. Normality
  means that for some positive species weights `q` and reaction weights `η`, the map taking `σ`
  to the sum of the reaction vectors with coefficients `η r * ∑ s, q s * src r s * σ s` is
  nonsingular on `S`.
* Suppose a strictly positive combination of all reaction vectors vanishes. Discordance gives
  a positive equilibrium with singular derivative on `S`; discordance of the extension gives
  a positive equilibrium unstable within its class (arbitrarily close starts can escape a fixed
  neighbourhood in finite time). Each assertion allows its own kinetics with the stated
  differentiability and partial signs at every positive composition. Weak reversibility implies
  normality and positive dependence, so a weakly reversible discordant network also admits such
  an unstable positive equilibrium.

The source's fully open extension adds only the outflows `s → 0`; adding the inflows `0 → s`
as well leaves concordance unchanged, an equivalence the source does not state.

Source: [G. Shinar and M. Feinberg, *Concordant chemical reaction networks*, Mathematical
Biosciences 240 (2012), 92–113 (arXiv:1109.2923v1, §7, equation (23), Definitions 7.2 and 7.5,
Remark 7.3, Theorems 6.3, 6.7, 7.4, 7.6 and 8.1, and Corollaries 6.4, 7.7, 8.2 and
8.3)][shinar2012concordant] (not read; unverified). -/
theorem_wanted boundary_eigenvalues_and_instability
    (hDistinct : ∀ r, src r ≠ prod r)
    (hReactions : Function.Injective fun r => (src r, prod r)) :
    let S := stoichiometricSubspace src prod
    let N : RealExponentNetwork Species Reaction :=
      ⟨fun r => NNReal.toReal ∘ src r, fun r => NNReal.toReal ∘ prod r⟩
    let compatible (a b : Species → ℝ≥0) := (fun s => (b s : ℝ) - a s) ∈ S
    let conservative := ∃ w : Species → ℝ, (∀ s, 0 < w s) ∧ ∀ σ ∈ S, ∑ s, w s * σ s = 0
    let dependent := ∃ κ : Reaction → ℝ, (∀ r, 0 < κ r) ∧ coefficientMap src prod κ = 0
    let f := speciesFormationRate src prod
    let eigen K (c : Species → ℝ≥0) (μ : ℝ) :=
      ∃ σ ∈ S, σ ≠ 0 ∧
        fderiv ℝ (fun x => f K (Real.toNNReal ∘ x)) (NNReal.toReal ∘ c) σ = μ • σ
    let equilibrium K (c : Species → ℝ≥0) :=
      (∀ x : Species → ℝ≥0, (∀ s, 0 < x s) → IsDifferentiablyMonotonicAt src K x) ∧
      (∀ s, 0 < c s) ∧ f K c = 0
    let unstable := ∃ K c, equilibrium K c ∧ IsUnstableInClass src prod K c
    (N.IsWeaklyReversible → IsNormalNetwork src prod ∧ dependent) ∧
    (N.IsWeaklyReversible → IsConcordant src prod → ∀ K, IsKinetics src K →
      ∀ a : Species → ℝ≥0, (∀ s, 0 < a s) →
        (∀ b, compatible a b → (∃ s, b s = 0) →
          f K b ≠ 0 ∧ ∃ s, b s = 0 ∧ 0 < f K b s) ∧
        (conservative → (∀ r, Continuous (K r)) →
          ∃ c, compatible a c ∧ (∀ s, 0 < c s) ∧ f K c = 0 ∧
            (IsWeaklyMonotonic src K → ∀ b, compatible a b → f K b = 0 → b = c))) ∧
    (∀ K (c : Species → ℝ≥0), (∀ s, 0 < c s) → IsDifferentiablyMonotonicAt src K c →
      (IsConcordant src prod → ¬ eigen K c 0) ∧
      (IsFullyOpenExtensionConcordant src prod →
        (∀ μ, eigen K c μ → μ ≤ 0) ∧ (IsNormalNetwork src prod → ∀ μ, eigen K c μ → μ < 0))) ∧
    (IsNormalNetwork src prod → IsFullyOpenExtensionConcordant src prod → IsConcordant src prod) ∧
    (dependent →
      (¬ IsConcordant src prod → ∃ K c, equilibrium K c ∧ eigen K c 0) ∧
      (¬ IsFullyOpenExtensionConcordant src prod → unstable)) ∧
    (N.IsWeaklyReversible → ¬ IsConcordant src prod → unstable)

end WantedExt.Biology.ConcordanceWanted
