/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Coalescent.KingmanHorton
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms

/-!
# The root-Horton law for Kingman trees

The two deferred statements are Theorems 21 and 23 of Y. Kovchegov and I. Zaliapin,
*Random self-similar trees: A mathematical theory of Horton laws*, arXiv:1905.02629v2.
The model and the deduction of Corollary 17 from these results are in
`Domains.Biology.PopulationGenetics.Coalescent.KingmanHorton`.
-/

@[expose] public section

namespace WantedExt.Biology.PopulationGenetics.Coalescent.KingmanHortonWanted

open Domains.Biology.PopulationGenetics.Coalescent.KingmanHorton
open MathlibExt.Biology.PopulationGenetics.Coalescent MeasureTheory

/-- **Finite shape law** (Kovchegov and Zaliapin, Theorem 21). For Kingman's tree on
`n + 1` leaves and an extended white noise with `n` independent, identically distributed,
atomless valley heights, every event of unordered, unlabelled shapes has the same probability.
For `n = 0` both shapes are a single leaf. At positive `n` extend the sample by peaks above
adjacent minima as in Example 15; only the order of the minima matters. In particular (183),
pruning the Kingman shape once has the law of the ordinary sample's level-set tree. -/
theorem_wanted kingman_whiteNoise_shape_law (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ]
    (n : ℕ) : SameShapeLaw μ n

/-- **Root-Horton law for Kingman's coalescent** (Kovchegov and Zaliapin, Theorem 23,
(186), (198) and the integral identity following (199)). For each positive order `j` the
number of order-`j` branches of a random-joining tree, divided by its `n + 1` leaves,
converges in probability as `n → ∞` to a positive finite constant `c j`. These same constants
are the half-integrals of the squared tail cluster densities `g j` on the nonnegative
half-line. The first density is `2/(t+2)` and the higher densities start at zero and obey
the triangular ODE, including a right derivative at zero. The inverse `j`-th roots of `c j`
tend to one exponent `R ∈ [2,4]`. The successive frequencies also satisfy the two-sided
bounds of Proposition 16(d,e). The paper's decimal `3.0438279…` is a numerical estimate,
not an exact value or a claim that successive frequency ratios converge.

Under the finite shape law, `whiteNoise_rootHorton_of_kingman` then gives Corollary 17:
normalizing the ordinary noise tree by its own leaf count gives `c (j+1) / c 2`, with the
same exponent `R`. The time scale in (198) is pair-merger rate `1/(n+1)`; waiting times do
not enter the shape law. -/
theorem_wanted kingman_rootHorton :
    ∃ (c : ℕ → ℝ) (g : ℕ → ℝ → ℝ) (R : ℝ),
      (∀ j, 0 < j → 0 < c j ∧ Concentrates (fun n => randomJoining (n + 1))
        (fun _ h => kingmanFraction j h) (c j)) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), g 1 t = 2 / (t + 2)) ∧
      (∀ j, 2 ≤ j → g j 0 = 0) ∧
      (∀ j, 0 < j → ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt (g (j + 1))
        ((g j t) ^ 2 / 2 - g j t * g (j + 1) t) (Set.Ici 0) t) ∧
      (∀ j, 0 < j → IntegrableOn (fun t => (g j t) ^ 2) (Set.Ici 0) ∧
        c j = (1 / 2) * ∫ t in Set.Ici (0 : ℝ), (g j t) ^ 2) ∧
      (∀ j, 0 < j → c j / c (j + 1) ∈ Set.Icc 2 4) ∧
      R ∈ Set.Icc 2 4 ∧ RootLaw c R

end WantedExt.Biology.PopulationGenetics.Coalescent.KingmanHortonWanted
