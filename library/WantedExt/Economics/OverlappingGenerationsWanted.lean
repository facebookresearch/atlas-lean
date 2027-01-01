/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Order.Filter.Extr

@[expose] public section

namespace MathlibExt.Economics.OverlappingGenerationsWanted

/-- Gross capital return under full depreciation, used at positive capital intensity. -/
noncomputable def grossReturn (A α k : ℝ) : ℝ :=
  α * A * Real.rpow k (α - 1)

/-- Wage per efficiency unit of human capital. -/
noncomputable def wage (A α k : ℝ) : ℝ :=
  (1 - α) * A * Real.rpow k α

/-- Adult utility from consumption and the transfer to the child. -/
noncomputable def utility (β θ : ℝ) (choice : ℝ × ℝ) : ℝ :=
  (1 - β) * Real.log choice.1 + β * Real.log (θ + choice.2)

/-- Consumption and transfer choices with positive consumption and no borrowing. -/
def consumptionTransferSet (I : ℝ) : Set (ℝ × ℝ) :=
  {choice | 0 < choice.1 ∧ 0 ≤ choice.2 ∧ choice.1 + choice.2 ≤ I}

/-- The child's adult wealth as a function of education financed by a parental transfer. -/
noncomputable def educationWealth (h : ℝ → ℝ) (w R b e : ℝ) : ℝ :=
  w * h e + (b - e) * R

/-- **The overlapping-generations economy with bequests, education and borrowing constraints.**
Construct the admissibility predicate for the supplied parameters, demography and paths,
with exactly the conditions below. This specifies a model, without asserting the existence
of an admissible infinite path.

Each birth cohort is a copy of the common measure space `ι`, a unit-mass population. Unlike the
source's continuum model, this variant allows atoms, because only the masses of the two groups
enter.
`alive s t` means that the cohort born at integer date `s` is alive at date `t`.
`family s` bijectively assigns its members their children in cohort `s + 1`; its inverse
assigns each child its unique parent. Group membership is inherited. Groups `0` and `1`
are rich and poor, with measurable masses `lam` and `1 - lam`. Individual education, transfers
and consumption equal the corresponding group representative's choices at every date.

Production uses positive productivity, physical capital and human capital, and real powers.
Both groups have positive mass (`0 < lam < 1`). The education technology is continuous on
`[0, ∞)` and differentiable on `(0, ∞)`; the limit at zero is taken strictly from the right,
and `γ : ℝ` makes its finiteness explicit. The feasible set gives `c > 0` and `b ≥ 0`; since
`θ > 0`, also `θ + b > 0`, so both logarithms in utility have positive arguments. Optimizer
feasibility is separate from `IsMaxOn`. These domain and regularity conditions make the economic
conventions explicit.

`e t g` is education funded from `b t g`, producing `hc (t + 1) g` and inheritance
`x (t + 1) g`; the resulting adult chooses `c (t + 1) g` and `b (t + 1) g`.
Initially every adult has human capital one. `a g` is initial physical capital ownership,
not a parental transfer: `a 0 = K 0 / lam` and `a 1 = 0`. At this initial boundary,
`x 0 g = a g * R 0` records the gross return on that ownership, and the same adult
wealth and consumption-transfer problem apply at date zero.

Source: O. Galor and O. Moav, "From physical to human capital accumulation: inequality
and the process of development", Review of Economic Studies 71(4):1001–1026 (2004),
https://doi.org/10.1111/0034-6527.00312, Sections 2.1–2.3: production (1)–(2),
wealth and preferences (3)–(7), human capital and education (8)–(9), the transfer problem,
and the rich/poor groups and aggregates (15)–(16). -/
def_wanted overlappingGenerationsEconomy
    (ι : Type*) [MeasurableSpace ι] (μ : MeasureTheory.Measure ι)
    (group : ι → Fin 2) (family : ℤ → ι ≃ ι) (alive : ℤ → ℤ → Prop)
    (A α β θ lam γ : ℝ) (h : ℝ → ℝ)
    (K H k Y R w : ℕ → ℝ) (a : Fin 2 → ℝ)
    (e b c hc x I : ℕ → Fin 2 → ℝ)
    (education transfer consumption : ℕ → ι → ℝ) :
    {admissible : Prop // admissible ↔
      0 < A ∧ α ∈ Set.Ioo 0 1 ∧ β ∈ Set.Ioo 0 1 ∧ 0 < θ ∧ lam ∈ Set.Ioo 0 1 ∧
      μ Set.univ = 1 ∧
      MeasurableSet {i | group i = 0} ∧ MeasurableSet {i | group i = 1} ∧
      μ {i | group i = 0} = ENNReal.ofReal lam ∧
      μ {i | group i = 1} = ENNReal.ofReal (1 - lam) ∧
      (∀ s t : ℤ, alive s t ↔ t = s ∨ t = s + 1) ∧
      (∀ (s : ℤ) (i : ι), group (family s i) = group i) ∧
      StrictMonoOn h (Set.Ici 0) ∧ StrictConcaveOn ℝ (Set.Ici 0) h ∧ h 0 = 1 ∧
      ContinuousOn h (Set.Ici 0) ∧
      (∀ e : ℝ, 0 < e → DifferentiableAt ℝ h e) ∧
      Filter.Tendsto (deriv h) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds γ) ∧
      Filter.Tendsto (deriv h) Filter.atTop (nhds (0 : ℝ)) ∧
      (∀ t : ℕ, 0 < K t ∧ 0 < H t ∧
        k t = K t / H t ∧ Y t = A * H t * Real.rpow (k t) α ∧
        R t = grossReturn A α (k t) ∧ w t = wage A α (k t)) ∧
      a 0 = K 0 / lam ∧ a 1 = 0 ∧ H 0 = 1 ∧
      (∀ g : Fin 2, hc 0 g = 1 ∧ x 0 g = a g * R 0) ∧
      (∀ (t : ℕ) (i : ι),
        education t i = e t (group i) ∧ transfer t i = b t (group i) ∧
        consumption t i = c t (group i)) ∧
      (∀ (t : ℕ) (g : Fin 2),
        hc (t + 1) g = h (e t g) ∧
        x (t + 1) g = (b t g - e t g) * R (t + 1) ∧
        I t g = w t * hc t g + x t g ∧
        (c t g, b t g) ∈ consumptionTransferSet (I t g) ∧
        IsMaxOn (utility β θ) (consumptionTransferSet (I t g)) (c t g, b t g) ∧
        e t g ∈ Set.Icc 0 (b t g) ∧
        IsMaxOn (educationWealth h (w (t + 1)) (R (t + 1)) (b t g))
          (Set.Icc 0 (b t g)) (e t g)) ∧
      (∀ t : ℕ,
        K (t + 1) = lam * (b t 0 - e t 0) + (1 - lam) * (b t 1 - e t 1) ∧
        H (t + 1) = lam * h (e t 0) + (1 - lam) * h (e t 1))}

end MathlibExt.Economics.OverlappingGenerationsWanted
