/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.SharedSpacerGaps

/-!
# Maximum likelihood estimator of the CRISPR spacer loss rate from two arrays

Under the ordered independent loss model, the gaps between consecutive shared spacers of two arrays
at leaves whose common ancestor lies at time `T > 0` have a law that depends only on the loss rate
`ρ` and forms a one-parameter exponential family whose sufficient statistic is the total gap
`D = (V_M - V_1) + (W_M - W_1)`; the maximum likelihood estimator of `ρ` given `M = m` and `D = d`
is explicit.

The construction of the model, the shared positions `V` and `W` and the law of their gaps are those
of `Domains.Biology.Phylogenetics.SharedSpacerGaps`; the statements here are about the first `m`
shared spacers.

Source: Franz Baumdicker, Ariana M. I. Huebner and Peter Pfaffelhuber, "The independent loss model
with ordered insertions for the evolution of CRISPR spacers", Theoretical Population Biology 119
(2018), 72–82, https://doi.org/10.1016/j.tpb.2017.11.001; numbering in arXiv:1703.00220: Definition
4.1, Theorem 4 and Remark 4.2.
-/

@[expose] public section

namespace WantedExt.Biology.SpacerLossRateMLEWanted

open MeasureTheory Set
open WantedExt.Biology.SharedSpacerGapsWanted

/-- The one-based position `V i` of the `i`-th spacer that the first array shares with the
second, for the arrays `array ω 0 T` and `array ω 1 T` at the leaves of two branches of length
`T` driven by the noise `ω` (`V` in `shared_spacer_gap_laws`), with `V 0 = 0`.

Source: Franz Baumdicker, Ariana M. I. Huebner and Peter Pfaffelhuber, "The independent loss model
with ordered insertions for the evolution of CRISPR spacers", Theor. Popul. Biol. 119 (2018),
72–82, https://doi.org/10.1016/j.tpb.2017.11.001; numbering in arXiv:1703.00220, Definition
4.1. -/
noncomputable def sharedV (T : ℝ) (ω : Noise) (i : ℕ) : ℕ :=
  sharedPosition (array ω 0 T) (array ω 1 T) i

/-- The one-based position `W i` of the `i`-th spacer that the second array shares with the
first, for the arrays `array ω 1 T` and `array ω 0 T` at the leaves of two branches of length
`T` driven by the noise `ω` (`W` in `shared_spacer_gap_laws`), with `W 0 = 0`.

Source: Franz Baumdicker, Ariana M. I. Huebner and Peter Pfaffelhuber, "The independent loss model
with ordered insertions for the evolution of CRISPR spacers", Theor. Popul. Biol. 119 (2018),
72–82, https://doi.org/10.1016/j.tpb.2017.11.001; numbering in arXiv:1703.00220, Definition
4.1. -/
noncomputable def sharedW (T : ℝ) (ω : Noise) (i : ℕ) : ℕ :=
  sharedPosition (array ω 1 T) (array ω 0 T) i

/-- The total `t = ∑ⱼ (Δvⱼ + Δwⱼ)` of a family of pairs `(Δvⱼ, Δwⱼ)` of natural numbers. For the
gap pairs `(v_i - v_{i-1}, w_i - w_{i-1})`, `i = 2, …, m`, of `m` shared spacers it is the
statistic `D = (v_m - v_1) + (w_m - w_1)`.

Source: Franz Baumdicker, Ariana M. I. Huebner and Peter Pfaffelhuber, "The independent loss model
with ordered insertions for the evolution of CRISPR spacers", Theor. Popul. Biol. 119 (2018),
72–82, https://doi.org/10.1016/j.tpb.2017.11.001; numbering in arXiv:1703.00220, Definition
4.1 and Theorem 4 (a). -/
def gapTotal {n : ℕ} (g : Fin n → ℕ × ℕ) : ℕ := ∑ j, ((g j).1 + (g j).2)

/-- The value `C(a + b, a) · p / (2 - p) · ((1 - p) / (2 - p))^(a + b)`, the mass that
`ancestralGapLaw p` gives to `(a, b)` when `0 ≤ p ≤ 1`. With `p = e^{-ρ T}`, `ρ > 0` and `T ≥ 0`
it is the source's law (3.1), which `shared_spacer_gap_laws` gives to the shifted pair
`(Δv - 1, Δw - 1)` of each gap between consecutive shared spacers after the first.

Source: Franz Baumdicker, Ariana M. I. Huebner and Peter Pfaffelhuber, "The independent loss model
with ordered insertions for the evolution of CRISPR spacers", Theor. Popul. Biol. 119 (2018),
72–82, https://doi.org/10.1016/j.tpb.2017.11.001; numbering in arXiv:1703.00220, Theorem 1 and
the proof of Theorem 4 (a). -/
noncomputable def gapPmf (p : ℝ) (a b : ℕ) : ℝ :=
  ((a + b).choose a : ℝ) * (p / (2 - p)) * ((1 - p) / (2 - p)) ^ (a + b)

/-- The likelihood of the loss rate `ρ` for observed gap pairs `g j = (Δv_j, Δw_j)` between
consecutive shared spacers of two arrays whose common ancestor lies at time `T`: the product over
`j` of `gapPmf (e^{-ρ T}) (Δv_j - 1) (Δw_j - 1)`, with truncated subtraction (observed gaps are
at least `1`). It involves no insertion rate. At `ρ = 0` it is `1` if every gap is `(1, 1)` and
`0` otherwise (`0 ^ 0 = 1`).

Source: Franz Baumdicker, Ariana M. I. Huebner and Peter Pfaffelhuber, "The independent loss model
with ordered insertions for the evolution of CRISPR spacers", Theor. Popul. Biol. 119 (2018),
72–82, https://doi.org/10.1016/j.tpb.2017.11.001; numbering in arXiv:1703.00220, Theorem 4. -/
noncomputable def gapLikelihood {n : ℕ} (T : ℝ) (g : Fin n → ℕ × ℕ) (ρ : ℝ) : ℝ :=
  ∏ j, gapPmf (Real.exp (-ρ * T)) ((g j).1 - 1) ((g j).2 - 1)

/-- **The gaps between shared spacers form a one-parameter exponential family in the loss rate.**
Let `θ, ρ, T > 0` be the insertion rate, the loss rate and the time to the common ancestor, let
`m ≥ 2`, and let `g` be `m - 1` pairs of positive integers. Under `noiseLaw θ ρ`, the probability
that the gaps `(V_i - V_{i-1}, W_i - W_{i-1})`, `i = 2, …, m`, between the positions `V = sharedV T`
and `W = sharedW T` of consecutive shared spacers equal `g` is `h(g) exp(c(ρ) t(g) - d(ρ))`, where
`t(g) = ∑ (Δv_i + Δw_i)`, `p = e^{-ρ T}`, `h(g) = ∏ C(Δv_i + Δw_i - 2, Δv_i - 1)`,
`c(ρ) = log ((1 - p) / (2 - p))` and
`d(ρ) = -(m - 1) log (p / (2 - p)) + 2 (m - 1) log ((1 - p) / (2 - p))`. The right-hand side does
not involve `θ`, so the law depends only on `ρ` (and `T`); it has the exponential-family form with
statistic `t`.

The source's formula, in the proof of its Theorem 4 (a), inherits the missing shift by one of its
Theorem 1: it has `h = ∏ C(Δv_i + Δw_i, Δv_i)` and `d(ρ) = -(m - 1) log (p / (2 - p))`. The source
does not prove this shifted form, which follows `shared_spacer_gap_laws`: `h(g)` is a product of
binomial coefficients of the shifted gaps `(Δv_i - 1, Δw_i - 1)`, and `d(ρ)` gains the term
`2 (m - 1) c(ρ)` because the shifted gaps total `t(g) - 2 (m - 1)`.

Source: Franz Baumdicker, Ariana M. I. Huebner and Peter Pfaffelhuber, "The independent loss model
with ordered insertions for the evolution of CRISPR spacers", Theor. Popul. Biol. 119 (2018),
72–82, https://doi.org/10.1016/j.tpb.2017.11.001; numbering in arXiv:1703.00220, Theorem 4 (a). -/
theorem_wanted spacerGaps_exponentialFamily (θ ρ T : ℝ) (hθ : 0 < θ) (hρ : 0 < ρ) (hT : 0 < T)
    (m : ℕ) (hm : 2 ≤ m) (g : Fin (m - 1) → ℕ × ℕ) (hg : ∀ j, 1 ≤ (g j).1 ∧ 1 ≤ (g j).2) :
    (noiseLaw θ ρ).real {ω | ∀ j : Fin (m - 1),
        (sharedV T ω ((j : ℕ) + 2) - sharedV T ω ((j : ℕ) + 1),
          sharedW T ω ((j : ℕ) + 2) - sharedW T ω ((j : ℕ) + 1)) = g j} =
      (∏ j, (((g j).1 + (g j).2 - 2).choose ((g j).1 - 1) : ℝ)) *
        Real.exp (Real.log ((1 - Real.exp (-ρ * T)) / (2 - Real.exp (-ρ * T))) *
            (gapTotal g : ℝ) -
          (-((m : ℝ) - 1) * Real.log (Real.exp (-ρ * T) / (2 - Real.exp (-ρ * T))) +
            2 * ((m : ℝ) - 1) *
              Real.log ((1 - Real.exp (-ρ * T)) / (2 - Real.exp (-ρ * T)))))

/-- **The maximum likelihood estimator of the loss rate.** Let `T > 0`, `m ≥ 2`, and let `g` be the
`m - 1` observed gap pairs of `m` shared spacers, with positive coordinates, and `d = gapTotal g`
(so `d ≥ 2 (m - 1)`). For `ρ > 0` the logarithm of the likelihood `gapLikelihood T g ρ` is
`log h(g) + (m - 1) log (e^{-ρ T} / (2 - e^{-ρ T})) +
(d - 2 (m - 1)) log ((1 - e^{-ρ T}) / (2 - e^{-ρ T}))`, where
`h(g) = ∏ C(Δv_i + Δw_i - 2, Δv_i - 1)` is free of `ρ`. Over the loss rates `ρ ≥ 0` the
likelihood has a unique maximizer, `ρ* = (1 / T) log (d / (2 (m - 1)))`, that is
`p* = e^{-ρ* T} = 2 (m - 1) / d`. In particular `ρ* = 0` exactly when `d = 2 (m - 1)`, all `m`
shared spacers being consecutive in both arrays. The parameter space includes `ρ = 0`, which the
model does not allow (statement `spacerGaps_exponentialFamily` needs `ρ > 0`), so that this
boundary case has a maximizer.

The source does not prove this corrected form: its objective (4.1) has `D` in place of
`d - 2 (m - 1)`, and its estimator (4.2) is `p* = 2 (m - 1) / (2 (m - 1) + D)`; both inherit the
missing shift by one of its Theorem 1.

Source: Franz Baumdicker, Ariana M. I. Huebner and Peter Pfaffelhuber, "The independent loss model
with ordered insertions for the evolution of CRISPR spacers", Theor. Popul. Biol. 119 (2018),
72–82, https://doi.org/10.1016/j.tpb.2017.11.001; numbering in arXiv:1703.00220, Theorem 4 (b).
-/
theorem_wanted spacerLossRate_mle (T : ℝ) (hT : 0 < T) (m : ℕ) (hm : 2 ≤ m)
    (g : Fin (m - 1) → ℕ × ℕ) (hg : ∀ j, 1 ≤ (g j).1 ∧ 1 ≤ (g j).2) :
    let ρStar := Real.log ((gapTotal g : ℝ) / (2 * ((m : ℝ) - 1))) / T
    (∀ ρ ∈ Ioi (0 : ℝ), Real.log (gapLikelihood T g ρ) =
      Real.log (∏ j, (((g j).1 + (g j).2 - 2).choose ((g j).1 - 1) : ℝ)) +
        (((m : ℝ) - 1) * Real.log (Real.exp (-ρ * T) / (2 - Real.exp (-ρ * T))) +
          ((gapTotal g : ℝ) - 2 * ((m : ℝ) - 1)) *
            Real.log ((1 - Real.exp (-ρ * T)) / (2 - Real.exp (-ρ * T))))) ∧
    0 ≤ ρStar ∧
      (∀ ρ ∈ Ici (0 : ℝ), gapLikelihood T g ρ ≤ gapLikelihood T g ρStar) ∧
      ∀ ρ ∈ Ici (0 : ℝ), gapLikelihood T g ρ = gapLikelihood T g ρStar → ρ = ρStar

end WantedExt.Biology.SpacerLossRateMLEWanted
