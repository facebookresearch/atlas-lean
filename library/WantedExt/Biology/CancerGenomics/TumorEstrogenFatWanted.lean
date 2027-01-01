/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.TumorEstrogenFat
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Well-posedness of the resistance-extended tumor–estrogen–fat model

Akman, Arendt, Geisler, Kristensen, Frigessi and Köhn-Luque extend the tumor–estrogen–fat model
of `Domains.Biology.CancerGenomics.TumorEstrogenFat` by splitting the tumor into
estrogen-sensitive cells `S` and resistant cells `R`, with estrogen `E` and fat `F`, under a
constant aromatase-inhibitor treatment that scales estrogen production by `p ∈ (0, 1]`:

`S' = k₁ E / (a₁ + E) · S (1 - m₁ (S + η R)) - c a₂ˡ / (a₂ˡ + Eˡ) · S - c a₃ˡ / (a₃ˡ + Eˡ) · S`,
`R' = k₃ R (1 - m₁ (S + η R)) + c a₃ˡ / (a₃ˡ + Eˡ) · S`,
`E' = p r F - μ E`,   `F' = k₂ F (1 - m₂ F) - α (S + R) F`,

with all fourteen parameters positive (`ResistanceParams`, which reuses the six parameters
`TumorEstrogenFat.Params` of the base model). A solution (`IsResistanceSolution`) uses the base
model's convention: derivatives within `[0, ∞)` at every `t ≥ 0`.

The target `isResistanceSolution_spec` is the source's Proposition 2: for non-negative initial
data there is a unique solution on `[0, ∞)`, and it is non-negative and bounded.

## Main definitions and results

* `ResistanceParams`: the fourteen positive parameters.
* `IsResistanceSolution`: solutions of the extended model on `[0, ∞)`.
* `isResistanceSolution_spec`: existence, uniqueness, non-negativity and boundedness (wanted).

## References

* [T. Akman, L. M. Arendt, J. Geisler, V. N. Kristensen, A. Frigessi and A. Köhn-Luque,
  *Modeling of mouse experiments suggests that optimal anti-hormonal treatment for breast cancer
  is diet-dependent* (Section 3, the extended model (3.1) and Proposition 2)][akman2023diet],
  published as [*Modeling of Mouse Experiments Suggests that Optimal Anti-Hormonal Treatment for
  Breast Cancer is Diet-Dependent*][akman2024diet].
-/

@[expose] public section

open Set

namespace WantedExt.Biology.CancerGenomics.TumorEstrogenFatWanted

/-- **Parameters of the resistance-extended tumor–estrogen–fat model.** The six positive
parameters of the base model (`Domains.Biology.CancerGenomics.TumorEstrogenFat.Params`: maximal
growth rate `k₁` of sensitive cells, half-saturation estrogen level `a₁`, inverse carrying
capacity `m₁`, estrogen production rate `r` per unit fat, estrogen washout rate `μ` and fat
consumption rate `α`), together with eight more positive parameters: the fat growth rate `k₂`, the
growth rate `k₃` of resistant cells, the Hill thresholds `a₂` (death of sensitive cells at low
estrogen) and `a₃` (adaptation into resistant cells), the inverse carrying capacity `m₂` of fat,
the maximal death and adaptation rate `c`, the Hill coefficient `l` and the competition factor
`η` of resistant cells.

Source: [T. Akman et al., *Modeling of mouse experiments suggests that optimal anti-hormonal
treatment for breast cancer is diet-dependent* (Section 3, the extended model
(3.1))][akman2023diet];
all parameters are positive, as on the page that states the result. -/
structure ResistanceParams extends Domains.Biology.CancerGenomics.TumorEstrogenFat.Params where
  /-- The fat growth rate `k₂`. -/
  k₂ : ℝ
  /-- The growth rate `k₃` of resistant cells. -/
  k₃ : ℝ
  /-- The Hill threshold `a₂` for the death of sensitive cells at low estrogen. -/
  a₂ : ℝ
  /-- The Hill threshold `a₃` for the adaptation of sensitive cells into resistant cells. -/
  a₃ : ℝ
  /-- The inverse carrying capacity `m₂` of fat. -/
  m₂ : ℝ
  /-- The maximal death and adaptation rate `c`. -/
  c : ℝ
  /-- The Hill coefficient `l`. -/
  l : ℝ
  /-- The competition factor `η` of resistant cells. -/
  η : ℝ
  k₂_pos : 0 < k₂
  k₃_pos : 0 < k₃
  a₂_pos : 0 < a₂
  a₃_pos : 0 < a₃
  m₂_pos : 0 < m₂
  c_pos : 0 < c
  l_pos : 0 < l
  η_pos : 0 < η

/-- **Solutions of the resistance-extended tumor–estrogen–fat model.**
`IsResistanceSolution P p S R E F` says that the sensitive cells `S`, the resistant cells `R`,
the estrogen concentration `E` and the fat volume `F`, as functions of time `t`, solve the
extended model with parameters `P` and constant treatment factor `p` for `t ≥ 0`: at every
`t ≥ 0`,

`S' = k₁ E / (a₁ + E) · S (1 - m₁ (S + η R)) - c a₂ˡ / (a₂ˡ + Eˡ) · S - c a₃ˡ / (a₃ˡ + Eˡ) · S`,
`R' = k₃ R (1 - m₁ (S + η R)) + c a₃ˡ / (a₃ˡ + Eˡ) · S`,
`E' = p r F - μ E`,   `F' = k₂ F (1 - m₂ F) - α (S + R) F`,

the derivatives taken within `[0, ∞)`, so one-sided at `t = 0`, as in the base model's
`Domains.Biology.CancerGenomics.TumorEstrogenFat.IsSolution`. Values at times `t < 0` are not
constrained, the initial values are not part of the predicate, the powers `xˡ` are the real
powers `Real.rpow`, and the quotients are Lean's division, with `x / 0 = 0`.

Source: [T. Akman et al., *Modeling of mouse experiments suggests that optimal anti-hormonal
treatment for breast cancer is diet-dependent* (Section 3, the extended model
(3.1))][akman2023diet];
derivatives within `[0, ∞)` are the base model's convention for a solution on `[0, ∞)`. -/
structure IsResistanceSolution (P : ResistanceParams) (p : ℝ) (S R E F : ℝ → ℝ) : Prop where
  deriv_sensitive : ∀ t, 0 ≤ t → HasDerivWithinAt S
    (P.k₁ * E t / (P.a₁ + E t) * S t * (1 - P.m₁ * (S t + P.η * R t)) -
      P.c * P.a₂ ^ P.l / (P.a₂ ^ P.l + E t ^ P.l) * S t -
      P.c * P.a₃ ^ P.l / (P.a₃ ^ P.l + E t ^ P.l) * S t) (Ici 0) t
  deriv_resistant : ∀ t, 0 ≤ t → HasDerivWithinAt R
    (P.k₃ * R t * (1 - P.m₁ * (S t + P.η * R t)) +
      P.c * P.a₃ ^ P.l / (P.a₃ ^ P.l + E t ^ P.l) * S t) (Ici 0) t
  deriv_estrogen : ∀ t, 0 ≤ t → HasDerivWithinAt E (p * P.r * F t - P.μ * E t) (Ici 0) t
  deriv_fat : ∀ t, 0 ≤ t → HasDerivWithinAt F
    (P.k₂ * F t * (1 - P.m₂ * F t) - P.α * (S t + R t) * F t) (Ici 0) t

/-- **Resistance-extended tumor–estrogen–fat model: well-posedness** (Akman et al.,
Proposition 2). Let `P` be parameters of the extended model (`k₁, k₂, k₃, a₁, a₂, a₃, m₁, m₂, c,
l, η, r, μ, α`, all positive), let the constant treatment factor satisfy `0 < p ≤ 1`, and let the
initial values `S₀, R₀, E₀, F₀` be non-negative. Then:

* the model has a solution `(S, R, E, F)` (`IsResistanceSolution P p S R E F`) with
  `(S, R, E, F)(0) = (S₀, R₀, E₀, F₀)`, and any two such solutions agree on `[0, ∞)`;
* every such solution satisfies `S(t) ≥ 0`, `R(t) ≥ 0`, `E(t) ≥ 0` and `F(t) ≥ 0` for all
  `t ≥ 0`, and is bounded on `[0, ∞)`: some constant `C` bounds `S(t)`, `R(t)`, `E(t)` and
  `F(t)` for all `t ≥ 0`.

Source: [T. Akman et al., *Modeling of mouse experiments suggests that optimal anti-hormonal
treatment for breast cancer is diet-dependent* (Section 3, Proposition 2)][akman2023diet]. -/
theorem_wanted isResistanceSolution_spec (P : ResistanceParams) {p : ℝ} (hp : 0 < p)
    (hp₁ : p ≤ 1) {S₀ R₀ E₀ F₀ : ℝ} (hS₀ : 0 ≤ S₀) (hR₀ : 0 ≤ R₀) (hE₀ : 0 ≤ E₀)
    (hF₀ : 0 ≤ F₀) :
    (∃ S R E F : ℝ → ℝ, IsResistanceSolution P p S R E F ∧
      S 0 = S₀ ∧ R 0 = R₀ ∧ E 0 = E₀ ∧ F 0 = F₀) ∧
    (∀ S R E F S' R' E' F' : ℝ → ℝ,
      IsResistanceSolution P p S R E F → S 0 = S₀ → R 0 = R₀ → E 0 = E₀ → F 0 = F₀ →
      IsResistanceSolution P p S' R' E' F' → S' 0 = S₀ → R' 0 = R₀ → E' 0 = E₀ → F' 0 = F₀ →
      EqOn S S' (Ici 0) ∧ EqOn R R' (Ici 0) ∧ EqOn E E' (Ici 0) ∧ EqOn F F' (Ici 0)) ∧
    ∀ S R E F : ℝ → ℝ,
      IsResistanceSolution P p S R E F → S 0 = S₀ → R 0 = R₀ → E 0 = E₀ → F 0 = F₀ →
      (∀ t, 0 ≤ t → 0 ≤ S t ∧ 0 ≤ R t ∧ 0 ≤ E t ∧ 0 ≤ F t) ∧
      ∃ C, ∀ t, 0 ≤ t → S t ≤ C ∧ R t ≤ C ∧ E t ≤ C ∧ F t ≤ C

end WantedExt.Biology.CancerGenomics.TumorEstrogenFatWanted
