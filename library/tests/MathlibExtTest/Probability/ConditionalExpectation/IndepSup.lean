/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ConditionalExpectation.IndepSup

/-! # Conditional expectations of independent products given a join -/

open MeasureTheory ProbabilityTheory

-- With the trivial σ-algebra in the first slot and the factor `1`, the product rule says that an
-- `X` independent of `B` has conditional expectation `E[X]` given `B`.
example {Ω : Type*} {m₀ : MeasurableSpace Ω} (Q : Measure Ω) [IsProbabilityMeasure Q]
    {mF mM : MeasurableSpace Ω} (hF : mF ≤ m₀) (hM : mM ≤ m₀) (hind : Indep mF mM Q)
    {X : Ω → ℝ} (hX : Measurable[mF] X) :
    Q[X | mM] =ᵐ[Q] fun _ => ∫ ω, X ω ∂Q := by
  have h := condExp_mul_sup_ae_eq_of_indep hF hM bot_le le_rfl hind hX
    (measurable_const : Measurable[mM] fun _ : Ω => (1 : ℝ))
  have h1 : X * (fun _ : Ω => (1 : ℝ)) = X := by
    ext ω
    simp
  rw [h1, bot_sup_eq, condExp_bot, condExp_const hM] at h
  filter_upwards [h] with ω hω
  simpa using hω

-- On a product of two probability spaces, a function of the first coordinate and a function of
-- the second are measurable for the independent coordinate σ-algebras; conditioning their product
-- on the second coordinate splits off the first factor's conditional expectation given `⊥`.
example (μ₁ μ₂ : Measure ℝ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] (f g : ℝ → ℝ)
    (hf : Measurable f) (hg : Measurable g) :
    (μ₁.prod μ₂)[(fun ω => f ω.1) * (fun ω => g ω.2) |
        ⊥ ⊔ MeasurableSpace.comap Prod.snd inferInstance] =ᵐ[μ₁.prod μ₂]
      (μ₁.prod μ₂)[fun ω => f ω.1 | ⊥] *
        (μ₁.prod μ₂)[fun ω => g ω.2 | MeasurableSpace.comap Prod.snd inferInstance] :=
  condExp_mul_sup_ae_eq_of_indep measurable_fst.comap_le measurable_snd.comap_le bot_le le_rfl
    (indepFun_prod (X := id) (Y := id) measurable_id measurable_id)
    (hf.comp (comap_measurable Prod.fst)) (hg.comp (comap_measurable Prod.snd))
