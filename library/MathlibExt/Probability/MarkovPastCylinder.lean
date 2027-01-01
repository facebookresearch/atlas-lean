/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MarkovSemigroupProjective

/-!
# The last transition on a past cylinder

## Main results

* `MathlibExt.Probability.MarkovSemigroupProjective.measure_preimage_inter_eq_setLIntegral`: let the
  laws of a process `X` at finitely many increasing times be the finite chain laws of Markov kernels
  `K` from a point. Let `A` be the event that the states at finitely many times, the last of them
  `s`, lie in a measurable set, and let `t > s`. Then for every measurable set `C`,
  `P (A ∩ {X t ∈ C})` is the integral of `K (t - s) (X s) C` over `A`.

## References

* [C. R. Shalizi with A. Kontorovich, *Almost None of the Theory of Stochastic Processes*,
  version 0.1.1, 3 July 2010 (§8.2, forward proof of Theorem 106, (8.7)–(8.10),
  pp. 63–64)][shalizi2010almost]
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory

namespace MathlibExt.Probability.MarkovSemigroupProjective

variable {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]

/-- **The last transition on a past cylinder.** Let `K u`, for `u ≥ 0`, be Markov kernels on a
measurable space `E`, let `x ∈ E`, and let `X u : Ω → E`, for `u ≥ 0`, be measurable functions on a
space `Ω` with a measure `P`. Suppose that for all times `0 ≤ r₁ < ⋯ < rₘ`, `m ≥ 1`, the law of
`(X r₁, …, X rₘ)` is the finite chain law of `K` from `x`: `X r₁` has law `K r₁ x`, and the
transition from the state at `rⱼ₋₁` to the state at `rⱼ` is `K (rⱼ - rⱼ₋₁)`. In particular, `P` is
a probability measure, and `X 0` has law `K 0 x`, which need not be the point mass at `x`.

For times `0 ≤ r₁ < ⋯ < rₘ = s < t` and measurable sets `B ⊆ Eᵐ` and `C ⊆ E`, put
`A = {(X r₁, …, X rₘ) ∈ B}`. Then `P (A ∩ {X t ∈ C}) = ∫_A K (t - s) (X s) C dP`. No relation
between the kernels, such as `K (u + v) = K v ∘ₖ K u`, is assumed.

Source: [C. R. Shalizi with A. Kontorovich, *Almost None of the Theory of Stochastic Processes*,
version 0.1.1, 3 July 2010 (§8.2, forward proof of Theorem 106, (8.7)–(8.10),
pp. 63–64)][shalizi2010almost]. -/
theorem measure_preimage_inter_eq_setLIntegral (K : ℝ≥0 → Kernel E E) [∀ u, IsMarkovKernel (K u)]
    (x : E) {P : Measure Ω} {X : ℝ≥0 → Ω → E} (hX : ∀ u, Measurable (X u))
    (hlaw : ∀ (n : ℕ) (r : Fin (n + 1) → ℝ≥0), StrictMono r →
      P.map (fun ω i => X (r i) ω) = finiteChainLaw K x 0 r)
    {n : ℕ} {r : Fin (n + 1) → ℝ≥0} (hr : StrictMono r) {s t : ℝ≥0} (hs : r (Fin.last n) = s)
    (hst : s < t) {B : Set (Fin (n + 1) → E)} (hB : MeasurableSet B) {C : Set E}
    (hC : MeasurableSet C) :
    P ((fun ω i => X (r i) ω) ⁻¹' B ∩ X t ⁻¹' C) =
      ∫⁻ ω in (fun ω i => X (r i) ω) ⁻¹' B, K (t - s) (X s ω) C ∂P := by
  subst hs
  have hpast : Measurable fun ω i => X (r i) ω := .of_eval fun i => hX (r i)
  have hsnoc : StrictMono (Fin.snoc r t : Fin (n + 2) → ℝ≥0) :=
    Fin.strictMono_iff_lt_succ.2 fun i => by
      cases i using Fin.lastCases with
      | last => simpa [← Fin.castSucc_succ] using hst
      | cast i => simpa [← Fin.castSucc_succ] using hr i.castSucc_lt_succ
  have hsplit : Measurable fun z : Fin (n + 2) → E => (Fin.init z, z (Fin.last (n + 1))) :=
    (Measurable.of_eval fun _ => measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have hjoint : P.map (fun ω => ((fun i => X (r i) ω), X t ω)) = finiteChainLaw K x 0 r ⊗ₘ
      (K (t - r (Fin.last n))).comap (fun w => w (Fin.last n)) (measurable_pi_apply _) := by
    rw [← map_init_last_finiteChainLaw_snoc, ← hlaw (n + 1) _ hsnoc,
      Measure.map_map hsplit (.of_eval fun _ => hX _)]
    congr 1
    funext ω
    simp [Fin.init_def]
  calc P ((fun ω i => X (r i) ω) ⁻¹' B ∩ X t ⁻¹' C)
      = P.map (fun ω => ((fun i => X (r i) ω), X t ω)) (B ×ˢ C) :=
        (Measure.map_apply (hpast.prodMk (hX t)) (hB.prod hC)).symm
    _ = ∫⁻ w in B, K (t - r (Fin.last n)) (w (Fin.last n)) C ∂P.map (fun ω i => X (r i) ω) := by
        rw [hjoint, Measure.compProd_apply_prod hB hC, hlaw n r hr]
        rfl
    _ = _ := setLIntegral_map hB
        ((Kernel.measurable_coe _ hC).comp (measurable_pi_apply (Fin.last n))) hpast

end MathlibExt.Probability.MarkovSemigroupProjective
