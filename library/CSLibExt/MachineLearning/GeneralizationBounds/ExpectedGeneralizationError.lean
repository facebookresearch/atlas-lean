/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.GeneralizationBounds.FiniteClass
public import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Expected generalization error of a randomized learning algorithm

A randomized learning algorithm is a Markov kernel `κ` from samples `s : Fin n → 𝒵` to
hypotheses in `𝒲`. With an i.i.d. sample `S ~ μ^{⊗n}` it induces the joint law
`P_{S,W} = μ^{⊗n} ⊗ κ` of the sample and the learned hypothesis (`sampleHypothesisLaw`), whose
second marginal is the law `P_W` of the learned hypothesis (`hypothesisLaw`). For a loss
`ℓ : 𝒲 → 𝒵 → ℝ`, the population risk `L_μ(w)` and the empirical risk `L_s(w)` are main's `risk`
and `empiricalRisk`, and the expected generalization error is
`gen(μ, κ) = E_{(S, W) ~ P_{S,W}}[L_μ(W) - L_S(W)]` (`expectedGeneralizationError`).

For a fixed hypothesis whose loss is integrable under the data law, the empirical risk is an
unbiased estimate of the population risk (`integral_empiricalRisk_pi`).
Hence, for an independent pair `(S̄, W̄) ~ μ^{⊗n} ⊗ P_W`, Fubini's
theorem gives `E[L_μ(W)] = E[L_S̄(W̄)]` (`integral_risk_eq_integral_empiricalRisk_prod`), and the
expected generalization error is `E[L_S̄(W̄)] - E[L_S(W)]`
(`expectedGeneralizationError_eq_sub`): it compares the empirical risk of the learned hypothesis
on its own training sample with that of an independent hypothesis of the same law on an
independent sample. No uniform convergence over `𝒲` enters.

## Main definitions

* `sampleHypothesisLaw μ κ`: the joint law `μ^{⊗n} ⊗ κ` of the sample and the hypothesis.
* `hypothesisLaw μ κ`: its second marginal, the law of the learned hypothesis.
* `expectedGeneralizationError ℓ μ κ`: `gen(μ, κ) = E[L_μ(W) - L_S(W)]`.

## Main results

* `hypothesisLaw_eq_comp`: `P_W = κ ∘ μ^{⊗n}`, the sample law pushed through the algorithm.
* `integral_empiricalRisk_pi`: `E_{S ~ μ^{⊗n}}[L_S(w)] = L_μ(w)`.
* `integral_risk_eq_integral_empiricalRisk_prod`: the ghost-sample identity
  `E[L_μ(W)] = E[L_S̄(W̄)]`.
* `integral_risk_decomposition`: `E[L_μ(W)] = E[L_S(W)] + gen(μ, κ)`.
* `expectedGeneralizationError_eq_sub`: `gen(μ, κ) = E[L_S̄(W̄)] - E[L_S(W)]`.
* `expectedGeneralizationError_const`: an algorithm that ignores its sample has expected
  generalization error `0`.

## Implementation notes

The decomposition and ghost-sample difference assume integrability of the loss under the product
of the hypothesis law and the data law, and of each training-coordinate loss under the joint law.
These are sufficient hypotheses for the identities, not requirements of the definition. If the risk
difference itself is not integrable under the joint law, its Bochner integral is zero. The sample
size is positive, and the loss may take any real values.

## References

* A. Xu and M. Raginsky, *Information-theoretic analysis of generalization capability of
  learning algorithms*, Advances in Neural Information Processing Systems 30 (NIPS 2017),
  Section 1, Eqs. (1)–(5) (p. 2), and Sections 3.1–3.2, Eq. (9) (p. 3).
* D. Russo and J. Zou, *How much does your data exploration overfit? Controlling bias via
  information usage*, IEEE Trans. Inform. Theory 66(1) (2020), 302–323 (read at arXiv,
  1511.05219v3), Section II (p. 2): the bias `E[φ_T - μ_T]` of a data-dependent choice `T` among
  finitely many estimators `φ_i` with means `μ_i`; when `φ_i` is the empirical risk of the `i`-th
  hypothesis, it is `-gen(μ, κ)`.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory

namespace CSLibExt.MachineLearning.GeneralizationBounds

variable {𝒵 𝒲 : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒲] {n : ℕ}

/-- **Joint law of a sample and a learned hypothesis.** For a data distribution `μ` on `𝒵` and a
randomized learning algorithm, a Markov kernel `κ` from samples in `𝒵ⁿ` to hypotheses in `𝒲`, the
law `P_{S,W} = μ^{⊗n} ⊗ κ` of the pair `(S, W)` of an i.i.d. sample `S ~ μ^{⊗n}` and the hypothesis
`W` that `κ` draws from it.

Source: introduced here, for the joint distribution `P_{S,W} = μ^{⊗n} ⊗ P_{W|S}` of A. Xu and M.
Raginsky, "Information-theoretic analysis of generalization capability of learning algorithms",
Advances in Neural Information Processing Systems 30 (NIPS 2017) (read in the proceedings PDF at
proceedings.neurips.cc), Section 1, Eqs. (1)–(4) (p. 2), which is stated there for a learning
algorithm characterized by a Markov kernel `P_{W|S}`. -/
noncomputable def sampleHypothesisLaw (μ : Measure 𝒵) (κ : Kernel (Fin n → 𝒵) 𝒲) :
    Measure ((Fin n → 𝒵) × 𝒲) :=
  (Measure.pi fun _ : Fin n => μ) ⊗ₘ κ

/-- **Law of the learned hypothesis.** For a data distribution `μ` on `𝒵` and a randomized learning
algorithm `κ` from samples in `𝒵ⁿ` to hypotheses in `𝒲`, the law `P_W` of the learned hypothesis:
the second marginal of the joint law `P_{S,W} = μ^{⊗n} ⊗ κ`.

Source: introduced here, for the law `P_W` of the output hypothesis in A. Xu and M. Raginsky,
"Information-theoretic analysis of generalization capability of learning algorithms", Advances in
Neural Information Processing Systems 30 (NIPS 2017) (read in the proceedings PDF at
proceedings.neurips.cc), Sections 3.1–3.2 (p. 3), where `P_{X̄,Ȳ} = P_X ⊗ P_Y` with `X = S` and
`Y = W`, which is stated there for a learning algorithm characterized by a Markov kernel `P_{W|S}`.
-/
noncomputable def hypothesisLaw (μ : Measure 𝒵) (κ : Kernel (Fin n → 𝒵) 𝒲) : Measure 𝒲 :=
  (sampleHypothesisLaw μ κ).snd

/-- **Expected generalization error of a randomized learning algorithm.** For a real loss `ℓ(w, z)`
of a hypothesis `w ∈ 𝒲` at an example `z ∈ 𝒵`, a data distribution `μ` on `𝒵`, a sample size `n ≥ 1`
and a randomized learning algorithm `κ` from samples in `𝒵ⁿ` to hypotheses in `𝒲`, the expectation
`gen(μ, κ) = E_{(S, W) ~ P_{S,W}}[L_μ(W) - L_S(W)]`, under the joint law `P_{S,W} = μ^{⊗n} ⊗ κ`, of
the difference between the population risk `L_μ(w) = E_{Z ~ μ}[ℓ(w, Z)]` and the empirical risk
`L_S(w) = (1/n) ∑ᵢ ℓ(w, Zᵢ)` of the learned hypothesis. When `L_μ(W) - L_S(W)` is not integrable
under `P_{S,W}`, the value is `0`.

Source: introduced here, for the expected generalization error `gen(μ, P_{W|S})` of A. Xu and M.
Raginsky, "Information-theoretic analysis of generalization capability of learning algorithms",
Advances in Neural Information Processing Systems 30 (NIPS 2017) (read in the proceedings PDF at
proceedings.neurips.cc), Section 1, Eq. (4) (p. 2), which is stated there for a nonnegative loss
`ℓ : 𝒲 × 𝒵 → ℝ₊`. -/
noncomputable def expectedGeneralizationError [NeZero n] (ℓ : 𝒲 → 𝒵 → ℝ) (μ : Measure 𝒵)
    [IsProbabilityMeasure μ] (κ : Kernel (Fin n → 𝒵) 𝒲) : ℝ :=
  ∫ p, (risk ℓ μ p.2 - empiricalRisk ℓ p.1 p.2) ∂(sampleHypothesisLaw μ κ)

section Laws

variable (μ : Measure 𝒵) [IsProbabilityMeasure μ] (κ : Kernel (Fin n → 𝒵) 𝒲)
  [IsMarkovKernel κ]

/-- **The joint law of a sample and a learned hypothesis is a probability measure.**

Source: derived here. -/
instance isProbabilityMeasure_sampleHypothesisLaw :
    IsProbabilityMeasure (sampleHypothesisLaw μ κ) := by
  unfold sampleHypothesisLaw
  infer_instance

/-- **The law of the learned hypothesis is a probability measure.**

Source: derived here. -/
instance isProbabilityMeasure_hypothesisLaw : IsProbabilityMeasure (hypothesisLaw μ κ) := by
  unfold hypothesisLaw
  infer_instance

/-- **The law of the learned hypothesis is the sample law pushed through the algorithm.** For a
data distribution `μ` on `𝒵` and a randomized learning algorithm `κ` from samples in `𝒵ⁿ` to
hypotheses in `𝒲`, `P_W = κ ∘ μ^{⊗n}`: the law of the learned hypothesis is the composition of the
sample law `μ^{⊗n}` with the Markov kernel `κ`.

Source: derived here. -/
theorem hypothesisLaw_eq_comp :
    hypothesisLaw μ κ = κ ∘ₘ Measure.pi (fun _ : Fin n => μ) :=
  Measure.snd_compProd _ _

end Laws

omit [MeasurableSpace 𝒲] in
/-- **The empirical risk is an unbiased estimate of the population risk.** For a data distribution
`μ` on `𝒵`, a sample size `n ≥ 1`, a real loss `ℓ(w, z)` and a hypothesis `w` such that `ℓ(w, ·)` is
integrable under `μ`, the expected empirical risk of `w` on an i.i.d. sample `S ~ μ^{⊗n}` is its
population risk: `E[L_S(w)] = L_μ(w)`.

Source's version: a nonnegative loss, with no integrability hypothesis.

Source: A. Xu and M. Raginsky, "Information-theoretic analysis of generalization capability of
learning algorithms", Advances in Neural Information Processing Systems 30 (NIPS 2017) (read in the
proceedings PDF at proceedings.neurips.cc), Section 3.2 (p. 3), where `L_μ(w) = E[f(S, w)]` for
`f(s, w) = (1/n) ∑ᵢ ℓ(w, zᵢ)`. -/
theorem integral_empiricalRisk_pi [NeZero n] {μ : Measure 𝒵} [IsProbabilityMeasure μ]
    {ℓ : 𝒲 → 𝒵 → ℝ} {w : 𝒲} (hw : Integrable (ℓ w) μ) :
    ∫ s, empiricalRisk ℓ s w ∂(Measure.pi fun _ : Fin n => μ) = risk ℓ μ w := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  simp only [empiricalRisk, risk]
  rw [integral_const_mul, integral_finsetSum _ fun i _ => integrable_comp_eval hw]
  have heval : ∀ i : Fin n, ∫ s, ℓ w (s i) ∂(Measure.pi fun _ : Fin n => μ) = ∫ z, ℓ w z ∂μ :=
    fun i => integral_comp_eval (μ := fun _ : Fin n => μ) hw.aestronglyMeasurable
  simp_rw [heval]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

-- Integrals of functions of the hypothesis under `P_{S,W}` are integrals under `P_W`.
private lemma integral_comp_snd_sampleHypothesisLaw {μ : Measure 𝒵}
    {κ : Kernel (Fin n → 𝒵) 𝒲} {g : 𝒲 → ℝ} (hg : AEStronglyMeasurable g (hypothesisLaw μ κ)) :
    ∫ p, g p.2 ∂(sampleHypothesisLaw μ κ) = ∫ w, g w ∂(hypothesisLaw μ κ) := by
  rw [hypothesisLaw, Measure.snd] at hg ⊢
  rw [integral_map measurable_snd.aemeasurable hg]

-- Under an independent pair `(S̄, W̄) ~ μ^{⊗n} ⊗ ν`, each loss `ℓ(W̄, Z̄ᵢ)` is integrable when
-- `ℓ` is integrable under `ν ⊗ μ`.
private lemma integrable_loss_eval_prod {μ : Measure 𝒵} [IsProbabilityMeasure μ] {ν : Measure 𝒲}
    [IsProbabilityMeasure ν] {ℓ : 𝒲 → 𝒵 → ℝ} (hint : Integrable (Function.uncurry ℓ) (ν.prod μ))
    (i : Fin n) :
    Integrable (fun q : (Fin n → 𝒵) × 𝒲 => ℓ q.2 (q.1 i))
      ((Measure.pi fun _ : Fin n => μ).prod ν) := by
  have hφ : MeasurePreserving (Prod.map (fun s : Fin n → 𝒵 => s i) id)
      ((Measure.pi fun _ : Fin n => μ).prod ν) (μ.prod ν) :=
    (measurePreserving_eval (fun _ : Fin n => μ) i).prod (MeasurePreserving.id ν)
  have hswap := hint.swap
  exact (hφ.integrable_comp hswap.aestronglyMeasurable).2 hswap

-- Under an independent pair `(S̄, W̄) ~ μ^{⊗n} ⊗ ν`, the empirical risk `L_S̄(W̄)` is integrable
-- when `ℓ` is integrable under `ν ⊗ μ`.
private lemma integrable_empiricalRisk_prod [NeZero n] {μ : Measure 𝒵} [IsProbabilityMeasure μ]
    {ν : Measure 𝒲} [IsProbabilityMeasure ν] {ℓ : 𝒲 → 𝒵 → ℝ}
    (hint : Integrable (Function.uncurry ℓ) (ν.prod μ)) :
    Integrable (fun q : (Fin n → 𝒵) × 𝒲 => empiricalRisk ℓ q.1 q.2)
      ((Measure.pi fun _ : Fin n => μ).prod ν) := by
  simp only [empiricalRisk]
  exact (integrable_finsetSum _ fun i _ => integrable_loss_eval_prod hint i).const_mul _

/-- **Ghost-sample identity for the expected population risk.** For a data distribution `μ` on `𝒵`,
a sample size `n ≥ 1`, a randomized learning algorithm `κ` from samples in `𝒵ⁿ` to hypotheses in `𝒲`
and a real loss `ℓ(w, z)` that is integrable in `(w, z)` under `P_W ⊗ μ`, the expected population
risk of the learned hypothesis equals the expected empirical risk of an independent pair
`(S̄, W̄) ~ μ^{⊗n} ⊗ P_W`: `E[L_μ(W)] = E[L_S̄(W̄)]`.

Source's version: a nonnegative loss, with no integrability hypothesis.

Source: A. Xu and M. Raginsky, "Information-theoretic analysis of generalization capability of
learning algorithms", Advances in Neural Information Processing Systems 30 (NIPS 2017) (read in the
proceedings PDF at proceedings.neurips.cc), Section 3.2 (p. 3), the step from Eq. (4) to Eq. (9),
with `L_μ(w) = E[f(S, w)]` for `f(s, w) = L_s(w)` and `P_{S̄,W̄} = P_S ⊗ P_W` as in Section 3.1. -/
theorem integral_risk_eq_integral_empiricalRisk_prod [NeZero n] {μ : Measure 𝒵}
    [IsProbabilityMeasure μ] (κ : Kernel (Fin n → 𝒵) 𝒲) [IsMarkovKernel κ] {ℓ : 𝒲 → 𝒵 → ℝ}
    (hint : Integrable (Function.uncurry ℓ) ((hypothesisLaw μ κ).prod μ)) :
    ∫ p, risk ℓ μ p.2 ∂(sampleHypothesisLaw μ κ) =
      ∫ q, empiricalRisk ℓ q.1 q.2
        ∂((Measure.pi fun _ : Fin n => μ).prod (hypothesisLaw μ κ)) := by
  have hrisk : Integrable (fun w => risk ℓ μ w) (hypothesisLaw μ κ) := hint.integral_prod_left
  rw [integral_comp_snd_sampleHypothesisLaw hrisk.aestronglyMeasurable,
    integral_prod_symm _ (integrable_empiricalRisk_prod hint)]
  refine integral_congr_ae ?_
  filter_upwards [hint.prod_right_ae] with w hw
  exact (integral_empiricalRisk_pi hw).symm

/-- **Expected population risk as empirical risk plus generalization error.** For a data
distribution `μ` on `𝒵`, a sample size `n ≥ 1`, a randomized learning algorithm `κ` from samples in
`𝒵ⁿ` to hypotheses in `𝒲` and a real loss `ℓ(w, z)` that is integrable in `(w, z)` under `P_W ⊗ μ`
and such that each `ℓ(w, sᵢ)` is integrable in `(s, w)` under `P_{S,W}`,
`E[L_μ(W)] = E[L_S(W)] + gen(μ, κ)`, with both expectations under `P_{S,W}`.

Source's version: a nonnegative loss, with no integrability hypothesis.

Source: A. Xu and M. Raginsky, "Information-theoretic analysis of generalization capability of
learning algorithms", Advances in Neural Information Processing Systems 30 (NIPS 2017) (read in the
proceedings PDF at proceedings.neurips.cc), Section 1, Eq. (5) (p. 2). -/
theorem integral_risk_decomposition [NeZero n] {μ : Measure 𝒵}
    [IsProbabilityMeasure μ] (κ : Kernel (Fin n → 𝒵) 𝒲) [IsMarkovKernel κ] {ℓ : 𝒲 → 𝒵 → ℝ}
    (hint : Integrable (Function.uncurry ℓ) ((hypothesisLaw μ κ).prod μ))
    (hint' : ∀ i, Integrable (fun p : (Fin n → 𝒵) × 𝒲 => ℓ p.2 (p.1 i))
      (sampleHypothesisLaw μ κ)) :
    ∫ p, risk ℓ μ p.2 ∂(sampleHypothesisLaw μ κ) =
      ∫ p, empiricalRisk ℓ p.1 p.2 ∂(sampleHypothesisLaw μ κ) +
        expectedGeneralizationError ℓ μ κ := by
  have hrisk : Integrable (fun w => risk ℓ μ w) (hypothesisLaw μ κ) := hint.integral_prod_left
  have hR : Integrable (fun p : (Fin n → 𝒵) × 𝒲 => risk ℓ μ p.2) (sampleHypothesisLaw μ κ) := by
    rw [hypothesisLaw, Measure.snd] at hrisk
    exact (integrable_map_measure hrisk.aestronglyMeasurable measurable_snd.aemeasurable).1 hrisk
  have hE : Integrable (fun p : (Fin n → 𝒵) × 𝒲 => empiricalRisk ℓ p.1 p.2)
      (sampleHypothesisLaw μ κ) := by
    simp only [empiricalRisk]
    exact (integrable_finsetSum _ fun i _ => hint' i).const_mul _
  rw [expectedGeneralizationError, integral_sub hR hE]
  ring

/-- **Expected generalization error as a ghost-sample difference.** For a data distribution `μ` on
`𝒵`, a sample size `n ≥ 1`, a randomized learning algorithm `κ` from samples in `𝒵ⁿ` to hypotheses
in `𝒲` and a real loss `ℓ(w, z)` that is integrable in `(w, z)` under `P_W ⊗ μ` and such that each
`ℓ(w, sᵢ)` is integrable in `(s, w)` under `P_{S,W}`, `gen(μ, κ) = E[L_S̄(W̄)] - E[L_S(W)]`, where
`(S̄, W̄) ~ μ^{⊗n} ⊗ P_W` is an independent pair and `(S, W) ~ P_{S,W}`.

Source's version: a nonnegative loss, with no integrability hypothesis.

Source: A. Xu and M. Raginsky, "Information-theoretic analysis of generalization capability of
learning algorithms", Advances in Neural Information Processing Systems 30 (NIPS 2017) (read in the
proceedings PDF at proceedings.neurips.cc), Section 3.2, Eq. (9) (p. 3). -/
theorem expectedGeneralizationError_eq_sub [NeZero n] {μ : Measure 𝒵} [IsProbabilityMeasure μ]
    (κ : Kernel (Fin n → 𝒵) 𝒲) [IsMarkovKernel κ] {ℓ : 𝒲 → 𝒵 → ℝ}
    (hint : Integrable (Function.uncurry ℓ) ((hypothesisLaw μ κ).prod μ))
    (hint' : ∀ i, Integrable (fun p : (Fin n → 𝒵) × 𝒲 => ℓ p.2 (p.1 i))
      (sampleHypothesisLaw μ κ)) :
    expectedGeneralizationError ℓ μ κ =
      ∫ q, empiricalRisk ℓ q.1 q.2
          ∂((Measure.pi fun _ : Fin n => μ).prod (hypothesisLaw μ κ)) -
        ∫ p, empiricalRisk ℓ p.1 p.2 ∂(sampleHypothesisLaw μ κ) := by
  rw [← integral_risk_eq_integral_empiricalRisk_prod κ hint,
    integral_risk_decomposition κ hint hint']
  ring

/-- **An algorithm that ignores its sample does not overfit.** For a data distribution `μ` on `𝒵`,
a sample size `n ≥ 1`, a probability measure `ν` on `𝒲` and a real loss `ℓ(w, z)` that is integrable
in `(w, z)` under `ν ⊗ μ`, the algorithm that draws its hypothesis from `ν` whatever the sample has
expected generalization error `0`.

Source: derived here, from Eq. (9) of A. Xu and M. Raginsky, "Information-theoretic analysis of
generalization capability of learning algorithms", Advances in Neural Information Processing Systems
30 (NIPS 2017) (read in the proceedings PDF at proceedings.neurips.cc), Section 3.2 (p. 3), for a
hypothesis independent of the sample. -/
theorem expectedGeneralizationError_const [NeZero n] {μ : Measure 𝒵} [IsProbabilityMeasure μ]
    {ν : Measure 𝒲} [IsProbabilityMeasure ν] {ℓ : 𝒲 → 𝒵 → ℝ}
    (hint : Integrable (Function.uncurry ℓ) (ν.prod μ)) :
    expectedGeneralizationError ℓ μ (Kernel.const (Fin n → 𝒵) ν) = 0 := by
  have hjoint : sampleHypothesisLaw μ (Kernel.const (Fin n → 𝒵) ν) =
      (Measure.pi fun _ : Fin n => μ).prod ν := Measure.compProd_const
  have hlaw : hypothesisLaw μ (Kernel.const (Fin n → 𝒵) ν) = ν := by
    rw [hypothesisLaw, hjoint, Measure.snd_prod]
  have hint₁ : Integrable (Function.uncurry ℓ)
      ((hypothesisLaw μ (Kernel.const (Fin n → 𝒵) ν)).prod μ) := by
    rwa [hlaw]
  have hint₂ : ∀ i, Integrable (fun p : (Fin n → 𝒵) × 𝒲 => ℓ p.2 (p.1 i))
      (sampleHypothesisLaw μ (Kernel.const (Fin n → 𝒵) ν)) := fun i => by
    rw [hjoint]
    exact integrable_loss_eval_prod hint i
  rw [expectedGeneralizationError_eq_sub _ hint₁ hint₂, hlaw, hjoint, sub_self]

end CSLibExt.MachineLearning.GeneralizationBounds
