/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.OnlineToBatch
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.Convex.Jensen
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-!
# Online-to-batch conversion in expectation

An online learner sees independent examples of one law one at a time and chooses each hypothesis
from the earlier examples alone. Does a small regret against a fixed comparator give a hypothesis of
small risk for the law? Let the decisions of $T \ge 1$ rounds lie in a set $K$ on which the risk is
convex, and let the incurred losses and the risk of the mean of the decisions be integrable. Then
the mean of the decisions has expected risk at most that of any comparator in $K$ plus the expected
regret against it divided by $T$. The losses need not be bounded or convex in the hypothesis.

* `decision`: the decision $w_t = A_t(z_0, \ldots, z_{t-1})$ of a learner at round $t$.
* `IsIidOnlineProtocol`: the i.i.d. online protocol: $T \ge 1$ rounds, decisions in a set $K$,
  losses measurable and integrable for the hypotheses of $K$, independent examples of law $D$ and
  incurred losses measurable in the examples.
* `measurable_incurredLoss_pastSigma`: in the protocol, the loss incurred at round $t$ is
  measurable for the $\sigma$-algebra of the examples $z_0, \ldots, z_t$.
* `integral_incurredLoss_eq_integral_risk`: in the protocol, if the loss incurred at round $t$ is
  integrable, it has the same mean as the risk of the decision of that round, which is integrable.
* `condExp_incurredLoss_ae_eq_risk`: in the protocol, if the loss incurred at round $t$ is
  integrable, its conditional expectation given the examples before the round is the risk of the
  decision, almost surely.
* `averagedHypothesis`: the mean $\bar w_T$ of the decisions $w_0, \ldots, w_{T-1}$, with value
  $0$ for $T = 0$.
* `integral_risk_averagedHypothesis_sub_le`: in the protocol, with a risk convex on $K$ and
  integrable incurred losses and risk of the average, the expected risk of the averaged
  hypothesis exceeds that of any comparator in $K$ by at most the expected regret divided by $T$.

**Reading.** The decision $w_t$ depends on $z_0, \ldots, z_{t-1}$ only, and $z_t$ is independent
of them, so the loss incurred at round $t$ has the risk of $w_t$ as conditional mean. Summing over
the rounds and applying Jensen's inequality to the convex risk at the mean of the decisions gives
the bound.

## References

* S. Shalev-Shwartz, Online learning and online convex optimization, Foundations and Trends in
  Machine Learning 4 (2011).
* E. Hazan, Introduction to Online Convex Optimization, second edition, MIT Press (2022).
* R. Durrett, Probability: Theory and Examples, fifth edition, Cambridge University Press (2019).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open CSLibExt.MachineLearning.GeneralizationBounds

namespace CSLibExt.MachineLearning.OnlineToBatch

variable {Ω 𝒵 E : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵]
  {μ : Measure Ω} {D : Measure 𝒵} [IsProbabilityMeasure D]

/-- **The decision of an online learner at a round.** For a learner $A$, which maps every round $t$
and every history $(z_0, \ldots, z_{t-1})$ of $t$ examples to a hypothesis, and examples
$z_0, z_1, \ldots$, the decision $w_t = A_t(z_0, \ldots, z_{t-1})$ at round $t$. Rounds are numbered
from $0$; the decision at round $0$ uses the empty history.

Source: in substance, S. Shalev-Shwartz, Online learning and online convex optimization, Foundations
and Trends in Machine Learning 4 (2011); E. Hazan, Introduction to Online Convex Optimization,
second edition, MIT Press (2022). -/
def decision (A : (t : ℕ) → (Fin t → 𝒵) → E) (z : ℕ → Ω → 𝒵) (t : ℕ) (ω : Ω) : E :=
  A t fun i => z i ω

/-- **The i.i.d. online protocol.** For a law $D$ of examples on a measurable space, a set $K$ of
hypotheses, a loss $\ell$, a number $T$ of rounds, examples $z_0, z_1, \ldots$ on a sample space
with measure $\mu$ and a learner $A$, the protocol holds when $T \ge 1$; the decisions $A_t(h)$ lie
in $K$ for every round $t < T$ and every history $h$; for every $w \in K$ the loss $\ell(w, \cdot)$
is measurable and integrable under $D$; the examples $z_0, \ldots, z_{T-1}$ are measurable,
independent under $\mu$ and of law $D$; and for every round $t < T$ the incurred loss
$(z_0, \ldots, z_t) \mapsto \ell(A_t(z_0, \ldots, z_{t-1}), z_t)$ is measurable for the product
$\sigma$-algebra. Only the first $T$ examples are constrained.

Source: in substance, S. Shalev-Shwartz, Online learning and online convex optimization, Foundations
and Trends in Machine Learning 4 (2011); E. Hazan, Introduction to Online Convex Optimization,
second edition, MIT Press (2022). -/
structure IsIidOnlineProtocol (μ : Measure Ω) (D : Measure 𝒵) (K : Set E) (ℓ : E → 𝒵 → ℝ)
    (T : ℕ) (z : ℕ → Ω → 𝒵) (A : (t : ℕ) → (Fin t → 𝒵) → E) : Prop where
  /-- There is at least one round. -/
  pos : 0 < T
  /-- The decisions of the rounds before $T$ lie in $K$. -/
  mem : ∀ t < T, ∀ h, A t h ∈ K
  /-- The loss of every hypothesis of $K$ is measurable in the example. -/
  measurable_loss : ∀ w ∈ K, Measurable (ℓ w)
  /-- The loss of every hypothesis of $K$ is integrable under $D$. -/
  integrable_loss : ∀ w ∈ K, Integrable (ℓ w) D
  /-- The examples of the rounds before $T$ are measurable. -/
  measurable_example : ∀ t < T, Measurable (z t)
  /-- The examples of the rounds before $T$ are independent. -/
  indep : iIndepFun (fun i : Fin T => z i) μ
  /-- The examples of the rounds before $T$ have law $D$. -/
  law : ∀ t < T, μ.map (z t) = D
  /-- The loss incurred at every round before $T$ is measurable in the examples up to that round. -/
  measurable_incurred : ∀ t < T,
    Measurable fun h : Fin (t + 1) → 𝒵 => ℓ (A t (Fin.init h)) (h (Fin.last t))

omit [MeasurableSpace Ω] in
-- The first n examples are measurable for the σ-algebra that they generate.
private theorem measurable_history_pastSigma (z : ℕ → Ω → 𝒵) (n : ℕ) :
    Measurable[pastSigma z n] fun ω (i : Fin n) => z i ω := by
  refine @Measurable.of_eval _ _ _ (pastSigma z n) _ _ fun i => ?_
  rw [measurable_iff_comap_le]
  exact le_iSup₂ (f := fun j (_ : j ∈ Set.Iio n) =>
    MeasurableSpace.comap (z j) inferInstance) (i : ℕ) i.isLt

omit [IsProbabilityMeasure D] in
/-- **In the i.i.d. online protocol with $T$ rounds, the loss $\ell(w_t, z_t)$ incurred at a round
$t < T$ is measurable for the $\sigma$-algebra generated by the examples $z_0, \ldots, z_t$.**

Source: derived here. -/
theorem measurable_incurredLoss_pastSigma {K : Set E} {ℓ : E → 𝒵 → ℝ} {T : ℕ}
    {z : ℕ → Ω → 𝒵} {A : (t : ℕ) → (Fin t → 𝒵) → E}
    (hP : IsIidOnlineProtocol μ D K ℓ T z A) {t : ℕ} (ht : t < T) :
    Measurable[pastSigma z (t + 1)] fun ω => ℓ (decision A z t ω) (z t ω) := by
  exact (hP.measurable_incurred t ht).comp (measurable_history_pastSigma z (t + 1))

omit [IsProbabilityMeasure D] in
-- The joint law of the first n examples is the product of n copies of the law of an example.
private theorem map_history_eq_pi {K : Set E} {ℓ : E → 𝒵 → ℝ} {T : ℕ}
    {z : ℕ → Ω → 𝒵} {A : (t : ℕ) → (Fin t → 𝒵) → E}
    (hP : IsIidOnlineProtocol μ D K ℓ T z A) {n : ℕ} (hn : n ≤ T) :
    μ.map (fun ω (i : Fin n) => z i ω) = Measure.pi fun _ => D := by
  have hind : iIndepFun (fun i : Fin n => z i) μ :=
    hP.indep.precomp (Fin.castLE_injective hn)
  rw [hind.map_fun_eq_pi_map fun i : Fin n =>
    (hP.measurable_example (i : ℕ) (lt_of_lt_of_le i.isLt hn)).aemeasurable]
  congr 1
  funext i
  exact hP.law (i : ℕ) (lt_of_lt_of_le i.isLt hn)

-- On every event of the first t examples, the loss incurred at round t and the risk of the decision
-- of that round have the same integral, and that risk is integrable.
private theorem integral_indicator_incurredLoss {K : Set E} {ℓ : E → 𝒵 → ℝ} {T : ℕ}
    {z : ℕ → Ω → 𝒵} {A : (t : ℕ) → (Fin t → 𝒵) → E}
    (hP : IsIidOnlineProtocol μ D K ℓ T z A) {t : ℕ} (ht : t < T)
    (hint : Integrable (fun ω => ℓ (decision A z t ω) (z t ω)) μ) {B : Set (Fin t → 𝒵)}
    (hB : MeasurableSet B) :
    Integrable (fun h : Fin t → 𝒵 => risk ℓ D (A t h)) (Measure.pi fun _ => D) ∧
    Integrable (fun ω => risk ℓ D (decision A z t ω)) μ ∧
      ∫ ω, ((fun ω (i : Fin t) => z i ω) ⁻¹' B).indicator
          (fun ω => ℓ (decision A z t ω) (z t ω)) ω ∂μ =
        ∫ ω, ((fun ω (i : Fin t) => z i ω) ⁻¹' B).indicator
          (fun ω => risk ℓ D (decision A z t ω)) ω ∂μ := by
  -- the first t + 1 examples, and the loss as a function of them
  set X : Ω → Fin (t + 1) → 𝒵 := fun ω i => z i ω
  have hX : Measurable X := Measurable.of_eval fun i =>
    hP.measurable_example (i : ℕ) (lt_of_lt_of_le i.isLt ht)
  set g : (Fin (t + 1) → 𝒵) → ℝ := fun h => ℓ (A t (Fin.init h)) (h (Fin.last t))
  have hg : Measurable g := hP.measurable_incurred t ht
  have hinit : Measurable fun h : Fin (t + 1) → 𝒵 => Fin.init h :=
    Measurable.of_eval fun i => measurable_pi_apply _
  set gB := (Fin.init ⁻¹' B).indicator g
  have hgB : Measurable gB := hg.indicator (hinit hB)
  set Y : Ω → Fin t → 𝒵 := fun ω i => z i ω
  have hY : Measurable Y := Measurable.of_eval fun i =>
    hP.measurable_example (i : ℕ) (lt_trans i.isLt ht)
  have hgX : (Y ⁻¹' B).indicator (fun ω => ℓ (decision A z t ω) (z t ω)) = gB ∘ X := by
    funext ω
    rfl
  have hlawX : μ.map X = Measure.pi fun _ => D := map_history_eq_pi hP ht
  have hgint : Integrable g (Measure.pi fun _ => D) := by
    rw [← hlawX, integrable_map_measure hg.aestronglyMeasurable hX.aemeasurable]
    exact hint
  have hgBint : Integrable gB (Measure.pi fun _ => D) := hgint.indicator (hinit hB)
  -- split the product measure at the last coordinate
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t + 1) => 𝒵) (Fin.last t)
  have he := measurePreserving_piFinSuccAbove (fun _ : Fin (t + 1) => D) (Fin.last t)
  set G : 𝒵 × (Fin t → 𝒵) → ℝ := fun p => ℓ (A t p.2) p.1
  set GB := (Prod.snd ⁻¹' B).indicator G
  have hGe : gB = GB ∘ e := by
    funext h
    simp only [Function.comp_apply, GB, G, gB, g, e,
      MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply, Fin.removeNth_last]
    by_cases hh : Fin.init h ∈ B
    · rw [Set.indicator_of_mem (show h ∈ Fin.init ⁻¹' B from hh),
        Set.indicator_of_mem (show (h (Fin.last t), Fin.init h) ∈ Prod.snd ⁻¹' B from hh)]
    · rw [Set.indicator_of_notMem (show h ∉ Fin.init ⁻¹' B from hh),
        Set.indicator_of_notMem (show (h (Fin.last t), Fin.init h) ∉ Prod.snd ⁻¹' B from hh)]
  have hGe' : g = G ∘ e := by
    funext h
    simp only [Function.comp_apply, G, g, e, MeasurableEquiv.piFinSuccAbove_apply,
      Fin.insertNthEquiv_symm_apply, Fin.removeNth_last]
  have hGint : Integrable G ((D).prod (Measure.pi fun _ : Fin t => D)) := by
    rw [← he.integrable_comp_emb e.measurableEmbedding, ← hGe']
    exact hgint
  have hGBint : Integrable GB ((D).prod (Measure.pi fun _ : Fin t => D)) :=
    hGint.indicator (measurable_snd hB)
  have hinner : ∀ h : Fin t → 𝒵, ∫ x, GB (x, h) ∂D = B.indicator (fun h => risk ℓ D (A t h)) h := by
    intro h
    by_cases hh : h ∈ B
    · rw [Set.indicator_of_mem hh]
      have : ∀ x, GB (x, h) = ℓ (A t h) x := fun x =>
        Set.indicator_of_mem (show (x, h) ∈ Prod.snd ⁻¹' B from hh) _
      simp_rw [this]
      rfl
    · rw [Set.indicator_of_notMem hh]
      have : ∀ x, GB (x, h) = 0 := fun x =>
        Set.indicator_of_notMem (show (x, h) ∉ Prod.snd ⁻¹' B from hh) _
      simp_rw [this, integral_zero]
  -- the risk of the decision as a function of the first t examples
  have hlawY : μ.map Y = Measure.pi fun _ => D := map_history_eq_pi hP ht.le
  have hr : Integrable (fun h : Fin t → 𝒵 => risk ℓ D (A t h)) (Measure.pi fun _ => D) :=
    hGint.integral_prod_right
  have hrB : Integrable (B.indicator fun h : Fin t → 𝒵 => risk ℓ D (A t h))
      (Measure.pi fun _ => D) := hr.indicator hB
  have hrint : Integrable (fun ω => risk ℓ D (decision A z t ω)) μ := by
    have : (fun ω => risk ℓ D (decision A z t ω)) = (fun h => risk ℓ D (A t h)) ∘ Y := rfl
    rw [this, ← integrable_map_measure (hlawY ▸ hr.aestronglyMeasurable) hY.aemeasurable, hlawY]
    exact hr
  refine ⟨hr, hrint, ?_⟩
  have hrY : (Y ⁻¹' B).indicator (fun ω => risk ℓ D (decision A z t ω)) =
      (B.indicator fun h => risk ℓ D (A t h)) ∘ Y := by
    funext ω
    rfl
  calc ∫ ω, (Y ⁻¹' B).indicator (fun ω => ℓ (decision A z t ω) (z t ω)) ω ∂μ
      = ∫ h, gB h ∂(μ.map X) := by
        rw [hgX, integral_map hX.aemeasurable (hlawX ▸ hgB.aestronglyMeasurable)]
        rfl
    _ = ∫ p, GB p ∂((D).prod (Measure.pi fun _ : Fin t => D)) := by
        rw [hlawX, hGe]
        exact he.integral_comp' GB
    _ = ∫ h, B.indicator (fun h => risk ℓ D (A t h)) h ∂(Measure.pi fun _ : Fin t => D) := by
        rw [integral_prod_symm GB hGBint]
        exact integral_congr_ae (Filter.Eventually.of_forall hinner)
    _ = ∫ ω, (Y ⁻¹' B).indicator (fun ω => risk ℓ D (decision A z t ω)) ω ∂μ := by
        rw [hrY, ← hlawY, integral_map hY.aemeasurable (hlawY ▸ hrB.aestronglyMeasurable)]
        rfl

/-- **In the i.i.d. online protocol with $T$ rounds, if the loss $\ell(w_t, z_t)$ incurred at a
round $t < T$ is integrable, then the risk $L_D(w_t)$ of the decision of that round is integrable
and has the same mean: $\mathbb{E}[\ell(w_t, z_t)] = \mathbb{E}[L_D(w_t)]$.** Here
$L_D(w) = \int \ell(w, z)\, dD(z)$.

Source: in substance, S. Shalev-Shwartz, Online learning and online convex optimization, Foundations
and Trends in Machine Learning 4 (2011). -/
theorem integral_incurredLoss_eq_integral_risk {K : Set E} {ℓ : E → 𝒵 → ℝ} {T : ℕ}
    {z : ℕ → Ω → 𝒵} {A : (t : ℕ) → (Fin t → 𝒵) → E}
    (hP : IsIidOnlineProtocol μ D K ℓ T z A) {t : ℕ} (ht : t < T)
    (hint : Integrable (fun ω => ℓ (decision A z t ω) (z t ω)) μ) :
    Integrable (fun ω => risk ℓ D (decision A z t ω)) μ ∧
      ∫ ω, ℓ (decision A z t ω) (z t ω) ∂μ = ∫ ω, risk ℓ D (decision A z t ω) ∂μ := by
  obtain ⟨-, h1, h2⟩ := integral_indicator_incurredLoss hP ht hint MeasurableSet.univ
  simpa only [Set.preimage_univ, Set.indicator_univ] using And.intro h1 h2

/-- **In the i.i.d. online protocol with $T$ rounds, if the loss $\ell(w_t, z_t)$ incurred at a
round $t < T$ is integrable, then its conditional expectation given the history $\mathcal F_{t-1}$
before the round is the risk of the decision:
$\mathbb{E}[\ell(w_t, z_t) \mid \mathcal F_{t-1}] = L_D(w_t)$ almost surely.** Here
$\mathcal F_{t-1}$ is the $\sigma$-algebra generated by $z_0, \ldots, z_{t-1}$, trivial at $t = 0$,
and $L_D(w) = \int \ell(w, z)\, dD(z)$.

Source: in substance, S. Shalev-Shwartz, Online learning and online convex optimization, Foundations
and Trends in Machine Learning 4 (2011); for the conditional mean of a function of independent
variables, R. Durrett, Probability: Theory and Examples, fifth edition, Cambridge University Press
(2019). -/
theorem condExp_incurredLoss_ae_eq_risk {K : Set E} {ℓ : E → 𝒵 → ℝ} {T : ℕ}
    {z : ℕ → Ω → 𝒵} {A : (t : ℕ) → (Fin t → 𝒵) → E}
    (hP : IsIidOnlineProtocol μ D K ℓ T z A) {t : ℕ} (ht : t < T)
    (hint : Integrable (fun ω => ℓ (decision A z t ω) (z t ω)) μ) :
    μ[fun ω => ℓ (decision A z t ω) (z t ω) | pastSigma z t] =ᵐ[μ]
      fun ω => risk ℓ D (decision A z t ω) := by
  have := hP.indep.isProbabilityMeasure
  set Y : Ω → Fin t → 𝒵 := fun ω i => z i ω
  have hY : Measurable Y := Measurable.of_eval fun i =>
    hP.measurable_example (i : ℕ) (lt_trans i.isLt ht)
  have hYpast : Measurable[pastSigma z t] Y := measurable_history_pastSigma z t
  have hle : pastSigma z t ≤ ‹MeasurableSpace Ω› := iSup₂_le fun i hi =>
    (hP.measurable_example i (lt_trans hi ht)).comap_le
  -- the events of the past are events of the first t examples
  have hcomap : pastSigma z t ≤ MeasurableSpace.comap Y inferInstance :=
    iSup₂_le fun i hi => by
      have : z i = (fun h : Fin t → 𝒵 => h ⟨i, hi⟩) ∘ Y := rfl
      rw [this, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le
  obtain ⟨hpi, hrint, -⟩ := integral_indicator_incurredLoss hP ht hint MeasurableSet.univ
  have hr : AEStronglyMeasurable (fun h : Fin t → 𝒵 => risk ℓ D (A t h)) (μ.map Y) := by
    rw [map_history_eq_pi hP ht.le]
    exact hpi.aestronglyMeasurable
  refine (ae_eq_condExp_of_forall_setIntegral_eq hle hint (fun s _ _ => hrint.integrableOn)
    (fun s hs _ => ?_) ?_).symm
  · obtain ⟨B, hB, rfl⟩ := (MeasurableSpace.measurableSet_comap).1 (hcomap s hs)
    rw [← integral_indicator (hY hB), ← integral_indicator (hY hB)]
    exact ((integral_indicator_incurredLoss hP ht hint hB).2.2).symm
  · refine ⟨hr.mk _ ∘ Y, hr.stronglyMeasurable_mk.comp_measurable hYpast, ?_⟩
    exact ae_of_ae_map hY.aemeasurable hr.ae_eq_mk

variable [AddCommGroup E] [Module ℝ E]

/-- **The averaged hypothesis.** For a learner $A$ with values in a real vector space, examples
$z_0, z_1, \ldots$ and $T$ rounds, the mean $\bar w_T = \frac{1}{T} \sum_{t < T} w_t$ of the
decisions $w_0, \ldots, w_{T-1}$: the sum starts with the decision before any example and excludes
the decision after the last example. For $T = 0$ the value is $0$.

Source: in substance, S. Shalev-Shwartz, Online learning and online convex optimization, Foundations
and Trends in Machine Learning 4 (2011); E. Hazan, Introduction to Online Convex Optimization,
second edition, MIT Press (2022). -/
noncomputable def averagedHypothesis (A : (t : ℕ) → (Fin t → 𝒵) → E) (z : ℕ → Ω → 𝒵) (T : ℕ)
    (ω : Ω) : E :=
  (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, decision A z t ω

/-- **In the i.i.d. online protocol with $T$ rounds on a set $K$ of hypotheses in a real vector
space, if the risk $L_D$ is convex on $K$, the incurred losses $\ell(w_t, z_t)$ for $t < T$ and the
risk $L_D(\bar w_T)$ of the averaged hypothesis are integrable, then for every comparator $u \in K$,
$\mathbb{E}[L_D(\bar w_T)] - L_D(u) \le R_T(u)/T$, where
$R_T(u) = \mathbb{E}\bigl[\sum_{t < T} (\ell(w_t, z_t) - \ell(u, z_t))\bigr]$ is the expected regret
against $u$.** Convexity of $L_D$ on $K$ includes convexity of $K$; $\mathbb{R}^d$ is a case.

Source: in substance, S. Shalev-Shwartz, Online learning and online convex optimization, Foundations
and Trends in Machine Learning 4 (2011); E. Hazan, Introduction to Online Convex Optimization,
second edition, MIT Press (2022). -/
theorem integral_risk_averagedHypothesis_sub_le {K : Set E} {ℓ : E → 𝒵 → ℝ} {T : ℕ}
    {z : ℕ → Ω → 𝒵} {A : (t : ℕ) → (Fin t → 𝒵) → E}
    (hP : IsIidOnlineProtocol μ D K ℓ T z A) (hconv : ConvexOn ℝ K (risk ℓ D))
    (hinc : ∀ t < T, Integrable (fun ω => ℓ (decision A z t ω) (z t ω)) μ)
    (havg : Integrable (fun ω => risk ℓ D (averagedHypothesis A z T ω)) μ) {u : E}
    (hu : u ∈ K) :
    ∫ ω, risk ℓ D (averagedHypothesis A z T ω) ∂μ - risk ℓ D u ≤
      (∫ ω, ∑ t ∈ Finset.range T, (ℓ (decision A z t ω) (z t ω) - ℓ u (z t ω)) ∂μ) / T := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.2 hP.pos
  have hstep := fun t (ht : t ∈ Finset.range T) =>
    integral_incurredLoss_eq_integral_risk hP (Finset.mem_range.1 ht)
      (hinc t (Finset.mem_range.1 ht))
  -- the comparator's loss has mean equal to its risk
  have hu_int : ∀ t < T, Integrable (fun ω => ℓ u (z t ω)) μ := fun t ht => by
    have h := hP.integrable_loss u hu
    rw [← hP.law t ht] at h
    exact (integrable_map_measure h.aestronglyMeasurable
      (hP.measurable_example t ht).aemeasurable).1 h
  have hu_mean : ∀ t < T, ∫ ω, ℓ u (z t ω) ∂μ = risk ℓ D u := fun t ht => by
    rw [risk, ← hP.law t ht, integral_map (hP.measurable_example t ht).aemeasurable]
    rw [hP.law t ht]
    exact (hP.measurable_loss u hu).aestronglyMeasurable
  -- Jensen's inequality at every sample
  have hjensen : ∀ ω, risk ℓ D (averagedHypothesis A z T ω) ≤
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, risk ℓ D (decision A z t ω) := fun ω => by
    have h := hconv.map_sum_le (t := Finset.range T) (w := fun _ => (T : ℝ)⁻¹)
      (p := fun t => decision A z t ω) (fun _ _ => inv_nonneg.2 hTpos.le)
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hTpos.ne'])
      fun t ht => hP.mem t (Finset.mem_range.1 ht) _
    unfold averagedHypothesis
    rw [Finset.smul_sum, Finset.mul_sum]
    simpa only [smul_eq_mul] using h
  have hsum_int : Integrable (fun ω => (T : ℝ)⁻¹ *
      ∑ t ∈ Finset.range T, risk ℓ D (decision A z t ω)) μ :=
    (integrable_finsetSum _ fun t ht => (hstep t ht).1).const_mul _
  have h1 : ∫ ω, risk ℓ D (averagedHypothesis A z T ω) ∂μ ≤
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ℓ (decision A z t ω) (z t ω) ∂μ := by
    calc ∫ ω, risk ℓ D (averagedHypothesis A z T ω) ∂μ
        ≤ ∫ ω, (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, risk ℓ D (decision A z t ω) ∂μ :=
          integral_mono havg hsum_int hjensen
      _ = (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ℓ (decision A z t ω) (z t ω) ∂μ := by
          rw [integral_const_mul, integral_finsetSum _ fun t ht => (hstep t ht).1]
          congr 1
          exact Finset.sum_congr rfl fun t ht => ((hstep t ht).2).symm
  have h2 : ∫ ω, ∑ t ∈ Finset.range T, (ℓ (decision A z t ω) (z t ω) - ℓ u (z t ω)) ∂μ =
      ∑ t ∈ Finset.range T, ∫ ω, ℓ (decision A z t ω) (z t ω) ∂μ - T * risk ℓ D u := by
    rw [integral_finsetSum (Finset.range T)
      (f := fun t ω => ℓ (decision A z t ω) (z t ω) - ℓ u (z t ω))
      fun t ht => (hinc t (Finset.mem_range.1 ht)).sub (hu_int t (Finset.mem_range.1 ht))]
    rw [Finset.sum_congr rfl fun t ht => integral_sub (hinc t (Finset.mem_range.1 ht))
      (hu_int t (Finset.mem_range.1 ht)), Finset.sum_sub_distrib,
      Finset.sum_congr rfl fun t ht => hu_mean t (Finset.mem_range.1 ht), Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
  rw [h2, le_div_iff₀ hTpos]
  have h3 := mul_le_mul_of_nonneg_left h1 hTpos.le
  rw [← mul_assoc, mul_inv_cancel₀ hTpos.ne', one_mul] at h3
  linarith

end CSLibExt.MachineLearning.OnlineToBatch
