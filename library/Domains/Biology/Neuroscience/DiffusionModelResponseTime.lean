/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Neuroscience.TwoBoundaryWienerDiffusion
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic

/-!
# Response time and nondecision time in the diffusion model

One trial of the diffusion model adds a nondecision time $U$ to the decision time $T$ of the
two-boundary Wiener diffusion decision process $(C, T)$
(`WantedExt.Biology.TwoBoundaryWienerDiffusionWanted.twoBoundaryWienerDiffusionDecisionProcess`).
The nondecision time is a real random variable, nonnegative almost surely and independent of the
Brownian driver (`IsNondecisionTime`); the response time is $\mathrm{RT} = T + U$
(`responseTime`), and the trial is observed as the pair $(C, \mathrm{RT})$ (`observation`). The
special cases are the constant nondecision time $U \equiv T_{er}$ (`constantNondecisionTime`) and
the uniform law on $[T_{er} - s_t / 2, T_{er} + s_t / 2]$ (`uniformNondecisionLaw`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Domains.Biology.Neuroscience.DiffusionModelResponseTime

open WantedExt.Biology.TwoBoundaryWienerDiffusionWanted

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Nondecision time.** A real random variable $U$ on a probability space $(\Omega, P)$ with
$U \geq 0$ almost surely and $U$ independent of the Brownian motion $W$: the time taken by the
stages of a trial outside the decision stage, such as stimulus encoding and response execution.
Reading a random variable as an almost everywhere measurable function, and independence of $W$ as
independence of $U$ from the path $\omega \mapsto (t \mapsto W_t(\omega))$ with the product
σ-algebra on functions $\mathbb{R} \to \mathbb{R}$, are introduced here.

Source: as defined on the repository page `graph/roadmap/Biology/mathematical-neuroscience/`
`part-02/part-04/brain-and-cognitive-science/decisions/diffusion-model-response-time.md`, which
credits R. Ratcliff and G. McKoon, *The diffusion decision model: Theory and data for two-choice
decision tasks*, Neural Computation 20(4) (2008), 873–922 (Section 2 and Figure 1 (bottom panel:
encoding time $u$, decision time $d$, response output time $w$; the nondecision component $u + w$
has mean $T_{er}$ and is uniform with range $s_t$; the worked example with $s_t = 100$ ms, SD
$28.9$ ms, decision SD $100$ ms and combined SD $104$ ms)) (not read; unverified). -/
structure IsNondecisionTime (P : Measure Ω) (W : ℝ → Ω → ℝ) (U : Ω → ℝ) : Prop where
  aemeasurable : AEMeasurable U P
  nonneg : ∀ᵐ ω ∂P, 0 ≤ U ω
  indep : IndepFun U (fun ω t => W t ω) P

/-- **Response time.** Let $(C, T)$ be the two-boundary Wiener diffusion decision process with
parameters $(v, a, z, s)$ driven by the Brownian motion $W$, and let $U$ be a nondecision time: a
real random variable with $U \geq 0$ almost surely and $U$ independent of $W$. The response time
is $\mathrm{RT} = T + U$: the decision time $T$ models the decision stage, and $U$ collects the
stages outside it and is added to $T$. Taking $\mathrm{RT}$ in $[0, \infty]$, where the decision
time is $\infty$ when no boundary is reached, and adding $U$ through its positive part, which
equals $U$ almost surely, are introduced here.

Source: as defined on the repository page `graph/roadmap/Biology/mathematical-neuroscience/`
`part-02/part-04/brain-and-cognitive-science/decisions/diffusion-model-response-time.md`, which
credits R. Ratcliff and G. McKoon, *The diffusion decision model: Theory and data for two-choice
decision tasks*, Neural Computation 20(4) (2008), 873–922 (Section 2 and Figure 1 (bottom panel:
encoding time $u$, decision time $d$, response output time $w$; the nondecision component $u + w$
has mean $T_{er}$ and is uniform with range $s_t$; the worked example with $s_t = 100$ ms, SD
$28.9$ ms, decision SD $100$ ms and combined SD $104$ ms)) (not read; unverified). -/
noncomputable def responseTime (P : Measure Ω) [IsProbabilityMeasure P] (v a z s : ℝ)
    (ha : 0 < a) (hz : z ∈ Set.Icc 0 a) (hs : 0 < s) (W : ℝ → Ω → ℝ)
    (hW : StatMech.SLE.IsStandardBrownianMotion W P)
    (U : {U : Ω → ℝ // IsNondecisionTime P W U}) : Ω → ℝ≥0∞ :=
  fun ω => ((twoBoundaryWienerDiffusionDecisionProcess Ω P v a z s ha hz hs W hW).1 ω).2 +
    ENNReal.ofReal (U.1 ω)

/-- **Observation of one trial.** For the two-boundary Wiener diffusion decision process $(C, T)$
with parameters $(v, a, z, s)$ driven by the Brownian motion $W$ and a nondecision time $U$, the
observation of one trial of the diffusion model is the pair $(C, \mathrm{RT})$ of the boundary
choice and the response time $\mathrm{RT} = T + U$.

Source: as defined on the repository page `graph/roadmap/Biology/mathematical-neuroscience/`
`part-02/part-04/brain-and-cognitive-science/decisions/diffusion-model-response-time.md`, which
credits R. Ratcliff and G. McKoon, *The diffusion decision model: Theory and data for two-choice
decision tasks*, Neural Computation 20(4) (2008), 873–922 (Section 2 and Figure 1 (bottom panel:
encoding time $u$, decision time $d$, response output time $w$; the nondecision component $u + w$
has mean $T_{er}$ and is uniform with range $s_t$; the worked example with $s_t = 100$ ms, SD
$28.9$ ms, decision SD $100$ ms and combined SD $104$ ms)) (not read; unverified). -/
noncomputable def observation (P : Measure Ω) [IsProbabilityMeasure P] (v a z s : ℝ)
    (ha : 0 < a) (hz : z ∈ Set.Icc 0 a) (hs : 0 < s) (W : ℝ → Ω → ℝ)
    (hW : StatMech.SLE.IsStandardBrownianMotion W P)
    (U : {U : Ω → ℝ // IsNondecisionTime P W U}) : Ω → (Bool ⊕ Unit) × ℝ≥0∞ :=
  fun ω => (((twoBoundaryWienerDiffusionDecisionProcess Ω P v a z s ha hz hs W hW).1 ω).1,
    responseTime P v a z s ha hz hs W hW U ω)

/-- **Constant nondecision time.** For a number $T_{er} \geq 0$, the nondecision time
$U \equiv T_{er}$ on a probability space with a Brownian motion $W$: the constant $T_{er}$ is
nonnegative and independent of $W$.

Source: as defined on the repository page `graph/roadmap/Biology/mathematical-neuroscience/`
`part-02/part-04/brain-and-cognitive-science/decisions/diffusion-model-response-time.md`, which
credits R. Ratcliff and G. McKoon, *The diffusion decision model: Theory and data for two-choice
decision tasks*, Neural Computation 20(4) (2008), 873–922 (Section 2 and Figure 1 (bottom panel:
encoding time $u$, decision time $d$, response output time $w$; the nondecision component $u + w$
has mean $T_{er}$ and is uniform with range $s_t$; the worked example with $s_t = 100$ ms, SD
$28.9$ ms, decision SD $100$ ms and combined SD $104$ ms)) (not read; unverified). -/
def constantNondecisionTime (P : Measure Ω) [IsProbabilityMeasure P] (W : ℝ → Ω → ℝ)
    (Ter : ℝ) (hTer : 0 ≤ Ter) : {U : Ω → ℝ // IsNondecisionTime P W U} :=
  ⟨fun _ => Ter, aemeasurable_const, Filter.Eventually.of_forall fun _ => hTer,
    indepFun_const_left Ter _⟩

open Classical in
/-- **Uniform law of a nondecision time.** For a mean $T_{er}$ and a range $s_t \geq 0$, the
uniform probability law on $[T_{er} - s_t / 2, T_{er} + s_t / 2]$. Taking, for $s_t > 0$, Lebesgue
measure conditioned on that interval (Lebesgue measure on the interval divided by its length
$s_t$) and, for $s_t = 0$, where the interval is the single point $T_{er}$, the point mass at
$T_{er}$ (the constant case), is introduced here. The page takes $s_t \le 2T_{er}$; the definition
does not require it.

Source: as defined on the repository page `graph/roadmap/Biology/mathematical-neuroscience/`
`part-02/part-04/brain-and-cognitive-science/decisions/diffusion-model-response-time.md`, which
credits R. Ratcliff and G. McKoon, *The diffusion decision model: Theory and data for two-choice
decision tasks*, Neural Computation 20(4) (2008), 873–922 (Section 2 and Figure 1 (bottom panel:
encoding time $u$, decision time $d$, response output time $w$; the nondecision component $u + w$
has mean $T_{er}$ and is uniform with range $s_t$; the worked example with $s_t = 100$ ms, SD
$28.9$ ms, decision SD $100$ ms and combined SD $104$ ms)) (not read; unverified). -/
noncomputable def uniformNondecisionLaw (Ter : ℝ) (st : ℝ≥0) : Measure ℝ :=
  if st = 0 then Measure.dirac Ter else volume[|Set.Icc (Ter - st / 2) (Ter + st / 2)]

end Domains.Biology.Neuroscience.DiffusionModelResponseTime
