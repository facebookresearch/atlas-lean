/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Ecology.AntFungusMutualism

/-!
# Invariance, boundedness and stable extinction in the ant–fungus mutualism model

* `positive_invariant_and_bounded`: the statement that, for positive parameters, every solution of
  the ant–fungus mutualism model (`Domains.Biology.Ecology.AntFungusMutualism.Params.field`) on
  $[0, \infty)$ starting with positive ant and fungus biomasses keeps both positive and stays
  bounded.
* `extinction_locallyAsymptoticallyStable`: the statement that, for positive parameters, the
  extinction state $(0,0)$ is stable and attracting for the solutions on $[0, \infty)$ starting
  close to it in the closed positive quadrant.
-/

public section

namespace WantedExt.Biology.Ecology.AntFungusMutualismWanted

open Domains.Biology.Ecology.AntFungusMutualism
open MathlibExt.Analysis.ODE (IsForwardSolution)
open Filter Topology

/-- **Invariance of the positive quadrant and boundedness in the ant–fungus mutualism model.**
Let $r_a$, $d_a$, $d_f$, $r_c$, $r_f$, $b$, $a$ be positive, and let $x(t) = (A(t), F(t))$ be a
solution on $[0, \infty)$ of the ant–fungus mutualism model

$$\frac{dA}{dt} = (r_a F - d_a A)\,A, \qquad
\frac{dF}{dt} = \Big(\frac{r_f\,a A^2}{b + aA^2} - d_f F - r_c A\Big)F,$$

with $A$ the worker-ant biomass and $F$ the fungus-garden biomass, such that $A(0) > 0$ and
$F(0) > 0$. Solutions are functions differentiable at every time $t \ge 0$ with these
derivatives, and distances are in the maximum norm; this reading is introduced here.

Y. Kang, M. Makiyama, R. Clark and J. Fewell, *Mathematical Modeling on Obligate Mutualism:
Interactions between leaf-cutter ants and their fungus garden* (Section 3 (Lemma 3.1,
Propositions 3.1–3.2, Theorems 3.1–3.3, Corollary 3.1)) (not read; unverified), as the page
credits it, states that the positive quadrant is invariant and that solutions are bounded:
$A(t) > 0$ and $F(t) > 0$ for every $t \ge 0$, and there is $C$ with $|x(t)| \le C$ for every
$t \ge 0$.

Source: as stated on the repository page [Extinction and bistable coexistence in the ant–fungus
mutualism
model](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/stochastic-evolutionary-and-interacting-population-models/part-03/obligate-mutualism-of-leaf-cutter-ants-and-fungus/extinction-and-bistable-coexistence-in-the-ant-fungus-mutualism-model.md),
which credits [Y. Kang, M. Makiyama, R. Clark and J. Fewell, *Mathematical Modeling on Obligate
Mutualism: Interactions between leaf-cutter ants and their fungus garden* (Section 3 (Lemma 3.1,
Propositions 3.1–3.2, Theorems 3.1–3.3, Corollary 3.1))][kang2011obligate]
(not read; unverified). -/
theorem_wanted positive_invariant_and_bounded (p : Params) {x : ℝ → Fin 2 → ℝ}
    (hx : IsForwardSolution p.field x) (h0 : 0 < x 0 0) (h1 : 0 < x 0 1) :
    (∀ t, 0 ≤ t → 0 < x t 0 ∧ 0 < x t 1) ∧ ∃ C, ∀ t, 0 ≤ t → ‖x t‖ ≤ C

/-- **Stable extinction in the ant–fungus mutualism model.** Let $r_a$, $d_a$, $d_f$, $r_c$, $r_f$,
$b$, $a$ be positive, and consider the solutions $x(t) = (A(t), F(t))$ on $[0, \infty)$ of the
ant–fungus mutualism model

$$\frac{dA}{dt} = (r_a F - d_a A)\,A, \qquad
\frac{dF}{dt} = \Big(\frac{r_f\,a A^2}{b + aA^2} - d_f F - r_c A\Big)F,$$

with $A$ the worker-ant biomass and $F$ the fungus-garden biomass, starting in the closed positive
quadrant: $A(0) \ge 0$ and $F(0) \ge 0$. Solutions are functions differentiable at every time
$t \ge 0$ with these derivatives, and distances are in the maximum norm. This reading, the
restriction to starts in the closed positive quadrant and the statement for every $a > 0$ are
introduced here.

Y. Kang, M. Makiyama, R. Clark and J. Fewell, *Mathematical Modeling on Obligate Mutualism:
Interactions between leaf-cutter ants and their fungus garden* (Section 3 (Lemma 3.1,
Propositions 3.1–3.2, Theorems 3.1–3.3, Corollary 3.1)) (not read; unverified), as the page
credits it, states that the extinction state $(0,0)$ is locally asymptotically stable whenever
$a \ne a_c$, where $a_c = 4b\big((r_c r_a + d_f d_a)/(r_a r_f)\big)^2$. This statement asserts
that, for every $a > 0$:

1. for every $\varepsilon > 0$ there is $\delta > 0$ such that every such solution with
   $|x(0)| < \delta$ satisfies $|x(t)| < \varepsilon$ for all $t \ge 0$;
2. there is $\delta > 0$ such that every such solution with $|x(0)| < \delta$ tends to $(0,0)$ as
   $t \to \infty$.

The source does not prove the case $a = a_c$.

Source: as stated on the repository page [Extinction and bistable coexistence in the ant–fungus
mutualism
model](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/stochastic-evolutionary-and-interacting-population-models/part-03/obligate-mutualism-of-leaf-cutter-ants-and-fungus/extinction-and-bistable-coexistence-in-the-ant-fungus-mutualism-model.md),
which credits [Y. Kang, M. Makiyama, R. Clark and J. Fewell, *Mathematical Modeling on Obligate
Mutualism: Interactions between leaf-cutter ants and their fungus garden* (Section 3 (Lemma 3.1,
Propositions 3.1–3.2, Theorems 3.1–3.3, Corollary 3.1))][kang2011obligate]
(not read; unverified). -/
theorem_wanted extinction_locallyAsymptoticallyStable (p : Params) :
    (∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → Fin 2 → ℝ, IsForwardSolution p.field x → 0 ≤ x 0 0 →
      0 ≤ x 0 1 → ‖x 0‖ < δ → ∀ t, 0 ≤ t → ‖x t‖ < ε) ∧
    ∃ δ > 0, ∀ x : ℝ → Fin 2 → ℝ, IsForwardSolution p.field x → 0 ≤ x 0 0 → 0 ≤ x 0 1 →
      ‖x 0‖ < δ → Tendsto x atTop (𝓝 0)

end WantedExt.Biology.Ecology.AntFungusMutualismWanted
