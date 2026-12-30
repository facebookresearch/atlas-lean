/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.RatioDependentOncolytic
public import Mathlib.Analysis.ODE.Basic

/-!
# Positive invariance of the triangle in the ratio-dependent oncolytic virotherapy model

The statement that solutions of the rescaled model which start in the triangle $\Omega$ and avoid
the origin stay in $\Omega$.
-/

public section

namespace WantedExt.Biology.CancerGenomics.RatioDependentOncolyticWanted

open Domains.Biology.CancerGenomics.RatioDependentOncolytic Set

/-- **Positive invariance of the triangle.** Let $\beta, \gamma, \delta > 0$, let
$\Omega = \{(x, y) : x \ge 0,\ y \ge 0,\ x + y \le 1\}$, and let $q$ be a solution on $[0, T]$
of the rescaled model

$$
x' = x(1 - x - y) - \frac{\beta x y}{x + y}, \qquad
y' = \gamma y(1 - x - y) + \frac{\beta x y}{x + y} - \delta y,
$$

with $q(0) \in \Omega$ and $q(t) \ne O = (0, 0)$ for every $t \in [0, T]$. The repository page
states that $\Omega$ is positively invariant; here this is the statement that $q(t) \in \Omega$ for
every $t \in [0, T]$.

Restricting to solutions that avoid the origin $O$, where the field is not differentiable, is
introduced here. The page's clause that every trajectory in the positive quadrant enters $\Omega$
in finite time is not part of this statement.

Source: as stated on the repository page [Ratio-dependent oncolytic virotherapy
model](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/cell-and-tumour-populations/ratio-dependent-oncolytic-virotherapy-model/ratio-dependent-oncolytic-virotherapy-model.md),
which credits [A. S. Novozhilov, F. S. Berezovskaya, E. V. Koonin and G. P. Karev, *Mathematical
modeling of tumor therapy with oncolytic viruses: regimes with complete tumor elimination within
the framework of deterministic models* (model (4), rescaled system (10), Lemmas 1-3 and
Propositions 1-4)][novozhilov2006mathematical] (not read; unverified). -/
theorem_wanted mapsTo_triangle {β γ δ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) {T : ℝ}
    {q : ℝ → Fin 2 → ℝ} (hq : IsIntegralCurveOn q (fun _ => field β γ δ) (Icc 0 T))
    (h0 : q 0 ∈ triangle) (hO : ∀ t ∈ Icc 0 T, q t ≠ 0) :
    ∀ t ∈ Icc 0 T, q t ∈ triangle

end WantedExt.Biology.CancerGenomics.RatioDependentOncolyticWanted
