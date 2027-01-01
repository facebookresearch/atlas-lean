/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.CoxianIncubationSEIR

/-!
# Threshold global stability of the Coxian-incubation SEIR model

The threshold theorem of the repository page on the SEIR model with Coxian-distributed incubation
`Domains.Biology.Epidemiology.CoxianIncubationSEIR.vectorField`, for `μ > 0`, `β ≥ 0` and
probabilities `p_i ∈ [0, 1]`, besides the positive exit rates, `γ > 0` and `p_0 = 1` of
`Domains.Biology.Epidemiology.CoxianIncubationSEIR.Params`:

* `global_stability`: if `R₀ ≤ 1`, the disease-free equilibrium is globally asymptotically stable
  in the simplex `Ω` and there is no endemic equilibrium; if `R₀ > 1`, there is a unique endemic
  equilibrium, and it is globally asymptotically stable in the interior of `Ω`.

The statements about endemic equilibria alone are proved in
`Domains.Biology.Epidemiology.CoxianIncubationSEIR`: `existsUnique_isEndemicEquilibrium` and
`not_isEndemicEquilibrium`.
-/

public section

namespace WantedExt.Biology.Epidemiology.CoxianIncubationSEIRWanted

open Domains.Biology.Epidemiology.CoxianIncubationSEIR

variable {n : ℕ} [NeZero n]

/-- **Threshold global stability of the Coxian-incubation SEIR model.** The repository page states
that if $R_0 \le 1$ the disease-free equilibrium is globally asymptotically stable in
$\Omega$, and that if $R_0 > 1$ there is a unique endemic equilibrium, which is globally
asymptotically stable in the interior of $\Omega$; no endemic equilibrium exists when
$R_0 \le 1$.

The following readings are introduced here. The parameters satisfy $\mu > 0$, $\beta \ge 0$,
$\gamma > 0$, $\lambda_i > 0$ and $p_i \in [0, 1]$, with $p_0 = 1$. $R_0$ is the spectral radius of
the next-generation matrix of the infected compartments at the disease-free state. $\Omega$ is the
set of states whose coordinates are nonnegative and add up to $1$, and its interior is the set of
states of $\Omega$ whose coordinates are all positive. An endemic equilibrium is an equilibrium in
$\Omega$ with a positive infectious fraction. A state is globally asymptotically stable in a set
$D$ when every solution on $[0, \infty)$ that starts in $D$ close enough to the state stays within
any prescribed distance of it, and every solution on $[0, \infty)$ that starts in $D$ tends to it;
the state itself need not lie in $D$.

Source: as stated on the repository page `graph/roadmap/Biology/epidemiology/`
`sir-seir-and-sis-models/global-stability-of-the-seir-model/`
`seir-models-with-coxian-distributed-incubation/`
`global-stability-of-the-coxian-incubation-seir-model.md`,
which credits Sungchan Kim, Jong Hyuk Byun and Il Hyo Jung, [*Global Stability of an SEIR
Epidemic Model where Empirical Distribution of Incubation Period has Approximated by Coxian
Distribution*, arXiv:1906.05556][kim2019global] (Section 4: Theorems 1–3)
(not read; unverified). -/
theorem_wanted global_stability (p : Params n) (hμ : 0 < p.μ) (hβ : 0 ≤ p.β)
    (hprob : ∀ i, p.prob i ∈ Set.Icc (0 : ℝ) 1) :
    (reproductionNumber p ≤ 1 →
      IsGloballyAsymptoticallyStableOn p (simplex n) (diseaseFree n) ∧
        ∀ x, ¬ IsEndemicEquilibrium p x) ∧
    (1 < reproductionNumber p → ∃ e, IsEndemicEquilibrium p e ∧
      (∀ x, IsEndemicEquilibrium p x → x = e) ∧
      IsGloballyAsymptoticallyStableOn p (simplexInterior n) e)

end WantedExt.Biology.Epidemiology.CoxianIncubationSEIRWanted
