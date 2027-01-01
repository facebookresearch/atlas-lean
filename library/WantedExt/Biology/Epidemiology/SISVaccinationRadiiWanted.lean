/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.SISVaccinationRadii

/-!
# Global stability of the disease-free equilibrium of the SIS model with vaccination

The statement that, for the SIS model with vaccination and heterogeneous interaction radii with
$\mathcal R_0 < 1$ and $\lambda \le \varphi$, every forward solution starting in the region
$\Omega$ converges to the disease-free equilibrium.
-/

public section

namespace WantedExt.Biology.Epidemiology.SISVaccinationRadiiWanted

open Domains.Biology.Epidemiology.SISVaccinationRadii MathlibExt.Analysis.ODE Filter Topology

/-- **Global attractivity of the disease-free equilibrium.** For the parameters of the model with
$\mathcal R_0 < 1$ and $\lambda \le \varphi$, every forward solution of the model that starts in
$\Omega = \{0 \le s_j, i_j,\ s_j + i_j \le 1\}$ converges to the disease-free equilibrium
$s_j^0 = \varphi / (\varphi + \theta(r_j))$, $i_j^0 = 0$. The repository page states that the
disease-free equilibrium is then globally asymptotically stable; here this is the statement that it
attracts every forward solution starting in $\Omega$.

Source: as stated on the repository page [Reproduction number of SIS with vaccination among
random walkers with heterogeneous interaction radii](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/epidemics-on-networks/metapopulation-and-mobility-models/sis-vaccination-on-random-walk-contact-networks/reproduction-number-with-heterogeneous-interaction-radii.md),
which credits [Xiao-Long Peng, Ze-Qiong Zhang, Junyuan Yang, Zhen Jin, *An SIS epidemic model with
vaccination in a dynamical contact network of mobile individuals with heterogeneous spatial
constraints* (Section 2 (model and Lemma 1), Section 3 (Theorem 2, $\mathcal R_0$ in equation (9)),
Section 4 (Theorems 3, 4 and 5), Section 5 (Theorem 6, persistence))][peng2019sis] (not read;
unverified). -/
theorem_wanted tendsto_diseaseFree {m : ℕ} (p : Params m) (hR : reproductionNumber p < 1)
    (hlam : p.lam ≤ p.φ) {x : ℝ → Fin m ⊕ Fin m → ℝ} (hx : IsForwardSolution (field p) x)
    (h0 : x 0 ∈ region m) : Tendsto x atTop (𝓝 (diseaseFree p))

end WantedExt.Biology.Epidemiology.SISVaccinationRadiiWanted
