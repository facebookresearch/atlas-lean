/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.Compactness.Compact

/-! # The Shapiro–Shapley convex-optimization uniqueness theorem for chemical equilibrium -/

@[expose] public section

namespace WantedExt.Chemistry.ThermodynamicsCoagulation

open Matrix

/-- **The Shapiro–Shapley theorem for a single ideal mixture.** Let $\ell, m \ge 1$, let
$A = (A_{ki})$ be a real $\ell \times m$ formula matrix with nonnegative entries and no zero column
($A_{ki}$ atoms of element $k$ in species $i$), let $b \in \mathbb{R}^\ell$ with $b \ne 0$, and let
$g \in \mathbb{R}^m$ (standard chemical potentials divided by $RT$). Put

$$P = \{n \in \mathbb{R}^m : n_i \ge 0 \text{ for all } i,\ A n = b\},\qquad
G(n) = \sum_{i=1}^m n_i \Bigl(g_i + \ln \frac{n_i}{N(n)}\Bigr),\qquad N(n) = \sum_{j=1}^m n_j,$$

and $I_+ = \{i : n_i > 0 \text{ for some } n \in P\}$. In $G$ the logarithm of $0$ is taken to be
$0$, so a species with $n_i = 0$ contributes $0$ (the convention $0 \ln 0 = 0$). Say that
$n \in P$ obeys the law of mass action when

$$\prod_{i=1}^m \Bigl(\frac{n_i}{N(n)}\Bigr)^{\nu_i} = \exp\Bigl(-\sum_{i=1}^m \nu_i g_i\Bigr)$$

for every reaction vector $\nu \in \mathbb{R}^m$ with $A \nu = 0$ and $\nu_i = 0$ for
$i \notin I_+$; the powers are real powers, and a factor with exponent $\nu_i = 0$ equals $1$.

If $P$ is nonempty, then:

1. $P$ is compact, $0 \notin P$, and $G$ is continuous and strictly convex on $P$;
2. $G$ has exactly one minimizer $n^*$ on $P$, and $n^*_i > 0$ if and only if $i \in I_+$;
3. there are element potentials $\lambda \in \mathbb{R}^\ell$ with
   $g_i + \ln(n^*_i / N(n^*)) = \sum_k \lambda_k A_{ki}$ for every $i \in I_+$, and $n^*$ obeys the
   law of mass action;
4. $n^*$ is the only $n \in P$ with $n_i > 0$ for every $i \in I_+$ that obeys the law of mass
   action.

Source: N. Z. Shapiro and L. S. Shapley, *Mass action laws and the Gibbs free energy function*,
Journal of the Society for Industrial and Applied Mathematics 13 (1965), no. 2, 353–375,
https://doi.org/10.1137/0113020 (not read; unverified), as cited in A. A. Alonso and G. Szederkényi,
*Uniqueness of feasible equilibria for mass action law (MAL) kinetic systems*, Journal of Process
Control 48 (2016), 41–71, https://doi.org/10.1016/j.jprocont.2016.10.002, read in the version
arXiv:1502.07110v2, Sec. 1, p. 3 (Shapiro and Shapley are credited there with basic results on the
existence and uniqueness of compositions that minimize the free energy), and in Y. Sughiyama,
D. Loutchko, A. Kamimura and T. J. Kobayashi, *Hessian geometric structure of chemical thermodynamic
systems with stoichiometric constraints*, Physical Review Research 4 (2022), 033065,
https://doi.org/10.1103/physrevresearch.4.033065, read in the version arXiv:2112.12403, Sec. I, p. 1
(credited there with the agreement of the detailed-balance and the free-energy characterizations of
equilibrium for ideal gases and dilute solutions). The statement below is stated as Shapiro and
Shapley's claim and is a target to prove: the cited sources read here do not state the compactness
of $P$, the strict convexity of $G$, the support of the minimizer, the element potentials or the law
of mass action in this form; they are part of the statement to prove. -/
public theorem_wanted shapiroShapley_chemical_equilibrium {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m)
    (A : Matrix (Fin ℓ) (Fin m) ℝ) (hA : ∀ k i, 0 ≤ A k i) (hcol : ∀ i, ∃ k, A k i ≠ 0)
    (b : Fin ℓ → ℝ) (hb : b ≠ 0) (g : Fin m → ℝ) :
    let P : Set (Fin m → ℝ) := {n | (∀ i, 0 ≤ n i) ∧ A *ᵥ n = b}
    let G : (Fin m → ℝ) → ℝ := fun n => ∑ i, n i * (g i + Real.log (n i / ∑ j, n j))
    let Iplus : Set (Fin m) := {i | ∃ n ∈ P, 0 < n i}
    let MassAction : (Fin m → ℝ) → Prop := fun n =>
      ∀ ν : Fin m → ℝ, A *ᵥ ν = 0 → (∀ i, i ∉ Iplus → ν i = 0) →
        ∏ i, (n i / ∑ j, n j) ^ ν i = Real.exp (-∑ i, ν i * g i)
    P.Nonempty →
      IsCompact P ∧ (0 : Fin m → ℝ) ∉ P ∧ ContinuousOn G P ∧ StrictConvexOn ℝ P G ∧
      ∃ nstar ∈ P,
        (∀ n ∈ P, G nstar ≤ G n) ∧
        (∀ n ∈ P, (∀ n' ∈ P, G n ≤ G n') → n = nstar) ∧
        (∀ i, 0 < nstar i ↔ i ∈ Iplus) ∧
        (∃ lam : Fin ℓ → ℝ, ∀ i ∈ Iplus,
          g i + Real.log (nstar i / ∑ j, nstar j) = ∑ k, lam k * A k i) ∧
        MassAction nstar ∧
        ∀ n ∈ P, (∀ i ∈ Iplus, 0 < n i) → MassAction n → n = nstar

end WantedExt.Chemistry.ThermodynamicsCoagulation
