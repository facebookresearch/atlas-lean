/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Domains.Biology.Ecology.MultiResourceChemostatInvasion

/-!
# Invasion fitness and coexistence in the multi-resource chemostat

Champagnat, Jabin and Méléard characterize the coexistence of traits in the multi-resource
chemostat through the invasion fitness: two distinct traits coexist exactly when each can invade
the other's equilibrium; the equilibrium densities are `C²` and bounded on the domain of
coexisting traits, which is open; and for a mutant `y` that can take the place of a resident `xᵢ`
of a coexisting community, coexistence of the community with `y` added forces `y` to invade the
residents and `xᵢ` to invade back, while these two invasions make `y` and `xᵢ` persist together.
This module states these targets for the saturated equilibrium, the coexistence domain and the
invasion fitness of `Domains.Biology.Ecology.MultiResourceChemostatInvasion`.

All four statements take the hypotheses of the dependency's statement
`WantedExt.Biology.MultiResourceChemostatWanted.exists_equilibrium_globalConvergence`, with the
same names: a compact trait space `X` in a real normed vector space; death rates `d` and
consumption efficiencies `η k` that are `ContDiffOn ℝ 2` on `X` and positive there (the source's
(2.6)); positive inflows `g`; (3.1) as `hA3`, `d y < ∑ k, η k y * g k` on `X`; and (3.2) as
`hA4`, for every finite family of distinct traits in `X`, at most one nonnegative solution `u`
of `d (y i) = ∑ k, η k (y i) * equilibriumResources η g y u k`. Under them, the source's
Theorem 3.2 makes `saturatedEquilibrium` the unique saturated equilibrium for distinct traits.

## Main results

* `mem_coexistenceDomain_two_iff`: two distinct traits coexist if and only if each has positive
  invasion fitness in the community of the other.
* `contDiffOn_saturatedEquilibrium_coexistenceDomain`: the equilibrium densities are `C²` and
  bounded on the coexistence domain `𝒟ₙ`, which is open in `Xⁿ`.
* `invasionFitness_pos_of_mem_coexistenceDomain_snoc`: if a mutant `y` coexists with a coexisting
  community `x`, it can invade `x`, and the resident `xᵢ` it may replace can invade back.
* `saturatedEquilibrium_snoc_pos_of_invasionFitness_pos`: conversely, if both invade, the mutant
  and `xᵢ` both have positive equilibrium density in the community `(x, y)`.

## References

* [N. Champagnat, P.-E. Jabin and S. Méléard, *Adaptation in a stochastic multi-resources
  chemostat model* (arXiv:1302.0552v1, Section 3.3)][champagnat2013adaptation]
-/

@[expose] public section

namespace WantedExt.Biology.MultiResourceChemostatInvasionWanted

open Domains.Biology.Ecology.MultiResourceChemostat
open Domains.Biology.Ecology.MultiResourceChemostatInvasion

/-- **Coexistence of two traits.** Let $X$ be a compact trait space in a real normed vector space,
let the death rate $d$ and the consumption efficiencies $\eta_k$ be $C^2$ on $X$
(`ContDiffOn ℝ 2`) and positive on $X$, let the inflow concentrations $g_k$ be positive, and
assume the source's (3.1), $d(y) < \sum_k \eta_k(y) g_k$ for every $y \in X$, and (3.2): for every
finite family $y_1, \dots, y_m$ of distinct traits in $X$, at most one nonnegative $u$ satisfies
$d(y_i) = \sum_k \eta_k(y_i)\, g_k / (1 + \sum_j \eta_k(y_j) u_j)$ for every $i$
(`equilibriumResources`). Then two distinct traits $x_1 \ne x_2$ in $X$ coexist, that is,
$(x_1, x_2)$ lies in the coexistence domain $\mathcal D_2$ (`coexistenceDomain`), if and only if
each has positive invasion fitness in the community of the other (`invasionFitness`):
$f(x_1; x_2) > 0$ and $f(x_2; x_1) > 0$.

Source: [N. Champagnat, P.-E. Jabin and S. Méléard, *Adaptation in a stochastic multi-resources
chemostat model* (arXiv:1302.0552v1, assumptions (3.1)–(3.2), p. 12, and Proposition 3.5, p.
21)][champagnat2013adaptation], stated there for a compact trait space contained in $\mathbb R^\ell$
for some $\ell$ (Section 2.1, p. 4), under its standing assumptions that $d$, the $\eta_k$ and the
$g_k$ are positive (pp. 4–5) and that $d$ and the $\eta_k$ are of class $C^2$ ((2.6), p. 8). -/
theorem_wanted mem_coexistenceDomain_two_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} (X : Set E) (hX : IsCompact X)
    (d : E → ℝ) (η : Fin r → E → ℝ) (g : Fin r → ℝ)
    (hd_smooth : ContDiffOn ℝ 2 d X) (hη_smooth : ∀ k, ContDiffOn ℝ 2 (η k) X)
    (hd_pos : ∀ y ∈ X, 0 < d y) (hη_pos : ∀ k y, y ∈ X → 0 < η k y)
    (hg_pos : ∀ k, 0 < g k)
    (hA3 : ∀ y ∈ X, d y < ∑ k, η k y * g k)
    (hA4 : ∀ (m : ℕ) (y : Fin m → E), (∀ i, y i ∈ X) → Function.Injective y →
      Set.Subsingleton {u : Fin m → ℝ | 0 ≤ u ∧
        ∀ i, d (y i) = ∑ k, η k (y i) * equilibriumResources η g y u k})
    (x₁ x₂ : E) (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X) (hne : x₁ ≠ x₂) :
    ![x₁, x₂] ∈ coexistenceDomain d η g X 2 ↔
      0 < invasionFitness d η g ![x₂] x₁ ∧ 0 < invasionFitness d η g ![x₁] x₂

/-- **Regularity of the coexistence equilibrium.** Under the hypotheses of
`mem_coexistenceDomain_two_iff` (a compact trait space $X$; $d$ and $\eta_k$ of class $C^2$ and
positive on $X$; positive $g_k$; the source's (3.1), $d(y) < \sum_k \eta_k(y) g_k$ on $X$; and its
(3.2), uniqueness of nonnegative solutions of the equilibrium equations for distinct traits in
$X$), let $n \ge 1$. Then the equilibrium
densities $x \mapsto \bar u(x)$ of the saturated equilibrium (`saturatedEquilibrium`) are $C^2$
(`ContDiffOn ℝ 2`) and bounded on the coexistence domain $\mathcal D_n$ (`coexistenceDomain`), and
$\mathcal D_n$ is open in $X^n$: it is the trace on $X^n$ of an open set of families of $n$
traits.

Source: [N. Champagnat, P.-E. Jabin and S. Méléard, *Adaptation in a stochastic multi-resources
chemostat model* (arXiv:1302.0552v1, assumptions (3.1)–(3.2), p. 12, and Lemma 3.6, p.
21)][champagnat2013adaptation], stated there for a compact trait space contained in $\mathbb R^\ell$
for some $\ell$ (Section 2.1, p. 4), under its standing assumptions that $d$, the $\eta_k$ and the
$g_k$ are positive (pp. 4–5) and that $d$ and the $\eta_k$ are of class $C^2$ ((2.6), p. 8). -/
theorem_wanted contDiffOn_saturatedEquilibrium_coexistenceDomain
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n r : ℕ} (X : Set E) (hX : IsCompact X)
    (d : E → ℝ) (η : Fin r → E → ℝ) (g : Fin r → ℝ)
    (hd_smooth : ContDiffOn ℝ 2 d X) (hη_smooth : ∀ k, ContDiffOn ℝ 2 (η k) X)
    (hd_pos : ∀ y ∈ X, 0 < d y) (hη_pos : ∀ k y, y ∈ X → 0 < η k y)
    (hg_pos : ∀ k, 0 < g k)
    (hA3 : ∀ y ∈ X, d y < ∑ k, η k y * g k)
    (hA4 : ∀ (m : ℕ) (y : Fin m → E), (∀ i, y i ∈ X) → Function.Injective y →
      Set.Subsingleton {u : Fin m → ℝ | 0 ≤ u ∧
        ∀ i, d (y i) = ∑ k, η k (y i) * equilibriumResources η g y u k})
    (hn : 1 ≤ n) :
    ContDiffOn ℝ 2 (fun x => (saturatedEquilibrium d η g x).1) (coexistenceDomain d η g X n) ∧
      (∃ C, ∀ x ∈ coexistenceDomain d η g X n, ‖(saturatedEquilibrium d η g x).1‖ ≤ C) ∧
      ∃ U : Set (Fin n → E), IsOpen U ∧
        coexistenceDomain d η g X n = U ∩ Set.univ.pi fun _ => X

/-- **Invasion by a coexisting mutant.** Under the hypotheses of `mem_coexistenceDomain_two_iff` (a
compact trait space $X$; $d$ and $\eta_k$ of class $C^2$ and positive on $X$; positive $g_k$; the
source's (3.1), $d(y) < \sum_k \eta_k(y) g_k$ on $X$; and its (3.2), uniqueness of nonnegative
solutions of the equilibrium equations for distinct traits in $X$), let $x = (x_1, \dots, x_n)$ lie
in the coexistence domain $\mathcal D_n$ (`coexistenceDomain`), let $y \in X$ differ from
$x_1, \dots, x_n$, and let $i$ be such that the family $x'$ obtained from $x$ by replacing $x_i$
with $y$ also lies in $\mathcal D_n$. If the family $(x, y)$, with the mutant $y$ last, lies in
$\mathcal D_{n+1}$, then the mutant has positive invasion fitness in the community $x$ and $x_i$ has
positive invasion fitness in the community $x'$ (`invasionFitness`): $f(y; x) > 0$ and
$f(x_i; x') > 0$.

Source: [N. Champagnat, P.-E. Jabin and S. Méléard, *Adaptation in a stochastic multi-resources
chemostat model* (arXiv:1302.0552v1, assumptions (3.1)–(3.2), p. 12, and Proposition 3.7, the "only
if" direction, p. 22)][champagnat2013adaptation], stated there for a compact trait space contained
in $\mathbb R^\ell$ for some $\ell$ (Section 2.1, p. 4), under its standing assumptions that $d$,
the $\eta_k$ and the $g_k$ are positive (pp. 4–5) and that $d$ and the $\eta_k$ are of class $C^2$
((2.6), p. 8). -/
theorem_wanted invasionFitness_pos_of_mem_coexistenceDomain_snoc
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n r : ℕ} (X : Set E) (hX : IsCompact X)
    (d : E → ℝ) (η : Fin r → E → ℝ) (g : Fin r → ℝ)
    (hd_smooth : ContDiffOn ℝ 2 d X) (hη_smooth : ∀ k, ContDiffOn ℝ 2 (η k) X)
    (hd_pos : ∀ y ∈ X, 0 < d y) (hη_pos : ∀ k y, y ∈ X → 0 < η k y)
    (hg_pos : ∀ k, 0 < g k)
    (hA3 : ∀ y ∈ X, d y < ∑ k, η k y * g k)
    (hA4 : ∀ (m : ℕ) (y : Fin m → E), (∀ i, y i ∈ X) → Function.Injective y →
      Set.Subsingleton {u : Fin m → ℝ | 0 ≤ u ∧
        ∀ i, d (y i) = ∑ k, η k (y i) * equilibriumResources η g y u k})
    (x : Fin n → E) (hx : x ∈ coexistenceDomain d η g X n) (y : E) (hy : y ∈ X)
    (hyx : ∀ j, y ≠ x j) (i : Fin n)
    (hxi : Function.update x i y ∈ coexistenceDomain d η g X n)
    (hxy : (Fin.snoc x y : Fin (n + 1) → E) ∈ coexistenceDomain d η g X (n + 1)) :
    0 < invasionFitness d η g x y ∧ 0 < invasionFitness d η g (Function.update x i y) (x i)

/-- **Persistence of an invading mutant.** Under the hypotheses of `mem_coexistenceDomain_two_iff`
(a compact trait space $X$; $d$ and $\eta_k$ of class $C^2$ and positive on $X$; positive $g_k$; the
source's (3.1), $d(y) < \sum_k \eta_k(y) g_k$ on $X$; and its (3.2), uniqueness of nonnegative
solutions of the equilibrium equations for distinct traits in $X$), let $x = (x_1, \dots, x_n)$ lie
in the coexistence domain $\mathcal D_n$ (`coexistenceDomain`), let $y \in X$ differ from
$x_1, \dots, x_n$, and let $i$ be such that the family $x'$ obtained from $x$ by replacing $x_i$
with $y$ also lies in $\mathcal D_n$. If $f(y; x) > 0$ and $f(x_i; x') > 0$ (`invasionFitness`),
then in the saturated equilibrium (`saturatedEquilibrium`) of the community $(x, y)$, with the
mutant $y$ last, both the density of $x_i$ and the density of the mutant are positive.

Source: [N. Champagnat, P.-E. Jabin and S. Méléard, *Adaptation in a stochastic multi-resources
chemostat model* (arXiv:1302.0552v1, assumptions (3.1)–(3.2), p. 12, and Proposition 3.7, the "if"
direction, p. 22, and its proof, p. 23)][champagnat2013adaptation], stated there for a compact trait
space contained in $\mathbb R^\ell$ for some $\ell$ (Section 2.1, p. 4), under its standing
assumptions that $d$, the $\eta_k$ and the $g_k$ are positive (pp. 4–5) and that $d$ and the
$\eta_k$ are of class $C^2$ ((2.6), p. 8). The source's proof shows the persistence stated here, by
ruling out the faces where the density of $x_i$ or that of the mutant vanishes. -/
theorem_wanted saturatedEquilibrium_snoc_pos_of_invasionFitness_pos
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n r : ℕ} (X : Set E) (hX : IsCompact X)
    (d : E → ℝ) (η : Fin r → E → ℝ) (g : Fin r → ℝ)
    (hd_smooth : ContDiffOn ℝ 2 d X) (hη_smooth : ∀ k, ContDiffOn ℝ 2 (η k) X)
    (hd_pos : ∀ y ∈ X, 0 < d y) (hη_pos : ∀ k y, y ∈ X → 0 < η k y)
    (hg_pos : ∀ k, 0 < g k)
    (hA3 : ∀ y ∈ X, d y < ∑ k, η k y * g k)
    (hA4 : ∀ (m : ℕ) (y : Fin m → E), (∀ i, y i ∈ X) → Function.Injective y →
      Set.Subsingleton {u : Fin m → ℝ | 0 ≤ u ∧
        ∀ i, d (y i) = ∑ k, η k (y i) * equilibriumResources η g y u k})
    (x : Fin n → E) (hx : x ∈ coexistenceDomain d η g X n) (y : E) (hy : y ∈ X)
    (hyx : ∀ j, y ≠ x j) (i : Fin n)
    (hxi : Function.update x i y ∈ coexistenceDomain d η g X n)
    (hfy : 0 < invasionFitness d η g x y)
    (hfx : 0 < invasionFitness d η g (Function.update x i y) (x i)) :
    0 < (saturatedEquilibrium d η g (Fin.snoc x y : Fin (n + 1) → E)).1 (Fin.castSucc i) ∧
      0 < (saturatedEquilibrium d η g (Fin.snoc x y : Fin (n + 1) → E)).1 (Fin.last n)

end WantedExt.Biology.MultiResourceChemostatInvasionWanted
