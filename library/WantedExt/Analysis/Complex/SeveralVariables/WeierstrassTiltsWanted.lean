/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Set.Card
public import MathlibExt.Analysis.Complex.SeveralVariables.Germ.WeierstrassPreparation
public import MathlibExt.Analysis.TuranThreeValueBoundedDistribution

/-! # Generic small tilts of a Weierstrass polynomial -/

open Filter Metric Topology
open MathlibExt.Analysis.TuranThreeValueBoundedDistributionWanted (rootMult)

namespace MathlibExt.SeveralComplexVariables

/-- **Generic small tilts separate the zeros of a Weierstrass polynomial.** Let $m,k$ be
nonnegative integers and let $U \times D \subseteq \mathbb C^m \times \mathbb C$ be a product
of open coordinate discs of finite radii containing the origin. For $x \in U$, let $P_x$ be a
monic polynomial of degree $k$ whose lower coefficients are holomorphic functions of $x$ and
vanish at $0$, so the coefficient germs form a Weierstrass polynomial. Suppose a holomorphic
function $\Delta$ on $U$ is nonzero somewhere and whenever $\Delta(x) \ne 0$ the polynomial
$P_x$ has exactly $k$ distinct zeros in $\mathbb C$, each of multiplicity one.

There is a Euclidean open ball $B$ of positive radius centred at $0$ in $\mathbb C^m$ and an
open subset $W$ dense in $B$ such that for every $e \in W$, $(1-t)e$ lies in $U$ throughout
$D$ and the holomorphic function $t \mapsto P_{(1-t)e}(t)$ has exactly $k$ distinct zeros in
$D$. For $m=0$ the only tilt is $0$; for $k=0$ the zero set is empty.

Source: [Jiří Lebl, *Tasty Bits of Several Complex Variables* (v4.5, December 9, 2026, §6.6,
Exercise 6.6.7(a), p. 192)][lebl2026scv] (not read; unverified). -/
public theorem_wanted exists_dense_open_tilts_of_isWeierstrassPolynomial {m k : ℕ}
    {U : Set (Fin m → ℂ)} {D : Set ℂ}
    (_hU : ∃ (c : Fin m → ℂ) (r : Fin m → ℝ), U = Set.univ.pi fun i => ball (c i) (r i))
    (_hD : ∃ (a : ℂ) (R : ℝ), D = ball a R) (_hU₀ : 0 ∈ U) (_hD₀ : 0 ∈ D)
    (P : (Fin m → ℂ) → Polynomial ℂ)
    (_hmonic : ∀ x ∈ U, (P x).Monic ∧ (P x).natDegree = k)
    (_hcoeff : ∀ j < k, ∀ x ∈ U, ∃ L : (Fin m → ℂ) →L[ℂ] ℂ,
      HasFDerivAt (fun y => (P y).coeff j) L x)
    (_hW : ∃ Q : Polynomial (holomorphicGerms m), holomorphicGerms.IsWeierstrassPolynomial Q k ∧
      ∀ j < k, (Q.coeff j).val = (↑(fun x => (P x).coeff j) : Germ (𝓝 (0 : Fin m → ℂ)) ℂ))
    (Δ : (Fin m → ℂ) → ℂ) (_hΔ : DifferentiableOn ℂ Δ U) (_hne : ∃ x ∈ U, Δ x ≠ 0)
    (_hsimple : ∀ x ∈ U, Δ x ≠ 0 →
      {t : ℂ | (P x).eval t = 0}.encard = k ∧
      ∀ t : ℂ, (P x).eval t = 0 → rootMult (fun z => (P x).eval z) 0 t = 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ W : Set (EuclideanSpace ℂ (Fin m)),
      W ⊆ ball 0 ρ ∧ IsOpen W ∧ ball 0 ρ ⊆ closure W ∧
      ∀ e ∈ W, Set.MapsTo (fun t : ℂ => (1 - t) • e.ofLp) D U ∧
        let H := fun t : ℂ => (P ((1 - t) • e.ofLp)).eval t
        DifferentiableOn ℂ H D ∧ {t ∈ D | H t = 0}.encard = k

end MathlibExt.SeveralComplexVariables
