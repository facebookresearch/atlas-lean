/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Domain.BoundedLipschitzDomain
public import MathlibExt.Analysis.PDE.PoissonDirichlet

/-!
# A bounded right inverse of the divergence on bounded Lipschitz domains

The repository page states that, on a connected bounded Lipschitz domain, every square-integrable
function with zero mean is the divergence of an $H^1_0$ vector field whose gradient norm is
controlled by the function's $L^2$ norm, and that the divergence therefore satisfies the
continuous inf-sup condition of the Stokes problem (`exists_linear_rightInverse_divergence`).

## References

* [L. Diening, M. Růžička and K. Schumacher, *A decomposition technique for John
  domains*][diening2010decomposition] (not read; unverified)
* [D. N. Arnold, *Lecture notes on Numerical Analysis of Partial Differential
  Equations*][arnold2018numerical] (not read; unverified)
-/

@[expose] public section

namespace WantedExt.Analysis.PDE.DivergenceRightInverseWanted

open MeasureTheory
open MathlibExt.Analysis.Domain.BoundedLipschitzDomain
open MathlibExt.Analysis.PDE.EllipticRegularityWanted

/-- **Bounded right inverse of the divergence on bounded Lipschitz domains.** Let $d \ge 1$, let
$\Omega \subset \mathbb{R}^d$ be a connected bounded Lipschitz domain, let
$L^2_0(\Omega) = \{ q \in L^2(\Omega) : \int_\Omega q \,dx = 0 \}$, and let
$H^1_0(\Omega; \mathbb{R}^d)$ carry the norm $v \mapsto \|\nabla v\|_{L^2(\Omega)}$. The
repository page states that there are a linear operator
$B : L^2_0(\Omega) \to H^1_0(\Omega; \mathbb{R}^d)$ and a constant $c > 0$, depending only on
$\Omega$, such that for every $f \in L^2_0(\Omega)$

$$\operatorname{div}(B f) = f \quad \text{and} \quad
\|\nabla B f\|_{L^2(\Omega)} \le c \, \|f\|_{L^2(\Omega)},$$

and that consequently, with $\beta = 1/c$,

$$\inf_{q \in L^2_0(\Omega) \setminus \{0\}}
\ \sup_{v \in H^1_0(\Omega; \mathbb{R}^d) \setminus \{0\}}
\frac{\int_\Omega \operatorname{div}(v)\, q \,dx}{\|\nabla v\|_{L^2(\Omega)} \, \|q\|_{L^2(\Omega)}}
\ \ge\ \beta > 0.$$

Here functions are real functions on $\mathbb{R}^d$, with Lebesgue measure on $\Omega$;
"connected" is `IsConnected`, so $\Omega$ is nonempty, and "bounded
Lipschitz domain" is `IsBoundedLipschitzDomain`. $L^2_0(\Omega)$ is the set of functions that
are square-integrable on $\Omega$ with integral $0$ over $\Omega$. A vector field
$v \in H^1_0(\Omega; \mathbb{R}^d)$ is a $d$-tuple of functions $v_i$ with each $v_i$ in
$H^1_0(\Omega)$ (`MemH10On`); its weak partial derivatives $\partial_j v_i$ on $\Omega$
(`IsWeakPartialDerivOn`) are square-integrable, its divergence is $\sum_i \partial_i v_i$, read
almost everywhere on $\Omega$, and
$\|\nabla v\|_{L^2(\Omega)} = \bigl(\sum_{i, j} \int_\Omega (\partial_j v_i)^2 \,dx\bigr)^{1/2}$.
The operator $B$ is read as a linear map on all real functions on $\mathbb{R}^d$, of which only
the values on $L^2_0(\Omega)$ matter. The infimum over $q$ of the supremum over $v$ is read
as: for every $q \in L^2_0(\Omega)$ with $\|q\|_{L^2(\Omega)} \ne 0$, the supremum of the
quotient over the $v$ with $\|\nabla v\|_{L^2(\Omega)} \ne 0$ is at least $1/c$.

Source: as stated on the repository page
`bounded-right-inverse-of-the-divergence-on-lipschitz-domains.md` in the folder
`mixed-finite-elements-and-discrete-inf-sup/` of
`graph/roadmap/Analysis/numerical-analysis/discretization-of-differential-equations/`
`finite-element-methods/higher-dimensional-finite-element-methods/`, which credits
[L. Diening, M. Růžička and K. Schumacher, *A decomposition technique for John
domains*][diening2010decomposition] (Section 1 (pp. 87–88), Theorem 3.8 (p. 92) and Theorem 5.2
(p. 103), with $q = 2$ and weight $w = 1$) (not read; unverified) and [D. N. Arnold, *Lecture
notes on Numerical Analysis of Partial Differential Equations*][arnold2018numerical] (Chapter 8,
Section 11, p. 144 (the bounded right inverse gives the continuous inf-sup condition; stated
there for planar domains)) (not read; unverified). -/
theorem_wanted exists_linear_rightInverse_divergence {d : ℕ} (hd : 1 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsBoundedLipschitzDomain Ω)
    (hΩc : IsConnected Ω) :
    let L20 : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
      {q | MemLp q 2 (volume.restrict Ω) ∧ ∫ x in Ω, q x = 0}
    let H10 : Set (Fin d → EuclideanSpace ℝ (Fin d) → ℝ) := {v | ∀ i, MemH10On Ω (v i)}
    let IsWeakGrad : (Fin d → EuclideanSpace ℝ (Fin d) → ℝ) →
        (Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℝ) → Prop := fun v Dv =>
      ∀ i j, MemLp (Dv i j) 2 (volume.restrict Ω) ∧ IsWeakPartialDerivOn Ω j (v i) (Dv i j)
    let gradNorm : (Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℝ) → ℝ := fun Dv =>
      Real.sqrt (∑ i, ∑ j, ∫ x in Ω, Dv i j x ^ 2)
    let l2Norm : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ := fun q => Real.sqrt (∫ x in Ω, q x ^ 2)
    ∃ (B : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] (Fin d → EuclideanSpace ℝ (Fin d) → ℝ)) (c : ℝ),
      0 < c ∧
      (∀ f ∈ L20, B f ∈ H10 ∧ ∃ Dv, IsWeakGrad (B f) Dv ∧
        (fun x => ∑ i, Dv i i x) =ᵐ[volume.restrict Ω] f ∧ gradNorm Dv ≤ c * l2Norm f) ∧
      ∀ q ∈ L20, l2Norm q ≠ 0 →
        1 / c ≤ sSup {r | ∃ v ∈ H10, ∃ Dv, IsWeakGrad v Dv ∧ gradNorm Dv ≠ 0 ∧
          r = (∫ x in Ω, (∑ i, Dv i i x) * q x) / (gradNorm Dv * l2Norm q)}

end WantedExt.Analysis.PDE.DivergenceRightInverseWanted
