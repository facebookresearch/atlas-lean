/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import MathlibExt.Probability.Diffusion.FokkerPlanckGradient

/-! # Testing an equation in double-divergence form -/

@[expose] public section

open MeasureTheory Set
open MathlibExt.Probability.FokkerPlanck (pderiv)
open scoped ContDiff

namespace WantedExt.Analysis.DoubleDivergenceTestingWanted

/-- **Testing an equation in double-divergence form.** Let $\Omega\subseteq\mathbb R^d$
be open, let $u$ be continuous on $\Omega$, and let the real coefficients $a_{jk}$,
$b_j$ and $c$ be measurable on $\Omega$. Assume $a_{jk}u$, $b_ju$, $cu$ and $f$
are locally integrable on $\Omega$. For $\varphi\in C_c^2(\Omega)$ put
$L^*\varphi=\sum_{j,k}a_{jk}\partial_j\partial_k\varphi
-\sum_j b_j\partial_j\varphi+c\varphi$.
The interior weak formulation is
$\int_\Omega uL^*\varphi\,dx=\int_\Omega f\varphi\,dx$
for every such test. Both integrands are integrable. If all coefficients, $f$ and
$u$ are smooth on $\Omega$, this formulation is equivalent to
$\sum_{j,k}\partial_j\partial_k(a_{jk}u)+\sum_j\partial_j(b_ju)+cu=f$
at every point of $\Omega$. The condition that $u$ is continuous on $\Omega$ is the source's
setting; the statement does not use it. The measurability of the coefficients is this page's
setting, not the source's, which allows discontinuous coefficients; the statement does not use it,
since local integrability of the products already makes every pairing finite.

Source: Victor Ivrii, [*Partial Differential Equations*, APM346](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=356),
snapshot of 7 June 2021, §11.4.1, Example 11.4.1, part 1, (11.4.1)–(11.4.2),
p. 346, which states the smooth-case equivalence without proof. Local integrability of the products
and $f$ is imposed to make the
pairings finite; see [§11.1, Remark 11.1.2(c), (11.1.5), p. 332](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=342). -/
theorem_wanted testing_equation_double_divergence
    {d : ℕ} {Ω : Set (Fin d → ℝ)}
    (hΩ : IsOpen Ω)
    (a : Fin d → Fin d → (Fin d → ℝ) → ℝ)
    (b : Fin d → (Fin d → ℝ) → ℝ)
    (c f u : (Fin d → ℝ) → ℝ)
    (_hu : ContinuousOn u Ω)
    (_ha : ∀ j k, Measurable (fun x : Ω => a j k x))
    (_hb : ∀ j, Measurable (fun x : Ω => b j x))
    (_hc : Measurable (fun x : Ω => c x))
    (hau : ∀ j k, LocallyIntegrableOn (fun x => a j k x * u x) Ω)
    (hbu : ∀ j, LocallyIntegrableOn (fun x => b j x * u x) Ω)
    (hcu : LocallyIntegrableOn (fun x => c x * u x) Ω)
    (hf : LocallyIntegrableOn f Ω) :
    let adjoint : ((Fin d → ℝ) → ℝ) → (Fin d → ℝ) → ℝ :=
      fun φ x => (∑ j, ∑ k, a j k x * pderiv j (pderiv k φ) x) -
        (∑ j, b j x * pderiv j φ x) + c x * φ x
    let weakFormulation : Prop :=
      ∀ φ : (Fin d → ℝ) → ℝ, ContDiffOn ℝ 2 φ Ω →
        HasCompactSupport φ → tsupport φ ⊆ Ω →
        (∫ x in Ω, u x * adjoint φ x) = ∫ x in Ω, f x * φ x
    (∀ φ : (Fin d → ℝ) → ℝ, ContDiffOn ℝ 2 φ Ω →
      HasCompactSupport φ → tsupport φ ⊆ Ω →
      IntegrableOn (fun x => u x * adjoint φ x) Ω ∧
        IntegrableOn (fun x => f x * φ x) Ω) ∧
    ((∀ j k, ContDiffOn ℝ ∞ (a j k) Ω) →
      (∀ j, ContDiffOn ℝ ∞ (b j) Ω) →
      ContDiffOn ℝ ∞ c Ω → ContDiffOn ℝ ∞ f Ω → ContDiffOn ℝ ∞ u Ω →
      ((∀ x ∈ Ω,
        (∑ j, ∑ k, pderiv j (pderiv k (fun y => a j k y * u y)) x) +
          (∑ j, pderiv j (fun y => b j y * u y) x) + c x * u x = f x) ↔
        weakFormulation))

end WantedExt.Analysis.DoubleDivergenceTestingWanted
