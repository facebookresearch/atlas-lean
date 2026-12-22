/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Geometry.Manifold.Instances.RiemannSphere

/-!
# Infinite limits at a finite point by reciprocation

A complex function tends to infinity at a finite point exactly when its reciprocal, taken on the
Riemann sphere, tends to zero there. Large values are the filter `Bornology.cobounded ℂ`, the
punctured approach to the point `a` is `𝓝[≠] a`, and the reciprocal of a value is the inversion
`RiemannSphere.inv` of the Riemann sphere: by `RiemannSphere.inv_coe` it sends `↑w` to
`OnePoint.invCoe w`, which is `∞` for `w = 0` (`OnePoint.invCoe_zero`) and `↑w⁻¹` otherwise. A
limit `↑0` on the sphere keeps the values away from `∞`, since `{∞}ᶜ` is a neighbourhood of `↑0`.

The proof passes between the sphere and the plane. Once the values are nonzero, the reciprocal
is the coerced `(f z)⁻¹`, and Mathlib's `Filter.tendsto_inv₀_cobounded` gives the forward
direction. For the converse, the coercion `ℂ → OnePoint ℂ` is an open embedding
(`OnePoint.isOpenEmbedding_coe`), so the reciprocals tend to zero in the plane through nonzero
values, and `Filter.tendsto_inv₀_nhdsNE_zero` inverts back.
-/

public section

open Filter Topology Bornology

namespace Complex

/-- **An infinite limit at a finite point by reciprocation.** For a complex function $f$ and
$a \in \mathbb{C}$, $f(z) \to \infty$ as $z \to a$ with $z \ne a$ (that is, for every $M > 0$,
$|f(z)| > M$ for all $z \ne a$ close enough to $a$) if and only if $1/f(z) \to 0$ as $z \to a$
with $z \ne a$. The reciprocal is taken on the extended plane, with $1/0 = \infty$: it is the
inversion of the Riemann sphere, and the point $\infty$ lies in no disc about $0$.

Here $f$ is defined on all of $\mathbb{C}$, which is more general than a function on a punctured
disc about $a$: such a function extends arbitrarily to $\mathbb{C}$, and neither side depends on
the values of $f$ outside a punctured disc about $a$.

Source: [J. C. Ponce Campuzano, *Complex Analysis* (chapter 2, “Riemann Sphere,” subsection
“Infinite Limits,” the first equivalence of the theorem following Examples 1–3; the subsection on
the point at infinity, for division by zero on the extended plane)][poncecampuzano2019complex]
(not read; unverified). -/
theorem tendsto_cobounded_iff_tendsto_riemannSphere_inv_nhds_zero (a : ℂ) (f : ℂ → ℂ) :
    Tendsto f (𝓝[≠] a) (cobounded ℂ) ↔
      Tendsto (fun z => RiemannSphere.inv (f z : OnePoint ℂ)) (𝓝[≠] a)
        (𝓝 ((0 : ℂ) : OnePoint ℂ)) := by
  constructor
  · intro hf
    have hne : ∀ᶠ z in 𝓝[≠] a, f z ≠ 0 := hf.eventually (eventually_ne_cobounded 0)
    have hlim : Tendsto (fun z => (((f z)⁻¹ : ℂ) : OnePoint ℂ)) (𝓝[≠] a)
        (𝓝 ((0 : ℂ) : OnePoint ℂ)) :=
      (OnePoint.continuous_coe.tendsto 0).comp (tendsto_inv₀_cobounded.comp hf)
    refine hlim.congr' ?_
    filter_upwards [hne] with z hz
    simp [RiemannSphere.inv_coe, OnePoint.invCoe, hz]
  · intro hf
    have hfne : ∀ᶠ z in 𝓝[≠] a, f z ≠ 0 := by
      have hopen : ({OnePoint.infty}ᶜ : Set (OnePoint ℂ)) ∈ 𝓝 ((0 : ℂ) : OnePoint ℂ) :=
        isClosed_singleton.isOpen_compl.mem_nhds (OnePoint.coe_ne_infty 0)
      filter_upwards [hf hopen] with z hz hz0
      apply hz
      simp [hz0]
    have h1 : Tendsto (fun z => (((f z)⁻¹ : ℂ) : OnePoint ℂ)) (𝓝[≠] a)
        (𝓝 ((0 : ℂ) : OnePoint ℂ)) := by
      refine hf.congr' ?_
      filter_upwards [hfne] with z hz
      simp [RiemannSphere.inv_coe, OnePoint.invCoe, hz]
    have h2 : Tendsto (fun z => (f z)⁻¹) (𝓝[≠] a) (𝓝 0) :=
      OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff.mpr h1
    have h3 : Tendsto (fun z => (f z)⁻¹) (𝓝[≠] a) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨h2, by filter_upwards [hfne] with z hz; exact inv_ne_zero hz⟩
    simpa only [Function.comp_def, inv_inv] using tendsto_inv₀_nhdsNE_zero.comp h3

end Complex
