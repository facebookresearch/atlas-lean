/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Dynamics.BirkhoffSum.Average
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import MathlibExt.Dynamics.Ergodic.KingmanSigned.BirkhoffPointwise
import Mathlib.MeasureTheory.Integral.Bochner.Set
import MathlibExt.Dynamics.Ergodic.ErgodicStructure

/-!
# Ergodicity from the almost-sure convergence of Birkhoff averages

Let `T` preserve a probability measure `μ`. If, for every integrable complex function `f`, the
Birkhoff averages `(1/n) ∑_{k<n} f (T^[k] x)` converge to `∫ f dμ` for `μ`-almost every `x`, then
`T` is ergodic. This is the implication (7) ⇒ (1) of exercise E.13 in Paulin's course notes.

## Main results

* `MathlibExt.Dynamics.Ergodic.measure_eq_zero_or_one_of_ae_tendsto_birkhoffAverage`: for a
  probability measure `μ` and any map `T`, under the hypothesis above every measurable `T`-invariant
  set has measure `0` or `1`; for a measure-preserving `T` this is ergodicity in the classical sense
  of strictly invariant measurable sets.
* `MathlibExt.Dynamics.Ergodic.ergodic_of_ae_tendsto_birkhoffAverage`: for a measure-preserving `T`,
  under the same hypothesis, `T` is ergodic in the sense of Mathlib's `Ergodic`, whose condition
  covers the null-measurable sets that are invariant up to a null set.

## Implementation notes

The proof follows Paulin's solution. For a measurable invariant set `A`, the indicator function
`g` of `A` satisfies `g ∘ T = g`, so its Birkhoff averages equal `g` from `n = 1` on
(`birkhoffAverage_apply_of_comp_eq`). The hypothesis then gives `g = μ(A)` almost everywhere, and
`g` takes the value `1` on `A`, so `μ(A) = 0` or `μ(A) = 1`. This argument does not use that `T`
is measurable or preserves `μ`, so the first theorem is stated for any map `T`. The second theorem
combines the first with `StatMech.ErgodicStructure.ergodic_iff_invariantsTrivial`.

## References

* [F. Paulin, *Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et
  différentiables*][paulin2026ergodic]
-/

@[expose] public section

open MeasureTheory Filter StatMech.BirkhoffAE
open scoped Topology

namespace MathlibExt.Dynamics.Ergodic

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {T : α → α}

/-- **Invariant sets are trivial when every Birkhoff average converges to the mean.** Let
$(X, \mathcal{B}, \mu)$ be a probability space and $T : X \to X$ a map. Suppose that for every
$\mu$-integrable function $f : X \to \mathbb{C}$ and for $\mu$-almost every $x \in X$,

$$\lim_{n \to \infty} \frac{1}{n} \sum_{k=0}^{n-1} f(T^k x) = \int_X f \, d\mu .$$

Then every $A \in \mathcal{B}$ that is invariant under $T$, that is, with $x \in A \iff T x \in A$
for every $x \in X$ (equivalently $T^{-1}A = A$), has $\mu(A) = 0$ or $\mu(A) = 1$. When $T$ is
measurable and preserves $\mu$, this condition on the invariant sets is the ergodicity of $T$.

Source: [F. Paulin, *Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et
différentiables* (§2.1, p. 39; exercise E.13, assertions (1) and (7), p. 66; solution of
(7) ⇒ (1), p. 72)][paulin2026ergodic], which states it for a measurable map $T$ that preserves
$\mu$. -/
theorem measure_eq_zero_or_one_of_ae_tendsto_birkhoffAverage [IsProbabilityMeasure μ]
    (h : ∀ f : α → ℂ, Integrable f μ →
      ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => birkhoffAverage ℂ T f n x) atTop (𝓝 (∫ y, f y ∂μ))) :
    ∀ A : Set α, MeasurableSet A → IsInvariantSet T A → μ A = 0 ∨ μ A = 1 := by
  intro A hAm hA
  -- The indicator function of `A`, with complex values.
  set g : α → ℂ := A.indicator fun _ => 1 with hg
  have hgT : g ∘ T = g := by
    funext x
    by_cases hx : x ∈ A
    · rw [Function.comp_apply, hg, Set.indicator_of_mem hx, Set.indicator_of_mem ((hA x).1 hx)]
    · rw [Function.comp_apply, hg, Set.indicator_of_notMem hx,
        Set.indicator_of_notMem fun h => hx ((hA x).2 h)]
  have hgi : Integrable g μ := (integrable_const (1 : ℂ)).indicator hAm
  have hint : ∫ y, g y ∂μ = (μ.real A : ℂ) := by
    rw [hg, integral_indicator_const _ hAm, Complex.real_smul, mul_one]
  -- The Birkhoff averages of `g` equal `g` from `n = 1` on, so `g = μ(A)` almost everywhere.
  have hae : ∀ᵐ x ∂μ, g x = (μ.real A : ℂ) := by
    filter_upwards [h g hgi] with x hx
    have hconst : Tendsto (fun n : ℕ => birkhoffAverage ℂ T g n x) atTop (𝓝 (g x)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact (birkhoffAverage_apply_of_comp_eq ℂ hgT (Nat.cast_ne_zero.2 (by omega)) x).symm
    rw [← hint]
    exact tendsto_nhds_unique hconst hx
  by_cases h0 : μ A = 0
  · exact Or.inl h0
  · right
    obtain ⟨x, hxA, hx⟩ := ((frequently_ae_mem_iff.2 h0).and_eventually hae).exists
    rw [hg, Set.indicator_of_mem hxA] at hx
    have hreal : μ.real A = 1 := by exact_mod_cast hx.symm
    rwa [measureReal_def, ENNReal.toReal_eq_one_iff] at hreal

/-- **Ergodicity up to null sets from the almost-sure convergence of all Birkhoff averages.** Let
$(X, \mathcal{B}, \mu)$ be a probability space and $T : X \to X$ a measurable map that preserves
$\mu$. Suppose that for every $\mu$-integrable function $f : X \to \mathbb{C}$ and for
$\mu$-almost every $x \in X$, the averages $\frac{1}{n} \sum_{k=0}^{n-1} f(T^k x)$ tend to
$\int_X f \, d\mu$ as $n \to \infty$. Then $T$ is ergodic in the following sense: every set
$A \subseteq X$ that is measurable up to a $\mu$-null set and satisfies $T^{-1}A = A$ up to a
$\mu$-null set has $\mu(A) = 0$ or $\mu(A) = 1$.

Source: derived here, from [F. Paulin, *Introduction à la théorie ergodique et aux systèmes
dynamiques topologiques et différentiables* (exercise E.13, assertions (1) and (7), p. 66;
solution of (7) ⇒ (1), p. 72)][paulin2026ergodic], which states the implication for the sets
$A \in \mathcal{B}$ with $T^{-1}A = A$. -/
theorem ergodic_of_ae_tendsto_birkhoffAverage [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ)
    (h : ∀ f : α → ℂ, Integrable f μ →
      ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => birkhoffAverage ℂ T f n x) atTop (𝓝 (∫ y, f y ∂μ))) :
    Ergodic T μ := by
  refine StatMech.ErgodicStructure.ergodic_iff_invariantsTrivial.2 ⟨hT, fun A hA => ?_⟩
  obtain ⟨hAm, hAT⟩ := MeasurableSpace.measurableSet_invariants.1 hA
  exact measure_eq_zero_or_one_of_ae_tendsto_birkhoffAverage h A hAm
    (isInvariantSet_iff_preimage_eq.2 hAT)

end MathlibExt.Dynamics.Ergodic

end
