/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.Kernel.Defs
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.GiryMonad

/-!
# Markov dilations and the convex order

On a nonempty compact convex set $K \subset \mathbb{R}^k$, a Markov dilation is a Markov kernel on
$K$ whose measure at every point has that point as barycenter, a probability measure is a dilation
of another when it is the image of the other under a Markov dilation, and the convex order compares
probability measures through their integrals of continuous convex functions. The convex order is
the reversed order of integrals of continuous concave functions, and it forces equal barycenters.

## Main definitions and results

* `dilationNotions`: Markov dilations, dilations and the convex order on `K`.
* `convexOrderGE_iff_and_integral_eq`: the concave form of the convex order, and equal
  barycenters.

See also `Choquet.ChoquetLE` in PhyslibAlpha, the same order on a compact convex set, and
`Choquet.ChoquetLE.isRepresentingMeasure`, its counterpart of equal barycenters; `MathlibExt`
cannot import it, so no bridge is stated here.

## References

* P. Cartier, J. M. G. Fell and P.-A. Meyer, *Comparaison des mesures portées par un ensemble
  convexe compact*, Bull. Soc. Math. France 92 (1964), 435–445.
* V. Strassen, *The existence of probability measures with given marginals*, Ann. Math. Statist.
  36 (1965), 423–439 (not read).
* E. Torgersen, *Comparison of Statistical Experiments*, Cambridge University Press (1991)
  (not read).
* R. R. Phelps, *Lectures on Choquet's Theorem*, 2nd ed., Lecture Notes in Mathematics 1757,
  Springer (2001) (not read).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace MathlibExt.Probability.MarkovDilation

variable {k : ℕ}

-- Three notions for Borel probability measures on a set `K` of `EuclideanSpace ℝ (Fin k)`:
-- Markov dilations, dilations and the convex order. The record constrains nothing;
-- `dilationNotions` defines its entries. It is left without a docstring on purpose, so that
-- `dilationNotions` is the one documented definition of the notions.
@[nolint docBlame]
structure DilationNotions (K : Set (EuclideanSpace ℝ (Fin k))) where
  /-- `IsMarkovDilation D`: the kernel `D` on `K` is a Markov dilation. -/
  IsMarkovDilation : Kernel K K → Prop
  /-- `IsDilationOf μ ν`: the probability measure `μ` on `K` is a dilation of `ν`. -/
  IsDilationOf : ProbabilityMeasure K → ProbabilityMeasure K → Prop
  /-- `ConvexOrderGE μ ν`: the probability measure `μ` on `K` dominates `ν` in the convex
  order. -/
  ConvexOrderGE : ProbabilityMeasure K → ProbabilityMeasure K → Prop

/-- **Markov dilation and concave-functional ordering.** Let $k \ge 1$, and let
$K \subset \mathbb{R}^k$ be a nonempty compact convex set with its Borel $\sigma$-algebra. For
Borel probability measures $\mu$ and $\nu$ on $K$:

1. a Markov dilation on $K$ is a Markov kernel $D$ on $K$ such that the probability measure
   $D(z, \cdot)$ has barycenter $z$ at every $z \in K$, that is,
   $\int_K w \, D(z, dw) = z$;
2. $\mu$ is a dilation of $\nu$ if $\mu = D\nu$ for a Markov dilation $D$ on $K$, that is,
   $\mu(B) = \int_K D(z, B) \, \nu(dz)$ for every Borel set $B \subseteq K$;
3. $\mu$ dominates $\nu$ in the convex order, written $\mu \succeq_{\mathrm{cx}} \nu$, if
   $\int_K \phi \, d\mu \ge \int_K \phi \, d\nu$ for every continuous convex function
   $\phi \colon K \to \mathbb{R}$.

Compactness of $K$ makes every integral above finite; the conditions $k \ge 1$ and that $K$ is
nonempty and convex belong to the setting of the definition and are not used by it.

Source: P. Cartier, J. M. G. Fell and P.-A. Meyer, *Comparaison des mesures portées par un
ensemble convexe compact*, Bull. Soc. Math. France 92 (1964), 435–445, in the publisher's
posting on Numdam, the version read: barycenters in Section 1 (p. 437), the order by continuous
convex functions in Theorem 1 (p. 437) and Section 3 (p. 441), and dilations in Section 4
(p. 442); these are stated there for positive Radon measures on a compact convex subset of a
locally convex space, metrizable in Section 4, with the dilated measure written $\nu = T\mu$
and the order written $\mu \prec \nu$. -/
noncomputable def dilationNotions (K : Set (EuclideanSpace ℝ (Fin k))) (_hk : 1 ≤ k)
    (_hK : Convex ℝ K) (_hKc : IsCompact K) (_hKn : K.Nonempty) : DilationNotions K :=
  let markov (D : Kernel K K) : Prop :=
    IsMarkovKernel D ∧ ∀ z : K, ∫ w, (w : EuclideanSpace ℝ (Fin k)) ∂(D z) = z
  { IsMarkovDilation := markov
    IsDilationOf := fun μ ν => ∃ D : Kernel K K, markov D ∧
      (μ : Measure K) = (ν : Measure K).bind D
    ConvexOrderGE := fun μ ν => ∀ φ : EuclideanSpace ℝ (Fin k) → ℝ, ContinuousOn φ K →
      ConvexOn ℝ K φ → ∫ z, φ z ∂(ν : Measure K) ≤ ∫ z, φ z ∂(μ : Measure K) }

/-- **The convex order through concave functions, and its barycenters.** Let $k \ge 1$, let
$K \subset \mathbb{R}^k$ be a nonempty compact convex set, and let $\mu$ and $\nu$ be Borel
probability measures on $K$. Then:

1. $\mu \succeq_{\mathrm{cx}} \nu$, that is, $\int_K \phi \, d\mu \ge \int_K \phi \, d\nu$ for
   every continuous convex function $\phi \colon K \to \mathbb{R}$, holds if and only if
   $\int_K \psi \, d\mu \le \int_K \psi \, d\nu$ for every continuous concave function
   $\psi \colon K \to \mathbb{R}$;
2. if $\mu \succeq_{\mathrm{cx}} \nu$, then $\mu$ and $\nu$ have the same barycenter:
   $\int_K z \, \mu(dz) = \int_K z \, \nu(dz)$.

Source: derived here, for the convex order of P. Cartier, J. M. G. Fell and P.-A. Meyer,
*Comparaison des mesures portées par un ensemble convexe compact*, Bull. Soc. Math. France 92
(1964), 435–445, Theorem 1 (p. 437), which is stated there for positive Radon measures on a
compact convex subset of a locally convex space. -/
theorem convexOrderGE_iff_and_integral_eq (K : Set (EuclideanSpace ℝ (Fin k))) (hk : 1 ≤ k)
    (hK : Convex ℝ K) (hKc : IsCompact K) (hKn : K.Nonempty) (μ ν : ProbabilityMeasure K) :
    ((dilationNotions K hk hK hKc hKn).ConvexOrderGE μ ν ↔
      ∀ ψ : EuclideanSpace ℝ (Fin k) → ℝ, ContinuousOn ψ K → ConcaveOn ℝ K ψ →
        ∫ z, ψ z ∂(μ : Measure K) ≤ ∫ z, ψ z ∂(ν : Measure K)) ∧
    ((dilationNotions K hk hK hKc hKn).ConvexOrderGE μ ν →
      ∫ z, (z : EuclideanSpace ℝ (Fin k)) ∂(μ : Measure K) =
        ∫ z, (z : EuclideanSpace ℝ (Fin k)) ∂(ν : Measure K)) := by
  have hiff : (dilationNotions K hk hK hKc hKn).ConvexOrderGE μ ν ↔
      ∀ ψ : EuclideanSpace ℝ (Fin k) → ℝ, ContinuousOn ψ K → ConcaveOn ℝ K ψ →
        ∫ z, ψ z ∂(μ : Measure K) ≤ ∫ z, ψ z ∂(ν : Measure K) := by
    constructor
    · intro h ψ hψc hψ
      have := h (fun x => -ψ x) hψc.neg hψ.neg
      simp only [integral_neg] at this
      linarith
    · intro h φ hφc hφ
      have := h (fun x => -φ x) hφc.neg hφ.neg
      simp only [integral_neg] at this
      linarith
  refine ⟨hiff, fun h => ?_⟩
  have : CompactSpace K := isCompact_iff_compactSpace.mp hKc
  have hint : ∀ ρ : ProbabilityMeasure K,
      Integrable (fun z : K => (z : EuclideanSpace ℝ (Fin k))) (ρ : Measure K) := fun ρ =>
    continuous_subtype_val.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  -- Every continuous linear functional has the same integral under both measures.
  have hlin : ∀ ℓ : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ,
      ∫ z, ℓ z ∂(μ : Measure K) = ∫ z, ℓ z ∂(ν : Measure K) := by
    intro ℓ
    have h1 := h ℓ ℓ.continuous.continuousOn ((ℓ : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] ℝ).convexOn hK)
    have h2 := (hiff.1 h) ℓ ℓ.continuous.continuousOn
      ((ℓ : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] ℝ).concaveOn hK)
    exact le_antisymm h2 h1
  ext i
  have hi := hlin (EuclideanSpace.proj i)
  rwa [(EuclideanSpace.proj i).integral_comp_comm (hint μ),
    (EuclideanSpace.proj i).integral_comp_comm (hint ν)] at hi

end MathlibExt.Probability.MarkovDilation
