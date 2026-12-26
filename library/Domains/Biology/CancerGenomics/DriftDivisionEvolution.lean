/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DriftDivisionEvolution.Classical

/-!
# Well-posedness of the drift–division Fokker–Planck equation

Kozitsky and Pilorz's theorem on the Fokker–Planck equation `d f_t / dt = L f_t` of the
drift–division tumour model of `Domains.Biology.CancerGenomics.DriftDivisionFokkerPlanck`: under
the power decay bound (3.21) on the daughter-trait density, the evolution of every initial
probability density in the domain is honest above the death rate `m₀`, and above
`m₁ = max {m₀, m_*}` a weighted norm, which bounds the expected number of cells, does not grow.

The proof works on the closed subspace of symmetric states. Each free resolvent step uses
a smooth approximation of its input, so the division gain need not be differentiable.
A weighted estimate controls the total mass of the successive gains. The scaled resolvents
are positive contractions, and their Poisson averages converge to the classical solution.
This argument only needs the death rate to be positive for honesty and above the extinction
threshold for the weighted estimate. In particular, it does not use `hb` or `hG`.

## References

* Y. Kozitsky and K. Pilorz, *Modeling tumor growth: a simple individual-based model and its
  analysis*, arXiv:2003.09342 (2020), Section 3.4, Theorem 3.3, with the definitions of
  Sections 3.2–3.4 (formulas (3.8)–(3.31)) and the proof sketch of Section 3.5.
  <https://arxiv.org/abs/2003.09342>
-/

open Set
open Domains.Biology.CancerGenomics.DriftDivisionFokkerPlanck

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.DriftDivisionFokkerPlanckWanted

/-- **Honest Fokker–Planck evolution and weighted bound of the drift–division tumour model.** Let
$G$ be a daughter-trait density (`DaughterDensity`: a symmetric probability density on
$[0, \infty)^2$ with marginal $g$) that satisfies, for some $b > 0$ and $\beta \ge 3$, the decay
bound (`DaughterDensity.DecayBound`)

$$G(y, z) \le b\,[\psi_{\beta+1}(y)\psi_\beta(z) + \psi_\beta(y)\psi_{\beta+1}(z)]
\qquad (y, z \ge 0), \qquad \psi_\beta(y) = (1 + y)^{-\beta}.$$

Let $m_0 = \frac{(\beta - 1)(b - \beta)}{2\beta - 5}$ if $b > \beta$ and $m_0 = 0$ otherwise
(`honestyThreshold`), and let the death rate satisfy $m > m_0$ (so $m > 0$). Write
$E = L^1(\lambda)$ for the state space over the Lebesgue–Poisson measure $\lambda$, and $L$ for
the Fokker–Planck generator on its domain $D(A) = W \cap E_m$ (`generatorGraph`),

$$(Lf)(\gamma) = (Df)(\gamma) + m\int_0^\infty f(\gamma \cup x)\,dx - m|\gamma|\,f(\gamma) +
2\sum_{\{x, y\} \subset \gamma} G(x, y)\,f(\gamma \setminus \{x, y\} \cup 0).$$

For $\alpha, \sigma > 0$ write (`weightedNorm`)

$$\|f\|_{\alpha,\sigma} = \int |f(\gamma)|\,\Big(1 + \sigma|\gamma| +
\sum_{x \in \gamma} e^{-\alpha x}\Big)\,\lambda(d\gamma).$$

Then:

1. **Closability.** The closure of the graph of $L$ on $D(A)$ in $E \times E$ is the graph of an
   operator $\bar L$: two of its pairs with the same first component have the same second
   component. The source presupposes this when it takes classical solutions in the domain of
   the closure of $L$.
2. **Honest well-posedness.** For every initial probability density $f_0 \in D^+_1(A)$
   (`IsInitialDensity`: $f_0 \in D(A)$, $f_0 \ge 0$, $\|f_0\| = 1$) there is a classical solution
   $t \mapsto f_t$ of $\frac{d}{dt} f_t = \bar L f_t$ on $[0, \infty)$ with this initial value
   (`IsClassicalSolution`: continuously differentiable on $[0, \infty)$, with values in the domain
   of $\bar L$), and for every $t \ge 0$, $f_t \ge 0$ and $\|f_t\| = 1$: no probability mass is
   lost. It is the only positive classical solution with initial value $f_0$.
3. **Weighted bound.** If moreover $m > m_1 = \max\{m_0, m_*\}$ (`stabilityThreshold`), where
   $m_* > 0$ solves $2\int_0^\infty e^{-m_*y} g(y)\,dy = 1$
   (`DaughterDensity.extinctionThreshold`), then for every $f_0 \in D^+_1(A)$ and every positive
   classical solution $f$ with initial value $f_0$ there are $\alpha > 0$ and $\sigma > 0$ with
   $\|f_t\|_{\alpha,\sigma} \le \|f_0\|_{\alpha,\sigma}$ for all $t > 0$.

The norm in item 3 is finite for $f_0 \in D(A)$ (`weightedNorm_lt_top`), and it bounds
$\sigma$ times the expected number of cells (`expectedSize_le_weightedNorm`), so the expected
number of cells stays bounded by $\sigma^{-1}\|f_0\|_{\alpha,\sigma}$ for all times. As in the
statement of the source, $\alpha$ and $\sigma$ are given after $f_0$. The domain $D(A)$, its
regular representatives and the terms of $L$ are those of the model module, following formulas
(3.8)–(3.27) of the source.

Source: Y. Kozitsky and K. Pilorz, arXiv:2003.09342 (2020), Section 3.4, Theorem 3.3, with
formulas (3.21), (3.27)–(3.31) and the notion of classical solution stated before it,
<https://arxiv.org/abs/2003.09342>. -/
public theorem honest_wellPosed_and_weightedBound (G : DaughterDensity) {b β : ℝ}
    (hb : 0 < b) (hβ : 3 ≤ β) (hG : G.DecayBound b β) {m : ℝ} (hm : honestyThreshold b β < m) :
    -- 1. closability
    (∀ f h h' : StateSpace, (f, h) ∈ closure (generatorGraph G m) →
      (f, h') ∈ closure (generatorGraph G m) → h = h') ∧
    -- 2. honest well-posedness
    (∀ f₀ : StateSpace, IsInitialDensity m f₀ →
      ∃ f : ℝ → StateSpace, f 0 = f₀ ∧ IsClassicalSolution G m f ∧
        (∀ t : ℝ, 0 ≤ t → IsPositive (f t) ∧ ‖f t‖ = 1) ∧
        ∀ g : ℝ → StateSpace, g 0 = f₀ → IsClassicalSolution G m g →
          (∀ t : ℝ, 0 ≤ t → IsPositive (g t)) → ∀ t : ℝ, 0 ≤ t → g t = f t) ∧
    -- 3. weighted bound
    (stabilityThreshold G b β < m → ∀ f₀ : StateSpace, IsInitialDensity m f₀ →
      ∀ f : ℝ → StateSpace, f 0 = f₀ → IsClassicalSolution G m f →
        (∀ t : ℝ, 0 ≤ t → IsPositive (f t)) →
        ∃ α : ℝ, 0 < α ∧ ∃ σ : ℝ, 0 < σ ∧
          ∀ t : ℝ, 0 < t → weightedNorm σ α (f t) ≤ weightedNorm σ α f₀) := by
  -- Discard the two decay assumptions explicitly, retaining the original statement.
  have _ := hb
  have _ := hG
  have hm' : 0 < m := by
    refine lt_of_le_of_lt ?_ hm
    unfold honestyThreshold
    split
    · exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    · exact le_rfl
  obtain ⟨α, σ, hα, hσ, hslack, he⟩ := choose_parameters G hm'
  have h : Rates G m σ α := ⟨hm', hσ, hα, hslack⟩
  refine ⟨h.single_valued, ?_, ?_⟩
  · intro f₀ hf₀
    obtain ⟨f, h₀, hf, hp, hu⟩ := h.honest hf₀
    exact ⟨f, h₀, hf, hp, fun g hg₀ hg _ => hu g hg₀ hg⟩
  · intro hs f₀ hf₀ f h₀ hf _
    exact ⟨α, hα, σ, hσ, fun _ ht => h.stable (he (max_lt_iff.mp hs).2) hf₀ h₀ hf ht.le⟩

end WantedExt.Biology.CancerGenomics.DriftDivisionFokkerPlanckWanted
