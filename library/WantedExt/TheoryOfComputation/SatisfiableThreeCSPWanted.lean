/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.CSP.BasicSDP
public import CSLibExt.Complexity.CSP.DictatorshipTest
public import CSLibExt.Complexity.CSP.LinearEmbedding

/-!
# Bhangale–Khot–Minzer: satisfiable 3-CSPs and the role of linear structure

Two results of Bhangale, Khot and Minzer on sets of triples that admit no linear embedding and are
semirich (`Cslib.Complexity.CSP.AdmitsLinearEmbedding`, `Cslib.Complexity.CSP.IsSemirich`):

* `Cslib.Complexity.CSP.exists_correlation_le_of_noiseStab_le`, the analytic lemma: for a
  distribution $\mu$ on triples with these properties, $\mathbb{E}_{\mu^{\otimes n}}[f g h]$ is
  small when one of $f$, $g$, $h$ has small noise stability;
* `Cslib.Complexity.CSP.exists_dictatorshipTest_of_integralityGap`: a $(1, s)$ integrality gap for
  the basic SDP relaxation of $P$-CSP, with an optimal solution whose local distributions have
  such supports, gives dictatorship tests for $P$ with perfect completeness and soundness
  $s + \varepsilon$ for every $\varepsilon > 0$.

## References

* A. Bhangale, S. Khot, D. Minzer, "On approximability of satisfiable k-CSPs: I",
  computational complexity 34 (2025), article 8 (the open-access version read).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Complexity.CSP

universe u

/-- **Bhangale–Khot–Minzer analytic lemma.** For every $m \in \mathbb{N}$ and all reals
$\varepsilon > 0$ and $\alpha > 0$ there are $\xi \in (0, 1]$ and $\delta > 0$ with the following
property. Let $A$, $B$ and $C$ be finite types with at most $m$ elements each, and let $\mu$ be a
probability distribution on $A \times B \times C$ such that every triple of positive probability
has probability at least $\alpha$, the three marginals of $\mu$ have full support, and the support
of $\mu$ is semirich and admits no linear embedding (as defined for sets of triples). Let
$n \in \mathbb{N}$ and let $f : A^n \to [-1, 1]$, $g : B^n \to [-1, 1]$ and
$h : C^n \to [-1, 1]$. If $\mathrm{Stab}_{1-\xi}(f) \le \delta$ or
$\mathrm{Stab}_{1-\xi}(g) \le \delta$ or $\mathrm{Stab}_{1-\xi}(h) \le \delta$, each noise
stability on a finite product space taken with respect to the corresponding marginal of $\mu$,
then
$\mathbb{E}[f(x) \, g(y) \, h(z)] \le \varepsilon$, where the triples $(x_i, y_i, z_i)$, $i < n$,
are independent with law $\mu$. The bound $\xi \le 1$ makes $1 - \xi$ a noise parameter in
$[0, 1]$.

Source: A. Bhangale, S. Khot, D. Minzer, "On approximability of satisfiable k-CSPs: I",
computational complexity 34 (2025), article 8, read in that open-access version:
Lemma 2.6. -/
public theorem_wanted exists_correlation_le_of_noiseStab_le (m : ℕ) (ε α : ℝ) (hε : 0 < ε)
    (hα : 0 < α) :
    ∃ ξ : unitInterval, 0 < (ξ : ℝ) ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ (A B C : Type u) [Fintype A] [Fintype B] [Fintype C],
        Fintype.card A ≤ m → Fintype.card B ≤ m → Fintype.card C ≤ m →
        ∀ μ : PMF (A × B × C), (∀ t ∈ μ.support, α ≤ (μ t).toReal) →
          (μ.map Prod.fst).support = Set.univ →
          (μ.map fun t ↦ t.2.1).support = Set.univ →
          (μ.map fun t ↦ t.2.2).support = Set.univ →
          IsSemirich μ.support → ¬AdmitsLinearEmbedding μ.support →
          ∀ (n : ℕ) (f : (Fin n → A) → ℝ) (g : (Fin n → B) → ℝ) (h : (Fin n → C) → ℝ),
            (∀ x, f x ∈ Set.Icc (-1) 1) → (∀ y, g y ∈ Set.Icc (-1) 1) →
            (∀ z, h z ∈ Set.Icc (-1) 1) →
            ((μ.map Prod.fst).noiseStab (unitInterval.symm ξ) f ≤ δ ∨
              (μ.map fun t ↦ t.2.1).noiseStab (unitInterval.symm ξ) g ≤ δ ∨
              (μ.map fun t ↦ t.2.2).noiseStab (unitInterval.symm ξ) h ≤ δ) →
            ∑ t : Fin n → A × B × C, (μ.iidTuple n t).toReal *
              (f (fun i ↦ (t i).1) * g (fun i ↦ (t i).2.1) * h (fun i ↦ (t i).2.2)) ≤ ε

/-- **Bhangale–Khot–Minzer dictatorship test from an integrality gap.** Let $q \ge 1$ and let
$P \subseteq [q]^3$ be a predicate whose set of triples $\{(y_0, y_1, y_2) : y \in P\}$ admits no
linear embedding and is semirich. Let $I$ be an instance of $P$-CSP (an instance of a generalized
CSP with payoff functions whose only payoff is the indicator of $P$) on a finite set $V$ of
variables, each of whose constraints of positive probability is applied to three distinct
variables, and whose optimum is at most $s$. Let $(b, b_0, \mu)$, with vectors in a real inner
product space, be a feasible solution of the basic SDP relaxation of $I$ with objective $1$, such
that for every constraint $c$ of positive probability the support of the local distribution $\mu_c$,
as the set of triples $\{(y_0, y_1, y_2) : \mu_c(y) > 0\}$, is semirich and admits no linear
embedding. Then for every $\varepsilon > 0$ there is a dictatorship test for $P$ with perfect
completeness and soundness $s + \varepsilon$.

Source claims: The source offers such a test as a route to hardness on satisfiable instances
(Section 1, p. 5, and Section 1.1, p. 9). It cites the Rich 2-to-1 Games Conjecture from Braverman,
Khot and Minzer (ITCS 2021), which, unlike the Unique Games Conjecture, costs nothing in
completeness (Section 1, p. 5), and it says that this conjecture together with a test of this kind
whose soundness is $\alpha$ makes it NP-hard to approximate $P$-CSP within $\alpha$ on satisfiable
instances (Section 1.1, p. 9). It leaves that application without a detailed treatment (Section 1,
p. 7). All these locators are in A. Bhangale, S. Khot, D. Minzer, *On approximability of satisfiable
k-CSPs: I*, computational complexity 34 (2025), article 8, read in that open-access version.

Source: A. Bhangale, S. Khot, D. Minzer, "On approximability of satisfiable k-CSPs: I",
computational complexity 34 (2025), article 8, read in that open-access version:
Theorem 1.1. -/
public theorem_wanted exists_dictatorshipTest_of_integralityGap {q : ℕ} [NeZero q]
    (P : Set (Fin 3 → Fin q))
    (hPlin : ¬AdmitsLinearEmbedding {t : Fin q × Fin q × Fin q | ![t.1, t.2.1, t.2.2] ∈ P})
    (hPrich : IsSemirich {t : Fin q × Fin q × Fin q | ![t.1, t.2.1, t.2.2] ∈ P})
    {V : Type*} [Fintype V] (I : PayoffInstance V (predicatePayoff P))
    (hdistinct : ∀ c ∈ I.constraints.support, Function.Injective c.2) (s : ℝ)
    (hopt : I.optimum ≤ s) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : V → Fin q → E) (b₀ : E) (μ : Unit × (Fin 3 → V) → PMF (Fin 3 → Fin q))
    (hsdp : I.IsBasicSDPSolution b b₀ μ) (hobj : I.sdpObjective μ = 1)
    (hloc : ∀ c ∈ I.constraints.support,
      IsSemirich {t : Fin q × Fin q × Fin q | ![t.1, t.2.1, t.2.2] ∈ (μ c).support} ∧
        ¬AdmitsLinearEmbedding {t : Fin q × Fin q × Fin q | ![t.1, t.2.1, t.2.2] ∈ (μ c).support})
    (ε : ℝ) (hε : 0 < ε) :
    ∃ T : DictatorshipTest (Fin q) 3, T.HasPerfectCompleteness P ∧ T.HasSoundness P (s + ε)

end Cslib.Complexity.CSP
