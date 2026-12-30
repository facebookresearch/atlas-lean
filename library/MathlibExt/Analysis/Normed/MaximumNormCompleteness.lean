/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# Completeness of continuous functions in the maximum norm

For all real numbers $a$ and $b$, the space of continuous complex-valued functions on the
interval $[a, b]$ with the supremum norm is complete: every sequence in it that is Cauchy for this
norm converges in this norm to a continuous function on $[a, b]$.
-/

public section

open Filter Topology

namespace MetaMathlibExt

/-- **Completeness of continuous functions in the maximum norm.** For real numbers $a$ and $b$,
let $I = [a, b]$ and let $C(I)$ be the space of continuous functions $I \to \mathbb{C}$ with the
supremum norm $\|f\|_\infty = \sup_{x \in I} |f(x)|$, which is the maximum of $|f|$ on $I$ when
$a \le b$. Then $C(I)$ is complete, that is, a Banach space: every sequence $(f_n)$ in $C(I)$ that
is Cauchy for this norm converges in this norm to some $g \in C(I)$.

The hypothesis $a \le b$ of the source is not needed: for $a > b$ the interval is empty and $C(I)$
has a single element.

This is `ContinuousMap.instCompleteSpaceOfCompactlyCoherentSpace` specialized to the compact
interval $I$ and the complete space $\mathbb{C}$, together with `cauchySeq_tendsto_of_complete`
for the sequence form.

Source: [G. Teschl, *Mathematical Methods in Quantum Mechanics* (§0.2, p. 14, (0.19), and
pp. 16–17, (0.29)–(0.31) and Theorem 0.18)][teschl2014mathematical] (not read; unverified) -/
theorem completeSpace_continuousMap_Icc (a b : ℝ) :
    CompleteSpace C(Set.Icc a b, ℂ) ∧
      ∀ f : ℕ → C(Set.Icc a b, ℂ), CauchySeq f → ∃ g, Tendsto f atTop (𝓝 g) :=
  ⟨ContinuousMap.instCompleteSpaceOfCompactlyCoherentSpace,
    fun _ hf => cauchySeq_tendsto_of_complete hf⟩

end MetaMathlibExt
