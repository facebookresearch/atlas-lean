/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Kernel.Composition.CompProd

/-!
# Adaptive data analysis: the transcript of an interaction

An analyst and a mechanism interact for `k` rounds. The mechanism holds data `x : D`. In round
`j` the analyst chooses a query `q_j : Q` from the transcript `((q_i, a_i))_{i < j}` of the earlier
rounds, and the mechanism answers `a_j : R` from `x`, that transcript and `q_j`. Randomized
analysts and mechanisms are families of kernels, and the law of the transcript of `k` rounds is a
kernel from the data to `Fin k → Q × R`. This models the interaction of Algorithm 1 of Jung,
Ligett, Neel, Roth, Sharifi-Malvajerdi and Shenfeld (arXiv:1909.03577v2, Section 2), whose analyst
is randomized and whose mechanism may be stateful.

* `AdaptiveDataAnalysis.transcript A M k`: the transcript kernel of `k` rounds, by recursion on
  `k` (`transcript_zero`, `transcript_succ`, and `transcript_succ_apply` for its value at `x`, an
  image measure under `measurable_snoc`).
* `AdaptiveDataAnalysis.instIsMarkovKernelTranscript`: for Markov kernels `A j` and `M j`, the
  transcript kernel is a Markov kernel.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace Cslib.Crypto.Privacy.AdaptiveDataAnalysis

variable {D Q R : Type*} [MeasurableSpace D] [MeasurableSpace Q] [MeasurableSpace R]

/-- **Transcript of an adaptive interaction.** Let $D$, $Q$ and $R$ be measurable spaces of data,
queries and answers. For each round $j$, let a kernel $A_j$ (the analyst) choose the query of
round $j$ from the transcript $h \in (Q \times R)^j$ of the earlier rounds, and let a kernel $M_j$
(the mechanism) answer it from the data $x \in D$, the transcript $h$ and the query. The
transcript kernel of $k$ rounds, a kernel from $D$ to $(Q \times R)^k$, is defined by recursion on
the number of rounds: after $0$ rounds it sends every $x$ to the Dirac mass at the empty
transcript, and after $j + 1$ rounds it is the image of the composition-product of the transcript
kernel of $j$ rounds with the kernel that draws $q$ from $A_j(h)$, ignoring the data, and then $a$
from $M_j(x, h, q)$, under the map appending the pair $(q, a)$ to $h$ as its last round. For
Markov kernels, the transcript kernel of $j + 1$ rounds at $x$ is thus the law of $h$ extended by
$(q, a)$, for $h$ drawn from the transcript kernel of $j$ rounds at $x$, $q \sim A_j(h)$ and
$a \sim M_j(x, h, q)$.

Source: C. Jung, K. Ligett, S. Neel, A. Roth, S. Sharifi-Malvajerdi, M. Shenfeld, "A New Analysis
of Differential Privacy's Generalization Guarantees", ITCS (2020), arXiv:1909.03577v2, Section 2,
Algorithm 1. -/
noncomputable def transcript (A : (j : ℕ) → Kernel (Fin j → Q × R) Q)
    (M : (j : ℕ) → Kernel ((D × (Fin j → Q × R)) × Q) R) :
    (k : ℕ) → Kernel D (Fin k → Q × R)
  | 0 => Kernel.const D (Measure.dirac Fin.elim0)
  | j + 1 => (transcript A M j ⊗ₖ (Kernel.prodMkLeft D (A j) ⊗ₖ M j)).map
      fun p ↦ Fin.snoc p.1 p.2

variable (A : (j : ℕ) → Kernel (Fin j → Q × R) Q)
  (M : (j : ℕ) → Kernel ((D × (Fin j → Q × R)) × Q) R)

theorem transcript_zero : transcript A M 0 = Kernel.const D (Measure.dirac Fin.elim0) := rfl

theorem transcript_succ (j : ℕ) :
    transcript A M (j + 1) = (transcript A M j ⊗ₖ (Kernel.prodMkLeft D (A j) ⊗ₖ M j)).map
      fun p ↦ Fin.snoc p.1 p.2 := rfl

-- Appending a round to a transcript is measurable.
theorem measurable_snoc (j : ℕ) :
    Measurable fun p : (Fin j → Q × R) × (Q × R) ↦ (Fin.snoc p.1 p.2 : Fin (j + 1) → Q × R) := by
  refine measurable_pi_iff.2 fun i ↦ ?_
  induction i using Fin.lastCases with
  | last => simpa using measurable_snd
  | cast i =>
    simp only [Fin.snoc_castSucc]
    exact (measurable_pi_apply i).comp measurable_fst

theorem transcript_succ_apply (j : ℕ) (x : D) :
    transcript A M (j + 1) x =
      ((transcript A M j ⊗ₖ (Kernel.prodMkLeft D (A j) ⊗ₖ M j)) x).map
        fun p ↦ Fin.snoc p.1 p.2 :=
  Kernel.map_apply _ (measurable_snoc j) x

-- For Markov kernels `A j` and `M j`, the transcript kernel of every number of rounds is a
-- Markov kernel.
instance instIsMarkovKernelTranscript [∀ j, IsMarkovKernel (A j)] [∀ j, IsMarkovKernel (M j)]
    (k : ℕ) : IsMarkovKernel (transcript A M k) := by
  induction k with
  | zero => rw [transcript_zero]; infer_instance
  | succ j ih => rw [transcript_succ]; exact Kernel.IsMarkovKernel.map _ (measurable_snoc j)

end Cslib.Crypto.Privacy.AdaptiveDataAnalysis
