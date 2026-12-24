/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.FellerGenealogy
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Genealogies of time-inhomogeneous Bienaymé–Galton–Watson processes

In a Bienaymé–Galton–Watson process in varying environment started from one individual, every
individual of generation `d` has, independently of all others, a random number of children with
law `g (d + 1)`. `bgwTree g n` is the law of its genealogy up to generation `n`, as a one-root
ordered forest `CutForest` of `MathlibExt.Probability.FellerGenealogy`: the children of every
individual are listed in order, and the individuals of generation `d` are the lineages at cut
`d` (`CutForest.width`). The children of one individual are independent genealogies placed side
by side, `forestPower` of `MathlibExt.Probability.FellerGenealogy`.

`stepComp f n` is the composition `f n ∘ ⋯ ∘ f 1` of a sequence of functions.

## Main definitions

* `stepComp f n`: the composition `f n ∘ ⋯ ∘ f 1`.
* `bgwTree g n`: the law of the genealogy up to generation `n`.

## Main results

* `isProbabilityMeasure_bgwTree`: for offspring laws that are probability measures, the
  genealogy has a probability law.

## References

* [N. Grosjean and T. Huillet, *On a coalescence process and its branching genealogy*
  (Section 2.2)][grosjean2017coalescence]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace MathlibExt.Probability.InhomogeneousGaltonWatsonTree

open MathlibExt.Probability.FellerGenealogy

/-- **Composition in the order of the steps.** For functions $f_1, f_2, \dots$ from a type to
itself, `stepComp f n` is the composition $f_n \circ f_{n-1} \circ \dots \circ f_1$, and the
identity for $n = 0$.

Source: derived here. -/
def stepComp {α : Type*} (f : ℕ → α → α) : ℕ → α → α
  | 0 => fun z => z
  | n + 1 => fun z => f (n + 1) (stepComp f n z)

/-- **Genealogy of a time-inhomogeneous Bienaymé–Galton–Watson process.** Let
$g_1, g_2, \dots$ be laws on $\mathbb N$. In the Bienaymé–Galton–Watson process in varying
environment started from one individual, every individual of generation $d$ has, independently
of all others, a random number of children with law $g_{d+1}$. `bgwTree g n` is the law of its
genealogy up to generation $n$, as an ordered forest with one root (`CutForest`): the root is
the initial individual, the children of every individual of generation $d < n$ are listed in
order, and the individuals of generation $d$ are the lineages at cut $d$. For measures $g_d$
that are not probability measures the same recursion defines a measure.

Source: [N. Grosjean and T. Huillet, *On a coalescence process and its branching genealogy*
(Section 2.2, the process introduced before Eq. (4))][grosjean2017coalescence]; the law of its
genealogy as a forest is derived here. -/
noncomputable def bgwTree : (ℕ → Measure ℕ) → ℕ → Measure CutForest
  | _, 0 => .dirac (.cons .nil .nil)
  | g, n + 1 => (g 1).bind fun k =>
      (forestPower (bgwTree (fun d => g (d + 1)) n) k).map fun c => .cons c .nil

/-- **The genealogy has a probability law.** Let $n$ be a natural number and let
$g_1, \dots, g_n$ be probability measures on $\mathbb N$. Then the law `bgwTree g n` of the
genealogy up to generation $n$ of the Bienaymé–Galton–Watson process in varying environment with
offspring laws $g_1, \dots, g_n$ is a probability measure.

Source: derived here. -/
theorem isProbabilityMeasure_bgwTree {g : ℕ → Measure ℕ} {n : ℕ}
    (hg : ∀ d ∈ Finset.Icc 1 n, IsProbabilityMeasure (g d)) :
    IsProbabilityMeasure (bgwTree g n) := by
  induction n generalizing g with
  | zero =>
    change IsProbabilityMeasure (Measure.dirac _)
    infer_instance
  | succ n ih =>
    have h1 : IsProbabilityMeasure (g 1) := hg 1 (by simp)
    have h' : IsProbabilityMeasure (bgwTree (fun d => g (d + 1)) n) :=
      ih fun d hd => hg (d + 1) (by simp only [Finset.mem_Icc] at hd ⊢; omega)
    refine isProbabilityMeasure_bind (measurable_of_countable _).aemeasurable
      (ae_of_all _ fun k => ?_)
    have := isProbabilityMeasure_forestPower (bgwTree (fun d => g (d + 1)) n) k
    exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).2
      inferInstance

end MathlibExt.Probability.InhomogeneousGaltonWatsonTree
