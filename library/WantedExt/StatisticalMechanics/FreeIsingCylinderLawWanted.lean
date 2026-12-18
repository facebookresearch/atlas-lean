/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from the following file in `openai/math`, at revision
3344da59991ed94f9ba711217b29c1d760badfa6:

* `lean/ComparatorChallenges/FreeIsing.lean`, lines 11–86:
  the word-tree model, relabelling action, free cylinder weights and factor-of-IID condition.

Authors: OpenAI (project attribution). No separate copyright holder is named in the source.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.List.Chain
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.ProductMeasure
public import MathlibExt.Probability.Percolation.LabelledBondPercolation
public import PhyslibExt.CondensedMatter.IsingModel.GKS

@[expose] public section

namespace MathlibExt.StatisticalMechanics.FreeIsingCylinderLawWanted

open MeasureTheory
open scoped BigOperators unitInterval

/-- Finite words with no consecutive equal letters. -/
abbrev Vertex (d : ℕ) := {w : List (Fin d) // w.IsChain (· ≠ ·)}

/-- The empty-word root of the word representation. -/
def root (d : ℕ) : Vertex d := ⟨[], by simp⟩

/-- An allowed one-letter extension; both endpoints are already reduced words. -/
def IsExtension (d : ℕ) (v w : Vertex d) : Prop :=
  ∃ a : Fin d, w.val = v.val ++ [a]

/-- The regular tree, with edges between words and their one-letter extensions. -/
def tree (d : ℕ) : SimpleGraph (Vertex d) :=
  SimpleGraph.fromRel (IsExtension d)

/-- All graph automorphisms, including those that move the empty-word root. -/
abbrev Automorphism (d : ℕ) := tree d ≃g tree d

abbrev SpinConfiguration (d : ℕ) := Vertex d → Bool
abbrev Labels (d : ℕ) := Vertex d → I

/-- For a tree automorphism $g$ and a configuration $x$, the reindexed configuration takes the
value $x(g^{-1}(v))$ at vertex $v$. -/
def reindex (d : ℕ) {α : Type*} (g : Automorphism d) (x : Vertex d → α) :
    Vertex d → α :=
  fun v => x (g.symm v)

/-- A factor map is measurable and equivariant almost everywhere for each fixed automorphism. -/
def IsIIDFactorMap (d : ℕ) (f : Labels d → SpinConfiguration d) : Prop :=
  Measurable f ∧ ∀ g : Automorphism d,
    ∀ᵐ x ∂MathlibExt.Probability.LabelledBondPercolation.uniformLabelLaw (Vertex d),
      f (reindex d g x) = reindex d g (f x)

/-- The induced edges, each oriented from its shorter word to its extension and counted once. -/
noncomputable def inducedEdges (d : ℕ) (S : Finset (Vertex d)) : Finset (↥S × ↥S) := by
  classical
  exact Finset.univ.filter (fun e => IsExtension d e.1.val e.2.val)

/-- Prescribing spins only on the finite vertex set `S`. -/
def cylinder (d : ℕ) (S : Finset (Vertex d)) (η : ↥S → Bool) :
    Set (SpinConfiguration d) :=
  {config | ∀ v : ↥S, config v.val = η v}

/-- A measure $\mu$ satisfies the free Ising cylinder law at $\beta$ if, for every nonempty
finite vertex set $S$ whose induced graph is connected and every spin assignment $\eta$ on $S$,
the mass of configurations agreeing with $\eta$ on $S$ is
$\tfrac12\prod_{\{v,w\}\in E(S)}\bigl((1+\tanh(\beta)\,\eta_v\eta_w)/2\bigr)$. The product
counts each induced edge once; the spin values are $+1$ for true and $-1$ for false. -/
def HasFreeIsingCylinderLaw (d : ℕ) (β : ℝ) (μ : Measure (SpinConfiguration d)) : Prop :=
  ∀ (S : Finset (Vertex d)) (η : ↥S → Bool), S.Nonempty →
    ((tree d).induce (↑S : Set (Vertex d))).Connected →
    μ (cylinder d S η) = ENNReal.ofReal
      ((1 / 2 : ℝ) * ∏ e ∈ inducedEdges d S,
        (1 + Real.tanh β * StatMech.Ising.spinB (η e.1) * StatMech.Ising.spinB (η e.2)) / 2)

/-- The free Ising law on the word model of the `d`-regular tree at `θ = tanh β` is a
probability measure with cylinder probabilities
`(1/2) ∏ {v,w} (1 + tanh β * η_v * η_w)/2` for every nonempty finite connected
vertex set and every spin assignment. Each induced unordered edge occurs once.

The refinement gives the factor-of-IID definition for this law: a measurable map from
independent uniform `[0,1]` vertex labels, equivariant almost everywhere for each fixed
member of the full automorphism group, realizes the law exactly when its output has
these cylinder probabilities. Thus existence of a factor means existence of such a map;
no common exceptional set over all automorphisms is required.

Source: the ATLAS page *The free Ising cylinder law on a regular tree* and
[FreeIsing.lean, lines 11–86](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/FreeIsing.lean#L11-L86).
-/
public def_wanted freeIsingLaw (d : ℕ) (β : ℝ) :
    {μ : Measure (SpinConfiguration d) //
      IsProbabilityMeasure μ ∧ HasFreeIsingCylinderLaw d β μ ∧
        ∀ f : Labels d → SpinConfiguration d,
          (IsIIDFactorMap d f ∧
            Measure.map f (MathlibExt.Probability.LabelledBondPercolation.uniformLabelLaw
              (Vertex d)) = μ) ↔
            (IsIIDFactorMap d f ∧
              HasFreeIsingCylinderLaw d β (Measure.map f
                (MathlibExt.Probability.LabelledBondPercolation.uniformLabelLaw (Vertex d))))}

end MathlibExt.StatisticalMechanics.FreeIsingCylinderLawWanted
