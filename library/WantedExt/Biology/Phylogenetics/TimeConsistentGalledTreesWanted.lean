/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.Phylogenetics.TemporalLabelling
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import WantedExt.Biology.GalledTreeSackinAiryWanted

/-!
# Counts of time-consistent galled trees

The counting function and the target asymptotics for a fixed positive number of galls.
-/

@[expose] public section

namespace WantedExt.Biology.Phylogenetics.TimeConsistentGalledTrees

open Cslib.Bioinformatics.Phylogenetics WantedExt.Biology.GalledTreeSackinAiryWanted
open Filter Real
open scoped Asymptotics

/-- **Counting time-consistent galled trees.** For natural numbers $n$ and $g$, count rooted
binary networks with $n$ leaves and $g$ reticulations. Each reticulation ends a gall formed by
two paths from a common split, and distinct galls share no vertices. A split may be the root.
Times agree along arcs into reticulations and increase strictly along all other arcs. Count
networks admitting such times, not choices of times. Isomorphisms preserve the root and all
arcs. They must also preserve the $n$ distinct leaf labels in the labelled mode, but need not
in the unlabelled mode. The single leaf counts once when $n=1$ and $g=0$. -/
noncomputable def timeConsistentGalledTreeCount (lab : LabelMode) (n g : ℕ) : ℕ :=
  if n = 1 ∧ g = 0 then 1 else
    Nat.card (Quot fun p q : {x : Presentation .general n //
      AdmitsTemporalLabelling x.val.2.1 (IsReticulation x.val.2.1) ∧
        Nat.card {v // IsReticulation x.val.2.1 v} = g} =>
      (netSetoid .general lab n).r p.val q.val)

/-- **Asymptotics for a fixed number of galls.** Let $E_{n,g}$ and $e_{n,g}$ count time-consistent
rooted binary galled trees with $n$ leaves and $g$ vertex-disjoint galls, respectively without
labels and with distinct leaf labels. The positive Otter constants are specified by the tree
asymptotic $E_{n,0} \sim \gamma n^{-3/2}\rho^{-n}/(2\sqrt\pi)$. For every fixed integer $g\ge1$,
put $c_g=2^{2g-1}/((2g)!\sqrt\pi)$. As $n$ tends to infinity,

$$E_{n,g}\sim c_g\gamma^{1-4g}n^{2g-3/2}\rho^{-n},$$

$$e_{n,g}\sim c_g n^{2g-3/2}2^n n!\sim c_g\sqrt{2\pi}(2/e)^n n^{n+2g-1}.$$

Source: [L. Agranat-Tamir, M. Fuchs, B. Gittenberger and N. A. Rosenberg,
*Enumerative combinatorics of unlabeled and labeled time-consistent galled trees*,
Theoretical Computer Science 1082 (2026), 116075 (Sections 3–4)
(not read; unverified)][agranatTamir2026enumerative]. -/
public theorem_wanted timeConsistentGalledTreeCount_asymptotics :
    ∃ γ ρ : ℝ, 0 < γ ∧ 0 < ρ ∧
      (fun n : ℕ => (timeConsistentGalledTreeCount .unlabeled n 0 : ℝ)) ~[atTop]
        (fun n : ℕ => γ / (2 * √π) * (n : ℝ) ^ (-3 / 2 : ℝ) * ρ⁻¹ ^ n) ∧
      ∀ g : ℕ, 1 ≤ g →
        let a := (2 : ℝ) ^ (2 * g - 1) / (2 * g).factorial
        let b := fun n : ℕ => (n : ℝ) ^ (2 * (g : ℝ) - 3 / 2)
        let f := fun n : ℕ => a / √π * b n * 2 ^ n * n.factorial
        (fun n : ℕ => (timeConsistentGalledTreeCount .unlabeled n g : ℝ)) ~[atTop]
          (fun n : ℕ => a / (γ ^ (4 * g - 1) * √π) * b n * ρ⁻¹ ^ n) ∧
        (fun n : ℕ => (timeConsistentGalledTreeCount .labeled n g : ℝ)) ~[atTop] f ∧
        f ~[atTop] (fun n : ℕ => a * √2 * (2 / exp 1) ^ n * (n : ℝ) ^ (n + 2 * g - 1))

end WantedExt.Biology.Phylogenetics.TimeConsistentGalledTrees
