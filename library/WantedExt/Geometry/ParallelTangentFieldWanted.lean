/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Geometry.FaryMilnorShared
public import WantedExt.Geometry.SurfaceTangentPlaneWanted
public import Mathlib

@[expose] public section

namespace WantedExt.Geometry.ParallelTangentFieldWanted

noncomputable section

open MathlibExt.Geometry.FaryMilnorWanted.Geometry.FaryMilnorProblem
open WantedExt.Geometry.SurfaceTangentPlaneWanted
open scoped ContDiff

/-- **Parallel tangent field along a surface path.** Let $S \subseteq \mathbb{R}^3$
be a smooth embedded surface, with a smooth regular local chart through every point.
Let $a = t_0 < \cdots < t_n = b$ be a finite subdivision, and let $\gamma : [a,b] \to S$
be continuous and smooth on each closed arc $[t_i,t_{i+1}]$.

The parallel tangent field predicate is defined by the following conditions on
$E : [a,b] \to \mathbb{R}^3$: $E(t) \in T_{\gamma(t)}S$ for every $t \in [a,b]$,
$E$ is continuous on $[a,b]$, $E$ is smooth on each closed arc, and
$\langle E'(t),w\rangle = 0$ for every $t \in (t_i,t_{i+1})$ and every
$w \in T_{\gamma(t)}S$. Smoothness on a closed arc is understood within that
interval, including its endpoints.

Source: Petrunin and Zamora Barrera, *What is differential geometry?: curves and
surfaces*, v7, §§16A–B, pp. 134–135 (arXiv:2012.11814,
https://arxiv.org/pdf/2012.11814v7#page=134). -/
public def_wanted parallelTangentField (S : Set Space)
    (_hS : ∀ p ∈ S, ∃ (s : ℝ × ℝ → Space) (U : Set (ℝ × ℝ)) (q : ℝ × ℝ),
      IsSurfaceChart S s U ∧ q ∈ U ∧ s q = p)
    (a b : ℝ) (n : ℕ) (t : Fin (n + 1) → ℝ)
    (_ht : StrictMono t) (_ha : t 0 = a) (_hb : t (Fin.last n) = b)
    (γ : ℝ → Space) (_hγS : Set.MapsTo γ (Set.Icc a b) S)
    (_hγcont : ContinuousOn γ (Set.Icc a b))
    (_hγsmooth : ∀ i : Fin n,
      ContDiffOn ℝ ∞ γ (Set.Icc (t i.castSucc) (t i.succ))) :
    { isParallel : (ℝ → Space) → Prop //
      ∀ E : ℝ → Space, isParallel E ↔
        (∀ u ∈ Set.Icc a b, E u ∈ tangentVectors S (γ u)) ∧
        ContinuousOn E (Set.Icc a b) ∧
        (∀ i : Fin n, ContDiffOn ℝ ∞ E (Set.Icc (t i.castSucc) (t i.succ))) ∧
        (∀ (i : Fin n) (u : ℝ), u ∈ Set.Ioo (t i.castSucc) (t i.succ) →
          ∀ w ∈ tangentVectors S (γ u), inner ℝ (velocity E u) w = 0) }

end

end WantedExt.Geometry.ParallelTangentFieldWanted
