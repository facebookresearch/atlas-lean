/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Path
public import MathlibExt.Analysis.Integration.RiemannPartition

@[expose] public section

namespace WantedExt.Analysis.PathChainTestingWanted

open MathlibExt.Analysis.Integration
open scoped Interval

/-- **Testing equivalence of path chains on their traces.** Let $U\subseteq\mathbb C$ and let
$\Gamma_1$ and $\Gamma_2$ be finite integer combinations of continuous paths in $U$. Each path
$\gamma_i:[a_i,b_i]\to\mathbb C$, where $a_i<b_i$, has a finite partition
$a_i=x_{i,0}<\cdots<x_{i,m_i}=b_i$ on whose closed subintervals it is $C^1$ with nonzero
velocity, including the one-sided velocities at the endpoints. A path on $[a_i,b_i]$ is
represented by a continuous path $p_i$ on $[0,1]$ through
$\gamma_i(t)=p_i((t-a_i)/(b_i-a_i))$.

Let $K$ be the union of the images of all paths in both presentations, including paths with
zero coefficient. For a continuous function $f:S\to\mathbb C$, where $S$ contains $K$, set
$\int_{\Gamma_r}f(z)\,dz=\sum_{i\in I_r}c_i\sum_{j=0}^{m_i-1}
\int_{x_{i,j}}^{x_{i,j+1}}f(\gamma_i(t))\gamma'_{i,j}(t)\,dt$, where $c_i\in\mathbb Z$ and
$\gamma'_{i,j}$ is the derivative within that closed subinterval. Values outside $S$ are
set to zero when evaluating this formula. The following three conditions are equivalent:
$\int_{\Gamma_1}f=\int_{\Gamma_2}f$ for every continuous $f:U\to\mathbb C$; the same equality
for every continuous $f:\mathbb C\to\mathbb C$; and the same equality for every continuous
$f:K\to\mathbb C$.

Source: Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*]
(https://www.jirka.org/ca/ca.pdf#page=59), v1.10 (November 5, 2026), §3.1, Definition 3.1.9,
p. 58, and Remark 3.1.10, p. 59; Definitions 3.1.1 and 3.1.3, pp. 52–53, give the path and
integral conventions. -/
theorem_wanted testing_equivalence_on_traces
    (U : Set ℂ) (n₁ n₂ : ℕ)
    (a b : Fin n₁ ⊕ Fin n₂ → ℝ)
    (hab : ∀ i, a i < b i)
    (z w : Fin n₁ ⊕ Fin n₂ → ℂ)
    (p : ∀ i, Path (z i) (w i))
    (P : ∀ i, Partition (a i) (b i))
    (c : Fin n₁ ⊕ Fin n₂ → ℤ)
    (hU : ∀ i, Set.range (p i) ⊆ U) :
    let γ : Fin n₁ ⊕ Fin n₂ → ℝ → ℂ :=
      fun i t => (p i).extend ((t - a i) / (b i - a i))
    let piece : ∀ i, Fin (P i).n → Set ℝ :=
      fun i j => Set.Icc ((P i).points j.castSucc) ((P i).points j.succ)
    ∀ (hC1 : ∀ i j, ContDiffOn ℝ 1 (γ i) (piece i j))
      (hregular : ∀ i j t, t ∈ piece i j → derivWithin (γ i) (piece i j) t ≠ 0),
    let pathIntegral : (Fin n₁ ⊕ Fin n₂) → (ℂ → ℂ) → ℂ :=
      fun i f => ∑ j : Fin (P i).n,
        ∫ t in (P i).points j.castSucc..(P i).points j.succ,
          f (γ i t) * derivWithin (γ i) (piece i j) t
    let chain₁ : (ℂ → ℂ) → ℂ :=
      fun f => ∑ i : Fin n₁, (c (.inl i) : ℂ) * pathIntegral (.inl i) f
    let chain₂ : (ℂ → ℂ) → ℂ :=
      fun f => ∑ i : Fin n₂, (c (.inr i) : ℂ) * pathIntegral (.inr i) f
    let testOn : Set ℂ → Prop := fun S =>
      ∀ f : S → ℂ, Continuous f →
        chain₁ (Function.extend Subtype.val f (fun _ => 0)) =
          chain₂ (Function.extend Subtype.val f (fun _ => 0))
    let testPlane : Prop := ∀ f : ℂ → ℂ, Continuous f → chain₁ f = chain₂ f
    let K : Set ℂ := ⋃ i, Set.range (p i)
    (testOn U ↔ testPlane) ∧ (testPlane ↔ testOn K)

end WantedExt.Analysis.PathChainTestingWanted
