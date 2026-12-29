/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import MathlibExt.Analysis.Complex.ContinuousHolomorphicOffAxesEntire
public import MathlibExt.Analysis.Complex.HaymanProblem694SourceFormulationDefs

/-!
# A real-analytic plane arc and its two sides

A real-analytic arc $C \subseteq \mathbb{C}$ is the image of a real interval $(a, b)$ under an
injective holomorphic map $\varphi$ on a domain $V$ with $V \cap \mathbb{R} = (a, b)$. Its two
sides in this chart are the images under $\varphi$ of the parts of $V$ above and below the real
axis.
-/

public section

open Set
open MathlibExt.Analysis.Complex.ContinuousHolomorphicOffAxesEntireWanted
open MathlibExt.Analysis.HaymanProblem694SourceFormulationWanted

namespace WantedExt.Analysis.RealAnalyticArcWanted

/-- **A real-analytic plane arc and its two sides.** The relation on triples
$(C,C_+,C_-)$ of subsets of $\mathbb C$ holds if and only if there are an open connected
set $V\subseteq\mathbb C$, real numbers $a<b$, and an injective holomorphic map
$\varphi:V\to\mathbb C$ such that $V\cap\mathbb R=(a,b)$ and
$C=\varphi((a,b))$. In this same chart, setting
$V_+=\{z\in V:\operatorname{Im}z>0\}$ and
$V_-=\{z\in V:\operatorname{Im}z<0\}$, the two sides are
$C_+=\varphi(V_+)$ and $C_-=\varphi(V_-)$.

Source: Jiří Lebl, *Guide to Cultivating Complex Analysis: Working the Complex Field*,
version 1.10 (November 5, 2026), §10.1, Definition 10.1.2, p. 221 and the first paragraph
of p. 222, https://www.jirka.org/ca/ca.pdf.
-/
public def realAnalyticArcAndSides :
    {arcAndSides : Set ℂ → Set ℂ → Set ℂ → Prop //
      ∀ C Cplus Cminus, arcAndSides C Cplus Cminus ↔
        ∃ (V : Set ℂ) (a b : ℝ) (φ : ℂ → ℂ),
          IsPlaneDomain V ∧ a < b ∧
          V ∩ realAxis = Complex.ofReal '' Ioo a b ∧
          (∀ z ∈ V, ∃ φ' : ℂ →L[ℂ] ℂ, HasFDerivAt φ φ' z) ∧
          InjOn φ V ∧
          C = φ '' (Complex.ofReal '' Ioo a b) ∧
          Cplus = φ '' {z ∈ V | 0 < z.im} ∧
          Cminus = φ '' {z ∈ V | z.im < 0}} :=
  ⟨_, fun _ _ _ => Iff.rfl⟩

end WantedExt.Analysis.RealAnalyticArcWanted
