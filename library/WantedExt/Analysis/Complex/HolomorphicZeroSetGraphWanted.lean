/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Complex.Basic

/-! # A holomorphic zero set as a graph in prescribed coordinates -/

@[expose] public section

open Set

namespace WantedExt.Analysis.Complex.HolomorphicZeroSetGraphWanted

/-- **A holomorphic zero set as a graph in prescribed coordinates.** Let
$U\subseteq\mathbb C^n\times\mathbb C^m$ be open, with coordinates $(z,w)$, and let
$F:U\to\mathbb C^m$ be holomorphic with $F(a,b)=0$. Suppose the partial derivative of $F$ in the
$w$ variables at $(a,b)$, the restriction of the complex derivative $F'$ of $F$ at $(a,b)$ to the
directions $(0,h)$, is invertible. Then there are open neighbourhoods $V$ of $a$ and $W$ of $b$
with $V\times W\subseteq U$ and a holomorphic $g:V\to W$ with $g(a)=b$ such that, for
$(z,w)\in V\times W$, $F(z,w)=0$ exactly when $w=g(z)$. Uniqueness is among $w\in W$ only.

Source: Jiří Lebl, *Tasty Bits of Several Complex Variables*, v4.5 (December 9, 2026), §1.3,
[Theorem 1.3.8, p. 32](https://www.jirka.org/scv/scv.pdf#page=32). -/
theorem_wanted exists_holomorphic_implicit_graph {n m : ℕ}
    {U : Set ((Fin n → ℂ) × (Fin m → ℂ))} {F : (Fin n → ℂ) × (Fin m → ℂ) → (Fin m → ℂ)}
    {a : Fin n → ℂ} {b : Fin m → ℂ} {F' : (Fin n → ℂ) × (Fin m → ℂ) →L[ℂ] (Fin m → ℂ)}
    (hU : IsOpen U) (hF : DifferentiableOn ℂ F U) (hab : (a, b) ∈ U) (hzero : F (a, b) = 0)
    (hF' : HasFDerivAt F F' (a, b))
    (hinv : (F' ∘L ContinuousLinearMap.inr ℂ (Fin n → ℂ) (Fin m → ℂ)).IsInvertible) :
    ∃ (V : Set (Fin n → ℂ)) (W : Set (Fin m → ℂ)) (g : (Fin n → ℂ) → (Fin m → ℂ)),
      IsOpen V ∧ a ∈ V ∧ IsOpen W ∧ b ∈ W ∧ V ×ˢ W ⊆ U ∧ MapsTo g V W ∧
        DifferentiableOn ℂ g V ∧ g a = b ∧ ∀ z ∈ V, ∀ w ∈ W, (F (z, w) = 0 ↔ w = g z)

end WantedExt.Analysis.Complex.HolomorphicZeroSetGraphWanted
