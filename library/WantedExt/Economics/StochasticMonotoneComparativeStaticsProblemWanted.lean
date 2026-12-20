/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.SupClosed

@[expose] public section

open MeasureTheory Set

namespace WantedExt.Economics.StochasticMonotoneComparativeStaticsProblemWanted

abbrev CoordinateProduct (k : ℕ) (Y : Fin k → Set ℝ) := (i : Fin k) → Y i

def StrongSetOrder (α : Type*) [Lattice α] (A B : Set α) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, a ⊔ b ∈ A ∧ a ⊓ b ∈ B

def StrongSetNondecreasing (α : Type*) [Lattice α] (T : Set ℝ)
    (A : T → Set α) : Prop :=
  ∀ tH tL : T, tL < tH → StrongSetOrder α (A tH) (A tL)

def LogSupermodular (α : Type*) [Lattice α] (h : α → ℝ) : Prop :=
  (∀ y, 0 ≤ h y) ∧
    ∀ y y', h y * h y' ≤ h (y ⊔ y') * h (y ⊓ y')

def DensityLogSupermodularAE (S : Type*) [MeasurableSpace S] [Lattice S]
    (Θ : Set ℝ) (μ : Measure S) (f : S × Θ → ℝ) : Prop :=
  (∀ s θ, 0 ≤ f (s, θ)) ∧
    ∀ θ θ' : Θ, ∀ᵐ p : S × S ∂μ.prod μ,
      f (p.1, θ) * f (p.2, θ') ≤
        f (p.1 ⊔ p.2, θ ⊔ θ') * f (p.1 ⊓ p.2, θ ⊓ θ')

def UtilityLogSupermodularAE (X S : Type*) [Lattice X] [MeasurableSpace S]
    [Lattice S] (μ : Measure S) (u : X × S → ℝ) : Prop :=
  (∀ x s, 0 ≤ u (x, s)) ∧
    ∀ x x' : X, ∀ᵐ p : S × S ∂μ.prod μ,
      u (x, p.1) * u (x', p.2) ≤
        u (x ⊔ x', p.1 ⊔ p.2) * u (x ⊓ x', p.1 ⊓ p.2)

noncomputable def expectedObjective (X S : Type*) [MeasurableSpace S]
    (Θ : Set ℝ) (μ : Measure S) (u : X × S → ℝ) (f : S × Θ → ℝ)
    (x : X) (θ : Θ) : ℝ :=
  ∫ s, u (x, s) * f (s, θ) ∂μ

def argmax (X S : Type*) [MeasurableSpace S] (Θ : Set ℝ) (μ : Measure S)
    (u : X × S → ℝ) (f : S × Θ → ℝ) (θ : Θ) (B : Set X) : Set X :=
  {x ∈ B | IsMaxOn (fun y => expectedObjective X S Θ μ u f y θ) B x}

/-- **Stochastic monotone comparative statics problem.**
Let $X$ and $S$ be finite products of subsets of the real line, ordered coordinatewise,
and let $\Theta$ be a subset of the real line. Use the induced Borel measurable spaces
on the coordinate sets and on $\Theta$, and the product measurable spaces on products.
Let $\mu$ be a nonnegative, sigma-finite product measure on $S$.
Let $u:X\times S\to\mathbb{R}$ and $f:S\times\Theta\to\mathbb{R}$ be bounded and measurable,
with $f(\cdot,\theta)$ integrable against $\mu$ for each $\theta\in\Theta$.
Write $U(x,\theta)=\int_S u(x,s)f(s,\theta)\,d\mu(s)$.
For $B\subseteq X$, let $M(\theta,B)$ be the set of all maximizers of $U(\cdot,\theta)$ on $B$.

For sets $A,B\subseteq X$, write $A\succeq B$ when every $a\in A$ and $b\in B$
satisfy $a\vee b\in A$ and $a\wedge b\in B$. A sublattice is a set closed under joins and meets.
The proposition (MCS) holds exactly when, for every $\theta_L\leq\theta_H$ in $\Theta$
and every pair of sublattices $B_H\succeq B_L$, one has
$M(\theta_H,B_H)\succeq M(\theta_L,B_L)$. Empty feasible sets and empty sets of maximizers
are allowed.

Source: S. Athey, “Monotone Comparative Statics Under Uncertainty”, Quarterly Journal of
Economics 117(1) (2002), 187–223, Section II.A, https://doi.org/10.1162/003355302753399481. -/
public def_wanted stochasticMonotoneComparativeStaticsProblem
    (n m : ℕ) (X : Fin n → Set ℝ) (S : Fin m → Set ℝ) (Θ : Set ℝ)
    (ν : (j : Fin m) → Measure (S j)) [SigmaFinite (Measure.pi ν)]
    (u : CoordinateProduct n X × CoordinateProduct m S → ℝ)
    (f : CoordinateProduct m S × Θ → ℝ)
    (hu : Measurable u) (hf : Measurable f)
    (hu_bounded : ∃ C : ℝ, ∀ p, |u p| ≤ C)
    (hf_bounded : ∃ C : ℝ, ∀ p, |f p| ≤ C)
    (hf_integrable : ∀ θ : Θ, Integrable (fun s => f (s, θ)) (Measure.pi ν)) :
    { MCS : Prop // MCS ↔
      ∀ θH θL : Θ, θL ≤ θH →
        ∀ BH BL : Set (CoordinateProduct n X),
          IsSublattice BH → IsSublattice BL →
          StrongSetOrder (CoordinateProduct n X) BH BL →
          StrongSetOrder (CoordinateProduct n X)
            (argmax (CoordinateProduct n X) (CoordinateProduct m S) Θ
              (Measure.pi ν) u f θH BH)
            (argmax (CoordinateProduct n X) (CoordinateProduct m S) Θ
              (Measure.pi ν) u f θL BL) }

end WantedExt.Economics.StochasticMonotoneComparativeStaticsProblemWanted
