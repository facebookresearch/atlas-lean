/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Data.Finset.Sym
public import Mathlib.Data.PNat.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Order.Compact

/-!
# Smoothness unit ball on a cube

A multi-index of order `r` is a multiset of `r` coordinate indices. We evaluate the iterated
Fréchet derivative on every ordering of those coordinate vectors, but count just one sup norm
per multiset.
-/

@[expose] public section

namespace MetaMathlibExt

/-- For positive integers $q,m$, Poggio et al. define $W_m^q$ as the class of continuous
functions $h : I_q \to \mathbb R$ on $I_q = [-1,1]^q$ that are $C^m$ in the interior and whose
partial derivatives through order $m$ extend continuously to $I_q$, with

$$
\|h\|_\infty + \sum_{1 \le |\alpha|_1 \le m} \|D^\alpha h\|_\infty \le 1.
$$

Here $\alpha$ is a tuple of $q$ nonnegative integers, $|\alpha|_1$ is their sum and $D^\alpha$
takes $\alpha_i$ derivatives in coordinate $i$. Each norm is the maximum absolute value on the
closed cube. The ambient function used for differentiation agrees with $h$ on the cube and is
unconstrained outside it.

Source: [T. Poggio, H. Mhaskar, L. Rosasco, B. Miranda and Q. Liao, *Why and when can deep-but
not shallow-networks avoid the curse of dimensionality: a review* (§3.2, definition of the
smoothness class)][poggio2017why] (not read; unverified). -/
def cubeSmoothnessUnitBall (q m : ℕ+) : Set C(↥(Set.Icc (-1 : Fin q → ℝ) 1), ℝ) :=
  let I := Set.Icc (-1 : Fin q → ℝ) 1
  {h | ∃ f : (Fin q → ℝ) → ℝ, (∀ x : I, f x = h x) ∧ ContDiffOn ℝ (m : ℕ) f (interior I) ∧
    ∃ D : (k : Fin m) → Sym (Fin q) (k.val + 1) → C(↥I, ℝ),
      (∀ (k : Fin m) (i : Fin (k.val + 1) → Fin q) (x : I), (x : Fin q → ℝ) ∈ interior I →
        D k (Sym.ofVector (List.Vector.ofFn i)) x =
          iteratedFDeriv ℝ (k.val + 1) f x (fun j => Pi.single (i j) 1)) ∧
      ‖h‖ + ∑ k, ∑ α, ‖D k α‖ ≤ 1}

end MetaMathlibExt
