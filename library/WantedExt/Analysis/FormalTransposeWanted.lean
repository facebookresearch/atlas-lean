/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Distribution.VariableOrderNeighbourhoods

@[expose] public section

namespace WantedExt.Analysis.FormalTransposeWanted

open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)
open MathlibExt.Analysis.VariableOrderNeighbourhoodsWanted (mixedPartial)
open scoped BigOperators ContDiff

/-- **Formal transpose of a differential operator with smooth coefficients.**
Let $U \subseteq \mathbb{R}^n$ be open, let $m$ be a nonnegative integer, and let
$L f = \sum_{|\alpha| \le m} a_\alpha\,\partial^\alpha f$ on $U$ for every
$f \in C^\infty(U;\mathbb{C})$, where $a_\alpha \in C^\infty(U;\mathbb{C})$.
Here $\alpha$ is an $n$-tuple of nonnegative integers, $|\alpha|$ is their sum,
and $\partial^\alpha$ is the corresponding mixed partial derivative.
The formal transpose for the bilinear pairing is the map
$L^\top : C_c^\infty(U;\mathbb{C}) \to C_c^\infty(U;\mathbb{C})$ defined by
$L^\top\varphi = \sum_{|\alpha| \le m}(-1)^{|\alpha|}
\partial^\alpha(a_\alpha\varphi)$ on $U$.
Tests are represented by their smooth zero extensions to $\mathbb{R}^n$;
their real and imaginary parts are smooth with compact support contained in $U$.

Source: Semyon Dyatlov, *Lecture notes for 18.155: distributions, elliptic
regularity, and applications to PDEs*, December 1, 2026, §9.1.1, Definition 9.1
and (9.1)–(9.3), p. 97; §7.3, Definition 7.12 and Remark 7.13, p. 84
(bilinear transpose on test functions),
<https://math.mit.edu/~dyatlov/18.155/155-notes.pdf#page=97>.
-/
def_wanted formalTranspose (n m : ℕ)
    (U : Set (EuclideanSpace ℝ (Fin n))) (hU : IsOpen U)
    (a : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℂ)
    (ha : ∀ α : Fin n → ℕ, (∑ i, α i) ≤ m → ContDiffOn ℝ ∞ (a α) U)
    (L : (EuclideanSpace ℝ (Fin n) → ℂ) → EuclideanSpace ℝ (Fin n) → ℂ)
    (hL : ∀ f : EuclideanSpace ℝ (Fin n) → ℂ, ContDiffOn ℝ ∞ f U →
      ∀ x ∈ U, L f x =
        ∑ α ∈ (Finset.univ.filter
          (fun α : Fin n → Fin (m + 1) => (∑ i, (α i : ℕ)) ≤ m)),
          a (fun i => (α i : ℕ)) x * mixedPartial (fun i => (α i : ℕ)) f x) :
    let tests := {φ : EuclideanSpace ℝ (Fin n) → ℂ //
      IsTestFunctionOn U (fun x => (φ x).re) ∧
      IsTestFunctionOn U (fun x => (φ x).im)}
    {T : tests → tests // ∀ φ x, x ∈ U → (T φ).val x =
      ∑ α ∈ (Finset.univ.filter
        (fun α : Fin n → Fin (m + 1) => (∑ i, (α i : ℕ)) ≤ m)),
        (-1 : ℂ) ^ (∑ i, (α i : ℕ)) *
          mixedPartial (fun i => (α i : ℕ))
            (fun y => a (fun i => (α i : ℕ)) y * φ.val y) x}

end WantedExt.Analysis.FormalTransposeWanted
