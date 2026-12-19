/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convex.Hull
public import WantedExt.Combinatorics.HPolyhedronRecessionConeWanted

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Combinatorics.ChvatalGomoryElementaryClosureAndRankWanted

open MathlibExt.Combinatorics.HPolyhedronRecessionConeWanted

def IsChvatalGomoryCut {n : ℕ} (P : Set (Fin n → ℝ))
    (c : Fin n → ℤ) (δ : ℝ) : Prop :=
  ∀ y ∈ P, dotProduct (fun i => (c i : ℝ)) y ≤ δ

def elementaryClosure {n : ℕ} (P : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {x | P.Nonempty ∧ ∀ (c : Fin n → ℤ) (δ : ℝ), IsChvatalGomoryCut P c δ →
    dotProduct (fun i => (c i : ℝ)) x ≤ (Int.floor δ : ℝ)}

/-- **Chvátal–Gomory elementary closure and rank.** For rational data `(A, b)`, let
`P = hPolyhedron A b`. A cut with integer normal `c` and real bound `δ` is
`cᵀx ≤ ⌊δ⌋`, where `cᵀy ≤ δ` for every `y ∈ P`. The elementary closure is the
intersection of these rounded halfspaces, with empty input giving empty output.
The returned data consists of this closure, the sequence `P⁽⁰⁾ = P`,
`P⁽ᵏ⁺¹⁾ = elementaryClosure P⁽ᵏ⁾`, and an optional rank. The rank is `some t`
exactly when `t` is the least natural number with
`P⁽ᵗ⁾ = convexHull ℝ (P ∩ ℤⁿ)`, where integer vectors are cast coordinatewise
into real space; it is `none` exactly when no such iteration exists.

Sources: V. Chvátal, "Edmonds polytopes and a hierarchy of combinatorial problems",
Discrete Mathematics 4(4) (1973), 305–337,
https://doi.org/10.1016/0012-365X(73)90167-2;
A. Schrijver, *Theory of Linear and Integer Programming*, Wiley, 1986, §23.1;
M. Conforti, G. Cornuéjols, and G. Zambelli, *Integer Programming*, Springer, 2014,
Ch. 5, https://doi.org/10.1007/978-3-319-11008-0. -/
public def_wanted chvatalGomoryElementaryClosureAndRank {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hrat : IsRationalPolyhedron A b) :
    let P := hPolyhedron A b
    let hull := convexHull ℝ
      (P ∩ Set.range (fun z : Fin n → ℤ => fun i => (z i : ℝ)))
    {data : Set (Fin n → ℝ) × (ℕ → Set (Fin n → ℝ)) × Option ℕ //
      let closure := data.1
      let iterates := data.2.1
      let rank := data.2.2
      closure = elementaryClosure P ∧
        iterates 0 = P ∧
        (∀ k : ℕ, iterates (k + 1) = elementaryClosure (iterates k)) ∧
        (∀ t : ℕ, rank = some t ↔
          iterates t = hull ∧ ∀ k : ℕ, iterates k = hull → t ≤ k) ∧
        (rank = none ↔ ¬ ∃ k : ℕ, iterates k = hull)}

end MathlibExt.Combinatorics.ChvatalGomoryElementaryClosureAndRankWanted
