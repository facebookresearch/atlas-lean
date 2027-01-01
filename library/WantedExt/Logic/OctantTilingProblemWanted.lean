/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Decidability.QuadrantTiling
public import Mathlib

@[expose] public section

namespace WantedExt.Logic.OctantTilingProblemWanted

/-- **The bounded or infinite octant.** For $N \in \mathbb N \cup \{\infty\}$, let
$\mathbb O_N = \{(n,m) \in \mathbb N^2 : m \le n \text{ and } n \le N\}$, with
$n \le \infty$ for every $n \in \mathbb N$. -/
def octant (N : WithTop ℕ) : Set (ℕ × ℕ) :=
  {p | p.2 ≤ p.1 ∧ (p.1 : WithTop ℕ) ≤ N}

/-- **Finite tiling system.** A system is a triple $(T,V,H)$ consisting of a finite set
$T \subseteq \mathbb N$ of tile labels and two subsets $V,H \subseteq T \times T$ of
allowed vertical and horizontal pairs, respectively. The set $T$ may be empty. -/
abbrev TilingSystem :=
  (T : Finset ℕ) × (Finset (↥T × ↥T) × Finset (↥T × ↥T))

/-- **Matching on an octant.** A map $\xi : \mathbb O_N \to T$ respects the matching
relations of $(T,V,H)$ if $(\xi(n,m),\xi(n+1,m)) \in H$ on every horizontal edge and
$(\xi(n,m),\xi(n,m+1)) \in V$ on every vertical edge. In each case both endpoints must
belong to $\mathbb O_N$. -/
def IsOctantTiling (D : TilingSystem) (N : WithTop ℕ)
    (ξ : octant N → ↥(D.1)) : Prop :=
  ∀ a b : octant N,
    (b.val = (a.val.1 + 1, a.val.2) → (ξ a, ξ b) ∈ D.2.2) ∧
    (b.val = (a.val.1, a.val.2 + 1) → (ξ a, ξ b) ∈ D.2.1)

/-- **The octant tiling problem.** A finite system $\mathcal D=(T,V,H)$ covers
$\mathbb O_N$ exactly when there is a map $\xi : \mathbb O_N \to T$ respecting all
horizontal and vertical matches. Every octant contains $(0,0)$, so an empty tile set
covers none. The octant $\mathbb O_0=\{(0,0)\}$ has no edges, and every choice of a tile
gives a constant tiling of it.

The infinite octant problem is the predicate on valid system codes that accepts
$\langle\mathcal D\rangle$ exactly when $\mathcal D$ covers
$\mathbb O_\infty=\{(n,m)\in\mathbb N^2:m\le n\}$. The code is the standard product
and list encoding of three increasing lists: the tile labels, the paired labels in $V$,
and the paired labels in $H$, in that order. This encoding is injective and has a
primitive-recursive partial decoder with domain exactly the valid codes.

Source: B. Bednarczyk and E. Kieroński, “Guarded Fragments Meet Dynamic Logic:
The Story of Regular Guards,” KR 2025, doi:10.24963/kr.2025/9. -/
def_wanted octant_tiling_problem_wanted :
    let pairList (T : Finset ℕ) (R : Finset (↥T × ↥T)) : List ℕ :=
      (R.image (fun p => Nat.pair p.1.val p.2.val)).sort (· ≤ ·)
    let code (D : TilingSystem) : ℕ :=
      Encodable.encode (D.1.sort (· ≤ ·), pairList D.1 D.2.1, pairList D.1 D.2.2)
    { F : (TilingSystem → WithTop ℕ → Prop) × (Set.range code → Prop) //
      (∃ c : Primcodable TilingSystem,
        (@Encodable.encode TilingSystem c.toEncodable = code) ∧
        ∀ (k : ℕ) (D : TilingSystem),
          @Encodable.decode TilingSystem c.toEncodable k = some D ↔ code D = k) ∧
      octant ⊤ = {p : ℕ × ℕ | p.2 ≤ p.1} ∧
      octant 0 = {(0, 0)} ∧
      (∀ N : WithTop ℕ, (0, 0) ∈ octant N) ∧
      (∀ (D : TilingSystem) (N : WithTop ℕ),
        F.1 D N ↔ ∃ ξ : octant N → ↥(D.1), IsOctantTiling D N ξ) ∧
      (∀ (D : TilingSystem) (N : WithTop ℕ), D.1 = ∅ → ¬ F.1 D N) ∧
      (∀ a b : octant 0,
        b.val ≠ (a.val.1 + 1, a.val.2) ∧ b.val ≠ (a.val.1, a.val.2 + 1)) ∧
      (∀ (D : TilingSystem) (t : ↥(D.1)), IsOctantTiling D 0 (fun _ => t)) ∧
      ∀ k : Set.range code,
        F.2 k ↔ ∃ D : TilingSystem, code D = k.val ∧ F.1 D ⊤ }

end WantedExt.Logic.OctantTilingProblemWanted
