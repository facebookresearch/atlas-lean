/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Order.UpperLower.Basic

public section

namespace WantedExt.RingTheory.CartesianPointSetsWanted

open Set

/-- **Cartesian point sets and nested coordinate fibers.** Let $\Xi \subseteq F^d$ be finite,
where $F$ is a field of characteristic zero and $d \ge 2$. For each coordinate $i$, list its
distinct values on $\Xi$ as $a_{i,0},\ldots,a_{i,r_i-1}$. Let $L_{i,j}$ be the set obtained
by deleting coordinate $i$ from the points with $i$th coordinate $a_{i,j}$, and order each
list by nonincreasing $|L_{i,j}|$.
Characteristic zero makes $F$ infinite, so injections $\mathbb{N}_0 \to F$ exist; the
statement's terms do not refer to the instance.

Then $\Xi = \{(u_i(\alpha_i))_{i=1}^d : \alpha \in A\}$ for some injections
$u_i : \mathbb{N}_0 \to F$ and some finite $A \subseteq \mathbb{N}_0^d$ closed under
coordinatewise decrease if and only if $L_{i,k} \subseteq L_{i,j}$ for every $i$ and
all $0 \le j \le k < r_i$.

Zhe Li, Shugong Zhang and Tian Dong, *Finite Sets of Affine Points with Unique Associated
Monomial Order Quotient Bases*, arXiv:1102.2471v3, §2, Definition 1 (p. 3), and §3.2,
Theorem 7 (pp. 7–8). -/
theorem_wanted isCartesian_iff_nested_coordinateFibers
    {F : Type*} [Field F] [_hF : CharZero F] {d : ℕ} (hd : 2 ≤ d)
    (Ξ : Finset (Fin d → F))
    (r : Fin d → ℕ) (a : (i : Fin d) → Fin (r i) → F)
    (ha_inj : ∀ i, Function.Injective (a i))
    (ha_range : ∀ i, Set.range (a i) =
      (fun x : Fin d → F => x i) '' (Ξ : Set (Fin d → F))) :
    let L (i : Fin d) (j : Fin (r i)) : Set ({t : Fin d // t ≠ i} → F) :=
      {y | ∃ x ∈ Ξ, x i = a i j ∧ (fun t : {t : Fin d // t ≠ i} => x t.1) = y}
    ∀ (_horder : ∀ (i : Fin d) (j k : Fin (r i)),
        j ≤ k → (L i k).ncard ≤ (L i j).ncard),
      (∃ (u : Fin d → ℕ → F) (A : Finset (Fin d → ℕ)),
        (∀ i, Function.Injective (u i)) ∧
        IsLowerSet (A : Set (Fin d → ℕ)) ∧
        (Ξ : Set (Fin d → F)) =
          (fun α : Fin d → ℕ => fun i => u i (α i)) '' (A : Set (Fin d → ℕ))) ↔
      ∀ (i : Fin d) (j k : Fin (r i)), j ≤ k → L i k ⊆ L i j

end WantedExt.RingTheory.CartesianPointSetsWanted
