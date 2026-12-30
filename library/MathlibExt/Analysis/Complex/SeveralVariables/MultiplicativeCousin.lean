/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic

/-!
# Multiplicative Cousin data and holomorphic splittings

Let $U \subseteq \mathbb{C}^n$ be open and let $(U_i)_{i \in I}$ be open sets with
$\bigcup_{i \in I} U_i = U$. Multiplicative Cousin data on this cover are holomorphic functions
$h_{ij}$ on the overlaps $U_i \cap U_j$ with $h_{ij} h_{ji} = 1$ on $U_i \cap U_j$ and
$h_{ij} h_{jk} h_{ki} = 1$ on $U_i \cap U_j \cap U_k$; the first identity makes each $h_{ij}$
nowhere zero on $U_i \cap U_j$. A holomorphic splitting of the data is a
family of nowhere-zero holomorphic functions $a_i$ on $U_i$ with $h_{ij} = a_i / a_j$ on
$U_i \cap U_j$. The multiplicative Cousin problem is solvable on $U$ if every choice of such a
cover and such data admits a splitting.

## Main definitions

* `MathlibExt.SeveralComplexVariables.IsMultiplicativeCousinData`: Cousin data on an open cover.
* `MathlibExt.SeveralComplexVariables.IsHolomorphicSplitting`: a holomorphic splitting.
* `MathlibExt.SeveralComplexVariables.MultiplicativeCousinSolvable`: solvability on $U$.

## Implementation notes

Points of $\mathbb{C}^n$ are those of `Fin n → ℂ`. A cover is a family of sets indexed by a type
in `Type`, the universe of $\mathbb{C}^n$ itself: this is the convention for an index set, as for
the open covers in Mathlib's `ParacompactSpace`. The functions $h_{ij}$ and $a_i$ are functions on
all of $\mathbb{C}^n$, but the definitions read $h_{ij}$ only on $U_i \cap U_j$ and $a_i$ only on
$U_i$, so their other values do not matter, and an empty overlap imposes nothing. Complex
differentiability on a set is `DifferentiableOn ℂ`, differentiability within the set at each of its
points; on an open set this is holomorphy. The pairs and triples of indices include repeated ones;
the conditions force $h_{ii} = 1$ on $U_i$, which every splitting gives as well. Lebl's definition
also asks each $h_{ij}$ to have no zero on $U_i \cap U_j$; that requirement is not a separate
clause here, since it follows from $h_{ij} h_{ji} = 1$, so the definition agrees with the cited
one. The page defines
solvability only for open $U$: here a set that is not open is not solvable, rather than vacuously
solvable.

## References

* [J. Lebl, *Tasty Bits of Several Complex Variables* (§4.6, Definition 4.6.7, p. 154)][lebl2026scv]
  (not read; unverified)
-/

@[expose] public section

namespace MathlibExt.SeveralComplexVariables

variable {n : ℕ} {ι : Type}

/-- **Multiplicative Cousin data.** For a set $U \subseteq \mathbb{C}^n$ and a family $(U_i)_i$ of
subsets of $\mathbb{C}^n$, a family of functions $h_{ij}$ is multiplicative Cousin data on the
cover if every $U_i$ is open, $\bigcup_i U_i = U$, each $h_{ij}$ is holomorphic on $U_i \cap U_j$
(complex differentiable at every point of the open set $U_i \cap U_j$),
$h_{ij} h_{ji} = 1$ on $U_i \cap U_j$, and $h_{ij} h_{jk} h_{ki} = 1$ on $U_i \cap U_j \cap U_k$.
The values of $h_{ij}$ off $U_i \cap U_j$ are not used. The cited definition also requires
$h_{ij}$ to have no zero on $U_i \cap U_j$; this is not stated as a clause because it follows
from $h_{ij} h_{ji} = 1$, so the cited definition is equivalent to this one.

Source: [J. Lebl, *Tasty Bits of Several Complex Variables* (§4.6, Definition 4.6.7,
p. 154)][lebl2026scv] (not read; unverified). -/
def IsMultiplicativeCousinData (U : Set (Fin n → ℂ)) (V : ι → Set (Fin n → ℂ))
    (h : ι → ι → (Fin n → ℂ) → ℂ) : Prop :=
  (∀ i, IsOpen (V i)) ∧ (⋃ i, V i) = U ∧
    (∀ i j, DifferentiableOn ℂ (h i j) (V i ∩ V j)) ∧
    (∀ i j, ∀ z ∈ V i ∩ V j, h i j z * h j i z = 1) ∧
    ∀ i j k, ∀ z ∈ V i ∩ V j ∩ V k, h i j z * h j k z * h k i z = 1

/-- **Holomorphic splitting of multiplicative Cousin data.** For a family $(U_i)_i$ of subsets of
$\mathbb{C}^n$ and functions $h_{ij}$, a family of functions $a_i$ splits the $h_{ij}$ if each $a_i$
is complex differentiable within $U_i$ at every point of $U_i$ (holomorphic on $U_i$ when $U_i$ is
open, as for Cousin data), has no zero on $U_i$, and $h_{ij} = a_i / a_j$ on $U_i \cap U_j$. The
values of $a_i$ off $U_i$ are not used.

Source: [J. Lebl, *Tasty Bits of Several Complex Variables* (§4.6, Definition 4.6.7,
p. 154)][lebl2026scv] (not read; unverified). -/
def IsHolomorphicSplitting (V : ι → Set (Fin n → ℂ)) (h : ι → ι → (Fin n → ℂ) → ℂ)
    (a : ι → (Fin n → ℂ) → ℂ) : Prop :=
  (∀ i, DifferentiableOn ℂ (a i) (V i)) ∧ (∀ i, ∀ z ∈ V i, a i z ≠ 0) ∧
    ∀ i j, ∀ z ∈ V i ∩ V j, h i j z = a i z / a j z

/-- **Solvability of the multiplicative Cousin problem.** A set $U \subseteq \mathbb{C}^n$ has
solvable multiplicative Cousin problem if it is open and, for every open cover $(U_i)_i$ of $U$,
indexed by a type, every multiplicative Cousin data $h_{ij}$ on the cover admit a holomorphic
splitting. A set that is not open is not solvable.

Source: [J. Lebl, *Tasty Bits of Several Complex Variables* (§4.6, Definition 4.6.7,
p. 154)][lebl2026scv] (not read; unverified). -/
def MultiplicativeCousinSolvable (U : Set (Fin n → ℂ)) : Prop :=
  IsOpen U ∧ ∀ (ι : Type) (V : ι → Set (Fin n → ℂ)) (h : ι → ι → (Fin n → ℂ) → ℂ),
    IsMultiplicativeCousinData U V h → ∃ a, IsHolomorphicSplitting V h a

end MathlibExt.SeveralComplexVariables
