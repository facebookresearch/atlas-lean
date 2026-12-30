/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.RegularWreathProduct
public import Mathlib.GroupTheory.Sylow
public import Mathlib.Data.ZMod.Basic

/-!
# Finite stages for a full Sylow basis

Rather than marking one subgroup for every set of primes, record a subgroup `avoid q`
for each excluded prime `q`. Intersecting these subgroups gives the other envelopes.
The single-prime marks need not be Sylow subgroups at a finite stage.
-/

@[expose] public section

namespace FullSylowBasis

open Nat (Primes)
open RegularWreathProduct

/-- A finite group with a designated subgroup free of `q`-torsion for each prime `q`. -/
structure Stage where
  /-- The ambient group at this stage. -/
  G : Type
  [group : Group G]
  [finite : Finite G]
  /-- The envelope excluding a single prime. -/
  avoid : Primes → Subgroup G
  /-- No element of order `q` belongs to the envelope excluding `q`. -/
  free : ∀ q : Primes, ∀ x ∈ avoid q, x ^ (q : ℕ) = 1 → x = 1

attribute [instance] Stage.group Stage.finite

/-- The mark at `p` lies in all envelopes except the one excluding `p`. -/
def Stage.mark (A : Stage) (p : Primes) : Subgroup A.G :=
  ⨅ (q : Primes) (_ : q ≠ p), A.avoid q

/-- Membership in a mark amounts to passing every other prime's exclusion. -/
theorem Stage.mem_mark {A : Stage} {p : Primes} {x : A.G} :
    x ∈ A.mark p ↔ ∀ q : Primes, q ≠ p → x ∈ A.avoid q := by
  simp only [mark, Subgroup.mem_iInf]

/-- An extension preserving the envelopes and separating every old element outside
`avoid q` from the new `p`-mark in every `p`-subgroup. -/
structure Step (A B : Stage) (p q : Primes) where
  /-- The inclusion of the old group. -/
  emb : A.G →* B.G
  /-- The old group embeds faithfully. -/
  inj : Function.Injective emb
  /-- Exclusions agree on the old group. -/
  reflect : ∀ (r : Primes) (x : A.G), emb x ∈ B.avoid r ↔ x ∈ A.avoid r
  /-- Any `p`-subgroup containing the new mark misses the old elements outside `avoid q`. -/
  separate : ∀ K : Subgroup B.G, IsPGroup p K → B.mark p ≤ K →
    ∀ x : A.G, emb x ∈ K → x ∈ A.avoid q

/-- In the base of a regular wreath product powers are computed pointwise. -/
theorem base_pow {D Q : Type} [Group D] [Group Q] {x : D ≀ᵣ Q} (h : x.right = 1)
    (n : ℕ) (i : Q) : (x ^ n).left i = x.left i ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ', h, ih]

/-- An element of a cyclic group of prime order killed by another prime is trivial,
by `Nat.Coprime.pow_left_bijective`. -/
theorem cyclic_eq_one {p q : Primes} (hne : p ≠ q) {x : Multiplicative (ZMod p)}
    (hx : x ^ (q : ℕ) = 1) : x = 1 := by
  have hc : (Nat.card (Multiplicative (ZMod p))).Coprime (q : ℕ) :=
    (Nat.card_zmod p).symm ▸ (Nat.coprime_primes p.property q.property).mpr (mt Subtype.ext hne)
  exact hc.pow_left_bijective.injective (hx.trans (one_pow _).symm)

end FullSylowBasis
