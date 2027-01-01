/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.RootSystem.Reduced

/-!
# Saturated subsets of the weight lattice

`WeightStrings.saturated` tests descent along every root, using the signed coroot pairing
as the upper bound. `WeightStrings.rules` gives the equivalent test with natural indices.
-/

@[expose] public section

namespace WeightStrings

variable {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
  (P : RootPairing ι ℝ M N)

/-- The weight lattice of a real root pairing `P` consists of all vectors on which every
coroot functional `RootPairing.coroot'` takes an integer value. -/
def lattice : Set M := {x | ∀ i, ∃ z : ℤ, P.coroot' i x = z}

/-- **Saturated subsets of the weight lattice.** For a reduced crystallographic root system,
a set $S$ is saturated if it lies in the weight lattice and, for each $x \in S$, each root
$\alpha$ and every integer $k$ with $0 < k \le \langle x, \alpha^\vee\rangle$, the weight
$x-k\alpha$ belongs to $S$. The predicate uses only the underlying real root pairing `P`.

Source: J. R. Stembridge,
[The partial order of dominant weights](https://websites.umich.edu/~jrs/papers/dominant.pdf),
Adv. Math. 136 (1998), 340–364: §1.2 (not read; unverified). -/
def saturated (S : Set M) : Prop :=
  S ⊆ lattice P ∧ ∀ x ∈ S, ∀ i : ι, ∀ k : ℤ,
    0 < k → (k : ℝ) ≤ P.coroot' i x → x - k • P.root i ∈ S

/-- For a finite reduced crystallographic root system `P` over the reals, subtracting any
integer multiple of a root from a weight gives a weight. A set $S$ is saturated exactly when
it lies in the weight lattice and contains $x-m\alpha$ for every $x\in S$, every root $\alpha$
and every natural number $m$ with $1 \le m \le \langle x, \alpha^\vee\rangle$.
A nonpositive coroot pairing admits no positive integer index.

The assumptions `_finite`, `_system` and `_reduced` retain the finite reduced root system
setting. The proof uses crystallographic integrality but not finiteness, spanning or reduction.

Source: [The Mathlib Community, *Mathlib* (RootPairing.root_coroot'_eq_pairing,
RootPairing.pairingIn and RootPairing.algebraMap_pairingIn)][mathlib-v4-36-0]. -/
theorem rules [_finite : Finite ι] [_system : P.IsRootSystem] [_reduced : P.IsReduced]
    [P.IsCrystallographic] (S : Set M) :
    (∀ x ∈ lattice P, ∀ i : ι, ∀ k : ℤ, x - k • P.root i ∈ lattice P) ∧
    (saturated P S ↔ S ⊆ lattice P ∧ ∀ x ∈ S, ∀ i : ι, ∀ m : ℕ,
      1 ≤ m → (m : ℝ) ≤ P.coroot' i x → x - m • P.root i ∈ S) ∧
    (∀ x : M, ∀ i : ι, P.coroot' i x ≤ 0 →
      ¬ ∃ k : ℤ, 0 < k ∧ (k : ℝ) ≤ P.coroot' i x) := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · intro x hx i k j
    obtain ⟨a, ha⟩ := hx j
    refine ⟨a - k * P.pairingIn ℤ i j, ?_⟩
    have hij : (P.pairingIn ℤ i j : ℝ) = P.coroot' j (P.root i) := by
      simpa using P.algebraMap_pairingIn ℤ i j
    rw [map_sub, map_zsmul, ha, Int.cast_sub, Int.cast_mul, hij, zsmul_eq_mul]
  · rintro ⟨hs, h⟩
    refine ⟨hs, fun x hx i m hm he => ?_⟩
    simpa only [natCast_zsmul] using h x hx i m (Int.natCast_pos.mpr hm) (by simpa using he)
  · rintro ⟨hs, h⟩
    refine ⟨hs, fun x hx i k hk he => ?_⟩
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk.le
    rw [natCast_zsmul]
    exact h x hx i m (Int.natCast_pos.mp hk) (by simpa using he)
  · rintro x i h ⟨k, hk, he⟩
    exact (Int.cast_pos.mpr hk : (0 : ℝ) < k).not_ge (he.trans h)

end WeightStrings
