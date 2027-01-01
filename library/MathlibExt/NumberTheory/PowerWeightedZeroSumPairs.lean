/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.WeightedZeroSumCosets
public import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Zero-sum-free pairs for power weights in a prime field

When `p ≡ 1 (mod k)` and `k ≥ 2`, the `k`-th powers form a subgroup of index `k` in the
units modulo the prime `p`. A unit outside this subgroup gives two distinct cosets.
The criterion `pair_no_weightedZeroSum_iff` then gives a pair with no weighted zero sum.

Source: Santanu Mondal, Krishnendu Paul and Shameek Paul, *On Unit-Weighted Zero-Sum
Constants of ℤₙ*, INTEGERS 24 (2024), Article A38, Lemma 7.6 and Corollary 7.8.
-/

namespace MetaMathlibExt

set_option quotPrecheck false in
/-- The set of positive `k` such that every length-`k` sequence in `M` has an `A`-weighted
zero-sum subsequence; `D_A(M)` is its least element. -/
local notation "davenportSet" R:max M:max A:max => {k : ℕ | 0 < k ∧ ∀ x : Fin k → M,
  ∃ I : Finset (Fin k), I.Nonempty ∧
    ∃ a : Fin k → R, (∀ i ∈ I, a i ∈ A) ∧ ∑ i ∈ I, a i • x i = 0}

/-- **Weighted zero-sum free pairs for $k$-th power weights modulo a prime.** Let $k \ge 2$, let
$p$ be a prime with $p \equiv 1 \pmod k$, and let $U(p)^k = \{u^k : u \in \mathbb{Z}_p^\times\}$.
Then some sequence $x_1, x_2$ in $\mathbb{Z}_p$ has no $U(p)^k$-weighted zero-sum subsequence:
there is no nonempty $I \subseteq \{1, 2\}$ with weights $a_i \in U(p)^k$ for $i \in I$ such that
$\sum_{i \in I} a_i x_i = 0$.

Hence the weighted Davenport constant $D_{U(p)^k}(p)$, the least positive $k'$ such that every
sequence of length $k'$ in $\mathbb{Z}_p$ has a $U(p)^k$-weighted zero-sum subsequence, is at
least $3$.

Source: Santanu Mondal, Krishnendu Paul and Shameek Paul, *On Unit-Weighted Zero-Sum Constants
of `ℤ_n`*, INTEGERS 24 (2024), Article A38, Corollary 7.8 (`integers-2024-A38-cor-7-8`). -/
public theorem davenport_unit_pow_ge_three {k p : ℕ} (hk : 2 ≤ k) (hp : p.Prime)
    (hpk : p % k = 1) :
    2 ∉ davenportSet (ZMod p) (ZMod p) {x : ZMod p | ∃ u : ZMod p, IsUnit u ∧ x = u ^ k} := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let A := (powMonoidHom k : (ZMod p)ˣ →* (ZMod p)ˣ).range
  have hdvd : k ∣ p - 1 := by
    refine ⟨p / k, ?_⟩
    have h := Nat.mod_add_div p k
    rw [hpk] at h
    omega
  have hindex : A.index = k := by
    change (powMonoidHom k : (ZMod p)ˣ →* (ZMod p)ˣ).range.index = k
    rw [IsCyclic.index_powMonoidHom_range, Nat.card_units, Nat.card_zmod, Nat.gcd_eq_right hdvd]
  obtain ⟨g, hg⟩ : ∃ g : (ZMod p)ˣ, g ∉ A := by
    apply not_forall.mp
    intro hall
    have htop : A = ⊤ := top_unique fun x _ => hall x
    have := Subgroup.index_eq_one.mpr htop
    omega
  have hq : (QuotientGroup.mk (1 : (ZMod p)ˣ) : (ZMod p)ˣ ⧸ A) ≠
      QuotientGroup.mk g := by
    intro he
    apply hg
    rw [QuotientGroup.eq] at he
    simpa using he
  let s : ZMod p := -(g : ZMod p)
  have hs : s ≠ 0 := neg_ne_zero.mpr g.ne_zero
  have hu1 : Units.mk0 (1 : ZMod p) one_ne_zero = 1 := by
    apply Units.ext
    rfl
  have hug : Units.mk0 (-s) (neg_ne_zero.mpr hs) = g := by
    apply Units.ext
    exact neg_neg (g : ZMod p)
  have hno := (pair_no_weightedZeroSum_iff A (x := (1 : ZMod p)) (y := s)
    one_ne_zero hs).mpr (by simpa only [hu1, hug] using hq)
  intro h
  obtain ⟨I, hI, a, ha, hsum⟩ := h.2 ![(1 : ZMod p), s]
  refine hno ⟨I, hI, a, ?_, ?_⟩
  · intro i hi
    obtain ⟨w, ⟨u, rfl⟩, haw⟩ := ha i hi
    refine ⟨u ^ k, ?_, ?_⟩
    · exact ⟨u, rfl⟩
    · simpa using haw.symm
  · simpa only [smul_eq_mul] using hsum

end MetaMathlibExt
