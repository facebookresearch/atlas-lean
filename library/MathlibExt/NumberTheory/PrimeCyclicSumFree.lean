/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs
public import MathlibExt.Combinatorics.Additive.DistinctLinkGraph
import Mathlib.Combinatorics.Additive.CauchyDavenport

/-!
# The maximum size of a sum-free subset of a prime cyclic group

Cauchy–Davenport bounds the size of the sumset, which is disjoint from a sum-free set. For
sharpness, take the appropriate congruence class modulo three among the representatives from
zero to $p-1$. Adding two chosen representatives, with or without a wrap modulo $p$, cannot
return to the chosen class.

## References

* I. Haviv and D. Levy, *Symmetric Complete Sum-free Sets in Cyclic Groups*,
  [arXiv:1703.04118v2](https://arxiv.org/abs/1703.04118v2), §1, pp. 1–2, discussion immediately
  before Theorem 1.1 and Theorem 1.1.
-/

namespace MathlibExt.NumberTheory

open Finset MetaMathlibExt
open scoped Pointwise

/-- **Maximum size of a sum-free set modulo a prime.** For every prime $p$, the greatest
cardinality of a subset of $\mathbb Z/p\mathbb Z$ containing no solution to $x+y=z$ is
$\lfloor(p+1)/3\rfloor$. The three elements need not be distinct.

Source: I. Haviv and D. Levy, *Symmetric Complete Sum-free Sets in Cyclic Groups*,
[arXiv:1703.04118v2](https://arxiv.org/abs/1703.04118v2), §1, pp. 1–2. The paragraph before
Theorem 1.1 gives the Cauchy–Davenport upper bound for every prime $p$. Theorem 1.1 recalls
Yap, Diananda–Yap and Rhemtulla–Street's classification for primes other than $3$; attainment
for $p=3$ is proved here. -/
public theorem isGreatest_sumFree_card_zmod (p : ℕ) (hp : p.Prime) :
    IsGreatest {k : ℕ | ∃ S : Finset (ZMod p), IsSumFreeSet (S : Set (ZMod p)) ∧ S.card = k}
      ((p + 1) / 3) := by
  classical
  let : NeZero p := ⟨hp.ne_zero⟩
  let m := (p + 1) / 3
  let r := if p % 3 = 1 then 2 else 1
  let f (i : ℕ) := ((3 * i + r : ℕ) : ZMod p)
  let S := (range m).image f
  have hrep (i : ℕ) (hi : i < m) : 3 * i + r < p := by
    dsimp [m] at hi; dsimp [r]; split <;> omega
  have hval (i : ℕ) (hi : i < m) : (f i).val = 3 * i + r := by
    exact (ZMod.val_natCast p (3 * i + r)).trans (Nat.mod_eq_of_lt (hrep i hi))
  have hS : IsSumFreeSet (S : Set (ZMod p)) := by
    intro x hx y hy hz
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
    obtain ⟨k, hk, he⟩ := mem_image.mp hz
    have h := congrArg ZMod.val he
    rw [hval k (mem_range.mp hk)] at h
    by_cases hl : (f i).val + (f j).val < p
    · rw [ZMod.val_add_of_lt hl, hval i (mem_range.mp hi), hval j (mem_range.mp hj)] at h
      dsimp [r] at h; split at h <;> omega
    · rw [ZMod.val_add_of_le (le_of_not_gt hl), hval i (mem_range.mp hi),
        hval j (mem_range.mp hj)] at h
      rw [hval i (mem_range.mp hi), hval j (mem_range.mp hj)] at hl
      dsimp [r] at h hl; split at h <;> split at hl <;> omega
  constructor
  · refine ⟨S, hS, ?_⟩
    have hinj : Set.InjOn f (range m : Finset ℕ) := by
      intro i hi j hj he
      have h := congrArg ZMod.val he
      rw [hval i (mem_range.mp hi), hval j (mem_range.mp hj)] at h; omega
    exact (card_image_of_injOn hinj).trans (card_range m)
  · rintro k ⟨A, hA, rfl⟩
    rcases A.eq_empty_or_nonempty with rfl | hne
    · simp
    have hd : Disjoint A (A + A) := by
      apply disjoint_left.mpr
      intro x hx hsum
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hsum
      exact hA _ ha _ hb hx
    have hc := card_le_univ (A ∪ (A + A))
    rw [card_union_of_disjoint hd, ZMod.card] at hc
    have hCD := ZMod.cauchy_davenport hp hne hne
    have := card_pos.mpr hne
    omega

end MathlibExt.NumberTheory
