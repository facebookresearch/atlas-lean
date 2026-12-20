/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import MathlibExt.Combinatorics.Additive.DistinctLinkGraph
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic.Linarith

/-!
# A sum-free subset of more than one third of a set of integers

Choose a prime $p=3q-1$ larger than every absolute value in the input. The residues from $q$ up
to $2q-1$ form a sum-free set of size $q$. Averaging inverse images over all dilations gives the
strict bound because $3q>p$ and the input is nonempty.

## References

* Y. Zhao, *Probabilistic Methods in Combinatorics*, MIT 18.226, Fall 2020, §2.2, Theorem 2.2.1
  and Remark 2.2.2, p. 12. <https://yufeizhao.com/pm/fa20/probmethod_notes.pdf>
-/

namespace MathlibExt.NumberTheory

open Finset MetaMathlibExt

/-- **A large sum-free subset of a set of nonzero integers.** Every nonempty finite set $A$ of
nonzero integers contains a subset $B$ with $3|B|\ge |A|+1$ such that $x+y\notin B$ whenever
$x,y\in B$, including when $x=y$.

Source: Y. Zhao, *Probabilistic Methods in Combinatorics*, MIT 18.226, Fall 2020, §2.2,
Theorem 2.2.1 and Remark 2.2.2, p. 12; the strict improvement over Erdős's one-third bound is
attributed there to Alon and Kleitman. <https://yufeizhao.com/pm/fa20/probmethod_notes.pdf> -/
public theorem exists_sumFree_subset_third (A : Finset ℤ) (hne : A.Nonempty) (h0 : 0 ∉ A) :
    ∃ B ⊆ A, IsSumFreeSet (B : Set ℤ) ∧ A.card + 1 ≤ 3 * B.card := by
  classical
  obtain ⟨p, hpA, hp, hp3⟩ := Nat.forall_exists_prime_gt_and_modEq (A.sup Int.natAbs)
    (q := 3) (a := 2) (by decide) (by decide)
  let : Fact p.Prime := ⟨hp⟩
  let q := (p + 1) / 3
  have hq : p + 1 = 3 * q := by change p % 3 = 2 at hp3; dsimp [q]; omega
  have hpos := hp.two_le
  let E := (Ico q (2 * q)).image (fun i : ℕ ↦ (i : ZMod p))
  have hmem (x : ZMod p) : x ∈ E ↔ q ≤ x.val ∧ x.val < 2 * q := by
    constructor
    · rintro hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      obtain ⟨hi₁, hi₂⟩ := mem_Ico.mp hi
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : i < p)] using And.intro hi₁ hi₂
    · intro hx
      exact mem_image.mpr ⟨x.val, mem_Ico.mpr hx, ZMod.natCast_zmod_val x⟩
  have hcard : E.card = q := by
    have hi : Set.InjOn (fun i : ℕ ↦ (i : ZMod p)) (Ico q (2 * q) : Finset ℕ) := by
      intro x hx y hy he
      obtain ⟨_, hx⟩ := mem_Ico.mp hx; obtain ⟨_, hy⟩ := mem_Ico.mp hy
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : x < p),
        Nat.mod_eq_of_lt (by omega : y < p)] using congrArg ZMod.val he
    change ((Ico q (2 * q)).image _).card = q
    rw [card_image_of_injOn hi, Nat.card_Ico]; omega
  have hfree : IsSumFreeSet (E : Set (ZMod p)) := by
    intro x hx y hy he
    obtain ⟨hx₁, hx₂⟩ := (hmem x).mp hx; obtain ⟨hy₁, hy₂⟩ := (hmem y).mp hy
    obtain ⟨hz₁, hz₂⟩ := (hmem _).mp he
    by_cases hc : x.val + y.val < p
    · rw [ZMod.val_add_of_lt hc] at hz₁ hz₂; omega
    · rw [ZMod.val_add_of_le (by omega : p ≤ x.val + y.val)] at hz₁ hz₂; omega
  let B (m : ZMod p) := A.filter (fun a : ℤ ↦ m * (a : ZMod p) ∈ E)
  have hcount (a : ℤ) (ha : a ∈ A) :
      ∑ m : ZMod p, (if m * (a : ZMod p) ∈ E then 1 else 0 : ℕ) = q := by
    have ha0 : a ≠ 0 := fun e ↦ h0 (e ▸ ha)
    have hlt := (le_sup (f := Int.natAbs) ha).trans_lt hpA
    have hz : (a : ZMod p) ≠ 0 := by
      intro H
      have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp H
      have hn : p ∣ a.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hd
      exact hlt.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr ha0) hn)
    have hh := Equiv.sum_comp (Equiv.mulRight₀ (a : ZMod p) hz)
      (fun z ↦ (if z ∈ E then 1 else 0 : ℕ))
    simpa [hcard] using hh
  have htotal : ∑ m : ZMod p, (B m).card = A.card * q := by
    simp only [B, card_filter, sum_comm (s := univ) (t := A)]
    calc ∑ a ∈ A, ∑ m : ZMod p, (if m * (a : ZMod p) ∈ E then 1 else 0 : ℕ) =
        ∑ _a ∈ A, q := sum_congr rfl (fun a ha ↦ hcount a ha)
      _ = _ := by simp
  have H : ∃ m, A.card < 3 * (B m).card := by
    by_contra! H
    have hs := sum_le_sum (s := (univ : Finset (ZMod p))) (fun m _ ↦ H m)
    rw [← mul_sum, htotal, sum_const, card_univ, ZMod.card, nsmul_eq_mul] at hs
    have hlt := Nat.mul_lt_mul_of_pos_left (by omega : p < 3 * q) (card_pos.mpr hne)
    nlinarith
  obtain ⟨m, hm⟩ := H
  refine ⟨B m, filter_subset .., ?_, hm⟩
  intro x hx y hy he
  have hz := (mem_filter.mp he).2
  rw [Int.cast_add, mul_add] at hz
  exact hfree _ (mem_filter.mp hx).2 _ (mem_filter.mp hy).2 hz

end MathlibExt.NumberTheory
