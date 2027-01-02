/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Data.Nat.Find
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Reduced loops through right cosets

A prefix of a reduced word records a vertex along its path in the right coset graph.
-/

namespace FreeGroup

open MulOpposite
open scoped Pointwise

variable {X : Type*}

-- Among the four signs of two distinct generators, at least one avoids three forbidden letters.
private theorem exists_letter_ne [nontriv : Nontrivial X] (a b c : X × Bool) :
    ∃ z : X × Bool, z ≠ a ∧ z ≠ b ∧ z ≠ c := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  by_contra! h
  have covered (z : X × Bool) : z = a ∨ z = b ∨ z = c := or_iff_not_imp_left.mpr fun ha ↦
    or_iff_not_imp_left.mpr (h z ha)
  grind [covered (x, false), covered (x, true), covered (y, false), covered (y, true)]

-- For an absent endpoint the choice of forbidden letter is immaterial.
private def forbidden (o : Option (X × Bool)) (d : X × Bool) : X × Bool :=
  ((o.getD d).1, !(o.getD d).2)

private theorem compatible_of_ne {o : Option (X × Bool)} {d z x : X × Bool}
    (hz : z ≠ forbidden o d) (hx : x ∈ o) (he : z.1 = x.1) : z.2 = x.2 := by
  rw [Option.mem_def.mp hx] at hz
  exact Bool.ne_not.mp fun h ↦ hz (Prod.ext he h)

private theorem reduced_bridge {u v : List (X × Bool)} (hu : IsReduced u) (hv : IsReduced v)
    {d z : X × Bool} (hl : z ≠ forbidden u.getLast? d) (hr : z ≠ forbidden v.head? d) :
    IsReduced ((u ++ [z]) ++ v) := by
  rw [List.append_assoc, List.singleton_append]
  apply List.IsChain.append hu (List.isChain_cons.mpr ⟨fun x hx ↦ compatible_of_ne hr hx, hv⟩)
  intro x hx y hy hxy
  obtain rfl : z = y := Option.some.inj (Option.mem_def.mp hy)
  exact (compatible_of_ne hl hx hxy.symm).symm

variable [decX : DecidableEq X] {N : Subgroup (FreeGroup X)}

-- Insert a single letter after the prescribed prefix, then conjugate a nonidentity element.
private theorem exists_mem_with_prefix [nontriv : Nontrivial X] [normal : N.Normal]
    {k : FreeGroup X} (hk : k ∈ N) (hk₁ : k ≠ 1) (g : FreeGroup X) :
    ∃ h ∈ N, g.toWord <+: h.toWord := by
  let d := (Classical.arbitrary X, false)
  obtain ⟨z, hz, hkz, hiz⟩ := exists_letter_ne (forbidden g.toWord.getLast? d)
    (forbidden k.toWord.head? d) (forbidden k⁻¹.toWord.head? d)
  let u := g.toWord ++ [z]
  have leftRed : IsReduced (u ++ k.toWord) :=
    reduced_bridge isReduced_toWord isReduced_toWord hz hkz
  have revRed : IsReduced (u ++ k⁻¹.toWord) :=
    reduced_bridge isReduced_toWord isReduced_toWord hz hiz
  have rightRed : IsReduced (k.toWord ++ invRev u) := by
    simpa only [toWord_inv, invRev_append, invRev_invRev] using
      (isReduced_iff_reduce_eq.mpr ((reduce_invRev).trans (congrArg invRev revRed.reduce_eq)))
  have reduced := leftRed.append_overlap rightRed (toWord_eq_nil_iff.not.mpr hk₁)
  refine ⟨mk u * k * (mk u)⁻¹, normal.conj_mem k hk _, ?_⟩
  rw [← mk_toWord (x := k), inv_mk, mul_mk, mul_mk, toWord_mk, reduced.reduce_eq]
  exact ⟨[z] ++ k.toWord ++ invRev u, by simp [u, List.append_assoc]⟩

omit decX in
private theorem exists_positive_period [uniq : Unique X] {k : FreeGroup X} (hk : k ∈ N)
    (hk₁ : k ≠ 1) : ∃ m : ℕ, 0 < m ∧ of (default : X) ^ m ∈ N := by
  have rep : of (default : X) ^ equivIntOfUnique k = k := equivIntOfUnique.symm_apply_apply k
  rw [← rep] at hk hk₁
  generalize equivIntOfUnique k = r at hk hk₁
  cases r with
  | ofNat n =>
    exact ⟨n, Nat.pos_of_ne_zero fun hn ↦ hk₁ (by simp [hn]), by simpa using hk⟩
  | negSucc n =>
    exact ⟨n + 1, Nat.succ_pos n, N.inv_mem_iff.mp (by simpa only [zpow_negSucc] using hk)⟩

-- Traversing the shortest positive period visits every residue class of exponents.
private theorem exists_loop_of_period (x : X) (r : ℤ) (per : ∃ m : ℕ, 0 < m ∧ of x ^ m ∈ N) :
    ∃ h ∈ N, ∃ i ≤ h.toWord.length,
      op (mk (h.toWord.take i)) • (N : Set (FreeGroup X)) =
        op (of x ^ r) • (N : Set (FreeGroup X)) := by
  classical
  let m := Nat.find per
  obtain ⟨hm, hp⟩ : 0 < m ∧ of x ^ m ∈ N := Nat.find_spec per
  let i := (r % (m : ℤ)).toNat
  have h₀ := Int.emod_nonneg r (b := (m : ℤ)) (by omega)
  have hi : i ≤ m := ((Int.toNat_lt h₀).mpr (Int.emod_lt_of_pos r (by omega))).le
  refine ⟨of x ^ m, hp, i, by simpa using hi, ?_⟩
  rw [toWord_of_pow, List.take_replicate, min_eq_left hi, ← toWord_of_pow, mk_toWord,
    rightCoset_eq_iff, ← zpow_natCast (of x) i, ← zpow_sub]
  have diff : r - (i : ℤ) = (m : ℤ) * (r / m) := by
    rw [Int.toNat_of_nonneg h₀, Int.emod_def]
    omega
  rw [diff, zpow_mul, zpow_natCast]
  exact N.zpow_mem hp _

/-- **Reduced loops for a nontrivial normal subgroup visit every right coset.**
Let $N$ be a nontrivial normal subgroup of the free group on $X$. For every $g$ there is
an $h\in N$ whose reduced word has a prefix representing $p$ with $Np=Ng$. The prefix may
be empty. Thus the loop based at $N$ read along the reduced word of $h$ visits $Ng$.
The proof here does not require the basis to be finite.

Source: [I. Kapovich and A. Myasnikov, *Stallings foldings and subgroups of free groups*
(Definition 3.5 and the proofs of Theorems 5.1 and 8.14)][kapovich2002stallings]. -/
public theorem exists_rightCoset_eq_prefix_of_normal (N : Subgroup (FreeGroup X))
    [normal : N.Normal] (hN : N ≠ ⊥) (g : FreeGroup X) :
    ∃ h ∈ N, ∃ i ≤ h.toWord.length,
      op (mk (h.toWord.take i)) • (N : Set (FreeGroup X)) = op g • (N : Set (FreeGroup X)) := by
  obtain ⟨k, hk⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hN
  have hk₁ : (k : FreeGroup X) ≠ 1 := fun he ↦ hk (Subtype.ext he)
  rcases subsingleton_or_nontrivial X with hs | hnt
  · rcases (subsingleton_iff_isEmpty_or_unique X).mp hs with hempty | ⟨⟨instUnique⟩⟩
    · exact (hk₁ (Subsingleton.elim _ _)).elim
    · have rep : of (default : X) ^ equivIntOfUnique g = g := equivIntOfUnique.symm_apply_apply g
      rw [← rep]
      exact exists_loop_of_period _ _ (exists_positive_period k.property hk₁)
  · obtain ⟨h, hh, w, hw⟩ := exists_mem_with_prefix k.property hk₁ g
    refine ⟨h, hh, g.toWord.length, ?_, ?_⟩
    · simp [← hw]
    · rw [← hw, List.take_left, mk_toWord]

end FreeGroup
