/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# The sharp no-wrap width for sums on an integer interval

## References

* B. Green, *Additive Combinatorics*, Oxford C3.10 (2025), §4.2, Lemma 4.3(vi).
-/

namespace ZMod
open Finset

private lemma fill (L s t : ℕ) (ht : t ≤ s * L) :
    ∃ f : Fin s → ℕ, (∀ i, f i ≤ L) ∧ ∑ i, f i = t := by
  induction s generalizing t with
  | zero => exact ⟨fun _ => 0, by simp, by simpa using (show 0 = t by grind)⟩
  | succ s ih =>
    have H : t - min t L ≤ s*L := by rw [Nat.succ_mul] at ht; omega
    obtain ⟨f,hf,hs⟩ := ih _ H
    refine ⟨Fin.cons (min t L) f, ?_, ?_⟩
    · intro i; refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simpa using hf j
    · rw [Fin.sum_cons, hs]; omega

/-- **Sharp interval width for reflecting equal sums modulo an integer.**
Let $a\in\mathbb Z$, let $L,s\ge0$ be integers, and let $m>0$ be a natural number. For all
ordered $s$-tuples in $[a,a+L]\cap\mathbb Z$, equality of sums after reduction modulo $m$
implies equality of integer sums if and only if $sL<m$.

Source: B. Green, [*Additive Combinatorics*](https://people.maths.ox.ac.uk/greenbj/papers/C3.10-Oxford-2025.pdf), Oxford C3.10 (2025), §4.2, Lemma 4.3(vi), p. 18 (sufficiency, for $s \ge 2$), and the remark in its proof, p. 19 (not read; unverified), that reduction modulo $m$ is injective on any interval of length at most $m$ (sufficiency, for $s = 1$). The case $s = 0$ and the sharp converse are not in the source; they are derived here. -/
public theorem freiman_interval_mod_iff (a : ℤ) (L s m : ℕ) (hm : 0 < m) :
    (∀ x y : Fin s → ℤ, (∀ i, x i ∈ Set.Icc a (a + L)) →
      (∀ i, y i ∈ Set.Icc a (a + L)) → (∑ i, (x i : ZMod m)) = ∑ i, (y i : ZMod m) →
        (∑ i, x i) = ∑ i, y i) ↔ s * L < m := by
  constructor
  · intro H; by_contra! h
    obtain ⟨f,hf,hs⟩ := fill L s m h
    let x i := a + (f i : ℤ)
    have hx : ∀ i, x i ∈ Set.Icc a (a+L) := fun i => by
      have := hf i; dsimp [x]; exact ⟨by omega,by omega⟩
    have hxsum : ∑ i, x i = (s : ℤ)*a + m := by
      simp [x, Finset.sum_add_distrib, ← Nat.cast_sum,hs]
    have hy : ∀ _ : Fin s, a ∈ Set.Icc a (a+L) := fun _ => ⟨le_rfl,by omega⟩
    have modsum : (∑ i, (x i : ZMod m)) = ∑ _ : Fin s, (a : ZMod m) := by
      simp only [← Int.cast_sum, hxsum, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      simp
    have he := H x (fun _ => a) hx hy modsum
    rw [hxsum] at he; simp at he; omega
  · intro hl x y hx hy hxy
    have bounds (f : Fin s → ℤ) (hf : ∀ i, f i ∈ Set.Icc a (a+L)) :
        (s : ℤ)*a ≤ ∑ i, f i ∧ ∑ i, f i ≤ s*(a+L) := by
      constructor
      · simpa using sum_le_sum (s := univ) (fun i _ => (hf i).1)
      · simpa using sum_le_sum (s := univ) (fun i _ => (hf i).2)
    obtain ⟨xl,xu⟩ := bounds x hx
    obtain ⟨yl,yu⟩ := bounds y hy
    rw [← Int.cast_sum, ← Int.cast_sum, intCast_eq_intCast_iff_dvd_sub] at hxy
    have hstrict : (s : ℤ)*L < m := by exact_mod_cast hl
    by_contra hne
    have hd := sub_ne_zero.mpr (Ne.symm hne)
    rcases lt_or_gt_of_ne hd with h | h
    · have HH := Int.le_of_dvd (neg_pos.mpr h) (dvd_neg.mpr hxy); nlinarith
    · have HH := Int.le_of_dvd h hxy; nlinarith

end ZMod
