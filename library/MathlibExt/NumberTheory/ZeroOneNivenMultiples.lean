/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Zero-one multiples with prescribed digit sum

Among the infinitely many powers of the base, infinitely many have the same residue modulo
$k$. Select $k$ distinct such powers. Their sum is divisible by $k$, and its digits record
the selected positions without carrying.

## References

* H. Fredricksen, E. J. Ionascu, F. Luca and P. Stănică, *Minimal Niven numbers*, §2, p. 2,
  [arXiv:0803.0477v1](https://arxiv.org/abs/0803.0477v1).
-/

namespace Nat

open Finset

private lemma power_mask (b : ℕ) (S : Finset ℕ) (n : ℕ) :
    let L := (List.range n).map (fun i ↦ if i ∈ S then 1 else 0)
    ofDigits b L = ∑ i ∈ range n, (if i ∈ S then b^i else 0) ∧
    L.sum = ((range n).filter (· ∈ S)).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h₁,h₂⟩ := ih
    dsimp only at h₁ h₂ ⊢
    rw [List.range_succ, List.map_append, ofDigits_append, List.sum_append, sum_range_succ,
      h₁, h₂, range_add_one, filter_insert]
    by_cases H : n ∈ S <;> simp [H]

/-- **A zero-one multiple with prescribed digit sum.** In every base $b\ge2$, every positive
integer $k$ has a positive multiple $N$ all of whose digits are zero or one, with digit sum
exactly $k$.

Source: H. Fredricksen, E. J. Ionascu, F. Luca and P. Stănică, *Minimal Niven numbers*, §2,
p. 2, [arXiv:0803.0477v1](https://arxiv.org/abs/0803.0477v1), existence construction, for $k$ coprime to $b$; the zero-one property for every $k$ is derived here. -/
public theorem exists_zero_one_multiple_digit_sum {b k : ℕ} (hb : 1 < b) (hk : 0 < k) :
    ∃ N : ℕ, 0 < N ∧ k ∣ N ∧ (b.digits N).sum = k ∧ ∀ d ∈ b.digits N, d = 0 ∨ d = 1 := by
  classical
  have : NeZero k := ⟨hk.ne'⟩
  let f (i : ℕ) := (b : ZMod k)^i
  obtain ⟨r, hr⟩ := Finite.exists_infinite_fiber f
  obtain ⟨S,hS,hcard⟩ := (Set.infinite_coe_iff.mp hr).exists_subset_card_eq k
  let n := S.sup id + 1
  have hcover : S ⊆ range n := fun i hi ↦ mem_range.mpr (Nat.lt_succ_of_le
    (le_sup (f := id) hi))
  have he : (range n).filter (· ∈ S) = S := by
    ext i; simp only [mem_filter]; exact ⟨And.right, fun h ↦ ⟨hcover h,h⟩⟩
  let L : List ℕ := (List.range n).map (fun i ↦ if i ∈ S then 1 else 0)
  have digit (d : ℕ) (hd : d ∈ L) : d = 0 ∨ d = 1 := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hd; split <;> simp
  have hL : L ∈ {L : List ℕ | L.length = n ∧ ∀ x ∈ L, x < b} :=
    ⟨by simp [L], fun x hx ↦ by rcases digit x hx with h | h <;> omega⟩
  obtain ⟨hval, hsum⟩ := power_mask b S n
  change ofDigits b L = _ at hval; change L.sum = _ at hsum
  rw [← sum_filter, he] at hval; rw [he, hcard] at hsum
  have hpos := sum_le_ofDigits L (by omega : 1 ≤ b)
  refine ⟨ofDigits b L, by omega, (ZMod.natCast_eq_zero_iff _ k).mp ?_,
    (sum_digits_ofDigits_eq_sum hb hL).trans hsum, ?_⟩
  · rw [hval, Nat.cast_sum]
    calc ∑ i ∈ S, ((b^i : ℕ) : ZMod k) = ∑ _i ∈ S, r := by
           apply sum_congr rfl; intro i hi
           simpa [f] using (show f i = r from hS hi)
         _ = 0 := by simp [hcard, nsmul_eq_mul]
  · intro d hd; apply digit
    have H := mem_digitsAppend_of_mem_digits n d hd
    rwa [(setInvOn_digitsAppend_ofDigits hb n).1 hL] at H

end Nat
