/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.StanleyStembridge.Parabolic

/-!
# Recognizing the row shape of a column word

The number of occurrences of zero-based column `c` in a tableau is the number of rows
longer than `c`. These tail counts determine a partition. In a parabolic history each
block contributes exactly one occurrence of every column smaller than its block size.
-/

namespace StanleyStembridge

variable {n : ℕ}

/-- A column word has row shape `p` when each zero-based column occurs once for each part
of `p` longer than its index. -/
@[expose] public def HasRowShape (w : Fin n → Fin n) (p : Nat.Partition n) : Prop :=
  ∀ c : ℕ, (Finset.univ.filter fun i => (w i).val = c).card = (p.parts.filter (c < ·)).card

private theorem tail_succ (L : Multiset ℕ) (c : ℕ) : (L.filter (c < ·)).card =
    (L.filter (c + 1 < ·)).card + L.count (c + 1) := by
  induction L using Multiset.induction_on with
  | empty => simp
  | cons k L ih =>
    by_cases h : c < k <;> by_cases h' : c + 1 < k <;> by_cases he : k = c + 1 <;>
      simp [h, h', he, eq_comm] <;> omega

/-- A word cannot have two different row shapes. -/
public theorem HasRowShape.unique {w : Fin n → Fin n} {p q : Nat.Partition n}
    (hp : HasRowShape w p) (hq : HasRowShape w q) : p = q := by
  apply Nat.Partition.ext
  apply Multiset.ext.mpr
  intro k
  cases k with
  | zero =>
    have h (p : Nat.Partition n) : 0 ∉ p.parts := fun hm => (p.parts_pos hm).false
    simp [Multiset.count_eq_zero_of_notMem, h]
  | succ k =>
    have h₁ := (hp k).symm.trans (hq k)
    have h₂ := (hp (k + 1)).symm.trans (hq (k + 1))
    have h₃ := tail_succ p.parts k
    have h₄ := tail_succ q.parts k
    omega

/-- Position permutations preserve the row-shape condition. -/
public theorem hasRowShape_comp {w : Fin n → Fin n} {s : Equiv.Perm (Fin n)} {p : Nat.Partition n} :
    HasRowShape (w ∘ s) p ↔ HasRowShape w p := by
  have he (c : ℕ) : (Finset.univ.filter fun i => (w (s i)).val = c).card =
      (Finset.univ.filter fun i => (w i).val = c).card := by
    simp only [Finset.card_filter]
    exact Equiv.sum_comp s (fun j => if (w j).val = c then (1 : ℕ) else 0)
  simp only [HasRowShape, Function.comp_apply, he]

namespace Hessenberg

/-- The block-size partition: its parts are the nonzero cardinalities of the cut fibers. -/
@[expose] public def blockPartition (e : Hessenberg n) : Nat.Partition n :=
  Nat.Partition.ofSums n (Finset.univ.val.map e.size) (by
    change ∑ k, e.size k = n
    simpa only [Fintype.card_sigma, Fintype.card_fin, size] using
      Fintype.card_congr (Equiv.sigmaFiberEquiv e.block))

private theorem block_columns {e : Hessenberg n} (h : e.Parabolic) {b c : Fin n} :
    (∃ i, e.block i = b ∧ e.canonicalWord i = c) ↔ c.val < e.size b := by
  let B := Finset.univ.filter fun i => e.block i = b
  let C := B.image e.canonicalWord
  have hB (i : Fin n) : i ∈ B ↔ e.block i = b := by simp [B]
  have hC (j : Fin n) : j ∈ C ↔ ∃ i, e.block i = b ∧ e.canonicalWord i = j := by simp [C, B]
  have hcard : C.card = e.size b := by
    have hinj : Set.InjOn e.canonicalWord (B : Set (Fin n)) := by
      intro i hi j hj he
      have hi' : e.cut i = b.val := congrArg Fin.val ((hB i).mp hi)
      have hj' : e.cut j = b.val := congrArg Fin.val ((hB j).mp hj)
      have hd : i.val - e.cut i = j.val - e.cut j := congrArg Fin.val he
      have h₁ := e.bound i; have h₂ := e.bound j
      exact Fin.ext (by omega)
    exact (Finset.card_image_of_injOn hinj).trans (Fintype.card_subtype _).symm
  rw [← hcard, ← hC]
  apply mem_initial_iff
  intro x y hxy hy
  obtain ⟨i, hi, hyi⟩ := (hC y).mp hy
  have h₁ : e.cut i = b.val := congrArg Fin.val hi
  have h₂ : i.val - e.cut i = y.val := congrArg Fin.val hyi
  have h₃ := e.bound i
  have hj : b.val + x.val ≤ i.val := by omega
  let j : Fin n := ⟨b.val + x.val, hj.trans_lt i.isLt⟩
  have hc := constant_window h (show e.cut i ≤ j.val by dsimp [j]; omega) (show j ≤ i from hj)
  exact (hC x).mpr ⟨j, Fin.ext (hc.trans h₁),
    Fin.ext (show b.val + x.val - e.cut j = x.val by omega)⟩

private theorem tail_blocks (e : Hessenberg n) (c : ℕ) :
    (e.blockPartition.parts.filter (c < ·)).card =
      (Finset.univ.filter (fun k => c < e.size k)).card := by
  let L := Finset.univ.val.map e.size
  have hf : (L.filter (· ≠ 0)).filter (c < ·) = L.filter (c < ·) := by
    rw [Multiset.filter_filter]
    congr 1
    funext k; apply propext; omega
  change ((L.filter (· ≠ 0)).filter (c < ·)).card = _
  rw [hf, Multiset.filter_map, Multiset.card_map]
  rfl

/-- In the canonical word for a parabolic cut the row lengths are exactly the nonempty
block sizes: each block of size greater than `c` contributes one occurrence of column `c`. -/
public theorem canonical_shape {e : Hessenberg n} (h : e.Parabolic) :
    HasRowShape e.canonicalWord e.blockPartition := by
  intro c
  rw [tail_blocks]
  by_cases hc : c < n
  · let z : Fin n := ⟨c, hc⟩
    apply Finset.card_bij (fun i _ => e.block i)
    · intro i hi
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, (block_columns (b := e.block i) (c := z) h).mp
        ⟨i, rfl, Fin.ext (Finset.mem_filter.mp hi).2⟩⟩
    · intro i hi j hj he
      have hcut : e.cut i = e.cut j := congrArg Fin.val he
      have h₁ : i.val - e.cut i = c := (Finset.mem_filter.mp hi).2
      have h₂ : j.val - e.cut j = c := (Finset.mem_filter.mp hj).2
      have h₃ := e.bound i; have h₄ := e.bound j
      exact Fin.ext (by omega)
    · intro b hb
      obtain ⟨i, hi, hz⟩ := (block_columns (b := b) (c := z) h).mpr (Finset.mem_filter.mp hb).2
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Fin.val hz⟩, hi⟩
  · have hs (k : Fin n) : e.size k ≤ n := by
      simpa [size, Fintype.card_subtype] using
        Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => e.block i = k)
    have h₁ (k : Fin n) : ¬(e.canonicalWord k).val = c := by
      have he := (e.canonicalWord k).isLt; omega
    have h₂ (k : Fin n) : ¬c < e.size k := by have he := hs k; omega
    simp [h₁, h₂]

end Hessenberg
end StanleyStembridge
