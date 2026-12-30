/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.StanleyStembridge.HistoryConsecutive
import Mathlib.Tactic.Ring

/-!
# The consecutive-cut modular law on histories

Interchange the columns of the two entries on opposite sides of the varying threshold.
If one recurs before the changed input, a shared exterior factor is already zero. Otherwise
the two-insertion scalar identity applies to the earlier and later windows.
-/

namespace StanleyStembridge.History

variable {n : ℕ}

private theorem joint {e : Hessenberg n} (w : Fin n → ℕ) {a b i : Fin n} (hb : b.val = a.val + 1)
    (hbi : b < i) {p q : ℕ} (ha : e.cut a = p) (hb' : e.cut b = p) (hi : e.cut i = q)
    (hn : ∀ k ∉ ({a, b, i} : Finset (Fin n)), e.cut k ≠ b.val) :
    let w' := w ∘ Equiv.swap a b
    let S := segment w p a
    weight e w + weight e w' = outside {a,b,i} e w *
      (Maya.weight S (w a) * Maya.weight (insert (w a) S) (w b) *
        Maya.weight (segment w q i) (w i) +
       Maya.weight S (w b) * Maya.weight (insert (w b) S) (w a) *
        Maya.weight (segment w' q i) (w i)) := by
  dsimp only
  have hba : a.val < b.val := by omega
  have hab : a ≠ b := fun h => hba.ne (congrArg Fin.val h)
  have hai : a < i := (show a < b from hba).trans hbi
  have hp : p ≤ a.val := ha ▸ e.bound a
  have hright (f : Fin n → ℕ) : segment f p b = insert (f a) (segment f p a) := by
    rw [hb, segment_right f a hp]
  rw [weight_three e w hab hai.ne hbi.ne, weight_three e _ hab hai.ne hbi.ne,
    outside_swap e w hb (by simp) (by simp) hn]
  simp only [step, hi, ha, hb', hright, Function.comp_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hai.ne.symm hbi.ne.symm,
    segment_swap w hb (p := p) (by omega) (Fin.val_ne_of_ne hab), mul_add]

/-- For a consecutive-cut triple, histories paired by transposing the two consecutive labels
at the cut satisfy the midpoint law, including coincidences of their columns. -/
public theorem consecutive_pair {lo mid hi : Hessenberg n} (w : Fin n → ℕ) (hw : ∀ k, w k ≠ 0)
    {i a b : Fin n} (hb : b.val = a.val + 1) (he : mid.cut a = mid.cut b)
    (hl : lo.RaiseAt mid i a) (hh : mid.RaiseAt hi i b) :
    let w' := w ∘ Equiv.swap a b
    2 * (weight mid w + weight mid w') =
      (weight lo w + weight lo w') + (weight hi w + weight hi w') := by
  dsimp only
  have hbi : b < i := by have he := hi.bound i; have he' := hh.2.1; omega
  have hai : a < i := by change a.val < i.val; omega
  let U : Finset (Fin n) := {a,b,i}
  have cutL (k) (hk : k ∉ U) := hl.2.2 k (show k ≠ i from fun h => hk (h ▸ by simp [U]))
  have cutH (k) (hk : k ∉ U) := (hh.2.2 k (show k ≠ i from fun h => hk (h ▸ by simp [U]))).symm
  have earlier {k : Fin n} (hk : k < i) : mid.cut k ≤ a.val :=
    (hl.2.2 k hk.ne).symm.trans_le ((lo.mono hk.le).trans_eq hl.1)
  have noCut (k) (hk : k ∉ U) : mid.cut k ≠ b.val := by
    have hn : k ≠ i := fun h => hk (h ▸ by simp [U])
    rcases lt_or_gt_of_ne hn with h | h
    · have hk' := earlier h; omega
    · have hk' := hi.mono h.le; rw [hh.2.1, cutH k hk] at hk'; omega
  rw [joint w hb hbi rfl he.symm hh.1 noCut,
    joint w hb hbi (hl.2.2 a hai.ne) ((hl.2.2 b hbi.ne).trans he.symm) hl.1
      (fun k hk => cutL k hk ▸ noCut k hk),
    joint w hb hbi (hh.2.2 a hai.ne).symm ((hh.2.2 b hbi.ne).symm.trans he.symm) hh.2.1
      (fun k hk => cutH k hk ▸ noCut k hk), outside_congr U lo mid w cutL,
    outside_congr U hi mid w cutH]
  let T := segment w (b.val + 1) i
  have hlow (f : Fin n → ℕ) : segment f a i =
      insert (f a) (insert (f b) (segment f (b.val + 1) i)) := by
    rw [segment_left f a hai, ← hb, segment_left f b hbi]
  have hswap : segment (w ∘ Equiv.swap a b) (b.val + 1) i = T :=
    segment_swap w hb (by omega) (Fin.val_ne_of_ne hbi.ne.symm)
  have hmid (f : Fin n → ℕ) : segment f b i = insert (f b) (segment f (b.val + 1) i) :=
    segment_left f b hbi
  simp only [hlow, hmid, hswap, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  have zero_if (j : Fin n) (hj : j = a ∨ j = b) (h : w j ∈ T) : outside U mid w = 0 := by
    obtain hz | ⟨k, hbk, hki, heq⟩ := mem_segment.mp h
    · exact (hw j hz).elim
    have hkU : k ∉ U := by simp [U]; omega
    apply Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hkU⟩)
    apply Maya.weight_of_mem
    refine mem_segment.mpr (.inr ⟨j, ?_, ?_, heq.symm⟩)
    · have hm := earlier (show k < i from hki); rcases hj with rfl | rfl <;> omega
    · rcases hj with rfl | rfl <;> omega
  dsimp only [U] at zero_if ⊢
  by_cases hca : w a ∈ T
  · simp only [zero_if a (.inl rfl) hca, zero_mul, mul_zero, add_zero]
  by_cases hcb : w b ∈ T
  · simp only [zero_if b (.inr rfl) hcb, zero_mul, mul_zero, add_zero]
  rw [← mul_add, ← mul_assoc, mul_comm 2, mul_assoc]
  exact congrArg (fun v => outside U mid w * v)
    (consecutive_scalar _ T (zero_mem w (mid.cut a) a) (zero_mem ..) hca hcb (w i))

end StanleyStembridge.History
