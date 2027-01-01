/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.StanleyStembridge.HistoryFactors
import Mathlib.Tactic.Ring

/-!
# The neighboring-input modular law on histories

For neighboring inputs the paired two-step calculation is the mixed Maya identity. Every
later column factor is unchanged by interchanging the two inputs because their separating
index is not a cut value.
-/

namespace StanleyStembridge.History

variable {n : ℕ}

private theorem sum_pair {e : Hessenberg n} (w : Fin n → ℕ) {i j : Fin n} (hj : j.val = i.val + 1)
    {p q : ℕ} (hp : e.cut i = p) (hq : e.cut j = q) (hqi : q ≤ i.val)
    (hn : ∀ k ∉ ({i, j} : Finset (Fin n)), e.cut k ≠ j.val) :
    weight e w + weight e (w ∘ Equiv.swap i j) = outside {i, j} e w *
      (Maya.weight (segment w p i) (w i) * Maya.weight (insert (w i) (segment w q i)) (w j) +
       Maya.weight (segment w p i) (w j) * Maya.weight (insert (w j) (segment w q i)) (w i)) := by
  have hi : i.val ≠ j.val := by omega
  have hij : i ≠ j := fun h => hi (congrArg Fin.val h)
  have hpi : p ≤ i.val := hp ▸ e.bound i
  have hright (f : Fin n → ℕ) : segment f q j = insert (f i) (segment f q i) := by
    rw [hj, segment_right _ _ hqi]
  rw [weight_two e w hij, weight_two e _ hij,
    outside_swap e w hj (Finset.mem_insert_self ..) (by simp) hn]
  simp only [step, hp, hq, hright, segment_swap w hj (p := p) (by omega) hi,
    segment_swap w hj (p := q) (by omega) hi, Function.comp_apply,
    Equiv.swap_apply_left, Equiv.swap_apply_right, mul_add]

/-- For the neighboring-input modular triple, adding a positive-column history's weight to its
transposed history's weight satisfies the midpoint law before summing over histories. -/
public theorem neighboring_pair {lo mid hi : Hessenberg n} (w : Fin n → ℕ) (hw : ∀ k, w k ≠ 0)
    {i j t : Fin n} (hj : j.val = i.val + 1) (hn : ∀ k, mid.cut k ≠ j.val)
    (hl : lo.RaiseAt mid j t) (hh : mid.RaiseAt hi i t) :
    let w' := w ∘ Equiv.swap i j
    2 * (weight mid w + weight mid w') =
      (weight lo w + weight lo w') + (weight hi w + weight hi w') := by
  dsimp only
  let S : Finset (Fin n) := {i, j}
  have hij : i ≠ j := fun h => by subst j; omega
  have hcutL (k) (hk : k ∉ S) : lo.cut k = mid.cut k := hl.2.2 k (fun h => hk (h ▸ by simp [S]))
  have hcutH (k) (hk : k ∉ S) : hi.cut k = mid.cut k :=
    (hh.2.2 k (fun h => hk (h ▸ by simp [S]))).symm
  have ht : t.val < i.val := by have h := hi.bound i; have he := hh.2.1; omega
  rw [sum_pair w hj hh.1 hl.2.1 (by omega) (fun k _ => hn k),
    sum_pair w hj ((hl.2.2 i hij).trans hh.1) hl.1 ht.le (fun k hk => hcutL k hk ▸ hn k),
    sum_pair w hj hh.2.1 ((hh.2.2 j hij.symm).symm.trans hl.2.1) (by omega)
      (fun k hk => hcutH k hk ▸ hn k),
    outside_congr S lo mid w hcutL, outside_congr S hi mid w hcutH,
    segment_left w t ht, ← mul_add]
  rw [← mul_assoc, mul_comm 2, mul_assoc]
  exact congrArg (fun v => outside S mid w * v)
    (mixed_pair _ (zero_mem w (t.val + 1) i) (hw t) (w i) (w j))

end StanleyStembridge.History
