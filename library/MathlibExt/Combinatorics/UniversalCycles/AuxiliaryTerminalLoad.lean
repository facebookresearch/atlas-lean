/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.TerminalLoads
public import MathlibExt.Combinatorics.UniversalCycles.DyadicBlocks

/-!
# Counting opposite rows for menus which extend beyond the assigned leaf
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **Opposite-face count with auxiliary letters.** Let $r\ge2$. At depth $L$ each owner's block
has at most $M$ letters and each leaf index has at most $Q$ owners. Each owner has at most $h$
additional letters, with each letter in at most $c$ such sets. Require support of the forward
windows inside the owner's enlarged block only for the selected rows. Over the entire row index
type, distinct rows of the same owner have disjoint forward window families, and every opposite
word is its forward word with the halves swapped. Then any $r$-face occurs in at most
$(Q+c)\lfloor\binom{M+h}{r}/(r+1)\rfloor$ selected opposite rows.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: link paths; terminal
auxiliary support count)][glockJoosKuhnOsthus2020]. -/
public theorem auxiliary_terminal_row_load {I J V : Type*} [Fintype I] [DecidableEq V]
    {r M h Q c : ℕ} (hr : 2 ≤ r) (Y : Finset V) (num : V → ℕ) (L : ℕ) (leaf : I → ℕ)
    (T : I → Finset V) (sz : ∀ i, (dyadicBlock Y num L (leaf i)).card ≤ M)
    (owner : ∀ j, (Finset.univ.filter (leaf · = j)).card ≤ Q) (size : ∀ i, (T i).card ≤ h)
    (reuse : ∀ v, (Finset.univ.filter fun i ↦ v ∈ T i).card ≤ c) (rows : Finset J) (link : J → I)
    (p b : J → Fin (r + (r + 1) - 1) ↪ V) : let K := fun i ↦ dyadicBlock Y num L (leaf i) ∪ T i
    (∀ j ∈ rows, pathCopy r (r+1) (p j) ⊆ (K (link j)).powersetCard r) →
    (∀ i j, link i = link j → i ≠ j → Disjoint (pathCopy r (r+1) (p i)) (pathCopy r (r+1) (p j))) →
    (∀ j v, b j v = p j ⟨if v.val < r then v.val + r else v.val - r, by
      have lt := v.isLt; split_ifs <;> omega⟩) → ∀ f : Finset V, f.card = r →
      (rows.filter fun j ↦ f ∈ pathCopy r (r+1) (b j)).card ≤ (Q+c)*((M+h).choose r / (r+1)) := by
  classical
  intro K support apart swap
  apply shared_terminal_opposite_load hr K (fun i ↦ (Finset.card_union_le ..).trans
    (Nat.add_le_add (sz i) (size i))) _ rows link p b support apart swap
  intro s hs; obtain ⟨v,hv⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  let root := Finset.univ.filter (leaf · = num v % (2^L))
  let aux := Finset.univ.filter fun i ↦ v ∈ T i
  have subset : (Finset.univ.filter fun i ↦ s ⊆ K i) ⊆ root ∪ aux := by
    intro i hi; rcases Finset.mem_union.mp ((Finset.mem_filter.mp hi).2 hv) with old | new
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp old).2.symm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,new⟩)
  exact ((Finset.card_le_card subset).trans (Finset.card_union_le ..)).trans
    (Nat.add_le_add (owner _) (reuse v))

end MathlibExt.Combinatorics.UniversalCycles
