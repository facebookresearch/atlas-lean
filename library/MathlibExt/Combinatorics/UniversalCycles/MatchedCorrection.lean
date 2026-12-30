/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.TaggedLocalRows
import MathlibExt.Combinatorics.UniversalCycles.ReserveCover

/-!
# Synchronized and one-sided corrections with separate precisions
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **A fixed family of descending correction words.** Each root has a simple forward word of
length $2r$ in $U$, with its second half in $Y$; the opposite word swaps those halves. The tagged
forward fan contains its root. Every other fan edge $e$ lies in $G$, meets $Y$ and satisfies
$|e\setminus S|<j+1$. No slice equality is required of the root. Different roots have disjoint
forward fans. For each $r$-set, both its degree in the union of the forward fans and the number
of rows whose opposite has it as a window are at most $D$.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: cover-down; synchronized row accounting)][glockKuhnLoOsthus2023]. -/
@[expose] public def DescendingRowBatch {n : ℕ} (r j D : ℕ) (L G : Finset (Finset (Fin n)))
    (U S Y : Finset (Fin n)) (x : ↥L → Fin n) (p b : ↥L → (Fin (r + (r + 1) - 1) ↪ Fin n)) :
    Prop := (∀ i l, p i l ∈ U) ∧ (∀ i l, r ≤ l.val → p i l ∈ Y) ∧
      (∀ i l, b i l = p i ⟨if l.val < r then l.val + r else l.val - r, by
        have h := l.isLt; split_ifs <;> omega⟩) ∧
      let F := fun i ↦ (pathCopy r (r + 1) (p i)).image (insert (x i))
      (∀ i : ↥L, i.val ∈ F i ∧ ∀ e ∈ F i, e ≠ i.val → e ∈ G ∧ (e \ S).card < j + 1 ∧
        (e ∩ Y).Nonempty) ∧ (∀ i l, i ≠ l → Disjoint (F i) (F l)) ∧
      ∀ s : Finset (Fin n), s.card = r → ((Finset.univ.biUnion F).filter (s ⊆ ·)).card ≤ D ∧
        (Finset.univ.filter fun i ↦ s ∈ pathCopy r (r + 1) (b i)).card ≤ D

end MathlibExt.Combinatorics.UniversalCycles
