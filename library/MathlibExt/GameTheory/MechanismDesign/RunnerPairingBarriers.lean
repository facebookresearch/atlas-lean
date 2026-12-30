/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! # Restoring lost auction labels from two ordered bid registers -/

@[expose] public section
namespace MathlibExt.GameTheory.RunnerPairingBarriers
open Finset

/-- **Possible labeling of an auction archive.** For $n+1$ sales numbered from zero
through $n$, the disclosed integer top bids and runner-up bids are separately sorted.
A labeling assigns a runner rank to each sale. Within the recorded range the ranks
must be in range and distinct, and a runner cannot outbid its assigned winner. The
values of the labeling function outside the recorded range are not part of the data.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 14.5.1, p. 242, uses the leading
two bids in a sale. The separate registers and their admissible labelings are defined here. -/
def legal (n : ℕ) (top runner : ℕ → ℕ) (p : ℕ → ℕ) :=
  Set.InjOn p (range (n + 1)) ∧ ∀ i≤n, p i≤n ∧ runner (p i)≤top i

/-- **A closed prefix bars every earlier runner from the last sale.** Fix $n+1$ sales
for any nonnegative integer $n$. The two registers are nondecreasing nonnegative
integer bids, and pairing equal ranks respects the winning bids at all recorded ranks.
For any proposed runner rank $j$ from zero through $n$, some compatible labeling puts
$j$ in the final sale exactly when, at each step $j≤i<n$, the runner at $i+1$ fits
under the top bid at $i$. Thus an entire suffix, not necessarily just the final rank,
is attainable. Ranks are distinguished even if their amounts tie; a barrier requires
strict incompatibility. Every other sale must remain legally matched at the same time.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 14.5.1, p. 242, concerns settlement
with a reserve. The sharp assignment ambiguity after losing the labels is established here. -/
theorem suffix (n : ℕ) (H R : ℕ → ℕ) (tops : Monotone H) (runners : Monotone R)
    (sorted : ∀ i ≤ n, R i ≤ H i) (j : ℕ) (rank : j ≤ n) :
    (∃ p, legal n H R p ∧ p n=j) ↔ ∀ i, j ≤ i → i < n → R (i + 1)≤H i := by
  classical
  constructor
  · rintro ⟨p,⟨inj, ok⟩, endpt⟩ k jk kn; by_contra! block
    let A := range (k + 1)
    have sub : A.image p ⊆ A := by
      intro t ht; obtain ⟨i, hi, rfl⟩ := mem_image.mp ht
      have ik : i≤k := by simpa [A] using hi
      have cap := (ok i (by omega)).2; have h := tops ik
      change p i ∈ range (k + 1); rw [mem_range]; by_contra! no
      exact block.not_ge ((runners no).trans (cap.trans h))
    have inc : (↑A : Set ℕ) ⊆ range (n + 1) := by
      intro i hi; change i ∈ range (k + 1) at hi; change i ∈ range (n + 1)
      simp only [mem_range] at hi ⊢; omega
    have eq : A.image p=A := eq_of_subset_of_card_le sub
      (by rw [card_image_of_injOn (inj.mono inc)])
    have inside : j ∈ A.image p := by rw [eq]; simpa [A] using jk
    obtain ⟨i, hi, pi⟩ := mem_image.mp inside
    have eqi := inj (inc hi) (show n ∈ range (n + 1) by simp) (pi.trans endpt.symm)
    have ik : i≤k := by simpa [A] using hi
    omega
  · intro openStep; let p := fun i => if i < j then i else if i=n then j else i + 1
    refine ⟨p,⟨?_, ?_⟩, by simp [p, rank.not_gt]⟩
    · intro a ha b hb eq; change a ∈ range (n + 1) at ha; change b ∈ range (n + 1) at hb
      simp only [mem_range] at ha hb; dsimp [p] at eq; split_ifs at eq <;> omega
    · intro i hi; dsimp [p]; split_ifs with lt en
      · exact ⟨hi, sorted i hi⟩
      · subst i; exact ⟨rank, (runners rank).trans (sorted n le_rfl)⟩
      · exact ⟨by omega, openStep i (by omega) (by omega)⟩

end MathlibExt.GameTheory.RunnerPairingBarriers
