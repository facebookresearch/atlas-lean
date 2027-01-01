/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic

/-! # Anonymous club sizes and the strength of participation spillovers -/

@[expose] public section
namespace MathlibExt.GameTheory.AnonymousClubInteraction
open Finset

/-- **Rationalizing club sizes at posted fees.** In snapshot $j$ the fee is $p_j$ and
exactly $k_j$ of $n$ people join. A participant values membership at a fixed personal
intercept plus $L$ for each *other* member. An outsider counts all $k_j$ current members
when considering entry; an insider counts $k_j-1$. Choices at indifference are unrestricted.
The intercepts must be the same in every snapshot, but neither identities nor utilities
are observed. This is a pure-equilibrium feasibility condition, not an equilibrium selection.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, tests unilateral changes.
The anonymous club-size observations are defined here. -/
def Fits {J : Type*} (n : ℕ) (k : J → ℕ) (p : J → ℝ) (L : ℝ) :=
  ∃ v : Fin n → ℝ, ∃ S : J → Finset (Fin n), ∀ j, (S j).card=k j ∧
    (∀ i ∈ S j, p j ≤ v i + L * ((k j : ℝ) - 1)) ∧ ∀ i ∉ S j, v i + L * k j ≤ p j

/-- **Sharp lower bound from anonymous membership reversals.** Consider a finite
nonempty family of snapshots with $0≤k_j≤n$. For any two snapshots with sizes $h>l$,
their fees must obey $p_h-p_l≤L(h-l-1)$. These restrictions suffice
jointly: memberships can be nested prefixes of one order. Thus a higher fee at size
$l+1$ than at size $l$ cannot be explained by any spillover. When all such adjacent
comparisons pass, the least nonnegative spillover is the maximum of zero and all fee
increases divided by $h-l-1$ across gaps of size two or larger. Every higher spillover
also works. Equal-size observations need not have equal fees and entry at a tie is legal.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, gives a pure equilibrium
test. The count-only inverse and the sharp fee-gap bound are proved here. -/
theorem identify {J : Type*} [Fintype J] [Nonempty J] (n : ℕ) (k : J → ℕ) (p : J → ℝ)
    (size : ∀ j, k j ≤ n) :
    let check := ∀ h l, k h=k l + 1 → p h ≤ p l
    let ratio := fun e : J × J => if k e.2 + 1 < k e.1 then
      (p e.1 - p e.2) / ((k e.1 : ℝ) - 1 - k e.2) else 0
    let floor := max 0 ((univ : Finset (J × J)).sup' univ_nonempty ratio)
    (∀ L : ℝ, 0 ≤ L → (Fits n k p L ↔ ∀ h l, k l < k h →
      p h - p l ≤ L * ((k h : ℝ) - 1 - k l))) ∧
      ∀ L : ℝ, 0 ≤ L ∧ Fits n k p L ↔ check ∧ floor ≤ L := by
  classical
  intro check ratio floor
  have law L : Fits n k p L ↔ ∀ h l, k l < k h → p h - p l ≤ L * ((k h : ℝ) - 1 - k l) := by
    constructor
    · rintro ⟨v, S, ok⟩ h l gap
      have ex : ∃ i ∈ S h, i ∉ S l := by
        by_contra! sub; have c := card_le_card sub; rw [(ok h).1, (ok l).1] at c; omega
      obtain ⟨i, ih, il⟩ := ex; linarith [(ok h).2.1 i ih, (ok l).2.2 i il]
    · intro all
      let G := fun j => p j - L * (k j : ℝ); let m := univ.inf' univ_nonempty G
      let U := fun i : Fin n => univ.filter fun j => i.val < k j
      let w := fun j => p j - L * ((k j : ℝ) - 1)
      let v := fun i : Fin n => ((insert m ((U i).image w)).max' (insert_nonempty ..))
      let S := fun j => (univ : Finset (Fin n)).filter fun i => i.val < k j
      refine ⟨v, S, ?_⟩; intro j
      have card : (S j).card=k j := by
        let f : Fin (k j) → Fin n := fun i => ⟨i.val, i.isLt.trans_le (size j)⟩
        have im : (univ.image f)=S j := by
          ext i; simp only [S, mem_image, mem_univ, true_and, mem_filter]
          constructor
          · rintro ⟨t, rfl⟩; exact t.isLt
          · intro l; exact ⟨⟨i.val, l⟩, Fin.ext rfl⟩
        have inj : Function.Injective f := fun a b same =>
          Fin.ext (congrArg (fun i : Fin n => i.val) same)
        rw [← im, card_image_of_injective _ inj]; simp
      refine ⟨card, ?_, ?_⟩
      · intro i mem; have h : w j ≤ v i := le_max' _ _ (mem_insert_of_mem (mem_image.mpr
            ⟨j, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp mem).2⟩, rfl⟩))
        dsimp [w] at h; linarith
      · intro i absent; have l : k j ≤ i.val := by
          by_contra! e; exact absent (mem_filter.mpr ⟨mem_univ _, e⟩)
        have h : v i ≤ G j := by
          apply max'_le; intro x mem; rcases mem_insert.mp mem with rfl|img
          · exact inf'_le G (mem_univ j)
          · obtain ⟨t, tm, rfl⟩ := mem_image.mp img; have lt := (mem_filter.mp tm).2
            have g := all t j (by omega); dsimp [w, G]; linarith only [g]
        dsimp [G] at h; linarith
  refine ⟨fun L _ => law L, ?_⟩; intro L; constructor
  · rintro ⟨nl, ok⟩; have all := (law L).1 ok
    refine ⟨?_, max_le nl ((sup'_le_iff ..).2 ?_)⟩
    · intro h l eq; have z := all h l (by omega); rw [eq] at z; push_cast at z; linarith
    · intro e _; dsimp [ratio]; split_ifs with gap
      · have g : (k e.2 : ℝ) + 1 < k e.1 := by exact_mod_cast gap
        exact (div_le_iff₀ (by linarith)).2 (all _ _ (by omega))
      · exact nl
  · rintro ⟨adj, bound⟩; refine ⟨(le_max_left ..).trans bound, (law L).2 ?_⟩; intro h l lt
    by_cases one : k h=k l + 1
    · have v := adj h l one; rw [one]; push_cast; linarith
    · have wide : k l + 1 < k h := by omega
      have rr := ((le_sup' ratio (mem_univ (h, l))).trans (le_max_right ..)).trans bound
      have g : (k l : ℝ) + 1 < k h := by exact_mod_cast wide
      dsimp [ratio] at rr; rw [ite_eq_left wide] at rr
      exact (div_le_iff₀ (by linarith)).1 rr

end MathlibExt.GameTheory.AnonymousClubInteraction
