/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-!
# Monotone recoupling of finite hybrid acceptance counts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.3.1, multiple-sample hybrids, pp. 225–226. Vadhan compares test acceptance across neighboring
hybrids. Optimal recoupling subject only to the individual level counts is proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.HybridMonotoneSeedRecoupling
open Finset

/-- **Largest acceptance count through a given hybrid level.** Level zero is included
and subsequent levels retain the larger of the previous record and their own count.
The count need not increase along the actual sequence.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.3.1, multiple-sample hybrids, pp. 225–226. Vadhan compares test acceptance across product
hybrids. The prefix maximum used to allocate the common seed space is defined here. -/
private def peak (m : ℕ → ℕ) : ℕ → ℕ
  | 0 => m 0
  | j+1 => max (peak m j) (m (j+1))

/-- **The largest downward count difference is the exact exceptional-seed budget.**
For each level through $n$, prescribe a count between zero and $D$ among $D$ seed
labels (sampled uniformly when $D>0$; $D=0$ is just the empty counting case). Only these
marginals are prescribed. A single exceptional set of at most $d$
seeds can be removed so that the accepting sets are nested in increasing order exactly
when every earlier acceptance count exceeds each later one by at most $d$. This holds
for every $d$ up to $D$, including zero and the whole seed budget. The coupling does
not claim to preserve any previously fixed joint trajectories.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.3.1, multiple-sample hybrids, pp. 225–226. Vadhan compares neighboring hybrid acceptance
probabilities. The sharp bad-seed budget and simultaneous coupling for fixed marginals are proved
here. -/
theorem recouple (D d n : ℕ) (m : ℕ → ℕ) (budget : d ≤ D) (cap : ∀ i ≤ n, m i ≤ D) :
    (∃ (A : ℕ → Finset ℕ) (E : Finset ℕ),E ⊆ range D ∧ E.card ≤ d ∧
      (∀ i≤n,A i ⊆ range D ∧ (A i).card=m i) ∧
      ∀ i j,i≤j → j≤n → A i\E ⊆ A j\E) ↔ ∀ i j,i≤j → j≤n → m i ≤ m j+d := by
  constructor
  · rintro ⟨A,E,_,ed,sizes,nested⟩ i j le hn
    have sub : A i ⊆ A j∪E := by
      intro x hx; by_cases e : x∈E; · exact mem_union_right _ e
      exact mem_union_left _ (mem_sdiff.mp (nested i j le hn (mem_sdiff.mpr ⟨hx,e⟩))).1
    have h := (card_le_card sub).trans (card_union_le ..)
    rw [(sizes i (by omega)).2,(sizes j hn).2] at h; omega
  · intro drop; have witness j : ∃ i≤j,peak m j=m i := by
      induction j with
      | zero => exact ⟨0,le_rfl,rfl⟩
      | succ j ih =>
        obtain ⟨i,le,e⟩ := ih; by_cases h : peak m j≤m (j+1)
        · exact ⟨j+1,le_rfl,max_eq_right h⟩
        · exact ⟨i,by omega,(max_eq_left (by omega)).trans e⟩
    have mon i j (h : i≤j) : peak m i ≤ peak m j := by
      induction j with
      | zero => have := Nat.eq_zero_of_le_zero h; subst i; rfl
      | succ j ih => by_cases e : i=j+1; · rw [e]
                     exact (ih (by omega)).trans (le_max_left ..)
    let g := fun i ↦ peak m i-d; let K := D-d
    have bounds i (hn : i≤n) : g i ≤ K ∧ g i ≤ m i ∧ m i-g i ≤ d := by
      obtain ⟨j,le,e⟩ := witness i; have u := cap j (by omega); have v := drop j i le hn
      have self : m i≤peak m i := by cases i with | zero => rfl | succ => exact le_max_right ..
      dsimp [g,K]; omega
    let A := fun i ↦ range (g i)∪Ico K (K+(m i-g i)); let E := Ico K D
    have clean i (hn : i≤n) : A i\E=range (g i) := by
      ext x; have b := bounds i hn; simp only [A,E,mem_sdiff,mem_union,mem_range,mem_Ico]
      dsimp [K] at *; omega
    refine ⟨A,E,?_,?_,?_,?_⟩
    · intro x hx; exact mem_range.mpr (mem_Ico.mp hx).2
    · simp [E,K,Nat.card_Ico]; omega
    · intro i hn; have b := bounds i hn; constructor
      · intro x hx; simp only [A,mem_union,mem_range,mem_Ico] at hx
        apply mem_range.mpr; dsimp [K] at *; omega
      · dsimp only [A]; rw [card_union_of_disjoint]; · simp [Nat.card_Ico]; omega
        apply disjoint_left.mpr; intro x u v
        have := mem_range.mp u; have := (mem_Ico.mp v).1; omega
    · intro i j le hn; rw [clean i (by omega),clean j hn]; apply range_mono
      exact Nat.sub_le_sub_right (mon i j le) d

end MathlibExt.Probability.HybridMonotoneSeedRecoupling
