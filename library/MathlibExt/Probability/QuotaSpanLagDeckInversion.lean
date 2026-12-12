/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-!
# Sample spans resolved by rank separation

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, finite numerical observations, pp. 24–25. Vadhan describes sampling numerical
observations. The without-replacement range histograms and rank-lag ambiguity are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.QuotaSpanLagDeckInversion
open Finset

/-- **Rank-lag multiplicity of a span.** Among $n$ sorted integer scores, count
pairs of ranks with exactly $j$ intermediate ranks and numerical difference $v$. Only
nonnegative integer scores are needed; ties are distinct population sites.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, finite numerical observations, pp. 24–25. Vadhan discusses finite numerical observations.
This rank-resolved span inventory is defined here. -/
def deck (x : ℕ → ℕ) (n j v : ℕ) :=
  ((range (n-(j+1))).filter (fun i ↦ x (i+j+1)-x i=v)).card

/-- **All fixed-quota range distributions recover exactly the rank-lag span decks.**
For quota $k+2$, each possible extreme pair counts once for every choice of $k$ interior
ranks. The resulting totals identify every span multiplicity at each rank gap by descending
inversion. Even all these distributions need not identify the population up to translation
or reflection. Two increasing populations starting at zero are given by the respective
successive gaps $(1,2,1,1,2,2,1,2)$ and $(1,2,2,1,2,1,1,2)$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, finite numerical observations, pp. 24–25. Vadhan studies numerical samples. The quota
distributions, inversion by rank separation and ambiguous populations are proved here. -/
theorem classify (x y : ℕ → ℕ) (n : ℕ) :
    let R := fun (f : ℕ → ℕ) k v ↦ ∑ j ∈ range n,deck f n j v*j.choose k
    (∀ a b k : ℕ,((Ioo a b).powersetCard k).card=(b-a-1).choose k) ∧
      ((∀ k v,k+2 ≤ n → R x k v=R y k v) ↔ ∀ j v,deck x n j v=deck y n j v) ∧
      (∃ X Y : Fin 9 → ℕ,StrictMono X ∧ StrictMono Y ∧ X 0=0 ∧ Y 0=0 ∧ X≠Y ∧
        (∃ i,X i+Y (Fin.rev i)≠Y 8) ∧ ∀ j v,deck (fun i ↦ X (Fin.ofNat 9 i)) 9 j v=
          deck (fun i ↦ Y (Fin.ofNat 9 i)) 9 j v) := by
  classical
  intro R
  have out (f : ℕ → ℕ) j v (h : n ≤ j+1) : deck f n j v=0 := by simp [deck,Nat.sub_eq_zero_of_le h]
  refine ⟨fun a b k ↦ by rw [card_powersetCard,Nat.card_Ioo],⟨?_,?_⟩,?_⟩
  · intro obs j v; have down (m : ℕ) : ∀ j,j < n → n-j ≤ m → deck x n j v=deck y n j v := by
      induction m with
      | zero => intro j hj h; omega
      | succ m ih =>
        intro j hj h; by_cases endp : n ≤ j+1
        · rw [out _ _ _ endp,out _ _ _ endp]
        · have same := obs j v (by omega); dsimp only [R] at same
          have tail : (∑ z ∈ (range n).erase j,deck x n z v*z.choose j)=
              ∑ z ∈ (range n).erase j,deck y n z v*z.choose j := by
            apply sum_congr rfl; intro z hz; obtain ⟨ne,inc⟩ := mem_erase.mp hz
            rcases lt_or_gt_of_ne ne with lt|gt
            · rw [Nat.choose_eq_zero_of_lt lt,mul_zero,mul_zero]
            · rw [ih z (mem_range.mp inc) (by omega)]
          rw [← sum_erase_add _ _ (mem_range.mpr hj),← sum_erase_add _ _ (mem_range.mpr hj)] at same
          simp only [Nat.choose_self,mul_one,tail] at same; omega
    by_cases l : j < n; · exact down _ _ l le_rfl
    rw [out _ _ _ (by omega),out _ _ _ (by omega)]
  · intro same k v _; apply sum_congr rfl; intro j _; rw [same]
  · let X : Fin 9 → ℕ := ![0,1,3,4,5,7,9,10,12]
    let Y : Fin 9 → ℕ := ![0,1,3,5,6,8,9,10,12]
    have valid : ∀ j : Fin 9,∀ v : Fin 13,deck (fun i ↦ X (Fin.ofNat 9 i)) 9 j v=
        deck (fun i ↦ Y (Fin.ofNat 9 i)) 9 j v := by decide
    refine ⟨X,Y,by decide,by decide,by decide,by decide,by decide,⟨1,by decide⟩,?_⟩
    intro j v; by_cases jp : j < 9
    · by_cases vp : v < 13; · exact valid ⟨j,jp⟩ ⟨v,vp⟩
      have z (f : Fin 9 → ℕ) (bound : ∀ i,f i ≤ 12) : deck (fun i ↦ f (Fin.ofNat 9 i)) 9 j v=0 := by
        dsimp [deck]; rw [filter_false_of_mem]; · rfl
        intro i _; change f (Fin.ofNat 9 (i+j+1))-f (Fin.ofNat 9 i)≠v
        have h := bound (Fin.ofNat 9 (i+j+1)); omega
      rw [z X (by decide),z Y (by decide)]
    · simp [deck,Nat.sub_eq_zero_of_le (by omega : 9 ≤ j+1)]

end MathlibExt.Probability.QuotaSpanLagDeckInversion
