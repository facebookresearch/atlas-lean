/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Best conditional guessing probability on a fixed-size retained set

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, Definition 6.9 and bounds on individual atom masses, pp. 172–173. Vadhan defines sources
using an upper bound on individual atom masses. The deterministic retention budget, rank window
optimum and equality cases are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.RetainedAtomWindowOptimum
open Finset

/-- **Rank window truncated at the alphabet boundary.** Keep the labels of at most $k$ consecutive
ranks starting at $a$. In the optimum below the entire window fits inside the alphabet.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, Definition 6.9 and bounds on individual atom masses, pp. 172–173. Vadhan bounds the mass
of an individual outcome when defining min-entropy. This deterministic retention window is
defined here. -/
def window (n k a : ℕ) : Finset (Fin n) := univ.filter (fun i ↦ a ≤ i.val ∧ i.val<a+k)

/-- **Minimum conditional guessing probability over retained labels.** Let a finite
nonempty ordered alphabet have strictly positive weights in nonincreasing order. Keep exactly
$k>0$ labels and condition on retention. At the first retained rank the consecutive $k$-window
has the same largest atom and at least as much total mass, so is no easier to guess than the
original set. Equality holds exactly when no mass is gained. Consequently the global optimum
is attained by a full window. The weights need not sum to one before conditioning.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, Definition 6.9 and bounds on individual atom masses, pp. 172–173. Vadhan measures
unpredictability using the largest atom. The fixed-size retention optimum and comparison at the
first retained rank are proved here. -/
theorem best (n k : ℕ) (pk : 0 < k) (fits : k ≤ n) (p : Fin n → ℝ)
    (pos : ∀ i, 0 < p i) (sorted : Antitone p) :
    let mass := fun S : Finset (Fin n) ↦ ∑ i ∈ S,p i
    let guess := fun (S : Finset (Fin n)) ↦ (∑ i ∈ S,if ∀ j ∈ S,i≤j then p i else 0)/mass S
    (∀ S : Finset (Fin n),S.card=k → ∃ a : Fin n,a ∈ S ∧ (∀ i ∈ S,a ≤ i) ∧ a.val+k≤n ∧
        guess (window n k a.val)≤guess S ∧
        (guess (window n k a.val)=guess S ↔ mass S=mass (window n k a.val))) ∧
      ∃ a : Fin n,a.val+k≤n ∧ IsLeast {v : ℝ | ∃ S : Finset (Fin n),S.card=k ∧ guess S=v}
        (guess (window n k a.val)) := by
  classical
  intro mass guess
  have size a (h : a+k≤n) : (window n k a).card=k := by
    let e : ↥(window n k a) ≃ Fin k := {
      toFun := fun i ↦ ⟨i.val.val-a,by have b := (mem_filter.mp i.property).2; omega⟩
      invFun := fun j ↦ ⟨⟨a+j.val,by omega⟩,mem_filter.mpr ⟨mem_univ _,by
        change a≤a+j.val ∧ a+j.val<a+k; have lt := j.isLt; omega⟩⟩
      left_inv := by
        intro i; apply Subtype.ext; apply Fin.ext
        have e := (mem_filter.mp i.property).2; dsimp; omega
      right_inv := by intro j; apply Fin.ext; dsimp; omega }
    simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_congr e
  have value S (a : Fin n) (mem : a ∈ S) (min : ∀ j ∈ S,a ≤ j) : guess S=p a/mass S := by
    dsimp only [guess]; congr 1
    calc
      _ = (if ∀ j ∈ S,a≤j then p a else 0) := sum_eq_single
        (f := fun i ↦ if ∀ j ∈ S,i≤j then p i else 0) a
        (fun j hj ne ↦ ite_eq_right (fun least ↦ ne (le_antisymm (least a mem) (min j hj))))
        (fun bad ↦ (bad mem).elim)
      _ = p a := ite_eq_left min
  have compare (S : Finset (Fin n)) (ct : S.card=k) :
      ∃ a : Fin n,a ∈ S ∧ (∀ i∈S,a ≤ i) ∧ a.val+k≤n ∧
      guess (window n k a.val)≤guess S ∧
        (guess (window n k a.val)=guess S ↔ mass S=mass (window n k a.val)) := by
    have ne : S.Nonempty := card_pos.mp (by omega); let a := S.min' ne; have am := min'_mem S ne
    have amin j hj : a ≤ j := min'_le _ _ hj
    have all : S⊆Ici a := fun j hj ↦ mem_Ici.mpr (amin j hj)
    have le := card_le_card all; rw [ct,Fin.card_Ici] at le
    have room : a.val+k≤n := by have h := a.isLt; omega
    let W := window n k a.val; have same : S.card=W.card := ct.trans (size _ room).symm
    have wm : a∈W := mem_filter.mpr ⟨mem_univ _,by omega⟩
    have wmin j (hj : j∈W) : a ≤ j := (mem_filter.mp hj).2.1
    have left j (hj : j∈S \ W) : p j≤p ⟨a.val+k-1,by omega⟩ := by
      have z := (mem_sdiff.mp hj); have first := amin j z.1; have out := z.2; simp [W,window] at out
      apply sorted; change a.val+k-1≤j.val; omega
    have right j (hj : j∈W \ S) : p ⟨a.val+k-1,by omega⟩≤p j := by
      have h := (mem_filter.mp (mem_sdiff.mp hj).1).2; apply sorted; change j.val≤a.val+k-1; omega
    let pivot := p ⟨a.val+k-1,by omega⟩
    have count : (S \ W).card=(W \ S).card := by
      have x := card_sdiff_add_card_inter S W; have y := card_sdiff_add_card_inter W S
      rw [inter_comm W S] at y; omega
    have l := sum_le_sum (fun j hj ↦ left j hj); have r := sum_le_sum (fun j hj ↦ right j hj)
    simp only [sum_const,count] at l r
    have u := sum_sdiff (inter_subset_left (s₁ := S) (s₂ := W)) (f := p)
    have v := sum_sdiff (inter_subset_right (s₁ := S) (s₂ := W)) (f := p)
    rw [show S \ (S ∩ W)=S \ W by ext; simp] at u; rw [show W \ (S ∩ W)=W \ S by ext; simp] at v
    have m : mass S≤mass W := by dsimp [mass]; linarith
    have ps : 0<mass S := sum_pos (fun j _ ↦ pos j) ne
    have pw : 0<mass W := ps.trans_le m
    refine ⟨a,am,amin,room,?_,?_⟩
    · change guess W≤guess S; rw [value W a wm wmin,value S a am amin]
      exact div_le_div_of_nonneg_left (pos a).le ps m
    · change guess W=guess S ↔ _
      rw [value W a wm wmin,value S a am amin,div_eq_div_iff pw.ne' ps.ne']; constructor
      · intro eq; exact mul_left_cancel₀ (pos a).ne' eq
      · rintro eq; rw [eq]
  refine ⟨compare,?_⟩; let menus := (univ : Finset (Fin n)).powersetCard k
  have non : menus.Nonempty := by
    obtain ⟨T,st,ct⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n)))
      (by simpa using fits)
    exact ⟨T,mem_powersetCard.mpr ⟨st,ct⟩⟩
  obtain ⟨S,mem,least⟩ := exists_min_image menus guess non
  obtain ⟨a,_,_,room,le,_⟩ := compare S (mem_powersetCard.mp mem).2
  refine ⟨a,room,⟨_,size _ room,rfl⟩,?_⟩; rintro z ⟨T,ct,rfl⟩
  exact le.trans (least T (mem_powersetCard.mpr ⟨subset_univ _,ct⟩))

end MathlibExt.Probability.RetainedAtomWindowOptimum
