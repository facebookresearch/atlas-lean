/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-!
# Common write orders behind bucket snapshots

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, direct-address hash storage, pp. 66–67. Vadhan discusses dictionary hashing with distinct
addresses. The inverse last-writer problem with collisions is proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.LastWriterSnapshotOrder
open Finset
variable {I J : Type*}

/-- **Common timestamp explanation.** Every listed bucket has the nominated key as
its last writer. Timestamps are distinct across all keys, not just within each bucket.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, direct-address hash storage, pp. 66–67. Vadhan discusses direct-mapped dictionary
addresses. The most-recent-write collision convention is added here. -/
def explains (H : J → Finset I) (v : J → I) (t : I → ℕ) := (∀ j,v j ∈ H j) ∧ Function.Injective t ∧
  ∀ j i,i ∈ H j → i≠v j → t i<t (v j)

/-- **Sink test for snapshot compatibility and possible last writers.** For each
reported nonempty bucket assume that its nominated winner belongs to it. Restrict to
any nonempty set of keys. Some surviving key must not lose to any other surviving
winner. This condition for every restriction is necessary and sufficient for a common
insertion order. When feasible, a specified key can be last exactly when it never loses
in any bucket containing it. This includes keys present in none of the snapshots.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, direct-address hash storage, pp. 66–67. Vadhan gives the dictionary hash-table setting.
The common ordering and final-key criterion for multiple collision snapshots are proved here. -/
theorem recover [Finite I] (H : J → Finset I) (v : J → I) (member : ∀ j, v j ∈ H j) :
    let edge := fun i k ↦ ∃ j,v j=k ∧ i ∈ H j ∧ i≠k
    let sink := fun (S : Finset I) i ↦ ∀ k ∈ S,¬edge i k
    ((∃ t,explains H v t) ↔ ∀ S : Finset I,S.Nonempty → ∃ i ∈ S,sink S i) ∧
      ∀ i,(∃ t,explains H v t ∧ ∀ k,t k≤t i) ↔
        (∃ t,explains H v t) ∧ ∀ j,i ∈ H j → v j=i := by
  classical
  let := Fintype.ofFinite I
  intro edge sink
  have inc (t : I → ℕ) (ok : explains H v t) i k (e : edge i k) : t i<t k := by
    obtain ⟨j,rfl,hi,ne⟩ := e; exact ok.2.2 j i hi ne
  have noEdge (i : I) (h : ∀ j,i ∈ H j → v j=i) k : ¬edge i k := by
    rintro ⟨j,rfl,hi,ne⟩; exact ne (h j hi).symm
  constructor
  · constructor
    · rintro ⟨t,ok⟩ S non; obtain ⟨i,hi,maxi⟩ := exists_max_image S t non
      exact ⟨i,hi,fun k hk e ↦ (maxi k hk).not_gt (inc t ok i k e)⟩
    · intro peel
      have build (S : Finset I) : ∃ t : I → ℕ,(∀ i ∈ S,t i<S.card) ∧
          (∀ i ∈ S,∀ k ∈ S,t i=t k → i=k) ∧ ∀ i ∈ S,∀ k ∈ S,edge i k → t i<t k := by
        induction S using strongInductionOn with
        | _ S ih =>
          rcases S.eq_empty_or_nonempty with rfl|non
          · exact ⟨fun _ ↦ 0,by simp⟩
          obtain ⟨i,hi,si⟩ := peel S non; let U := S.erase i
          obtain ⟨t,bd,inj,pre⟩ := ih U (erase_ssubset hi)
          let g := fun k ↦ if k=i then U.card else t k
          have hcard : U.card+1=S.card := card_erase_add_one hi
          have inU k (hk : k ∈ S) (ne : k≠i) : k ∈ U := mem_erase.mpr ⟨ne,hk⟩
          refine ⟨g,?_,?_,?_⟩
          · intro k hk; by_cases e : k=i
            · simp [g,e,hcard.symm]
            · rw [show g k=t k by simp [g,e]]; have := bd k (inU _ hk e); omega
          · intro a ha b hb eq; by_cases x : a=i <;> by_cases y : b=i
            · exact x.trans y.symm
            · simp [g,x,y] at eq; have := bd b (inU _ hb y); omega
            · simp [g,x,y] at eq; have := bd a (inU _ ha x); omega
            · apply inj _ (inU _ ha x) _ (inU _ hb y); simpa [g,x,y] using eq
          · intro a ha b hb ab; by_cases x : a=i
            · exact False.elim (si b hb (x ▸ ab))
            · by_cases y : b=i
              · simpa [g,x,y] using bd a (inU _ ha x)
              · simpa [g,x,y] using pre _ (inU _ ha x) _ (inU _ hb y) ab
      obtain ⟨t,_,inj,pre⟩ := build univ
      exact ⟨t,member,fun a b eq ↦ inj a (mem_univ _) b (mem_univ _) eq,
        fun j i hi ne ↦ pre i (mem_univ _) (v j) (mem_univ _) ⟨j,rfl,hi,ne⟩⟩
  · intro i; constructor
    · rintro ⟨t,ok,maxi⟩; refine ⟨⟨t,ok⟩,?_⟩; intro j hi; by_contra bad
      exact (maxi _).not_gt (ok.2.2 _ _ hi (Ne.symm bad))
    · rintro ⟨⟨t,ok⟩,last⟩; let top := (∑ k,t k)+1
      have ltTop k : t k<top := by
        have h := single_le_sum (fun j _ ↦ Nat.zero_le (t j)) (mem_univ k); dsimp [top]; omega
      let T := fun k ↦ if k=i then top else t k
      refine ⟨T,⟨member,?_,?_⟩,?_⟩
      · intro a b eq; by_cases x : a=i <;> by_cases y : b=i
        · exact x.trans y.symm
        · have bad : top=t b := by simpa only [T,ite_eq_left x,ite_eq_right y] using eq
          exact False.elim ((ltTop b).ne bad.symm)
        · have bad : t a=top := by simpa only [T,ite_eq_right x,ite_eq_left y] using eq
          exact False.elim ((ltTop a).ne bad)
        · apply ok.2.1; simpa only [T,ite_eq_right x,ite_eq_right y] using eq
      · intro j k hk ne; have nk : k≠i := fun e ↦ ne (e.trans (last j (e ▸ hk)).symm)
        by_cases win : v j=i
        · simp [T,nk,win,ltTop]
        · simpa [T,nk,win] using ok.2.2 j k hk ne
      · intro k; simp [T]; split_ifs <;> grind

end MathlibExt.Combinatorics.LastWriterSnapshotOrder
