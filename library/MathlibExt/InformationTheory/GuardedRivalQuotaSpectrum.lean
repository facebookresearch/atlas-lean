/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# Full quota spectrum for guarded word confusions

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
Foundations and Trends in Theoretical Computer Science 7 (2012), nos. 1–3, 1–336,
§5.1, Definition 5.2, p. 133. Vadhan defines relative Hamming distance. The spacing and quota
restrictions on the two error sets are local.
-/

@[expose] public section

namespace MathlibExt.InformationTheory.GuardedRivalQuotaSpectrum
open Finset

private def alt (b : Bool) (j : ℕ) : Bool := if j%2=0 then b else !b
private theorem flip (b j) : alt b (j+1) = !(alt b j) := by
  by_cases h : j%2=0
  · simp [alt,h,show (j+1)%2≠0 by omega]
  · simp [alt,h,show (j+1)%2=0 by omega]
private theorem cnt (n : ℕ) (b : Bool) : ((range n).filter (fun j ↦ alt b j=true)).card =
    n/2 + if b=true then n%2 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [range_add_one,filter_insert]; split
    · rw [card_insert_of_notMem (by simp),ih]; rename_i h
      cases b <;> simp [alt] at h ⊢ <;> omega
    · rw [ih]; rename_i h; cases b <;> simp [alt] at h ⊢ <;> omega

/-- **A guard-respecting assignment of disagreements to two rival explanations.**
A site is addressed by its block and its index below that block's length. Its Boolean
color identifies the explanation charged for corrupting that site. Two different sites
of the same color must be more than $r$ units apart. Colors beyond the recorded sites
are irrelevant. For binary reports this is the common-report test on the disagreements:
at each such site the report chooses one candidate's bit and charges the other.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
Foundations and Trends in Theoretical Computer Science 7 (2012), nos. 1–3, 1–336,
§5.1, Definition 5.2, p. 133. Vadhan defines relative Hamming distance. The spacing constraint on
each rival's substitutions is local. -/
def safe {m : ℕ} (L : Fin m → ℕ) (p : Fin m → ℕ → ℕ) (r : ℕ) (c : Fin m → ℕ → Bool) :=
  ∀ i j a b, a<L i → b<L j → (i≠j ∨ a≠b) → c i a=c j b → r < (p i a - p j b) + (p j b - p i a)

/-- **A two-step spacing test and an integer interval decide guarded rival quotas.**
List all disagreement sites in increasing order within their blocks. Neighboring sites
in a block are at most the guard distance $r$ apart. Sites from different blocks are more
than $r$ apart. Fix an exact charge $k$ for the first candidate; the other pays for all
remaining disagreements. A common explanation with that charge exists precisely when
every pair two indices apart in a block is more than $r$ apart and $k$ lies between
the sum of the block half-lengths rounded down and that sum plus the number of odd blocks.
In particular the whole quota interval is attained; its endpoints alone do not certify
a common explanation when a triple is packed too tightly.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
Foundations and Trends in Theoretical Computer Science 7 (2012), nos. 1–3, 1–336,
§5.1, Definition 5.2, p. 133. Vadhan uses fractional Hamming distance for finite words. The
two-sided guarded error criterion and all attainable integer charges are local. -/
theorem spectrum {m : ℕ} (L : Fin m → ℕ) (p : Fin m → ℕ → ℕ) (r k : ℕ)
    (inc : ∀ i a b, a < b → b < L i → p i a < p i b)
    (near : ∀ i a, a + 1 < L i → p i (a + 1) ≤ p i a + r)
    (far : ∀ i j, i ≠ j → ∀ a b, a < L i → b < L j → r < (p i a - p j b) + (p j b - p i a)) :
    let O := univ.filter (fun i ↦ L i%2=1); let low := ∑ i,L i/2
    (∃ c, safe L p r c ∧ (∑ i,((range (L i)).filter (fun a ↦ c i a=true)).card)=k) ↔
      (∀ i a, a+2<L i → p i a+r<p i (a+2)) ∧ low ≤ k ∧ k ≤ low+O.card := by
  classical
  let O := univ.filter (fun i ↦ L i%2=1); let low := ∑ i,L i/2
  let paint := fun (T : Finset (Fin m)) i j ↦ alt (decide (i∈T)) j
  have weight (T : Finset (Fin m)) (sub : T⊆O) :
      (∑ i,((range (L i)).filter (fun a ↦ paint T i a=true)).card)=low+T.card := by
    simp only [paint,cnt,sum_add_distrib,low,decide_eq_true_eq]; congr 1
    calc
      _ = ∑ i : Fin m, (if i∈T then 1 else 0) := by
        apply sum_congr rfl; intro i _; split_ifs with h
        · exact (mem_filter.mp (sub h)).2
        · rfl
      _ = _ := by simp
  have dist {i a b} (h : a<b) (hb : b<L i) : (p i a-p i b)+(p i b-p i a)=p i b-p i a := by
    have e := inc i a b h hb; omega
  constructor
  · rintro ⟨c,ok,load⟩
    have adj (i a) (ha : a+1<L i) : c i (a+1) = !(c i a) := by
      have neq : c i a ≠ c i (a+1) := by
        intro e; have h := ok i i a (a+1) (by omega) ha (Or.inr (by omega)) e
        rw [dist (by omega) ha] at h; have l := near i a ha; omega
      cases u : c i a <;> cases v : c i (a+1) <;> simp_all
    have pattern (i a) (ha : a<L i) : c i a = alt (c i 0) a := by
      induction a with
      | zero => simp [alt]
      | succ a ih => rw [adj i a ha,flip,ih (by omega)]
    refine ⟨?_,?_⟩
    · intro i a h
      have eq : c i a=c i (a+2) := by
        rw [adj i (a+1) h,adj i a (by omega),Bool.not_not]
      have t := ok i i a (a+2) (by omega) h (Or.inr (by omega)) eq
      rw [dist (by omega) h] at t; omega
    · let T := O.filter (fun i ↦ c i 0=true)
      have load' : k = low + T.card := by
        rw [← load,← weight T (filter_subset _ _)]; apply sum_congr rfl; intro i _
        have cc : ((range (L i)).filter (fun a ↦ c i a=true)) =
            (range (L i)).filter (fun a ↦ alt (c i 0) a=true) := by
          apply filter_congr; intro a h; rw [pattern i a (mem_range.mp h)]
        rw [cc]; simp only [paint,cnt,decide_eq_true_eq]; by_cases o : i∈O
        · simp [T,o]
        · have ev : L i%2=0 := by simp [O] at o; omega
          simp [T,ev,o]
      have h := card_le_card (show T⊆O from filter_subset _ _); change low≤k ∧ k≤low+O.card; omega
  · rintro ⟨gap,lo,hi⟩
    change k≤low+O.card at hi; change low≤k at lo
    obtain ⟨T,sub,num⟩ := exists_subset_card_eq (s := O) (show k-low ≤ O.card by omega)
    refine ⟨paint T,?_,by rw [weight T sub,num]; omega⟩
    intro i j a b ha hb sep same; by_cases e : i=j
    · subst j; have ab : a≠b := sep.resolve_left (fun h ↦ h rfl)
      have ordered (s t : ℕ) (lt : s<t) (ht : t<L i) (eq : paint T i s=paint T i t) :
          r < (p i s-p i t)+(p i t-p i s) := by
        have notadj : t≠s+1 := by
          rintro rfl
          dsimp only [paint] at eq
          rw [flip] at eq
          cases e : alt (decide (i∈T)) s <;> simp [e] at eq
        have step := gap i s (by omega : s+2 < L i); have bound : p i (s+2)≤p i t := by
          rcases Nat.eq_or_lt_of_le (show s+2≤t by omega) with h|h
          · rw [h]
          · exact (inc i _ _ h ht).le
        rw [dist lt ht]; omega
      rcases lt_or_gt_of_ne ab with h|h
      · exact ordered a b h hb same
      · rw [Nat.add_comm]; exact ordered b a h ha same.symm
    · exact far i j e a b ha hb

end MathlibExt.InformationTheory.GuardedRivalQuotaSpectrum
