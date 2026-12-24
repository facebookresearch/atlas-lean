/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! # Independently switchable changes between two circular bit tapes -/

@[expose] public section
namespace ScanFiber
open Finset

/-- **A circular scan register counts marks on the unrolled tape.**
The integer ledger starts at zero. Each next site contributes zero or one, and advancing a
whole lap of $n$ sites adds the same natural population $m$ at every origin. A clockwise scan
from $i$ through the site just before $j$ reports the difference of the two register values.
Intervals crossing the numbering seam need no special endpoint convention.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, tape positions and motion, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered tape sites. The periodic occupancy ledger is local. Defined here. -/
def ledger (n m : ℕ) (A : ℕ → ℤ) := A 0 = 0 ∧
  (∀ i, A (i + 1) = A i ∨ A (i + 1) = A i + 1) ∧ ∀ i, A (i + n) = A i + m

private def tally (D : ℕ) (S : Finset ℕ) (k : ℕ) : ℕ :=
  ∑ j ∈ range k, if j % D ∈ S then 1 else 0

private theorem next (D : ℕ) (S : Finset ℕ) (k : ℕ) :
    tally D S (k + 1) = tally D S k + if k % D ∈ S then 1 else 0 := sum_range_succ ..

private theorem lap (D : ℕ) (S : Finset ℕ) (sub : S ⊆ range D) (k : ℕ) :
    tally D S (k + D) = tally D S k + S.card := by
  induction k with
  | zero =>
    simp only [zero_add,tally,range_zero,sum_empty,zero_add]
    have cut : (range D).filter (fun i => i % D ∈ S) = S := by
      ext i; simp only [mem_filter,mem_range]; constructor
      · rintro ⟨hi,hs⟩; simpa only [Nat.mod_eq_of_lt hi] using hs
      · intro hi; have b := mem_range.mp (sub hi); exact ⟨b,by rwa [Nat.mod_eq_of_lt b]⟩
    simp only [sum_boole,cut,Nat.cast_id]
  | succ k ih =>
    rw [show k + 1 + D=k + D + 1 by omega,next,ih,next,Nat.add_mod_right]; omega

private theorem steps (D : ℕ) (S : Finset ℕ) (a b : ℕ) (le : a ≤ b) :
    tally D S a ≤ tally D S b ∧ tally D S b + a ≤ tally D S a + b := by
  induction b,le using Nat.le_induction with
  | base => omega
  | succ b _ ih => rw [next]; split_ifs <;> omega

private theorem bound {n m : ℕ} {A : ℕ → ℤ} (v : ledger n m A) (i : ℕ) : 0 ≤ A i ∧ A i ≤ i := by
  induction i with
  | zero => simp [v.1]
  | succ i ih => obtain h|h:=v.2.1 i <;> rw [h] <;> omega

/-- **All subsets of a disjoint change partition preserve every circular scan envelope.**
Two bit ledgers on the same positive finite tape have populations $m$ and $m + D$, with $D>0$.
There is one periodic packet index at every changed site. For each subset $S$ of the $D$
indices there is a bit tape of population $m+|S|$: on its selected packets it uses the fuller
tape and elsewhere the lighter tape. This includes sites losing marks. For every clockwise
interval the hybrid count lies between the two original counts, in whichever order they occur.
Thus arbitrary integer lower and upper scan bounds met by both tapes survive every subset
choice, not only an ordered sequence of intermediate total counts.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, tape positions and motion, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies tape motion. The signed switch packets are local. Proved here. -/
theorem packets (n m D : ℕ) (hn : 0 < n) (hd : 0 < D) (A B : ℕ → ℤ)
    (va : ledger n m A) (vb : ledger n (m + D) B) :
    ∃ color : ℕ → ℕ, (∀ i, color i < D ∧ color (i + n) = color i) ∧
      ∀ S ⊆ range D, ∃ C : ℕ → ℤ, ledger n (m + S.card) C ∧
        (∀ i, C (i + 1)-C i = if color i ∈ S then B (i + 1)-B i else A (i + 1)-A i) ∧
        ∀ i j, i ≤ j → C j-C i ∈ Set.Icc (min (A j-A i) (B j-B i)) (max (A j-A i) (B j-B i)) := by
  have floor' (i : ℕ) : 0 ≤ (n:ℤ) + B i-A i := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      by_cases small : i < n
      · have x:=bound va i; have y:=bound vb i; omega
      · have eq : i = i-n + n := by omega
        have x:=va.2.2 (i-n); have y:=vb.2.2 (i-n); rw [←eq] at x y
        have lo:=ih (i-n) (by omega); omega
  let p := fun i => ((n:ℤ) + B i-A i).toNat
  have lift i : (p i : ℤ) = (n:ℤ) + B i-A i := Int.toNat_of_nonneg (floor' i)
  have turn i : p (i + n) = p i + D := by
    have h:=lift (i + n); rw [va.2.2,vb.2.2] at h; have v:=lift i; omega
  let color := fun i => (min (p i) (p (i + 1))) % D
  refine ⟨color,fun i => ⟨Nat.mod_lt _ hd,?_⟩,?_⟩
  · dsimp only [color]
    rw [turn,show i + n + 1 = i + 1 + n by omega,turn,min_add_add_right,Nat.add_mod_right]
  · intro S sub; let t := fun i => (tally D S (p i) : ℤ)
    let C := fun i => A i + t i-t 0
    have switched i : C (i + 1)-C i = if color i ∈ S then B (i + 1)-B i else A (i + 1)-A i := by
      have u:=lift i; have v:=lift (i + 1)
      dsimp only [C,t,color]; rcases va.2.1 i with ha|ha <;> rcases vb.2.1 i with hb|hb
      · simp [show p (i + 1)=p i by omega,ha,hb]
      · have e : p (i + 1)=p i + 1 := by omega
        simp only [ha,hb,e,next,min_eq_left (show p i ≤ p i + 1 by omega)]
        split_ifs <;> omega
      · have e : p i=p (i + 1) + 1 := by omega
        simp only [ha,hb,e,next,min_eq_right (show p (i + 1) ≤ p (i + 1) + 1 by omega)]
        split_ifs <;> omega
      · simp [show p (i + 1)=p i by omega,ha,hb]
    refine ⟨C,⟨by simp [C,va.1],?_,?_⟩,switched,?_⟩
    · intro i; have h:=switched i; split_ifs at h <;>
        rcases va.2.1 i with x|x <;> rcases vb.2.1 i with y|y <;> omega
    · intro i; dsimp only [C,t]; rw [va.2.2,turn,lap _ _ sub]; omega
    · intro i j _; have x:=lift i; have y:=lift j
      dsimp only [C,t,Set.mem_Icc]; rcases le_total (p i) (p j) with le|le
      · obtain ⟨k1,k2⟩:=steps D S _ _ le
        have h1 : (tally D S (p i):ℤ) ≤ tally D S (p j) := by exact_mod_cast k1
        have h2 : (tally D S (p j):ℤ) + p i ≤ tally D S (p i) + (p j:ℤ) := by exact_mod_cast k2
        constructor <;> omega
      · obtain ⟨k1,k2⟩:=steps D S _ _ le
        have h1 : (tally D S (p j):ℤ) ≤ tally D S (p i) := by exact_mod_cast k1
        have h2 : (tally D S (p i):ℤ) + p j ≤ tally D S (p j) + (p i:ℤ) := by exact_mod_cast k2
        constructor <;> omega

/-- **One unit of extra population can require changing every site of a long tape.**
On a tape of $2k + 1$ sites fix all nonwrapping adjacent pair counts to one. A binary register
of site values satisfying those readings is determined by the first bit: every even site
has that same value and every odd site its complement. The two feasible tapes thus differ
at every site, although their total populations are only one apart. No restriction on the
unobserved adjacent pair across the seam is imposed.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, tape positions and motion, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies adjacent tape sites. The compulsory size of a switch packet is local. Proved here. -/
theorem forced (k : ℕ) (x : ℕ → Bool) (reads : ∀ i < 2 * k, x (i + 1) = !(x i)) :
    (∀ j ≤ k, x (2 * j) = x 0) ∧ (∀ j < k, x (2 * j + 1) = !(x 0)) ∧
    (∑ i ∈ range (2 * k + 1), (if x i then 1 else 0)) = k + (if x 0 then 1 else 0) := by
  have even (j : ℕ) (le : j ≤ k) : x (2 * j)=x 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show 2 * (j + 1)=2 * j + 1 + 1 by omega,reads _ (by omega),reads _ (by omega),
        Bool.not_not,ih (by omega)]
  have odd j (lt : j < k) : x (2 * j + 1)= !(x 0) := by rw [reads _ (by omega),even j (by omega)]
  have count (j : ℕ) (le : j ≤ k) : (∑ i ∈ range (2 * j), (if x i then 1 else 0)) = j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show 2 * (j + 1)=2 * j + 1 + 1 by omega,sum_range_succ,sum_range_succ,ih (by omega),
        even j (by omega),
        odd j (by omega)]; cases x 0 <;> rfl
  exact ⟨even,odd,by rw [sum_range_succ,count k le_rfl,even k le_rfl]⟩

end ScanFiber
