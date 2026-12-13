/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-!
# Attainable post-deletion totals of unique-neighbor bins

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.10(1), p. 126. Vadhan calls an endpoint of exactly one selected incidence a unique
neighbor. The integral survivor spectrum with exact singleton count is derived here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.ExactSingletonSurvivorTotals
open Finset

/-- **Attainable surviving load with exactly $k$ singleton bins among $m+k$.**
Designate $m$ bins as nonsingletons. Each of them is empty or retains between two
incidences and its initial capacity. The $k$ designated singleton bins contribute $k$
without a capacity check. This models deletion of individual incidences, rather than
whole neighbors, when each designated singleton bin initially has at least one incidence.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.10(1), p. 126. Vadhan defines unique neighbors by a single incident edge from the
selected set. This exact-singleton deletion predicate is defined here. -/
def attainable (c : ℕ → ℕ) (m k t : ℕ) := ∃ S ⊆ range (m+k),S.card=m ∧ ∃ y : ℕ → ℕ,
  (∀ i∈S,y i=0 ∨ (2≤y i ∧ y i≤c i)) ∧ t=k+∑ i∈S,y i

private theorem fill (c : ℕ → ℕ) (big : ∀ i, 2 ≤ c i) (j v : ℕ) (lo : 2 * j ≤ v)
    (hi : v ≤ ∑ i ∈ range j, c i) :
    ∃ y : ℕ → ℕ, (∀ i < j, 2 ≤ y i ∧ y i ≤ c i) ∧ (∑ i ∈ range j, y i) = v := by
  induction j generalizing v with
  | zero => simp only [range_zero,sum_empty,Nat.le_zero] at hi; exact ⟨c,by simp,by simp [hi]⟩
  | succ j ih =>
    let T := ∑ i∈range j,c i; rw [sum_range_succ] at hi; change v≤T+c j at hi
    let x := max 2 (v-T); have cap := big j
    have enough := sum_le_sum (s:=range j) (fun i _ ↦ big i)
    simp only [sum_const,card_range,smul_eq_mul] at enough; change j*2≤T at enough
    obtain ⟨y,b,s⟩ := ih (v-x) (by dsimp [x]; omega) (by change _≤T; dsimp [x]; omega)
    let z := fun i ↦ if i=j then x else y i
    refine ⟨z,?_,?_⟩
    · intro i le; by_cases e : i=j
      · subst i; dsimp [z,x]; simp only [ite_true]; omega
      · simpa only [z,ite_eq_right e] using b i (by omega)
    · rw [sum_range_succ]; have e : (∑ i∈range j,z i)=v-x := by
        rw [←s]; exact sum_congr rfl fun i h ↦ ite_eq_right (Nat.ne_of_lt (mem_range.mp h))
      rw [e]; change v-x+(if j=j then x else y j)=v
      rw [ite_eq_left rfl]; have xv : x≤v := by dsimp only [x]; omega
      exact Nat.sub_add_cancel xv

/-- **The exact-singleton load spectrum has either a parity obstruction or a single gap.**
All original bins have at least two incidences. Capacities are given in descending
order; leave $m$ bins nonsingleton and $k$ bins singleton. Subtract $k$ from the
total. Its upper bound is the sum of the largest $m$ capacities. Up to that bound
every even residual is attainable; odd residuals occur precisely from three onward
and only if some bin has capacity above two. These conditions are sufficient with
labeled bins and integral incidence counts.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.10(1), p. 126. Vadhan uses singleton incidences to detect unique neighbors. The
complete parity-versus-gap classification under a prescribed singleton count is derived here. -/
theorem spectrum (c : ℕ → ℕ) (down : Antitone c) (big : ∀ i, 2 ≤ c i) (m k : ℕ) :
    ∀ t,attainable c m k t ↔ ∃ v,t=k+v ∧ v≤∑ i∈range m,c i ∧
      (v%2=0 ∨ 3≤v ∧ 2<c 0) := by
  classical
  intro t; constructor
  · rintro ⟨S,_,sz,y,hy,h⟩; let v := ∑ i∈S,y i
    have bound : (∑ i∈S,c i)≤∑ i∈range m,c i := by
      let F := range m; let L := S\F; let R := F\S
      have eq : L.card=R.card := by
        dsimp [L,R]
        rw [card_sdiff,card_sdiff,inter_comm S F,sz]
        simp [F]
      have a := sum_le_sum (s:=L) (fun i hi ↦ down (show m ≤ i by
        have z := (mem_sdiff.mp hi).2
        exact Nat.le_of_not_gt fun e ↦ z (mem_range.mpr e)))
      have b := sum_le_sum (s:=R) (fun i hi ↦ down (mem_range.mp (mem_sdiff.mp hi).1).le)
      simp only [sum_const,smul_eq_mul,eq] at a b
      have g := sum_sdiff (f:=c) (inter_subset_left (s₁:=S) (s₂:=F))
      have f := sum_sdiff (f:=c) (inter_subset_right (s₁:=S) (s₂:=F))
      have e : S\(S∩F)=L := by ext i; simp [L]
      have d : F\(S∩F)=R := by ext i; simp [R]
      rw [e] at g; rw [d] at f; change _≤∑ i∈F,c i; omega
    refine ⟨v,h,
      (sum_le_sum (fun i hi ↦ (hy i hi).elim (by rintro e; rw [e]; omega) And.right)).trans bound,
      ?_⟩
    by_cases even : v%2=0
    · exact .inl even
    · right; have odd : ∃ i∈S,y i%2≠0 := by
        by_contra! all; have e : v=2*∑ i∈S,y i/2 := by
          rw [mul_sum]; apply sum_congr rfl; intro i hi; have g := all i hi; omega
        omega
      obtain ⟨i,hi,e⟩ := odd
      have a := hy i hi
      have vge := single_le_sum (s:=S) (fun j _ ↦ Nat.zero_le (y j)) hi
      have cap := down (Nat.zero_le i); change _≤v at vge; omega
  · rintro ⟨v,rfl,top,par⟩; let j := min m (v/2)
    have jm : j≤m := min_le_left ..; have lo : 2*j≤v := by dsimp [j]; omega
    have hi : v≤∑ i∈range j,c i := by
      by_cases e : j=m
      · rwa [e]
      · have eq : j=v/2 := by dsimp [j] at *; omega
        have b := sum_le_sum (s:=range j) (fun i _ ↦ big i)
        simp only [sum_const,card_range,smul_eq_mul] at b
        rcases par with par|⟨size,large⟩
        · omega
        · have non : 0∈range j := mem_range.mpr (by omega)
          have extra := single_le_sum (s:=range j) (fun i _ ↦ Nat.zero_le (c i-2)) non
          have s : (∑ i∈range j,c i)=(∑ i∈range j,(c i-2))+j*2 := by
            have e : j*2=∑ _i∈range j,2 := by simp
            rw [e,←sum_add_distrib]
            apply sum_congr rfl; intro i _; have t := big i; omega
          omega
    obtain ⟨y,fit,total⟩ := fill c big j v lo hi
    let z := fun i ↦ if i<j then y i else 0
    refine ⟨range m,range_mono (by omega),card_range _,z,?_,?_⟩
    · intro i _
      by_cases e : i<j <;> simp only [z,e,ite_true,ite_false] <;>
        first | exact .inr (fit i e) | exact .inl trivial
    · have e : (∑ i∈range m,z i)=v := by
        have h := sum_subset (f:=z) (range_mono jm)
          (fun i _ ni ↦ ite_eq_right (fun l ↦ ni (mem_range.mpr l)))
        rw [←h,←total]; exact sum_congr rfl (fun i hi ↦ ite_eq_left (mem_range.mp hi))
      rw [e]

end MathlibExt.Combinatorics.ExactSingletonSurvivorTotals
