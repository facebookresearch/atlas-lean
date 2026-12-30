/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Key-gap inventories from modular bucket conflicts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, key collisions at hash addresses, pp. 66–67. Vadhan discusses address collisions. The
changing modulus, gap inversion and six-key ambiguity are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.ModularConflictGapHistogram
open Finset

/-- **Conflict weight for a directory size from bounded key-gap weights.** A
zero gap always collides. Among the positive gaps through $n$, count only multiples of
the modulus. The weights may refer to arbitrary sampled key pairs rather than a uniform set.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, key collisions at hash addresses, pp. 66–67. Vadhan discusses addresses shared by
different keys. This variable-modulus conflict statistic is defined here. -/
def conflicts (n : ℕ) (w : ℕ → ℝ) (m : ℕ) := w 0+∑ j ∈ range n,if m ∣ j+1 then w (j+1) else 0

/-- **Moduli through one above the gap bound determine all gap weights.**
Observe the total collision weights of a pair of nonnegative integer keys under reduction
modulo each positive size through $n+1$. Equal readings are equivalent to equal weights
at every gap from zero to $n$. Equal positive pair-gap histograms can still come from
six-element sets not related by translation or reversal, even with both endpoints fixed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, key collisions at hash addresses, pp. 66–67. Vadhan uses collisions at directory
addresses. The divisibility inversion and the ambiguity of the underlying ordered key locations
are proved here. -/
theorem identify (n : ℕ) (u v : ℕ → ℝ) :
    (∀ a b m : ℕ,a ≤ b → (a%m=b%m ↔ m ∣ b-a)) ∧
      ((∀ m,0 < m → m ≤ n+1 → conflicts n u m=conflicts n v m) ↔ ∀ d,d ≤ n → u d=v d) ∧
      ∃ A B : Fin 6 → ℕ,StrictMono A ∧ StrictMono B ∧ A 0=0 ∧ B 0=0 ∧ A 5=17 ∧ B 5=17 ∧
        A≠B ∧ (∃ i,A i+B i.rev≠17) ∧ ∀ d : Fin 18,
          (univ.filter (fun p : Fin 6 × Fin 6 ↦ p.1 < p.2 ∧ A p.2-A p.1=d.val)).card=
          (univ.filter (fun p : Fin 6 × Fin 6 ↦ p.1 < p.2 ∧ B p.2-B p.1=d.val)).card := by
  classical
  refine ⟨fun _ _ _ le ↦ Nat.modEq_iff_dvd' le,⟨?_,?_⟩,?_⟩
  · intro obs
    have top (w : ℕ → ℝ) : conflicts n w (n+1)=w 0 := by
      dsimp [conflicts]; rw [sum_eq_zero,add_zero]; intro j hj; have cap := mem_range.mp hj
      have nd : ¬n+1 ∣ j+1 := fun h ↦ (by have := Nat.le_of_dvd (by omega : 0 < j+1) h; omega)
      simp [nd]
    have base := obs (n+1) (by omega) le_rfl; rw [top,top] at base
    have recov (s : ℕ) (bound : s < n) : u (n-s)=v (n-s) := by
      induction s using Nat.strong_induction_on with
      | ind s ih =>
        let k := n-s; have pk : 0 < k := by dsimp [k]; omega
        have pkn : k ≤ n := Nat.sub_le ..; have t := obs k pk (by omega)
        dsimp only [conflicts] at t; rw [base,add_right_inj] at t
        have idx : k-1 ∈ range n := mem_range.mpr (by omega)
        rw [← sum_erase_add _ (fun j ↦ if k ∣ j+1 then u (j+1) else 0) idx,
          ← sum_erase_add _ (fun j ↦ if k ∣ j+1 then v (j+1) else 0) idx] at t
        have diff : (∑ j ∈ (range n).erase (k-1),if k ∣ j+1 then u (j+1) else 0)=
            ∑ j ∈ (range n).erase (k-1),if k ∣ j+1 then v (j+1) else 0 := by
          apply sum_congr rfl; intro j hj; obtain ⟨ne,cap⟩ := mem_erase.mp hj
          by_cases h : k ∣ j+1; swap; · simp [h]
          have l := Nat.le_of_dvd (by omega : 0 < j+1) h; have jn := mem_range.mp cap
          have js : n-(j+1) < s := by dsimp [k] at *; omega
          simpa [h,Nat.sub_sub_self (by omega : j+1 ≤ n)] using ih _ js (by omega)
        rw [diff,add_right_inj,show k-1+1=k by omega] at t; simpa using t
    intro d le; by_cases dz : d=0; · simpa [dz] using base
    simpa [Nat.sub_sub_self le] using recov (n-d) (by omega)
  · intro h m _ _; dsimp only [conflicts]; rw [h 0 (by omega)]; congr 1
    apply sum_congr rfl; intro j hj; rw [h (j+1) (mem_range.mp hj)]
  · let A : Fin 6 → ℕ := ![0,1,4,10,12,17]; let B : Fin 6 → ℕ := ![0,1,8,11,13,17]
    exact ⟨A,B,by decide,by decide,rfl,rfl,rfl,rfl,by decide,by decide,by decide⟩

end MathlibExt.Combinatorics.ModularConflictGapHistogram
