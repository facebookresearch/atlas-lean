/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-!
# Recovering load counts from subset collisions

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and dictionary example, pp. 66–67. Vadhan examines collisions
between hash values. Here the hash assignment is fixed, all subset orders are available, and the
aim is to recover load multiplicities rather than identify individual keys.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.CollisionSampleLoadInversion
open Finset

/-- **Single-bucket subset count.** Given the load of each bucket in a finite table,
count ways to choose a bucket and $r$ of its keys. For positive $r$ these count the
monochromatic $r$-subsets exactly once. At order zero the statistic counts the buckets,
including the empty ones, not just the unique empty subset of keys.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and dictionary example, pp. 66–67. Vadhan studies collisions
for finite address ranges. These deterministic measurements use subsets of all orders of a fixed
hashed population. -/
def samples {B : Type*} [Fintype B] (load : B → ℕ) (r : ℕ) := ∑ b,(load b).choose r

/-- **Histogram of bucket occupancies.** Record how many buckets have each exact load,
not which keys occupy them. This census includes load zero. Tables with different bucket
types can have identical histograms.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and dictionary example, pp. 66–67. The source uses bucket
assignments for a static dictionary. This histogram forgets address names and key identities. -/
def bins {B : Type*} [Fintype B] (load : B → ℕ) (r : ℕ) := #{b : B | load b=r}

private theorem expand {U : Type*} [Fintype U] (x : U → ℕ) (N : ℕ) (h : ∀ b, x b ≤ N)
    (r : ℕ) (rn : r ≤ N) :
    samples x r=bins x r+∑ j ∈ (range (N+1)).filter (fun j ↦ r<j),bins x j*j.choose r := by
  have collect : samples x r=∑ j ∈ range (N+1),bins x j*j.choose r := by
    unfold samples bins; simp_rw [card_filter,sum_mul]; rw [sum_comm]
    apply sum_congr rfl; intro b _
    rw [sum_eq_single (x b)]
    · simp
    · intro j _ ne; simp [Ne.symm ne]
    · intro bad; exact (bad (mem_range.mpr (by have := h b; omega))).elim
  rw [collect]; have single := sum_erase_add (range (N+1)) (fun j ↦ bins x j*j.choose r)
    (show r ∈ range (N+1) by simp; omega)
  rw [← single,Nat.choose_self,mul_one,Nat.add_comm]; congr 1
  rw [show (range (N+1)).filter (fun j ↦ r<j)=((range (N+1)).erase r).filter (fun j ↦ r<j) by
    ext j; simp; omega, sum_filter]; apply sum_congr rfl; intro j hj
  by_cases le : r<j; · simp [le]
  have lt : j<r := by have := (mem_erase.mp hj).1; omega
  simp [le,Nat.choose_eq_zero_of_lt lt]

/-- **Descending inversion, including partially observed orders.** Suppose both load
tables are bounded by $N$. At every order $r$ through $N$, subtract the known contributions
of loads strictly larger than $r$ to recover the number at $r$. Consequently the subset
counts at all orders at least $k$ agree iff the load histograms there agree, even for two
different bucket alphabets. If $k=0$ the total bucket count is part of the data; positive
orders alone cannot detect extra empty buckets.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and dictionary example, pp. 66–67. The textbook's collision
bound uses pairs. The triangular inversion below instead recovers a whole load tail from the
within-bucket subset counts. -/
theorem recover {B C : Type*} [Fintype B] [Fintype C] (f : B → ℕ) (g : C → ℕ)
    (N : ℕ) (hf : ∀ b, f b ≤ N) (hg : ∀ c, g c ≤ N) (k : ℕ) :
    let above := fun r ↦ (range (N+1)).filter (fun j ↦ r<j)
    (∀ r,r ≤ N → samples f r=bins f r+∑ j ∈ above r,bins f j*j.choose r) ∧
      ((∀ r,k ≤ r → r ≤ N → samples f r=samples g r) ↔
        ∀ r,k ≤ r → r ≤ N → bins f r=bins g r) := by
  classical
  intro above
  refine ⟨expand f N hf,⟨?_,?_⟩⟩
  · intro obs r lo hi
    induction h : N-r using Nat.strong_induction_on generalizing r with
    | ind m ih =>
      have high : ∀ j ∈ above r,bins f j=bins g j := by
        intro j hj; obtain ⟨jr,gt⟩ := mem_filter.mp hj; have := mem_range.mp jr
        exact ih (N-j) (by omega) j (by omega) (by omega) rfl
      have e := obs r lo hi; rw [expand f N hf r hi,expand g N hg r hi] at e
      have tailEq : (∑ j ∈ above r,bins f j*j.choose r)=(∑ j ∈ above r,bins g j*j.choose r) :=
        sum_congr rfl (fun j hj ↦ congrArg (fun v ↦ v*j.choose r) (high j hj))
      change bins f r+ (∑ j ∈ above r,bins f j*j.choose r)=bins g r+_ at e
      rw [tailEq] at e; exact Nat.add_right_cancel e
  · intro hist r lo hi; rw [expand f N hf r hi,expand g N hg r hi,hist r lo hi]; congr 1
    apply sum_congr rfl; intro j hj; obtain ⟨jr,gt⟩ := mem_filter.mp hj; have := mem_range.mp jr
    rw [hist j (by omega) (by omega)]

end MathlibExt.Combinatorics.CollisionSampleLoadInversion
