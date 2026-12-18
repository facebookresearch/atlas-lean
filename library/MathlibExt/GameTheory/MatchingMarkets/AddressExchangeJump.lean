/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic

/-! # Short improving exchanges on a circular housing roster -/

@[expose] public section
namespace MathlibExt.GameTheory.AddressExchangeJump

/-- **Improving exchange among distinct residents.** Houses are indexed cyclically in
an $N$-address town. Each resident strictly prefers the house either one or $k$
steps clockwise and has no other improving move. `exchange N k L` says that the
nonempty list `L` of steps around one proposed trading cycle has every step equal to
$1$ or $k$, that its sum is a multiple of $N$ (the cycle returns to its starting
address), and that no nonempty contiguous segment of `L` other than `L` itself has a
sum that is a multiple of $N$ (no resident participates twice).

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 10.15, p. 192, compares office assignments with
trades by groups. The circular roster and its permitted changes are specified here. -/
def exchange (N k : ℕ) (L : List ℕ) := L ≠ [] ∧ (∀ v ∈ L, v = 1 ∨ v = k) ∧ N ∣ L.sum ∧
  ∀ pre seg post : List ℕ, L = pre ++ seg ++ post → seg≠[] → pre ++ post ≠ [] → ¬N ∣ seg.sum

/-- **A one-address change can make small voluntary trades disappear.** Let the town
have $mq$ houses with $m≥2$ and $q≥2$. At long jump $m$ the shortest improving
exchange (one trading cycle) has $q$ residents. Write $q=(m+1)h+r+1$, $0≤r≤m$.
Replacing only the long jump by $m+1$ changes that minimum to $m(h+1)$, and every
improving exchange then has length divisible by $m$. In a town of $2m$, changing the
preferred long destination by one address thus takes the shortest exchange from two
residents to $m$ residents.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 10.15, p. 192, asks about a group's own
alternative assignment. The two sharp exchange sizes are derived here. -/
theorem minima (m h r : ℕ) (many : 2 ≤ m) (hr : r ≤ m) :
    let q := (m + 1) * h + r + 1; let N := m * q
    let sizes := fun k => {s | ∃ L, exchange N k L ∧ L.length=s}
    2 ≤ q → IsLeast (sizes m) q ∧ IsLeast (sizes (m + 1)) (m * (h + 1)) ∧
      (∀ L, exchange N (m + 1) L → m ∣ L.length) := by
  intro q N sizes qq
  have mp : 0<m := by omega
  have np : 0<N := Nat.mul_pos mp (by omega)
  have pos (L : List ℕ) (live : L≠[]) (good : ∀ v ∈ L, 0<v) : 0<L.sum := by
    cases L with
    | nil => exact False.elim (live rfl)
    | cons x xs => have xx := good x (by simp); simp only [List.sum_cons]; omega
  have lap k (L : List ℕ) (kp : 0<k) (ok : ∀ v ∈ L, v=1 ∨ v=k) (full : L.sum=N) :
      exchange N k L := by
    have nz : L≠[] := by rintro rfl; simp only [List.sum_nil] at full; omega
    refine ⟨nz, ok, full ▸ dvd_refl _, ?_⟩
    intro pre seg post shape live outside d
    have every v (mem : v ∈ pre++seg++post) : 0<v := by
      rw [← shape] at mem; rcases ok v mem with e|e <;> omega
    have ss := pos seg live (fun i hi => every i (by simp [hi]))
    have out := pos (pre++post) outside (fun i hi => every i (by
      simp only [List.mem_append] at hi ⊢; tauto))
    rw [shape, List.sum_append, List.sum_append] at full; rw [List.sum_append] at out
    have v := Nat.le_of_dvd ss d; omega
  have info (L : List ℕ) k (ok : ∀ v ∈ L, v=1 ∨ v=k + 1) :
      ∃ b, b≤L.length ∧ L.sum=L.length + k * b := by
    induction L with
    | nil => exact ⟨0, by simp, by simp⟩
    | cons x xs ih =>
      obtain ⟨b, sz, ss⟩ := ih (fun i hi => ok i (by simp [hi]))
      rcases ok x (by simp) with hx|hx
      · exact ⟨b, by simp; omega, by simp [hx, ss]; omega⟩
      · exact ⟨b + 1, by simp; omega, by simp [hx, ss, Nat.mul_add]; omega⟩
  have detail L (ok : exchange N (m + 1) L) : m ∣ L.length ∧ m * (h + 1)≤L.length := by
    obtain ⟨b, bs, add⟩ := info L m ok.2.1
    have div := dvd_trans (show m ∣ N from ⟨q, rfl⟩) ok.2.2.1
    rw [add] at div
    have md : m ∣ L.length := (Nat.dvd_add_iff_left (dvd_mul_right m b)).mpr div
    obtain ⟨t, eq⟩ := md
    have sm := pos L ok.1 (fun i hi => by rcases ok.2.1 i hi with x|x <;> omega)
    have ge := Nat.le_of_dvd sm ok.2.2.1
    have top := Nat.mul_le_mul_left m bs
    have v : m * q≤m * ((m + 1) * t) := by dsimp [N] at ge; nlinarith only [add, ge, top, eq]
    have bound := Nat.le_of_mul_le_mul_left v mp
    have th : h<t := by
      by_contra! bad; have smaller := Nat.mul_le_mul_left (m + 1) bad; dsimp [q] at bound; omega
    exact ⟨⟨t, eq⟩, by rw [eq]; exact Nat.mul_le_mul_left _ th⟩
  refine ⟨⟨?_, ?_⟩,⟨?_, ?_⟩, fun L ok => (detail L ok).1⟩
  · refine ⟨List.replicate q m, lap m _ mp ?_ ?_, by simp⟩
    · intro i hi; right; exact (List.eq_of_mem_replicate hi)
    · simp [N, Nat.mul_comm]
  · rintro s ⟨L, ok, rfl⟩
    have le (A : List ℕ) (hyp : ∀ i ∈ A, i≤m) : A.sum≤m * A.length := by
      induction A with
      | nil => simp
      | cons x xs ih =>
        have a := hyp x (by simp); have b := ih (fun i hi => hyp i (by simp [hi]))
        simp only [List.sum_cons, List.length_cons, Nat.mul_succ]; omega
    have sm := pos L ok.1 (fun i hi => by rcases ok.2.1 i hi with e|e <;> omega)
    have ub := le L (fun i hi => by rcases ok.2.1 i hi with e|e <;> omega)
    exact Nat.le_of_mul_le_mul_left ((Nat.le_of_dvd sm ok.2.2.1).trans ub) mp
  · let L := List.replicate (m - r) 1++List.replicate (m * h + r) (m + 1)
    refine ⟨L, lap (m + 1) L (by omega) ?_ ?_, ?_⟩
    · intro i hi; rcases List.mem_append.mp hi with e|e
      · exact Or.inl (List.eq_of_mem_replicate e)
      · exact Or.inr (List.eq_of_mem_replicate e)
    · dsimp [L, N, q]; simp only [List.sum_append, List.sum_replicate, smul_eq_mul, mul_one]
      have sub := Nat.sub_add_cancel hr; nlinarith only [sub]
    · dsimp [L]; simp only [List.length_append, List.length_replicate, Nat.mul_add, Nat.mul_one]
      omega
  · rintro s ⟨L, ok, rfl⟩; exact (detail L ok).2

end MathlibExt.GameTheory.AddressExchangeJump
