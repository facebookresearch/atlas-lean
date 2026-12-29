/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.HarmonicNumeratorTree
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Squared-prime divisibility in two harmonic numerator trees -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def seven : Finset ℕ :=
  { 6, 42, 48, 295, 299, 337, 341, 2096, 2390 }

private def thirteen : Finset ℕ :=
  { 12, 156, 168 }

private def pass7 (n : ℕ) : Prop :=
  (((7 : ℤ) ∣ (harmonic n).num ↔ (n = 0 ∨ n ∈ seven)) ∧
    ((49 : ℤ) ∣ (harmonic n).num ↔ n = 0 ∨ n = 6))

private theorem t7x0 : ∀ a : Fin 7, pass7 (0 + a.val) := by unfold pass7; decide +kernel

private theorem t7x6 : ∀ a : Fin 7, pass7 (42 + a.val) := by unfold pass7; decide +kernel

private theorem t7x42 : ∀ a : Fin 7, pass7 (294 + a.val) := by unfold pass7; decide +kernel

private theorem t7x48 : ∀ a : Fin 7, pass7 (336 + a.val) := by unfold pass7; decide +kernel

private theorem t7x295 : ∀ a : Fin 7, pass7 (2065 + a.val) := by unfold pass7; decide +kernel

private theorem t7x299 : ∀ a : Fin 7, pass7 (2093 + a.val) := by unfold pass7; decide +kernel

private theorem t7x337 : ∀ a : Fin 7, pass7 (2359 + a.val) := by unfold pass7; decide +kernel

private theorem t7x341 : ∀ a : Fin 7, pass7 (2387 + a.val) := by unfold pass7; decide +kernel

private theorem valid7 (n : ℕ) (h : n / 7 = 0 ∨ n / 7 ∈ seven) (hn : n < 2401) : pass7 n := by
  simp only [seven, mem_insert, mem_singleton] at h
  let a : Fin 7 := Fin.ofNat 7 n
  rcases h with h | h | h | h | h | h | h | h | h | h
  · have e : 0 + a.val = n := by change 0 + n % 7 = n; omega
    exact e ▸ t7x0 a
  · have e : 42 + a.val = n := by change 42 + n % 7 = n; omega
    exact e ▸ t7x6 a
  · have e : 294 + a.val = n := by change 294 + n % 7 = n; omega
    exact e ▸ t7x42 a
  · have e : 336 + a.val = n := by change 336 + n % 7 = n; omega
    exact e ▸ t7x48 a
  · have e : 2065 + a.val = n := by change 2065 + n % 7 = n; omega
    exact e ▸ t7x295 a
  · have e : 2093 + a.val = n := by change 2093 + n % 7 = n; omega
    exact e ▸ t7x299 a
  · have e : 2359 + a.val = n := by change 2359 + n % 7 = n; omega
    exact e ▸ t7x337 a
  · have e : 2387 + a.val = n := by change 2387 + n % 7 = n; omega
    exact e ▸ t7x341 a
  · omega
  · omega

private theorem find7 (n : ℕ) (hn : n < 2401) (h : (7 : ℤ) ∣ (harmonic n).num) :
    n = 0 ∨ n ∈ seven := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases z : n = 0
    · exact Or.inl z
    have par := MathlibExt.NumberTheory.harmonic_num_parent (p := 7) (by decide) h
    have le : n / 7 < n := Nat.div_lt_self (by omega) (by decide)
    have prev := ih _ le (by omega) par
    exact ((valid7 n prev hn).1).mp h

private theorem all7 (n : ℕ) (hn : 0 < n) (h : n < 2401) :
    ((7 : ℤ) ∣ (harmonic n).num ↔ n ∈ seven) ∧ ((49 : ℤ) ∣ (harmonic n).num ↔ n = 6) := by
  have table : ∀ n ∈ seven, pass7 n := by
    intro n ha
    simp only [seven, mem_insert, mem_singleton] at ha;
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> apply valid7 <;>
      decide +kernel
  have forward : (7 : ℤ) ∣ (harmonic n).num → n ∈ seven := fun hh ↦
    (find7 _ h hh).resolve_left (by omega)
  refine ⟨⟨forward, fun m ↦ ((table _ m).1).mpr (Or.inr m)⟩, ?_, ?_⟩
  · intro hh; have m := forward (dvd_trans (by
    decide : (7 : ℤ) ∣ 49) hh)
    exact (((table _ m).2).mp hh).resolve_left (by omega)
  · rintro rfl; exact ((table _ (by decide)).2).mpr (Or.inr rfl)

private def pass13 (n : ℕ) : Prop :=
  (((13 : ℤ) ∣ (harmonic n).num ↔ (n = 0 ∨ n ∈ thirteen)) ∧
    ((169 : ℤ) ∣ (harmonic n).num ↔ n = 0 ∨ n = 12))

private theorem t13x0 : ∀ a : Fin 13, pass13 (0 + a.val) := by unfold pass13; decide +kernel

private theorem t13x12 : ∀ a : Fin 13, pass13 (156 + a.val) := by
  unfold pass13
  decide +kernel

private theorem t13x156 : ∀ a : Fin 13, pass13 (2028 + a.val) := by
  unfold pass13
  decide +kernel

private theorem t13x168 : ∀ a : Fin 13, pass13 (2184 + a.val) := by
  unfold pass13
  decide +kernel

private theorem valid13 (n : ℕ) (h : n / 13 = 0 ∨ n / 13 ∈ thirteen) : pass13 n := by
  simp only [thirteen, mem_insert, mem_singleton] at h
  let a : Fin 13 := Fin.ofNat 13 n
  rcases h with h | h | h | h
  · have e : 0 + a.val = n := by change 0 + n % 13 = n; omega
    exact e ▸ t13x0 a
  · have e : 156 + a.val = n := by change 156 + n % 13 = n; omega
    exact e ▸ t13x12 a
  · have e : 2028 + a.val = n := by change 2028 + n % 13 = n; omega
    exact e ▸ t13x156 a
  · have e : 2184 + a.val = n := by change 2184 + n % 13 = n; omega
    exact e ▸ t13x168 a

private theorem find13 (n : ℕ) (h : (13 : ℤ) ∣ (harmonic n).num) : n = 0 ∨ n ∈ thirteen := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases z : n = 0
    · exact Or.inl z
    have par := MathlibExt.NumberTheory.harmonic_num_parent (p := 13) (by decide) h
    have le : n / 13 < n := Nat.div_lt_self (by omega) (by decide)
    have prev := ih _ le par
    exact ((valid13 n prev).1).mp h

private theorem all13 (n : ℕ) (hn : 0 < n) :
    ((13 : ℤ) ∣ (harmonic n).num ↔ n ∈ thirteen) ∧ ((169 : ℤ) ∣ (harmonic n).num ↔ n = 12) := by
  have table : ∀ n ∈ thirteen, pass13 n := by
    intro n ha
    simp only [thirteen, mem_insert, mem_singleton] at ha;
    rcases ha with rfl | rfl | rfl <;> apply valid13 <;> decide +kernel
  have forward : (13 : ℤ) ∣ (harmonic n).num → n ∈ thirteen := fun hh ↦
    (find13 _ hh).resolve_left (by omega)
  refine ⟨⟨forward, fun m ↦ ((table _ m).1).mpr (Or.inr m)⟩, ?_, ?_⟩
  · intro hh; have m := forward (dvd_trans (by
    decide : (13 : ℤ) ∣ 169) hh)
    exact (((table _ m).2).mp hh).resolve_left (by omega)
  · rintro rfl; exact ((table _ (by decide)).2).mpr (Or.inr rfl)

/-- **Squared-prime divisibility in two harmonic numerator trees**

Let $H_n=1+1/2+\cdots+1/n$ in lowest terms. For $0 < n < 7^4$, seven divides its numerator
exactly at $6,42,48,295,299,337,341,2096,2390$, and 49 does so only at 6.
For every positive $n$, thirteen divides the numerator exactly at $12,156,168$,
and 169 does so only at 12. The range at seven is bounded, unlike the assertion at thirteen.

Divisibility at an index forces divisibility at its quotient by the prime. At thirteen the
three positive indices and zero have no further qualifying children, so the finite tests
exhaust all indices.

Source: Jeffrey C. Lagarias, *Euler’s constant: Euler’s work and modern developments*,
[arXiv:1303.1856v6](https://arxiv.org/pdf/1303.1856v6#page=5) (2013), §2.2, pp. 5–6, for the
harmonic partial sums. The prime and prime-square classifications
are derived here. -/
public theorem squared_prime_divisibility_in_two_harmonic_numerator_trees :
    let seven : Finset ℕ := { 6, 42, 48, 295, 299, 337, 341, 2096, 2390 }
    let thirteen : Finset ℕ := { 12, 156, 168 }
    (∀ n : ℕ,
        0 < n →
          n < 2401 →
            ((7 : ℤ) ∣ (harmonic n).num ↔ n ∈ seven) ∧
              ((49 : ℤ) ∣ (harmonic n).num ↔ n = 6)) ∧
      ∀ n : ℕ,
        0 < n →
          ((13 : ℤ) ∣ (harmonic n).num ↔ n ∈ thirteen) ∧
            ((169 : ℤ) ∣ (harmonic n).num ↔ n = 12) := by
  intro seven thirteen
  exact ⟨all7, all13⟩

end MetaMathlibExt
