/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.FifteenTheorem.Basic
public import MathlibExt.NumberTheory.QuadraticForms.TernaryGenus.LocalGlobal
public import MathlibExt.NumberTheory.QuadraticForms.TernaryGenus.LocalTable

/-!
# The fifteen theorem: seven ternary forms that are alone in their genus

The forms `x² + y² + 3 z²`, `x² + 2 y² + 3 z²`, `x² + 2 y² + 5 z²`, `x² + 2 y² + 6 z²`,
`x² + 2 y² - 2 y z + 3 z²`, `x² + 2 y² - 2 y z + 5 z²` and `x² + 2 y² - 2 y z + 6 z²` each
represent every positive integer outside an explicit exceptional set (L. E. Dickson; used in
Bhargava's proof of the fifteen theorem).

Each form is alone in its genus: every reduced form of its determinant is either equivalent to it
or separated from it by a congruence modulo a power of a prime dividing twice the determinant.
These finite facts are recorded in certificates (`cert113`, …) checked by `decide`, and the
local–global theorem `MathlibExt.NumberTheory.TernaryGenus.reps_of_forall_padic` turns them into
integral representations. The local representations at the primes dividing twice the determinant
come from residue tables (`local113_2`, …) and Hensel's lemma.

## Main results

* `reps_113`, `reps_123`, `reps_125`, `reps_126`, `reps_1_23`, `reps_1_25`, `reps_1_26`: the seven
  representation theorems.
* `reps_of_cert`, `reps_of_cert₂`: the local–global theorem for a form alone in its genus, and
  for a genus of two classes.

## References

* L. E. Dickson, *Ternary quadratic forms and congruences*, Ann. of Math. 28 (1927), 333–341.
* B. W. Jones and G. Pall, *Regular and semi-regular positive ternary quadratic forms*, Acta
  Math. 70 (1939), 165–191.
* M. Bhargava, *On the Conway–Schneeberger fifteen theorem*, in *Quadratic forms and their
  applications* (Dublin, 1999), Contemp. Math. 272, Amer. Math. Soc., 2000, 27–37.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.FifteenTheorem

open MathlibExt.NumberTheory.TernaryGenus

/-- A form alone in its genus, as certified by `C`, represents every positive integer that it
represents over `ℤ_[p]` for every prime `p ∣ 2 d`. -/
theorem reps_of_cert {L : List (List ℤ)} {S : Sym3} (hL : ofList 3 L = S.toMatrix)
    (hS : S.PosDef) {C : GenusCert} (hC : C.check S S.det = true) (ht : C.targets = [S])
    {n : ℕ} (hn : 0 < n)
    (hloc : ∀ (p : ℕ) [Fact p.Prime], (p : ℤ) ∣ 2 * S.det →
      ∃ y : Fin 3 → ℤ_[p], qform (castP p S.toMatrix) y = n) :
    Represents (ofList 3 L) n := by
  obtain ⟨S', hS', x, hx⟩ := reps_of_forall_padic hS hC (N := n) (by exact_mod_cast hn)
    (fun p _ hp => by
      obtain ⟨y, hy⟩ := hloc p hp
      exact ⟨y, by rw [hy]; push_cast; rfl⟩)
  rw [ht, List.mem_singleton] at hS'
  subst hS'
  exact ⟨x, by rw [evalQ_eq_toQuadraticForm', hL]; exact hx⟩

/-- If the genus of `S₁` consists of the classes of `S₁` and `S₂`, as certified by `C`, every
positive integer represented by `S₁` over `ℤ_[p]` for every prime `p ∣ 2 d` is represented by
`S₁` or by `S₂`. -/
theorem reps_of_cert₂ {L₁ L₂ : List (List ℤ)} {S₁ S₂ : Sym3} (hL₁ : ofList 3 L₁ = S₁.toMatrix)
    (hL₂ : ofList 3 L₂ = S₂.toMatrix) (hS : S₁.PosDef) {C : GenusCert}
    (hC : C.check S₁ S₁.det = true) (ht : C.targets = [S₁, S₂]) {n : ℕ} (hn : 0 < n)
    (hloc : ∀ (p : ℕ) [Fact p.Prime], (p : ℤ) ∣ 2 * S₁.det →
      ∃ y : Fin 3 → ℤ_[p], qform (castP p S₁.toMatrix) y = n) :
    Represents (ofList 3 L₁) n ∨ Represents (ofList 3 L₂) n := by
  obtain ⟨S', hS', x, hx⟩ := reps_of_forall_padic hS hC (N := n) (by exact_mod_cast hn)
    (fun p _ hp => by
      obtain ⟨y, hy⟩ := hloc p hp
      exact ⟨y, by rw [hy]; push_cast; rfl⟩)
  rw [ht, List.mem_cons, List.mem_singleton] at hS'
  rcases hS' with rfl | rfl
  · exact Or.inl ⟨x, by rw [evalQ_eq_toQuadraticForm', hL₁]; exact hx⟩
  · exact Or.inr ⟨x, by rw [evalQ_eq_toQuadraticForm', hL₂]; exact hx⟩

/-- `q` has a divisor `a` with `2 ≤ a < q`. -/
def hasSmallDivisor (q : ℕ) : Bool :=
  (List.range q).any fun a => decide (2 ≤ a) && decide (q % a = 0)

/-- For `m > 0`: every divisor `q ≥ 2` of `m` is in `qs` or has a divisor `a` with `2 ≤ a < q`. For
`m = 0` the check runs over `q = 0` only and is always `true`. -/
def primesCovered (m : ℕ) (qs : List ℕ) : Bool :=
  (List.range (m + 1)).all fun q =>
    !(decide (2 ≤ q) && decide (m % q = 0)) || qs.contains q || hasSmallDivisor q

/-- The primes dividing `m` lie in a given list. -/
theorem mem_of_prime_dvd {p : ℕ} [hp : Fact p.Prime] {m : ℕ} {qs : List ℕ} (h : (p : ℤ) ∣ m)
    (hm : 0 < m) (hqs : primesCovered m qs = true) : p ∈ qs := by
  have h' : p ∣ m := by exact_mod_cast h
  simp only [primesCovered, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, List.contains_iff_mem]
    at hqs
  rcases hqs p (Nat.lt_succ_of_le (Nat.le_of_dvd hm h')) with ((h₁ | h₁) | h₁) | h₁
  · exact absurd hp.out.two_le h₁
  · exact absurd (Nat.mod_eq_zero_of_dvd h') h₁
  · exact h₁
  · simp only [hasSmallDivisor, List.any_eq_true, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq] at h₁
    obtain ⟨a, ha, ha2, hap⟩ := h₁
    rcases hp.out.eq_one_or_self_of_dvd a (Nat.dvd_of_mod_eq_zero hap) with rfl | rfl <;> omega

/-- The form `x² + y² + 3 z²` (determinant `3`). -/
def form113 : Sym3 := ⟨1, 0, 0, 1, 0, 3⟩

/-- The reduced forms of determinant `3`, each equivalent to `form113` or separated
from it by a congruence. -/
def cert113 : GenusCert where
  boundA := 1
  boundF := 2
  targets := [form113]
  entries := [
    ⟨⟨1, 0, 0, 1, 0, 3⟩, .equiv 0 ⟨-1, 0, 0, 0, -1, 0, 0, 0, -1⟩⟩,
    ⟨⟨1, 0, 0, 2, -1, 2⟩, .obsT (-2) (-1) (0) 2 3⟩,
    ⟨⟨1, 0, 0, 2, 1, 2⟩, .obsT (-2) (-1) (0) 2 3⟩]

/-- Residue witnesses for `form113` at `2`. -/
def local113_2 : List LocalWitness := [
    ⟨1, -1, 0, 0, 0, 1⟩,
    ⟨2, -1, -1, 0, 0, 1⟩,
    ⟨3, 0, 0, -1, 2, 1⟩,
    ⟨5, -1, -1, -1, 0, 1⟩,
    ⟨6, -5, -1, -2, 0, 1⟩,
    ⟨7, -2, 0, -1, 0, 2⟩,
    ⟨9, -3, 0, 0, 0, 1⟩,
    ⟨10, -3, -1, 0, 0, 1⟩,
    ⟨11, -2, -2, -1, 0, 2⟩,
    ⟨13, -1, 0, -2, 0, 1⟩,
    ⟨14, -1, -1, -2, 0, 1⟩,
    ⟨15, -4, -2, -3, 1, 2⟩,
    ⟨17, -2, -1, -2, 0, 2⟩,
    ⟨18, -3, -3, 0, 0, 1⟩,
    ⟨19, -4, 0, -1, 2, 1⟩,
    ⟨21, -3, 0, -2, 0, 1⟩,
    ⟨22, -3, -1, -2, 0, 1⟩,
    ⟨23, -4, -2, -1, 1, 2⟩,
    ⟨25, -3, -2, -2, 0, 1⟩,
    ⟨26, -3, -1, -4, 0, 1⟩,
    ⟨27, 0, 0, -3, 2, 1⟩,
    ⟨29, -1, -1, -3, 0, 1⟩,
    ⟨30, -3, -3, -2, 0, 1⟩,
    ⟨31, -2, 0, -3, 0, 2⟩]

/-- Residue witnesses for `form113` at `3`. -/
def local113_3 : List LocalWitness := [
    ⟨1, -1, 0, 0, 0, 0⟩,
    ⟨2, -1, -1, 0, 0, 0⟩,
    ⟨3, 0, 0, -1, 2, 1⟩,
    ⟨4, -1, 0, -1, 0, 0⟩,
    ⟨5, -1, -1, -1, 0, 0⟩,
    ⟨7, -2, 0, -1, 0, 0⟩,
    ⟨8, -2, -2, 0, 0, 0⟩,
    ⟨10, -3, -1, 0, 0, 1⟩,
    ⟨11, -2, -2, -1, 0, 0⟩,
    ⟨12, 0, 0, -2, 2, 1⟩,
    ⟨13, -1, 0, -2, 0, 0⟩,
    ⟨14, -1, -1, -2, 0, 0⟩,
    ⟨16, -2, 0, -2, 0, 0⟩,
    ⟨17, -2, -1, -2, 0, 0⟩,
    ⟨19, -4, 0, -1, 0, 0⟩,
    ⟨20, -2, -2, -2, 0, 0⟩,
    ⟨21, -3, 0, -2, 0, 1⟩,
    ⟨22, -3, -1, -2, 0, 1⟩,
    ⟨23, -1, -1, -4, 0, 0⟩,
    ⟨25, -3, -2, -2, 0, 1⟩,
    ⟨26, -2, -1, -4, 0, 0⟩]

/-- The form `x² + 2 y² + 3 z²` (determinant `6`). -/
def form123 : Sym3 := ⟨1, 0, 0, 2, 0, 3⟩

/-- The reduced forms of determinant `6`, each equivalent to `form123` or separated
from it by a congruence. -/
def cert123 : GenusCert where
  boundA := 2
  boundF := 4
  targets := [form123]
  entries := [
    ⟨⟨1, 0, 0, 1, 0, 6⟩, .obsT (-1) (-1) (0) 3 2⟩,
    ⟨⟨1, 0, 0, 2, 0, 3⟩, .equiv 0 ⟨-1, 0, 0, 0, -1, 0, 0, 0, -1⟩⟩,
    ⟨⟨2, -1, 0, 2, 0, 2⟩, .obsT (-1) (0) (0) 2 1⟩,
    ⟨⟨2, 0, 0, 2, -1, 2⟩, .obsT (-1) (0) (0) 2 1⟩,
    ⟨⟨2, 0, 0, 2, 1, 2⟩, .obsT (-1) (0) (0) 2 1⟩,
    ⟨⟨2, 1, 0, 2, 0, 2⟩, .obsT (-1) (0) (0) 2 1⟩]

/-- Residue witnesses for `form123` at `2`. -/
def local123_2 : List LocalWitness := [
    ⟨1, -1, 0, 0, 0, 1⟩,
    ⟨2, 0, -1, 0, 1, 2⟩,
    ⟨3, 0, 0, -1, 2, 1⟩,
    ⟨5, 0, -1, -1, 1, 2⟩,
    ⟨6, -1, -1, -1, 0, 1⟩,
    ⟨7, -2, 0, -1, 0, 2⟩,
    ⟨9, -1, -2, 0, 0, 1⟩,
    ⟨11, 0, -2, -1, 2, 1⟩,
    ⟨13, -1, 0, -2, 0, 1⟩,
    ⟨14, 0, -1, -2, 1, 2⟩,
    ⟨15, -1, -1, -2, 0, 1⟩,
    ⟨17, -3, -2, 0, 0, 1⟩,
    ⟨18, -2, -1, -2, 0, 2⟩,
    ⟨19, -1, -3, 0, 0, 1⟩,
    ⟨21, -1, -2, -2, 0, 1⟩,
    ⟨22, -2, -3, 0, 0, 2⟩,
    ⟨23, -3, -1, -2, 0, 1⟩,
    ⟨25, -2, -3, -1, 0, 2⟩,
    ⟨27, 0, 0, -3, 2, 1⟩,
    ⟨29, 0, -1, -3, 1, 2⟩,
    ⟨30, -1, -1, -3, 0, 1⟩,
    ⟨31, -2, 0, -3, 0, 2⟩]

/-- Residue witnesses for `form123` at `3`. -/
def local123_3 : List LocalWitness := [
    ⟨1, -1, 0, 0, 0, 0⟩,
    ⟨2, 0, -1, 0, 1, 0⟩,
    ⟨3, 0, 0, -1, 2, 1⟩,
    ⟨4, -1, 0, -1, 0, 0⟩,
    ⟨5, 0, -1, -1, 1, 0⟩,
    ⟨6, -1, -1, -1, 0, 0⟩,
    ⟨7, -2, 0, -1, 0, 0⟩,
    ⟨8, 0, -2, 0, 1, 0⟩,
    ⟨10, -4, -3, -1, 0, 0⟩,
    ⟨11, 0, -2, -1, 1, 0⟩,
    ⟨12, 0, 0, -2, 2, 1⟩,
    ⟨13, -1, 0, -2, 0, 0⟩,
    ⟨14, 0, -1, -2, 1, 0⟩,
    ⟨15, -1, -1, -2, 0, 0⟩,
    ⟨16, -2, 0, -2, 0, 0⟩,
    ⟨17, -3, -2, 0, 0, 1⟩,
    ⟨19, -1, -3, 0, 0, 0⟩,
    ⟨20, 0, -2, -2, 1, 0⟩,
    ⟨21, -1, -2, -2, 0, 0⟩,
    ⟨22, -2, -3, 0, 0, 0⟩,
    ⟨23, -3, -1, -2, 0, 1⟩,
    ⟨24, -2, -2, -2, 0, 0⟩,
    ⟨25, -2, -3, -1, 0, 0⟩,
    ⟨26, 0, -4, -4, 1, 0⟩]

/-- The form `x² + 2 y² + 5 z²` (determinant `10`). -/
def form125 : Sym3 := ⟨1, 0, 0, 2, 0, 5⟩

/-- The reduced forms of determinant `10`, each equivalent to `form125` or separated
from it by a congruence. -/
def cert125 : GenusCert where
  boundA := 2
  boundF := 5
  targets := [form125]
  entries := [
    ⟨⟨1, 0, 0, 1, 0, 10⟩, .obsT (-2) (-1) (0) 2 4⟩,
    ⟨⟨1, 0, 0, 2, 0, 5⟩, .equiv 0 ⟨-1, 0, 0, 0, -1, 0, 0, 0, -1⟩⟩,
    ⟨⟨2, -1, -1, 2, 0, 4⟩, .obsT (-1) (0) (0) 2 1⟩,
    ⟨⟨2, -1, -1, 2, 1, 4⟩, .obsT (-1) (0) (0) 2 1⟩,
    ⟨⟨2, -1, 1, 2, -1, 4⟩, .obsT (-1) (0) (0) 2 1⟩,
    ⟨⟨2, -1, 1, 2, 0, 4⟩, .obsT (-1) (0) (0) 2 1⟩,
    ⟨⟨2, 0, -1, 2, 0, 3⟩, .obsT (-2) (-1) (0) 2 4⟩,
    ⟨⟨2, 0, 0, 2, -1, 3⟩, .obsT (-2) (-1) (0) 2 4⟩,
    ⟨⟨2, 0, 0, 2, 1, 3⟩, .obsT (-2) (-1) (0) 2 4⟩,
    ⟨⟨2, 0, 1, 2, 0, 3⟩, .obsT (-2) (-1) (0) 2 4⟩,
    ⟨⟨2, 1, -1, 2, -1, 4⟩, .obsT (-1) (0) (0) 2 1⟩,
    ⟨⟨2, 1, -1, 2, 0, 4⟩, .obsT (-1) (0) (0) 2 1⟩,
    ⟨⟨2, 1, 1, 2, 0, 4⟩, .obsT (-1) (0) (0) 2 1⟩,
    ⟨⟨2, 1, 1, 2, 1, 4⟩, .obsT (-1) (0) (0) 2 1⟩]

/-- Residue witnesses for `form125` at `2`. -/
def local125_2 : List LocalWitness := [
    ⟨1, -1, 0, 0, 0, 1⟩,
    ⟨2, 0, -1, 0, 1, 2⟩,
    ⟨3, -1, -1, 0, 0, 1⟩,
    ⟨5, 0, 0, -1, 2, 1⟩,
    ⟨6, -1, 0, -1, 0, 1⟩,
    ⟨7, 0, -1, -1, 1, 2⟩,
    ⟨9, -2, 0, -1, 0, 2⟩,
    ⟨10, -2, -3, -2, 0, 2⟩,
    ⟨11, -2, -1, -1, 0, 2⟩,
    ⟨13, 0, -2, -1, 2, 1⟩,
    ⟨14, -1, -2, -1, 0, 1⟩,
    ⟨15, 0, -1, -3, 1, 2⟩,
    ⟨17, -2, -2, -1, 0, 2⟩,
    ⟨18, 0, -3, 0, 1, 2⟩,
    ⟨19, -1, -3, 0, 0, 1⟩,
    ⟨21, -1, 0, -2, 0, 1⟩,
    ⟨22, 0, -1, -2, 1, 2⟩,
    ⟨23, -1, -1, -2, 0, 1⟩,
    ⟨25, -2, -2, -3, 0, 2⟩,
    ⟨26, -2, -1, -2, 0, 2⟩,
    ⟨27, -3, -3, 0, 0, 1⟩,
    ⟨29, -1, -2, -2, 0, 1⟩,
    ⟨30, -3, -2, -3, 0, 1⟩,
    ⟨31, -3, -1, -2, 0, 1⟩]

/-- Residue witnesses for `form125` at `5`. -/
def local125_5 : List LocalWitness := [
    ⟨1, -1, 0, 0, 0, 0⟩,
    ⟨2, 0, -1, 0, 1, 0⟩,
    ⟨3, -1, -1, 0, 0, 0⟩,
    ⟨4, -2, 0, 0, 0, 0⟩,
    ⟨5, 0, 0, -1, 2, 1⟩,
    ⟨6, -1, 0, -1, 0, 0⟩,
    ⟨7, 0, -1, -1, 1, 0⟩,
    ⟨8, -1, -1, -1, 0, 0⟩,
    ⟨9, -2, 0, -1, 0, 0⟩,
    ⟨11, -2, -1, -1, 0, 0⟩,
    ⟨12, -2, -2, 0, 0, 0⟩,
    ⟨13, 0, -2, -1, 1, 0⟩,
    ⟨14, -1, -2, -1, 0, 0⟩,
    ⟨16, -3, -1, -1, 0, 0⟩,
    ⟨17, -2, -2, -1, 0, 0⟩,
    ⟨18, 0, -3, 0, 1, 0⟩,
    ⟨19, -1, -3, 0, 0, 0⟩,
    ⟨20, 0, 0, -2, 2, 1⟩,
    ⟨21, -1, 0, -2, 0, 0⟩,
    ⟨22, 0, -1, -2, 1, 0⟩,
    ⟨23, -1, -1, -2, 0, 0⟩,
    ⟨24, -2, 0, -2, 0, 0⟩,
    ⟨26, -2, -1, -2, 0, 0⟩,
    ⟨27, -3, -3, 0, 0, 0⟩,
    ⟨28, 0, -2, -2, 1, 0⟩,
    ⟨29, -1, -2, -2, 0, 0⟩,
    ⟨30, -5, 0, -1, 0, 1⟩,
    ⟨31, -3, -1, -2, 0, 0⟩,
    ⟨32, -2, -2, -2, 0, 0⟩,
    ⟨33, -1, -4, 0, 0, 0⟩,
    ⟨34, -4, -3, 0, 0, 0⟩,
    ⟨36, -4, 0, -2, 0, 0⟩,
    ⟨37, -3, -2, -2, 0, 0⟩,
    ⟨38, 0, -3, -2, 1, 0⟩,
    ⟨39, -1, -3, -2, 0, 0⟩,
    ⟨41, -3, -4, 0, 0, 0⟩,
    ⟨42, -2, -3, -2, 0, 0⟩,
    ⟨43, -5, -3, 0, 0, 1⟩,
    ⟨44, -4, -2, -2, 0, 0⟩,
    ⟨45, 0, 0, -3, 2, 1⟩,
    ⟨46, -1, 0, -3, 0, 0⟩,
    ⟨47, 0, -1, -3, 1, 0⟩,
    ⟨48, -1, -1, -3, 0, 0⟩,
    ⟨49, -2, 0, -3, 0, 0⟩,
    ⟨51, -2, -1, -3, 0, 0⟩,
    ⟨52, 0, -4, -2, 1, 0⟩,
    ⟨53, 0, -2, -3, 1, 0⟩,
    ⟨54, -3, 0, -3, 0, 0⟩,
    ⟨55, 0, -5, -1, 1, 1⟩,
    ⟨56, -3, -1, -3, 0, 0⟩,
    ⟨57, -2, -2, -3, 0, 0⟩,
    ⟨58, -1, -1, -6, 0, 0⟩,
    ⟨59, -3, -5, 0, 0, 0⟩,
    ⟨61, -4, 0, -3, 0, 0⟩,
    ⟨62, -3, -2, -3, 0, 0⟩,
    ⟨63, 0, -3, -3, 1, 0⟩,
    ⟨64, -1, -3, -3, 0, 0⟩,
    ⟨66, -4, -5, 0, 0, 0⟩,
    ⟨67, -2, -3, -3, 0, 0⟩,
    ⟨68, -4, -4, -2, 0, 0⟩,
    ⟨69, -4, -2, -3, 0, 0⟩,
    ⟨70, 0, -5, -2, 1, 1⟩,
    ⟨71, -1, -5, -2, 0, 0⟩,
    ⟨72, -3, -3, -3, 0, 0⟩,
    ⟨73, -1, -6, 0, 0, 0⟩,
    ⟨74, -2, -5, -2, 0, 0⟩,
    ⟨76, -2, -6, 0, 0, 0⟩,
    ⟨77, 0, -4, -3, 1, 0⟩,
    ⟨78, -1, -4, -3, 0, 0⟩,
    ⟨79, -4, -3, -3, 0, 0⟩,
    ⟨80, 0, 0, -4, 2, 1⟩,
    ⟨81, -1, 0, -4, 0, 0⟩,
    ⟨82, 0, -1, -4, 1, 0⟩,
    ⟨83, -1, -1, -4, 0, 0⟩,
    ⟨84, -2, 0, -4, 0, 0⟩,
    ⟨86, -2, -1, -4, 0, 0⟩,
    ⟨87, 0, -4, -6, 1, 0⟩,
    ⟨88, 0, -2, -4, 1, 0⟩,
    ⟨89, -3, 0, -4, 0, 0⟩,
    ⟨91, -3, -1, -4, 0, 0⟩,
    ⟨92, -2, -2, -4, 0, 0⟩,
    ⟨93, -4, -4, -3, 0, 0⟩,
    ⟨94, -7, 0, -3, 0, 0⟩,
    ⟨95, 0, -5, -3, 1, 1⟩,
    ⟨96, -4, 0, -4, 0, 0⟩,
    ⟨97, -3, -2, -4, 0, 0⟩,
    ⟨98, 0, -3, -4, 1, 0⟩,
    ⟨99, -1, -3, -4, 0, 0⟩,
    ⟨101, -3, -6, -2, 0, 0⟩,
    ⟨102, -2, -3, -4, 0, 0⟩,
    ⟨103, -4, -4, -6, 0, 0⟩,
    ⟨104, -4, -2, -4, 0, 0⟩,
    ⟨105, -5, 0, -4, 0, 1⟩,
    ⟨106, -1, -5, -6, 0, 0⟩,
    ⟨107, -3, -3, -4, 0, 0⟩,
    ⟨108, -6, -6, 0, 0, 0⟩,
    ⟨109, -2, -5, -6, 0, 0⟩,
    ⟨111, -4, -5, -3, 0, 0⟩,
    ⟨112, 0, -4, -4, 1, 0⟩,
    ⟨113, -1, -4, -4, 0, 0⟩,
    ⟨114, -4, -3, -4, 0, 0⟩,
    ⟨116, -2, -4, -4, 0, 0⟩,
    ⟨117, 0, -6, -3, 1, 0⟩,
    ⟨118, -1, -6, -3, 0, 0⟩,
    ⟨119, -1, -7, -2, 0, 0⟩,
    ⟨120, -5, -5, -3, 0, 1⟩,
    ⟨121, -3, -4, -4, 0, 0⟩,
    ⟨122, 0, -1, -7, 1, 0⟩,
    ⟨123, -5, -3, -4, 0, 1⟩,
    ⟨124, -6, -2, -4, 0, 0⟩]

/-- The form `x² + 2 y² + 6 z²` (determinant `12`). -/
def form126 : Sym3 := ⟨1, 0, 0, 2, 0, 6⟩

/-- The reduced forms of determinant `12`, each equivalent to `form126` or separated
from it by a congruence. -/
def cert126 : GenusCert where
  boundA := 3
  boundF := 6
  targets := [form126]
  entries := [
    ⟨⟨1, 0, 0, 1, 0, 12⟩, .obsT (-1) (-1) (0) 2 2⟩,
    ⟨⟨1, 0, 0, 2, 0, 6⟩, .equiv 0 ⟨-1, 0, 0, 0, -1, 0, 0, 0, -1⟩⟩,
    ⟨⟨1, 0, 0, 3, 0, 4⟩, .obsT (0) (-1) (0) 2 2⟩,
    ⟨⟨1, 0, 0, 4, -2, 4⟩, .obsT (0) (-1) (0) 2 2⟩,
    ⟨⟨1, 0, 0, 4, 2, 4⟩, .obsT (0) (-1) (0) 2 2⟩,
    ⟨⟨2, -1, -1, 3, 0, 3⟩, .obsT (-1) (0) (0) 2 2⟩,
    ⟨⟨2, -1, -1, 3, 1, 3⟩, .obsT (-1) (0) (0) 2 2⟩,
    ⟨⟨2, -1, 0, 2, 0, 4⟩, .obsT (-1) (0) (0) 2 1⟩,
    ⟨⟨2, -1, 1, 3, -1, 3⟩, .obsT (-1) (0) (0) 2 2⟩,
    ⟨⟨2, -1, 1, 3, 0, 3⟩, .obsT (-1) (0) (0) 2 2⟩,
    ⟨⟨2, 0, -1, 2, -1, 4⟩, .obsT (-1) (0) (0) 2 1⟩,
    ⟨⟨2, 0, -1, 2, 1, 4⟩, .obsT (-1) (0) (0) 2 1⟩,
    ⟨⟨2, 0, 0, 2, 0, 3⟩, .obsH (-1) (0) (-1) 2 3⟩,
    ⟨⟨2, 0, 1, 2, -1, 4⟩, .obsT (-1) (0) (0) 2 1⟩,
    ⟨⟨2, 0, 1, 2, 1, 4⟩, .obsT (-1) (0) (0) 2 1⟩,
    ⟨⟨2, 1, -1, 3, -1, 3⟩, .obsT (-1) (0) (0) 2 2⟩,
    ⟨⟨2, 1, -1, 3, 0, 3⟩, .obsT (-1) (0) (0) 2 2⟩,
    ⟨⟨2, 1, 0, 2, 0, 4⟩, .obsT (-1) (0) (0) 2 1⟩,
    ⟨⟨2, 1, 1, 3, 0, 3⟩, .obsT (-1) (0) (0) 2 2⟩,
    ⟨⟨2, 1, 1, 3, 1, 3⟩, .obsT (-1) (0) (0) 2 2⟩]

/-- Residue witnesses for `form126` at `2`. -/
def local126_2 : List LocalWitness := [
    ⟨1, -1, 0, 0, 0, 1⟩,
    ⟨2, 0, -1, 0, 1, 2⟩,
    ⟨3, -1, -1, 0, 0, 1⟩,
    ⟨6, 0, 0, -1, 2, 2⟩,
    ⟨7, -1, 0, -1, 0, 1⟩,
    ⟨9, -1, -1, -1, 0, 1⟩,
    ⟨10, -2, 0, -1, 0, 2⟩,
    ⟨11, -3, -1, 0, 0, 1⟩,
    ⟨14, 0, -2, -1, 2, 2⟩,
    ⟨15, -1, -2, -1, 0, 1⟩,
    ⟨17, -3, -2, 0, 0, 1⟩,
    ⟨18, -2, -2, -1, 0, 2⟩,
    ⟨19, -1, -3, 0, 0, 1⟩,
    ⟨22, 0, 0, -3, 2, 2⟩,
    ⟨23, -1, 0, -3, 0, 1⟩,
    ⟨25, -1, 0, -2, 0, 1⟩,
    ⟨26, 0, -1, -2, 1, 2⟩,
    ⟨27, -1, -1, -2, 0, 1⟩,
    ⟨30, -2, -1, -2, 0, 2⟩,
    ⟨31, -3, 0, -3, 0, 1⟩]

/-- Residue witnesses for `form126` at `3`. -/
def local126_3 : List LocalWitness := [
    ⟨1, -1, 0, 0, 0, 0⟩,
    ⟨2, 0, -1, 0, 1, 0⟩,
    ⟨3, -1, -1, 0, 0, 0⟩,
    ⟨4, -2, 0, 0, 0, 0⟩,
    ⟨5, 0, -2, -2, 1, 0⟩,
    ⟨6, 0, 0, -1, 2, 1⟩,
    ⟨7, -1, 0, -1, 0, 0⟩,
    ⟨8, 0, -1, -1, 1, 0⟩,
    ⟨10, -2, 0, -1, 0, 0⟩,
    ⟨11, -3, -1, 0, 0, 1⟩,
    ⟨12, -2, -2, 0, 0, 0⟩,
    ⟨13, -4, 0, -2, 0, 0⟩,
    ⟨14, 0, -2, -1, 1, 0⟩,
    ⟨15, -1, -2, -1, 0, 0⟩,
    ⟨16, -1, -3, -2, 0, 0⟩,
    ⟨17, -3, -2, 0, 0, 1⟩,
    ⟨19, -1, -3, 0, 0, 0⟩,
    ⟨20, -3, -4, -1, 0, 1⟩,
    ⟨21, -2, -1, -4, 0, 0⟩,
    ⟨22, -2, -3, 0, 0, 0⟩,
    ⟨23, -3, -2, -1, 0, 1⟩,
    ⟨24, 0, 0, -2, 2, 1⟩,
    ⟨25, -1, 0, -2, 0, 0⟩,
    ⟨26, 0, -1, -2, 1, 0⟩]

/-- The form `x² + 2 y² - 2 y z + 3 z²` (determinant `5`). -/
def form1_23 : Sym3 := ⟨1, 0, 0, 2, -1, 3⟩

/-- The reduced forms of determinant `5`, each equivalent to `form1_23` or separated
from it by a congruence. -/
def cert1_23 : GenusCert where
  boundA := 2
  boundF := 3
  targets := [form1_23]
  entries := [
    ⟨⟨1, 0, 0, 1, 0, 5⟩, .obsT (-1) (-1) (0) 2 3⟩,
    ⟨⟨1, 0, 0, 2, -1, 3⟩, .equiv 0 ⟨-1, 0, 0, 0, -1, 0, 0, 0, -1⟩⟩,
    ⟨⟨1, 0, 0, 2, 1, 3⟩, .equiv 0 ⟨-1, 0, 0, 0, -1, -1, 0, 0, -1⟩⟩]

/-- Residue witnesses for `form1_23` at `2`. -/
def local1_23_2 : List LocalWitness := [
    ⟨1, -1, 0, 0, 0, 1⟩,
    ⟨2, 0, -1, 0, 1, 2⟩,
    ⟨3, 0, 0, -1, 1, 1⟩,
    ⟨5, -3, -2, 2, 0, 1⟩,
    ⟨6, -2, -1, 0, 0, 2⟩,
    ⟨7, 0, -1, 1, 1, 1⟩,
    ⟨9, -1, -2, 0, 0, 1⟩,
    ⟨10, 0, -1, -2, 2, 1⟩,
    ⟨11, -2, -1, 1, 0, 2⟩,
    ⟨13, -1, 0, -2, 0, 1⟩,
    ⟨14, -2, -1, -2, 0, 2⟩,
    ⟨15, 0, -2, 1, 1, 1⟩,
    ⟨17, -3, -2, 0, 0, 1⟩,
    ⟨18, 0, -1, 2, 2, 1⟩,
    ⟨19, -1, -1, 2, 0, 1⟩,
    ⟨21, -3, 0, -2, 0, 1⟩,
    ⟨22, -2, -1, 2, 0, 2⟩,
    ⟨23, 0, -1, -3, 1, 1⟩,
    ⟨25, -3, 0, -4, 0, 1⟩,
    ⟨26, 0, -1, 4, 1, 2⟩,
    ⟨27, 0, 0, -3, 1, 1⟩,
    ⟨29, -1, -2, 2, 0, 1⟩,
    ⟨30, -2, -1, 4, 0, 2⟩,
    ⟨31, -2, 0, -3, 0, 2⟩]

/-- Residue witnesses for `form1_23` at `5`. -/
def local1_23_5 : List LocalWitness := [
    ⟨1, -1, 0, 0, 0, 0⟩,
    ⟨2, 0, -1, 0, 1, 0⟩,
    ⟨3, 0, 0, -1, 1, 0⟩,
    ⟨4, -1, 0, -1, 0, 0⟩,
    ⟨6, -2, -1, 0, 0, 0⟩,
    ⟨7, 0, -1, 1, 1, 0⟩,
    ⟨8, -1, -1, 1, 0, 0⟩,
    ⟨9, -1, -2, 0, 0, 0⟩,
    ⟨10, 0, -1, -2, 2, 1⟩,
    ⟨11, -2, -1, 1, 0, 0⟩,
    ⟨12, 0, 0, -2, 1, 0⟩,
    ⟨13, -1, 0, -2, 0, 0⟩,
    ⟨14, -2, -1, -2, 0, 0⟩,
    ⟨15, 0, -2, 1, 1, 1⟩,
    ⟨16, -2, 0, -2, 0, 0⟩,
    ⟨17, -3, -2, 0, 0, 0⟩,
    ⟨18, 0, -1, 2, 1, 0⟩,
    ⟨19, -1, -1, 2, 0, 0⟩,
    ⟨21, -3, 0, -2, 0, 0⟩,
    ⟨22, -2, -1, 2, 0, 0⟩,
    ⟨23, 0, -1, -3, 1, 0⟩,
    ⟨24, -1, -1, -3, 0, 0⟩,
    ⟨26, -4, -1, -2, 0, 0⟩,
    ⟨27, 0, 0, -3, 1, 0⟩,
    ⟨28, 0, -2, 2, 1, 0⟩,
    ⟨29, -1, -2, 2, 0, 0⟩,
    ⟨31, -2, 0, -3, 0, 0⟩,
    ⟨32, -2, -2, 2, 0, 0⟩,
    ⟨33, -1, -4, 0, 0, 0⟩,
    ⟨34, -4, -3, 0, 0, 0⟩,
    ⟨35, 0, -1, 3, 1, 1⟩,
    ⟨36, -1, -1, 3, 0, 0⟩,
    ⟨37, -3, -2, 2, 0, 0⟩,
    ⟨38, -4, -4, 5, 0, 0⟩,
    ⟨39, -2, -1, 3, 0, 0⟩,
    ⟨40, 0, -2, -4, 2, 1⟩,
    ⟨41, -3, -4, 0, 0, 0⟩,
    ⟨42, 0, -3, 2, 1, 0⟩,
    ⟨43, -1, -3, 2, 0, 0⟩,
    ⟨44, -3, -1, 3, 0, 0⟩,
    ⟨46, -2, -3, 2, 0, 0⟩,
    ⟨47, 0, -2, 3, 1, 0⟩,
    ⟨48, -1, -2, 3, 0, 0⟩,
    ⟨49, -1, 0, -4, 0, 0⟩,
    ⟨51, -2, -2, 3, 0, 0⟩,
    ⟨52, -2, 0, -4, 0, 0⟩,
    ⟨53, -5, -2, 2, 0, 1⟩,
    ⟨54, -2, -5, 0, 0, 0⟩,
    ⟨56, -3, -2, 3, 0, 0⟩,
    ⟨57, -3, 0, -4, 0, 0⟩,
    ⟨58, 0, -1, 4, 1, 0⟩,
    ⟨59, -1, -1, 4, 0, 0⟩,
    ⟨60, 0, -4, 2, 1, 1⟩,
    ⟨61, -1, -4, 2, 0, 0⟩,
    ⟨62, -2, -1, 4, 0, 0⟩,
    ⟨63, 0, -3, 3, 1, 0⟩,
    ⟨64, -1, -3, 3, 0, 0⟩,
    ⟨65, -5, -2, -4, 0, 1⟩,
    ⟨66, -4, -5, 0, 0, 0⟩,
    ⟨67, -2, -3, 3, 0, 0⟩,
    ⟨68, -1, -1, -5, 0, 0⟩,
    ⟨69, -3, -4, 2, 0, 0⟩,
    ⟨71, -2, -1, -5, 0, 0⟩,
    ⟨72, -3, -3, 3, 0, 0⟩,
    ⟨73, -1, -2, 4, 0, 0⟩,
    ⟨74, -4, -1, 4, 0, 0⟩,
    ⟨76, -2, -2, 4, 0, 0⟩,
    ⟨77, -7, -2, 2, 0, 0⟩,
    ⟨78, -6, -3, 2, 0, 0⟩,
    ⟨79, -4, -3, 3, 0, 0⟩,
    ⟨81, -3, -2, 4, 0, 0⟩,
    ⟨82, 0, -5, 2, 1, 0⟩,
    ⟨83, 0, -4, 3, 1, 0⟩,
    ⟨84, -1, -4, 3, 0, 0⟩,
    ⟨85, -5, -4, 2, 0, 1⟩,
    ⟨86, -2, -5, 2, 0, 0⟩,
    ⟨87, -2, -4, 3, 0, 0⟩,
    ⟨88, -4, -2, 4, 0, 0⟩,
    ⟨89, -7, -2, -4, 0, 0⟩,
    ⟨90, 0, -3, 4, 1, 1⟩,
    ⟨91, -1, -3, 4, 0, 0⟩,
    ⟨92, -3, -4, 3, 0, 0⟩,
    ⟨93, -1, -2, -6, 0, 0⟩,
    ⟨94, -2, -3, 4, 0, 0⟩,
    ⟨96, -3, -1, 5, 0, 0⟩,
    ⟨97, -5, -2, 4, 0, 1⟩,
    ⟨98, -4, -5, 2, 0, 0⟩,
    ⟨99, -3, -3, 4, 0, 0⟩,
    ⟨101, -3, -2, -6, 0, 0⟩,
    ⟨102, -2, -1, -6, 0, 0⟩,
    ⟨103, 0, -2, 5, 1, 0⟩,
    ⟨104, -1, -2, 5, 0, 0⟩,
    ⟨106, -4, -3, 4, 0, 0⟩,
    ⟨107, 0, -5, 3, 1, 0⟩,
    ⟨108, -1, -5, 3, 0, 0⟩,
    ⟨109, -1, 0, -6, 0, 0⟩,
    ⟨110, 0, -4, 7, 1, 1⟩,
    ⟨111, -2, -5, 3, 0, 0⟩,
    ⟨112, 0, -4, 4, 1, 0⟩,
    ⟨113, -1, -4, 4, 0, 0⟩,
    ⟨114, -4, -1, -6, 0, 0⟩,
    ⟨115, -5, -3, 4, 0, 1⟩,
    ⟨116, -2, -4, 4, 0, 0⟩,
    ⟨117, -3, 0, -6, 0, 0⟩,
    ⟨118, -6, -5, 2, 0, 0⟩,
    ⟨119, -4, -2, 5, 0, 0⟩,
    ⟨121, -3, -4, 4, 0, 0⟩,
    ⟨122, 0, -1, 6, 1, 0⟩,
    ⟨123, 0, -3, 5, 1, 0⟩,
    ⟨124, -1, -3, 5, 0, 0⟩]

/-- The form `x² + 2 y² - 2 y z + 5 z²` (determinant `9`). -/
def form1_25 : Sym3 := ⟨1, 0, 0, 2, -1, 5⟩

/-- The reduced forms of determinant `9`, each equivalent to `form1_25` or separated
from it by a congruence. -/
def cert1_25 : GenusCert where
  boundA := 2
  boundF := 4
  targets := [form1_25]
  entries := [
    ⟨⟨1, 0, 0, 1, 0, 9⟩, .obsT (-1) (-1) (0) 3 2⟩,
    ⟨⟨1, 0, 0, 2, -1, 5⟩, .equiv 0 ⟨-1, 0, 0, 0, -1, 0, 0, 0, -1⟩⟩,
    ⟨⟨1, 0, 0, 2, 1, 5⟩, .equiv 0 ⟨-1, 0, 0, 0, -1, -1, 0, 0, -1⟩⟩,
    ⟨⟨1, 0, 0, 3, 0, 3⟩, .obsT (0) (-1) (0) 3 1⟩,
    ⟨⟨2, -1, 0, 2, 0, 3⟩, .obsT (-1) (0) (0) 3 1⟩,
    ⟨⟨2, 1, 0, 2, 0, 3⟩, .obsT (-1) (0) (0) 3 1⟩]

/-- Residue witnesses for `form1_25` at `2`. -/
def local1_25_2 : List LocalWitness := [
    ⟨1, -1, 0, 0, 0, 1⟩,
    ⟨2, 0, -1, 0, 1, 2⟩,
    ⟨3, -1, -1, 0, 0, 1⟩,
    ⟨5, 0, 0, -1, 1, 1⟩,
    ⟨6, -1, 0, -1, 0, 1⟩,
    ⟨9, 0, -1, 1, 1, 1⟩,
    ⟨10, -1, -1, 1, 0, 1⟩,
    ⟨11, -3, -1, 0, 0, 1⟩,
    ⟨13, -2, -1, 1, 0, 2⟩,
    ⟨14, -3, 0, -1, 0, 1⟩,
    ⟨17, 0, -2, 1, 1, 1⟩,
    ⟨18, 0, -1, -2, 2, 1⟩,
    ⟨19, -1, -1, -2, 0, 1⟩,
    ⟨21, -1, 0, -2, 0, 1⟩,
    ⟨22, -2, -1, -2, 0, 2⟩,
    ⟨25, -2, -1, 3, 0, 2⟩,
    ⟨26, 0, -1, 2, 2, 1⟩,
    ⟨27, -1, -1, 2, 0, 1⟩,
    ⟨29, 0, -3, 1, 1, 1⟩,
    ⟨30, -2, -1, 2, 0, 2⟩]

/-- Residue witnesses for `form1_25` at `3`. -/
def local1_25_3 : List LocalWitness := [
    ⟨1, -1, 0, 0, 0, 0⟩,
    ⟨2, 0, -1, 0, 1, 0⟩,
    ⟨3, -1, -1, 0, 0, 0⟩,
    ⟨4, -2, 0, 0, 0, 0⟩,
    ⟨5, 0, 0, -1, 1, 0⟩,
    ⟨6, -1, 0, -1, 0, 0⟩,
    ⟨7, -4, -3, 0, 0, 0⟩,
    ⟨8, 0, -2, 0, 1, 0⟩,
    ⟨10, -1, -1, 1, 0, 0⟩,
    ⟨11, -3, -1, 0, 0, 1⟩,
    ⟨12, -2, -2, 0, 0, 0⟩,
    ⟨13, -2, -1, 1, 0, 0⟩,
    ⟨14, -3, 0, -1, 0, 1⟩,
    ⟨15, -1, -1, -3, 0, 0⟩,
    ⟨16, -4, 0, 0, 0, 0⟩,
    ⟨17, 0, -2, 1, 1, 0⟩,
    ⟨19, -1, -1, -2, 0, 0⟩,
    ⟨20, 0, 0, -2, 1, 0⟩,
    ⟨21, -1, 0, -2, 0, 0⟩,
    ⟨22, -2, -1, -2, 0, 0⟩,
    ⟨23, 0, -3, 2, 1, 0⟩,
    ⟨24, -2, 0, -2, 0, 0⟩,
    ⟨25, -4, -1, 1, 0, 0⟩,
    ⟨26, 0, -1, 2, 1, 0⟩]

/-- The form `x² + 2 y² - 2 y z + 6 z²` (determinant `11`). -/
def form1_26 : Sym3 := ⟨1, 0, 0, 2, -1, 6⟩

/-- The reduced forms of determinant `11`, each equivalent to `form1_26` or separated
from it by a congruence. -/
def cert1_26 : GenusCert where
  boundA := 2
  boundF := 5
  targets := [form1_26]
  entries := [
    ⟨⟨1, 0, 0, 1, 0, 11⟩, .obsH (-2) (-1) (0) 2 3⟩,
    ⟨⟨1, 0, 0, 2, -1, 6⟩, .equiv 0 ⟨-1, 0, 0, 0, -1, 0, 0, 0, -1⟩⟩,
    ⟨⟨1, 0, 0, 2, 1, 6⟩, .equiv 0 ⟨-1, 0, 0, 0, -1, -1, 0, 0, -1⟩⟩,
    ⟨⟨1, 0, 0, 3, -1, 4⟩, .obsH (-1) (0) (-1) 2 3⟩,
    ⟨⟨1, 0, 0, 3, 1, 4⟩, .obsH (-1) (0) (-1) 2 3⟩]

/-- Residue witnesses for `form1_26` at `2`. -/
def local1_26_2 : List LocalWitness := [
    ⟨1, -1, 0, 0, 0, 1⟩,
    ⟨2, 0, -1, 0, 1, 2⟩,
    ⟨3, -1, -1, 0, 0, 1⟩,
    ⟨6, 0, 0, -1, 1, 1⟩,
    ⟨7, -1, 0, -1, 0, 1⟩,
    ⟨9, -1, -2, 0, 0, 1⟩,
    ⟨10, 0, -1, 1, 1, 1⟩,
    ⟨11, -1, -1, 1, 0, 1⟩,
    ⟨14, -2, -1, 1, 0, 2⟩,
    ⟨15, -3, 0, -1, 0, 1⟩,
    ⟨17, -3, -2, 0, 0, 1⟩,
    ⟨18, 0, -2, 1, 1, 1⟩,
    ⟨19, -1, -2, 1, 0, 1⟩,
    ⟨22, 0, -1, -2, 2, 1⟩,
    ⟨23, -1, -1, -2, 0, 1⟩,
    ⟨25, -1, 0, -2, 0, 1⟩,
    ⟨26, -2, -1, -2, 0, 2⟩,
    ⟨27, -3, -3, 0, 0, 1⟩,
    ⟨30, 0, -1, 2, 2, 1⟩,
    ⟨31, -1, -1, 2, 0, 1⟩]

/-- Residue witnesses for `form1_26` at `11`. -/
def local1_26_11 : List LocalWitness := [
    ⟨1, -1, 0, 0, 0, 0⟩,
    ⟨2, 0, -1, 0, 1, 0⟩,
    ⟨3, -1, -1, 0, 0, 0⟩,
    ⟨4, -2, 0, 0, 0, 0⟩,
    ⟨5, -4, -4, 3, 0, 0⟩,
    ⟨6, 0, 0, -1, 1, 0⟩,
    ⟨7, -1, 0, -1, 0, 0⟩,
    ⟨8, 0, -2, 0, 1, 0⟩,
    ⟨9, -1, -2, 0, 0, 0⟩,
    ⟨10, 0, -1, 1, 1, 0⟩,
    ⟨11, -1, -1, 1, 0, 0⟩,
    ⟨12, -2, -2, 0, 0, 0⟩,
    ⟨13, 0, -5, 3, 1, 0⟩,
    ⟨14, -2, -1, 1, 0, 0⟩,
    ⟨15, -3, 0, -1, 0, 0⟩,
    ⟨16, -4, 0, 0, 0, 0⟩,
    ⟨17, -3, -2, 0, 0, 0⟩,
    ⟨18, 0, -2, 1, 1, 0⟩,
    ⟨19, -1, -2, 1, 0, 0⟩,
    ⟨20, -1, -4, 7, 0, 0⟩,
    ⟨21, -2, -3, 4, 0, 0⟩,
    ⟨22, -2, -2, 1, 0, 0⟩,
    ⟨23, -1, -1, -2, 0, 0⟩,
    ⟨24, 0, 0, -2, 1, 0⟩,
    ⟨25, -1, 0, -2, 0, 0⟩,
    ⟨26, -2, -1, -2, 0, 0⟩,
    ⟨27, -3, -3, 0, 0, 0⟩,
    ⟨28, -2, 0, -2, 0, 0⟩,
    ⟨29, 0, 0, -5, 1, 0⟩,
    ⟨30, 0, -1, 2, 1, 0⟩,
    ⟨31, -1, -1, 2, 0, 0⟩,
    ⟨32, 0, -4, 0, 1, 0⟩,
    ⟨33, -3, 0, -2, 0, 0⟩,
    ⟨34, -2, -1, 2, 0, 0⟩,
    ⟨35, -5, -1, 1, 0, 0⟩,
    ⟨36, -2, -4, 0, 0, 0⟩,
    ⟨37, -4, -1, -5, 0, 0⟩,
    ⟨38, -4, -1, -2, 0, 0⟩,
    ⟨39, -3, -1, 2, 0, 0⟩,
    ⟨40, 0, -2, 2, 1, 0⟩,
    ⟨41, -1, -2, 2, 0, 0⟩,
    ⟨42, -1, -1, 5, 0, 0⟩,
    ⟨43, -2, -4, 4, 0, 0⟩,
    ⟨44, -2, -2, 2, 0, 0⟩,
    ⟨45, -2, -1, 5, 0, 0⟩,
    ⟨46, 0, -4, 1, 1, 0⟩,
    ⟨47, -1, -4, 1, 0, 0⟩,
    ⟨48, -4, -4, 0, 0, 0⟩,
    ⟨49, -3, -2, 2, 0, 0⟩,
    ⟨50, 0, -1, -3, 1, 0⟩,
    ⟨51, -1, -1, -3, 0, 0⟩,
    ⟨52, 0, 0, -7, 1, 0⟩,
    ⟨53, -6, -3, 4, 0, 0⟩,
    ⟨54, 0, 0, -3, 1, 0⟩,
    ⟨55, -1, 0, -3, 0, 0⟩,
    ⟨56, -4, -2, 2, 0, 0⟩,
    ⟨57, 0, -2, 5, 1, 0⟩,
    ⟨58, -2, 0, -3, 0, 0⟩,
    ⟨59, -3, -1, -3, 0, 0⟩,
    ⟨60, -6, 0, -2, 0, 0⟩,
    ⟨61, -2, -2, 5, 0, 0⟩,
    ⟨62, 0, -1, 3, 1, 0⟩,
    ⟨63, -1, -1, 3, 0, 0⟩,
    ⟨64, -5, -4, 4, 0, 0⟩,
    ⟨65, -5, -2, 2, 0, 0⟩,
    ⟨66, -2, -1, 3, 0, 0⟩,
    ⟨67, -1, -5, 1, 0, 0⟩,
    ⟨68, -6, -4, 0, 0, 0⟩,
    ⟨69, -2, -5, 4, 0, 0⟩,
    ⟨70, -4, 0, -3, 0, 0⟩,
    ⟨71, -3, -1, 3, 0, 0⟩,
    ⟨72, 0, -4, 2, 1, 0⟩,
    ⟨73, -1, -4, 2, 0, 0⟩,
    ⟨74, 0, -2, 3, 1, 0⟩,
    ⟨75, -1, -2, 3, 0, 0⟩,
    ⟨76, -2, -4, 2, 0, 0⟩,
    ⟨77, -6, -1, 5, 0, 0⟩,
    ⟨78, -2, -2, 3, 0, 0⟩,
    ⟨79, -5, 0, -3, 0, 0⟩,
    ⟨80, -1, -2, -6, 0, 0⟩,
    ⟨81, -3, -4, 2, 0, 0⟩,
    ⟨82, -4, -5, 1, 0, 0⟩,
    ⟨83, -3, -2, 3, 0, 0⟩,
    ⟨84, 0, -5, 6, 1, 0⟩,
    ⟨85, 0, -1, -6, 1, 0⟩,
    ⟨86, -3, -3, 5, 0, 0⟩,
    ⟨87, -5, -1, 3, 0, 0⟩,
    ⟨88, -4, -4, 2, 0, 0⟩,
    ⟨89, -1, -2, -4, 0, 0⟩,
    ⟨90, 0, -3, 3, 1, 0⟩,
    ⟨91, -1, -3, 3, 0, 0⟩,
    ⟨92, -2, -2, -4, 0, 0⟩,
    ⟨93, -4, -3, 5, 0, 0⟩,
    ⟨94, -2, -3, 3, 0, 0⟩,
    ⟨95, -1, -5, 2, 0, 0⟩,
    ⟨96, 0, 0, -4, 1, 0⟩,
    ⟨97, -1, 0, -4, 0, 0⟩,
    ⟨98, -2, -5, 2, 0, 0⟩,
    ⟨99, -3, -3, 3, 0, 0⟩,
    ⟨100, -2, 0, -4, 0, 0⟩,
    ⟨101, 0, -4, 5, 1, 0⟩,
    ⟨102, -1, -4, 5, 0, 0⟩,
    ⟨103, -3, -5, 2, 0, 0⟩,
    ⟨104, -4, -2, -4, 0, 0⟩,
    ⟨105, -3, 0, -4, 0, 0⟩,
    ⟨106, 0, -1, 4, 1, 0⟩,
    ⟨107, -1, -1, 4, 0, 0⟩,
    ⟨108, -6, -6, 0, 0, 0⟩,
    ⟨109, 0, -1, 6, 1, 0⟩,
    ⟨110, -2, -1, 4, 0, 0⟩,
    ⟨111, -1, -4, 3, 0, 0⟩,
    ⟨112, -4, 0, -4, 0, 0⟩,
    ⟨113, -5, -2, -4, 0, 0⟩,
    ⟨114, -2, -4, 3, 0, 0⟩,
    ⟨115, -3, -1, 4, 0, 0⟩,
    ⟨116, -2, -3, 7, 0, 0⟩,
    ⟨117, -4, -4, 5, 0, 0⟩,
    ⟨118, -3, -1, 6, 0, 0⟩,
    ⟨119, -3, -4, 3, 0, 0⟩,
    ⟨120, 0, -2, 4, 1, 0⟩]

theorem cert113_check : cert113.check form113 form113.det = true := by
  decide +kernel

theorem local113_2_check :
    localCheck form113 2 5 5 [] local113_2 = true := by
  decide +kernel

theorem local113_3_check :
    localCheck form113 3 3 2 [6] local113_3 = true := by
  decide +kernel

/-- `x² + y² + 3 z²` represents every positive integer outside `InExc 3 2 [6]`. -/
theorem reps_113 : ∀ n : ℕ, 0 < n → ¬ InExc 3 2 [6] n →
    Represents (ofList 3 [[1, 0, 0], [0, 1, 0], [0, 0, 3]]) n := by
  intro n hn hexc
  refine reps_of_cert (S := form113) (C := cert113) (by decide) (by decide)
    cert113_check rfl hn ?_
  intro p _ hp
  have hmem : p ∈ [2, 3] :=
    mem_of_prime_dvd (m := 6) (by simpa [form113, Sym3.det] using hp) (by norm_num)
      (by decide)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact exists_padic_of_localCheck local113_2_check (by norm_num) (by norm_num) hn
      (fun _ _ _ _ => List.not_mem_nil)
  · exact exists_padic_of_localCheck local113_3_check (by norm_num) (by norm_num) hn
      (fun a c h₁ h₂ h₃ => hexc ⟨a, c, h₁, h₂, h₃⟩)

theorem cert123_check : cert123.check form123 form123.det = true := by
  decide +kernel

theorem local123_2_check :
    localCheck form123 2 5 4 [10] local123_2 = true := by
  decide +kernel

theorem local123_3_check :
    localCheck form123 3 3 3 [] local123_3 = true := by
  decide +kernel

/-- `x² + 2 y² + 3 z²` represents every positive integer outside `InExc 2 4 [10]`. -/
theorem reps_123 : ∀ n : ℕ, 0 < n → ¬ InExc 2 4 [10] n →
    Represents (ofList 3 [[1, 0, 0], [0, 2, 0], [0, 0, 3]]) n := by
  intro n hn hexc
  refine reps_of_cert (S := form123) (C := cert123) (by decide) (by decide)
    cert123_check rfl hn ?_
  intro p _ hp
  have hmem : p ∈ [2, 3] :=
    mem_of_prime_dvd (m := 12) (by simpa [form123, Sym3.det] using hp) (by norm_num)
      (by decide)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact exists_padic_of_localCheck local123_2_check (by norm_num) (by norm_num) hn
      (fun a c h₁ h₂ h₃ => hexc ⟨a, c, h₁, h₂, h₃⟩)
  · exact exists_padic_of_localCheck local123_3_check (by norm_num) (by norm_num) hn
      (fun _ _ _ _ => List.not_mem_nil)

theorem cert125_check : cert125.check form125 form125.det = true := by
  decide +kernel

theorem local125_2_check :
    localCheck form125 2 5 5 [] local125_2 = true := by
  decide +kernel

theorem local125_5_check :
    localCheck form125 5 3 2 [10, 15] local125_5 = true := by
  decide +kernel

/-- `x² + 2 y² + 5 z²` represents every positive integer outside `InExc 5 2 [10, 15]`. -/
theorem reps_125 : ∀ n : ℕ, 0 < n → ¬ InExc 5 2 [10, 15] n →
    Represents (ofList 3 [[1, 0, 0], [0, 2, 0], [0, 0, 5]]) n := by
  intro n hn hexc
  refine reps_of_cert (S := form125) (C := cert125) (by decide) (by decide)
    cert125_check rfl hn ?_
  intro p _ hp
  have hmem : p ∈ [2, 5] :=
    mem_of_prime_dvd (m := 20) (by simpa [form125, Sym3.det] using hp) (by norm_num)
      (by decide)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact exists_padic_of_localCheck local125_2_check (by norm_num) (by norm_num) hn
      (fun _ _ _ _ => List.not_mem_nil)
  · exact exists_padic_of_localCheck local125_5_check (by norm_num) (by norm_num) hn
      (fun a c h₁ h₂ h₃ => hexc ⟨a, c, h₁, h₂, h₃⟩)

theorem cert126_check : cert126.check form126 form126.det = true := by
  decide +kernel

theorem local126_2_check :
    localCheck form126 2 5 4 [5, 13] local126_2 = true := by
  decide +kernel

theorem local126_3_check :
    localCheck form126 3 3 3 [] local126_3 = true := by
  decide +kernel

/-- `x² + 2 y² + 6 z²` represents every positive integer outside `InExc 2 4 [5, 13]`. -/
theorem reps_126 : ∀ n : ℕ, 0 < n → ¬ InExc 2 4 [5, 13] n →
    Represents (ofList 3 [[1, 0, 0], [0, 2, 0], [0, 0, 6]]) n := by
  intro n hn hexc
  refine reps_of_cert (S := form126) (C := cert126) (by decide) (by decide)
    cert126_check rfl hn ?_
  intro p _ hp
  have hmem : p ∈ [2, 3] :=
    mem_of_prime_dvd (m := 24) (by simpa [form126, Sym3.det] using hp) (by norm_num)
      (by decide)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact exists_padic_of_localCheck local126_2_check (by norm_num) (by norm_num) hn
      (fun a c h₁ h₂ h₃ => hexc ⟨a, c, h₁, h₂, h₃⟩)
  · exact exists_padic_of_localCheck local126_3_check (by norm_num) (by norm_num) hn
      (fun _ _ _ _ => List.not_mem_nil)

theorem cert1_23_check : cert1_23.check form1_23 form1_23.det = true := by
  decide +kernel

theorem local1_23_2_check :
    localCheck form1_23 2 5 5 [] local1_23_2 = true := by
  decide +kernel

theorem local1_23_5_check :
    localCheck form1_23 5 3 2 [5, 20] local1_23_5 = true := by
  decide +kernel

/-- `x² + 2 y² - 2 y z + 3 z²` represents every positive integer outside `InExc 5 2 [5, 20]`. -/
theorem reps_1_23 : ∀ n : ℕ, 0 < n → ¬ InExc 5 2 [5, 20] n →
    Represents (ofList 3 [[1, 0, 0], [0, 2, -1], [0, -1, 3]]) n := by
  intro n hn hexc
  refine reps_of_cert (S := form1_23) (C := cert1_23) (by decide) (by decide)
    cert1_23_check rfl hn ?_
  intro p _ hp
  have hmem : p ∈ [2, 5] :=
    mem_of_prime_dvd (m := 10) (by simpa [form1_23, Sym3.det] using hp) (by norm_num)
      (by decide)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact exists_padic_of_localCheck local1_23_2_check (by norm_num) (by norm_num) hn
      (fun _ _ _ _ => List.not_mem_nil)
  · exact exists_padic_of_localCheck local1_23_5_check (by norm_num) (by norm_num) hn
      (fun a c h₁ h₂ h₃ => hexc ⟨a, c, h₁, h₂, h₃⟩)

theorem cert1_25_check : cert1_25.check form1_25 form1_25.det = true := by
  decide +kernel

theorem local1_25_2_check :
    localCheck form1_25 2 5 4 [7, 15] local1_25_2 = true := by
  decide +kernel

theorem local1_25_3_check :
    localCheck form1_25 3 3 3 [] local1_25_3 = true := by
  decide +kernel

/-- `x² + 2 y² - 2 y z + 5 z²` represents every positive integer outside `InExc 2 4 [7, 15]`. -/
theorem reps_1_25 : ∀ n : ℕ, 0 < n → ¬ InExc 2 4 [7, 15] n →
    Represents (ofList 3 [[1, 0, 0], [0, 2, -1], [0, -1, 5]]) n := by
  intro n hn hexc
  refine reps_of_cert (S := form1_25) (C := cert1_25) (by decide) (by decide)
    cert1_25_check rfl hn ?_
  intro p _ hp
  have hmem : p ∈ [2, 3] :=
    mem_of_prime_dvd (m := 18) (by simpa [form1_25, Sym3.det] using hp) (by norm_num)
      (by decide)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact exists_padic_of_localCheck local1_25_2_check (by norm_num) (by norm_num) hn
      (fun a c h₁ h₂ h₃ => hexc ⟨a, c, h₁, h₂, h₃⟩)
  · exact exists_padic_of_localCheck local1_25_3_check (by norm_num) (by norm_num) hn
      (fun _ _ _ _ => List.not_mem_nil)

theorem cert1_26_check : cert1_26.check form1_26 form1_26.det = true := by
  decide +kernel

theorem local1_26_2_check :
    localCheck form1_26 2 5 4 [5, 13] local1_26_2 = true := by
  decide +kernel

theorem local1_26_11_check :
    localCheck form1_26 11 2 2 [] local1_26_11 = true := by
  decide +kernel

/-- `x² + 2 y² - 2 y z + 6 z²` represents every positive integer outside `InExc 2 4 [5, 13]`. -/
theorem reps_1_26 : ∀ n : ℕ, 0 < n → ¬ InExc 2 4 [5, 13] n →
    Represents (ofList 3 [[1, 0, 0], [0, 2, -1], [0, -1, 6]]) n := by
  intro n hn hexc
  refine reps_of_cert (S := form1_26) (C := cert1_26) (by decide) (by decide)
    cert1_26_check rfl hn ?_
  intro p _ hp
  have hmem : p ∈ [2, 11] :=
    mem_of_prime_dvd (m := 22) (by simpa [form1_26, Sym3.det] using hp) (by norm_num)
      (by decide)
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact exists_padic_of_localCheck local1_26_2_check (by norm_num) (by norm_num) hn
      (fun a c h₁ h₂ h₃ => hexc ⟨a, c, h₁, h₂, h₃⟩)
  · exact exists_padic_of_localCheck local1_26_11_check (by norm_num) (by norm_num) hn
      (fun _ _ _ _ => List.not_mem_nil)

end MathlibExt.NumberTheory.FifteenTheorem
