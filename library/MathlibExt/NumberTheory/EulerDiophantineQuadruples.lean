/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Even
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Int.Fib.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Euler's Diophantine quadruples

## References

* A. Dujella, [*A proof of the Hoggatt–Bergum conjecture*](https://web.math.pmf.unizg.hr/~duje/pdf/pams.pdf),
  §1, p. 1, introduction and Theorem 1.
* A. Dujella, [*Diophantine m-tuples and elliptic curves*](https://web.math.pmf.unizg.hr/~duje/pdf/congo2024.pdf),
  printed slides 7–8.
-/

namespace MetaMathlibExt

/-- **Positive integral Diophantine tuples.** A finite set of natural numbers is a Diophantine
tuple if every member is positive and $ab+1$ is a square whenever $a<b$ are members.

Source: M. Cipu, A. Dujella and Y. Fujita, [*Extensions of a Diophantine triple by adjoining
smaller elements*](https://web.math.pmf.unizg.hr/~duje/pdf/CDF_MJM.pdf), §1, p. 1. -/
@[expose] public def DiophantineMTuple (S : Finset ℕ) : Prop :=
  (∀ a ∈ S, 0 < a) ∧ ∀ a ∈ S, ∀ b ∈ S, a < b → IsSquare (a * b + 1)

private lemma assemble {a b c d : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (h₁ : IsSquare (a * b + 1)) (h₂ : IsSquare (a * c + 1)) (h₃ : IsSquare (a * d + 1))
    (h₄ : IsSquare (b * c + 1)) (h₅ : IsSquare (b * d + 1)) (h₆ : IsSquare (c * d + 1)) :
    ({a,b,c,d} : Finset ℕ).card = 4 ∧ DiophantineMTuple {a,b,c,d} := by
  refine ⟨?_,?_,?_⟩
  · simp [Finset.card_insert_of_notMem,hab.ne,hbc.ne,hcd.ne,(hab.trans hbc).ne,
      (hbc.trans hcd).ne,(hab.trans (hbc.trans hcd)).ne]
  · intro x hx; simp only [Finset.mem_insert,Finset.mem_singleton] at hx; omega
  · intro x hx y hy hxy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
    all_goals first | assumption | omega

private lemma pair_formulas {a b r : ℕ} (hr : r ^ 2 = a * b + 1) :
    let c := a + b + 2 * r
    let d := 4 * r * (a + r) * (b + r)
    a * c + 1 = (a + r) ^ 2 ∧ b * c + 1 = (b + r) ^ 2 ∧ a * d + 1 = (2 * a * (b + r) + 1) ^ 2 ∧
      b * d + 1 = (2 * b * (a + r) + 1) ^ 2 ∧ c * d + 1 = (2 * (a + r) * (b + r) + 1) ^ 2 := by
  dsimp only; zify at hr ⊢
  refine ⟨?_,?_,?_,?_,?_⟩
  · linear_combination -hr
  · linear_combination -hr
  · linear_combination 4 * a * (b + r) * hr
  · linear_combination 4 * b * (a + r) * hr
  · linear_combination 4 * (a + r) * (b + r) * hr

/-- **Euler's extension of a Diophantine pair.** For $0<a<b$ and $ab+1=r^2$, let
$c=a+b+2r$ and $d=4r(a+r)(b+r)$. Then $b<c<d$, and $\{a,b,c,d\}$ is a four-element
Diophantine tuple of positive integers.

Source: A. Dujella, [*A proof of the Hoggatt–Bergum conjecture*](https://web.math.pmf.unizg.hr/~duje/pdf/pams.pdf),
§1, p. 1, Euler's construction before Theorem 1. -/
public theorem euler_diophantine_pair_extension {a b r : ℕ} (ha : 0 < a) (hab : a < b)
    (hr : r ^ 2 = a * b + 1) :
    let c := a + b + 2 * r
    let d := 4 * r * (a + r) * (b + r)
    b < c ∧ c < d ∧ ({a,b,c,d} : Finset ℕ).card = 4 ∧ DiophantineMTuple {a,b,c,d} := by
  dsimp only
  have hbc : b < a + b + 2 * r := by omega
  have hr₀ : 0 < r := by by_contra! h; simp [show r = 0 by omega] at hr
  have hcd : a + b + 2 * r < 4 * r * (a + r) * (b + r) := by
    have h₁ : a + r ≤ (a + r) * (b + r) := Nat.le_mul_of_pos_right _ (by omega)
    have h₂ : b + r ≤ (a + r) * (b + r) := Nat.le_mul_of_pos_left _ (by omega)
    have h₃ := Nat.mul_le_mul_right ((a + r) * (b + r)) hr₀
    nlinarith
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := pair_formulas hr
  refine ⟨hbc,hcd,assemble ha hab hbc hcd ⟨r,?_⟩ ⟨a + r,?_⟩ ⟨2 * a * (b + r) + 1,?_⟩
    ⟨b + r,?_⟩ ⟨2 * b * (a + r) + 1,?_⟩ ⟨2 * (a + r) * (b + r) + 1,?_⟩⟩ <;> simp_all only [sq]

private lemma family (j : ℕ) (hj : 0 < j) :
    let k := j + 1
    4 * k < 16 * k ^ 3 - 4 * k ∧ ({j,j + 2,4 * k,16 * k ^ 3 - 4 * k} : Finset ℕ).card = 4 ∧
      DiophantineMTuple {j,j + 2,4 * k,16 * k ^ 3 - 4 * k} := by
  obtain ⟨_,hd,H⟩ := euler_diophantine_pair_extension (a := j) (b := j + 2) (r := j + 1)
    hj (by omega) (by ring)
  have hc : j + (j + 2) + 2 * (j + 1) = 4 * (j + 1) := by ring
  have he : 4 * (j + 1) * (j + (j + 1)) * (j + 2 + (j + 1)) + 4 * (j + 1) =
      16 * (j + 1) ^ 3 := by ring
  rw [hc,show 4 * (j + 1) * (j + (j + 1)) * (j + 2 + (j + 1)) =
    16 * (j + 1) ^ 3 - 4 * (j + 1) by omega] at hd H
  exact ⟨hd,H⟩

/-- **Euler's one-parameter family of quadruples.** For every natural $k\ge2$, the four
numbers $k-1,k+1,4k,16k^3-4k$ are distinct positive integers and each pairwise product
increased by one is a square.

Source: A. Dujella, [*Diophantine m-tuples and elliptic curves*](https://web.math.pmf.unizg.hr/~duje/pdf/congo2024.pdf),
printed slide 8, Euler's family. -/
public theorem euler_diophantine_quadruple_family {k : ℕ} (hk : 2 ≤ k) :
    ({k - 1,k + 1,4 * k,16 * k ^ 3 - 4 * k} : Finset ℕ).card = 4 ∧
      DiophantineMTuple {k - 1,k + 1,4 * k,16 * k ^ 3 - 4 * k} := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  exact (family j (by omega)).2

/-- **Fermat’s quadruple.** The set $\{1,3,8,120\}$ is a four-element Diophantine tuple.

Source: A. Dujella, [*Diophantine m-tuples and elliptic curves*](https://web.math.pmf.unizg.hr/~duje/pdf/congo2024.pdf),
printed slide 7, the six square products of Fermat's quadruple. -/
public theorem fermat_diophantine_quadruple :
    ({1,3,8,120} : Finset ℕ).card = 4 ∧ DiophantineMTuple {1,3,8,120} :=
  euler_diophantine_quadruple_family (k := 2) (by decide)

/-- **Infinitely many integral Diophantine quadruples.** There are infinitely many different
four-element sets of positive integers with all six products plus one square.

Source: A. Dujella, [*Diophantine m-tuples and elliptic curves*](https://web.math.pmf.unizg.hr/~duje/pdf/congo2024.pdf),
printed slide 8; distinctness follows from the least member in Euler's family. -/
public theorem infinite_diophantine_quadruples :
    {S : Finset ℕ | S.card = 4 ∧ DiophantineMTuple S}.Infinite := by
  let f (j : ℕ) : Finset ℕ := {j + 1,j + 3,4 * (j + 2),16 * (j + 2) ^ 3 - 4 * (j + 2)}
  have least (j i : ℕ) (hi : i ∈ f j) : j + 1 ≤ i := by
    have hl := (family (j + 1) (by omega)).1
    change 4 * (j + 2) < 16 * (j + 2) ^ 3 - 4 * (j + 2) at hl
    simp only [f,Finset.mem_insert,Finset.mem_singleton] at hi; omega
  have hmem (j : ℕ) : j + 1 ∈ f j := Finset.mem_insert_self ..
  have hinj : Function.Injective f := by
    intro j k he
    have := least j (k + 1) (he ▸ hmem k); have := least k (j + 1) (he ▸ hmem j); omega
  apply (Set.infinite_range_of_injective hinj).mono
  rintro _ ⟨j,rfl⟩; exact (family (j + 1) (by omega)).2

private lemma cassini {k : ℕ} :
    (Nat.fib (2 * k + 1)) ^ 2 = Nat.fib (2 * k) * Nat.fib (2 * k + 2) + 1 := by
  have h := Int.fib_succ_mul_fib_pred_sub_fib_sq (((2 * k + 1 : ℕ) : ℤ))
  rw [Int.natAbs_natCast, (show Odd (2 * k + 1) from ⟨k,rfl⟩).neg_one_pow] at h
  have hi : ((2 * k + 1 : ℕ) : ℤ) - 1 = ((2 * k : ℕ) : ℤ) := by push_cast; ring
  rw [hi, ← Nat.cast_add_one, Int.fib_natCast, Int.fib_natCast, Int.fib_natCast] at h
  exact_mod_cast (show (Nat.fib (2 * k + 1) : ℤ) ^ 2 = Nat.fib (2 * k) * Nat.fib (2 * k + 2) + 1 by
    linear_combination -h)

/-- **Fibonacci Diophantine quadruples.** For each $k\ge1$, the numbers $F_{2k}$, $F_{2k+2}$,
$F_{2k+4}$ and $4F_{2k+1}F_{2k+2}F_{2k+3}$ form a four-element Diophantine tuple.

Source: A. Dujella, [*A proof of the Hoggatt–Bergum conjecture*](https://web.math.pmf.unizg.hr/~duje/pdf/pams.pdf),
§1, Theorem 1, p. 1 (existence of the displayed extension). -/
public theorem fibonacci_diophantine_quadruples {k : ℕ} (hk : 1 ≤ k) :
    let F := Nat.fib
    let d := 4 * F (2 * k + 1) * F (2 * k + 2) * F (2 * k + 3)
    ({F (2 * k),F (2 * k + 2),F (2 * k + 4),d} : Finset ℕ).card = 4 ∧
      DiophantineMTuple {F (2 * k),F (2 * k + 2),F (2 * k + 4),d} := by
  let F := Nat.fib
  have h₀ : 0 < F (2 * k) := Nat.fib_pos.mpr (by omega)
  have h₁ : F (2 * k) < F (2 * k + 2) := (Nat.fib_lt_fib (by omega : 2 ≤ 2 * k)).mpr (by omega)
  have hh := (euler_diophantine_pair_extension h₀ h₁ cassini).2.2
  have h₂ : F (2 * k) + F (2 * k + 1) = F (2 * k + 2) := Nat.fib_add_two.symm
  have h₃ : F (2 * k + 2) + F (2 * k + 1) = F (2 * k + 3) := by
    rw [add_comm]; exact Nat.fib_add_two.symm
  have h₄ : F (2 * k) + F (2 * k + 2) + 2 * F (2 * k + 1) = F (2 * k + 4) := by
    rw [show F (2 * k + 4) = F (2 * k + 2) + F (2 * k + 3) from Nat.fib_add_two,← h₃,← h₂]; ring
  change _ ∧ DiophantineMTuple _ at hh ⊢
  simp only [F] at h₂ h₃ h₄ hh ⊢
  rwa [h₄,h₂,h₃] at hh

end MetaMathlibExt
