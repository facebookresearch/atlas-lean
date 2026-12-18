/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.LinearCode
public import Mathlib.Algebra.Field.ZMod

/-!
# Coordinate-specific binary MacWilliams transformation

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §2.7, Exercise 2.36(1)–(3), p. 51.
-/

@[expose] public section

namespace Cslib.CodingTheory.PositionalMacWilliams

open Finset LinearCode
open scoped Matrix

variable {ι R : Type*} [Fintype ι] [CommRing R]

/-- **Positional weight enumerator of a binary linear code.**
For a binary linear code $C$ on a finite coordinate set, assign two weights $X_i,Y_i$ in a
commutative ring to each coordinate $i$. Each word contributes the product choosing $X_i$ for
a zero bit and $Y_i$ for a one bit. The enumerator is the sum of these products over $C$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §2.7, Exercise 2.36, p. 51. -/
noncomputable def enumerator (C : LinearCode (ZMod 2) ι) (X Y : ι → R) : R := by
  classical exact ∑ w : C, ∏ i, if w.val i = 0 then X i else Y i

private def bitChar : AddChar (ZMod 2) ℤ := ⟨fun a ↦ (-1) ^ a.val, rfl, by decide⟩

omit [Fintype ι] in
private lemma bit_sum (f : ι → ZMod 2) (s : Finset ι) : bitChar (∑ i ∈ s, f i) =
    ∏ i ∈ s, bitChar (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bitChar]
  | insert a s h ih => simp [h, AddChar.map_add_eq_mul, ih]

private lemma factor (a : ZMod 2) (X Y : R) :
    (if a = 0 then X + Y else X - Y) =
      ∑ b : ZMod 2, (bitChar (a * b) : R) * (if b = 0 then X else Y) := by
  rw [show (univ : Finset (ZMod 2)) = {0, 1} by decide]
  rcases (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) a with rfl | rfl <;>
    simp [show bitChar 0 = 1 by decide, show bitChar 1 = -1 by decide, sub_eq_add_neg]

open Classical in
/-- **Character expansion of one transformed word.**
Let $w$ be any binary word on a finite coordinate set and $X_i,Y_i$ elements of a commutative
ring. In its positional product substitute $X_i+Y_i$ for each zero-bit factor and $X_i-Y_i$
for each one-bit factor. The result is the sum over all binary words $v$ of their original
positional products times $(-1)^{w\cdot v}$, using the binary dot product as a bit exponent.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §2.7, Exercise 2.36(1), p. 51. It asks for the wordwise character
expansion with formal variables. Here it is proved for coordinate weights valued in an
arbitrary commutative ring. -/
theorem word_transform (w : ι → ZMod 2) (X Y : ι → R) :
    (∏ i, if w i = 0 then X i + Y i else X i - Y i) =
      ∑ v : ι → ZMod 2, (-1 : R) ^ (w ⬝ᵥ v).val * ∏ i, if v i = 0 then X i else Y i := by
  classical
  simp_rw [factor]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro v _
  rw [prod_mul_distrib, ← Int.cast_prod, ← bit_sum]
  change (((-1 : ℤ) ^ (w ⬝ᵥ v).val : ℤ) : R) * _ = _
  push_cast
  rfl

private lemma orthogonal_sum (C : LinearCode (ZMod 2) ι) (v : ι → ZMod 2) :
    letI := Classical.propDecidable
    ∑ c : C, (-1 : R) ^ (c.val ⬝ᵥ v).val = if v ∈ dual C then (Nat.card C : R) else 0 := by
  classical
  let ψ : AddChar C ℤ := ⟨fun c ↦ bitChar (c.val ⬝ᵥ v), by simp [bitChar], fun x y ↦ by
    change bitChar ((x.val + y.val) ⬝ᵥ v) = _
    rw [add_dotProduct, AddChar.map_add_eq_mul]⟩
  have hψ : ψ = 0 ↔ v ∈ dual C := by
    rw [mem_dual]
    constructor
    · intro h c hc
      have he := congrArg (fun f : AddChar C ℤ ↦ f ⟨c, hc⟩) h
      change bitChar (c ⬝ᵥ v) = 1 at he
      rw [dotProduct_comm]
      exact (show ∀ b : ZMod 2, bitChar b = 1 → b = 0 by decide) _ he
    · intro h
      exact AddChar.ext _ _ fun x ↦ by
        change bitChar (x.val ⬝ᵥ v) = 1
        rw [dotProduct_comm, h x x.property]; rfl
  have h := congrArg (fun z : ℤ ↦ (z : R)) ψ.sum_eq_ite
  simp only [Int.cast_sum, hψ] at h
  change (∑ x : C, (((-1 : ℤ) ^ (x.val ⬝ᵥ v).val : ℤ) : R)) = _ at h
  split_ifs at h ⊢ <;> simpa [Nat.card_eq_fintype_card] using h

/-- **Positional MacWilliams identity over any commutative ring.**
Let $C$ be a binary linear subspace on a finite set of coordinates and $C^\perp$ its dot-product
dual. For arbitrary weights $X_i,Y_i$ in a commutative ring, multiplying the dual positional
enumerator by the cardinality of $C$ gives the primal enumerator at the coordinatewise sums
and differences of the weights. The formula requires no division, including in characteristic
two. Independent polynomial variables may be used for all weights.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §2.7, Exercise 2.36(2), p. 51. It asks for the formal identity
divided by |C|. Here the denominator-cleared identity is proved over any commutative ring,
without assuming |C| invertible. -/
theorem positional_identity (C : LinearCode (ZMod 2) ι) (X Y : ι → R) :
    (Nat.card C : R) * enumerator (dual C) X Y = enumerator C (X + Y) (X - Y) := by
  classical
  let term (v : ι → ZMod 2) := ∏ i, if v i = 0 then X i else Y i
  unfold enumerator
  simp only [Pi.add_apply, Pi.sub_apply, word_transform, mul_sum]
  rw [sum_comm (s := (univ : Finset C))]
  have expand (v : ι → ZMod 2) : (∑ c : C, (-1 : R) ^ (c.val ⬝ᵥ v).val * term v) =
      if v ∈ dual C then (Nat.card C : R) * term v else 0 := by
    rw [← sum_mul, orthogonal_sum]; split_ifs <;> simp
  simp_rw [show ∀ v : ι → ZMod 2, (∑ c : C, (-1 : R) ^ (c.val ⬝ᵥ v).val *
    ∏ i, if v i = 0 then X i else Y i) = _ from expand]
  symm
  rw [← sum_filter]
  exact sum_subtype _ (fun v ↦ by simp : ∀ v, v ∈ univ.filter (· ∈ dual C) ↔ v ∈ dual C) _

open Classical in
/-- **Ordinary and split weight enumerators by substitution.**
For a binary linear code $C$ with finitely many coordinates and an element $z$ of a commutative
ring, setting all zero-bit weights to $1$ and all one-bit weights to $z$ gives the sum of
$z^{\mathrm{wt}(w)}$ over codewords $w$, where weight counts nonzero positions. More generally,
given a subset $S$ of coordinates and ring elements $a,b$, giving each nonzero position weight
$a$ inside $S$ and $b$ outside records the two support sizes separately.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §2.7, Exercise 2.36(3), p. 51. It asks for the ordinary weight
enumerator by the (1,z) substitution. The additional split weighting on a chosen coordinate
subset is proved here. -/
theorem enumerator_specializations [DecidableEq ι] (C : LinearCode (ZMod 2) ι) (z a b : R)
    (S : Finset ι) :
    enumerator C 1 (fun _ ↦ z) = ∑ w : C, z ^ hammingNorm w.val ∧
      enumerator C 1 (fun i ↦ if i ∈ S then a else b) =
        ∑ w : C, a ^ #{i ∈ S | w.val i ≠ 0} * b ^ #{i ∈ Sᶜ | w.val i ≠ 0} := by
  classical
  unfold enumerator
  constructor
  · apply sum_congr (by ext; simp)
    intro w _
    simp [prod_ite, hammingNorm]
  · apply sum_congr (by ext; simp)
    intro w _
    simp only [Pi.one_apply]
    rw [prod_ite]
    simp only [prod_const_one, one_mul]
    rw [prod_ite, prod_const, prod_const]
    congr 2 <;> congr 1 <;> ext i <;> simp [and_comm]

end Cslib.CodingTheory.PositionalMacWilliams
