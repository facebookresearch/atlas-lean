/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Positivity
public import Mathlib.Data.Fin.Basic

/-!
# How many cross-pair XORs can two lists exclude?

The promise and the output predicate are separate: on inputs outside the promise there
may still be missing words. The sharp count below concerns those words; it does not measure
communication or compute an optimal protocol. Chen, Hu and Ren, Problem 1.2 and the
paragraph after Theorem 1.4, give the search relation and the random-guess error bound.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.XorMissingStringWanted

/-- A valid XOR-Missing-String answer differs from every cross-pair bitwise XOR
of Alice's sequence `x` and Bob's sequence `y`. -/
def ValidAnswer {n m : ℕ} (x y : Fin m → Fin n → Bool) (s : Fin n → Bool) : Prop :=
  ∀ i j : Fin m, s ≠ fun k : Fin n => Bool.xor (x i k) (y j k)

/-- **XOR-Missing-String** `(n, m)` is the search problem in which Alice and Bob
each receive `m` strings of length `n` and output an `n`-bit string different
from every cross-pair bitwise XOR. Its relation accepts exactly the triples
`(x, y, s)` satisfying the admissible-instance bound and `ValidAnswer x y s`.
The bound `m < 2^(n/2)` is expressed equivalently as `m^2 < 2^n`, without
rounding `n/2` when `n` is odd. Repeated input strings are allowed; no positivity
assumption on `n` or `m` is imposed.

Source: Lijie Chen, Yang Hu and Hanlin Ren,
"New Algebrization Barriers to Circuit Lower Bounds via Communication Complexity
of Missing-String", ITCS 2026, arXiv:2511.14038v1, Problem 1.2. -/
public def xorMissingString (n m : ℕ) :
    { R : (Fin m → Fin n → Bool) → (Fin m → Fin n → Bool) → (Fin n → Bool) → Prop //
      ∀ (x y : Fin m → Fin n → Bool) (s : Fin n → Bool),
        R x y s ↔ m ^ 2 < 2 ^ n ∧ ValidAnswer x y s } :=
  ⟨fun x y s => m ^ 2 < 2 ^ n ∧ ValidAnswer x y s, fun _ _ _ => Iff.rfl⟩

end Cslib.XorMissingStringWanted

namespace Cslib.Complexity.XorMissingString

open Cslib.XorMissingStringWanted

variable {n m : ℕ}

private def cross (x y : Fin m → Fin n → Bool) (p : Fin m × Fin m) (k : Fin n) : Bool :=
  Bool.xor (x p.1 k) (y p.2 k)

/-- **Missing words for two XOR input lists.** These are the binary words of length `n`
outside the image of the cross-pair XOR map. Repeated inputs and equal XORs from different
pairs exclude a word only once. The numerical promise is not part of this finite set.

Source: Chen, Hu and Ren, [Problem 1.2, p. 3](https://arxiv.org/pdf/2511.14038v1#page=5),
for the output condition; the complement is represented here as a finite set. -/
def missingWords (x y : Fin m → Fin n → Bool) : Finset (Fin n → Bool) :=
  (Finset.univ.image (fun p : Fin m × Fin m => fun k => Bool.xor (x p.1 k) (y p.2 k)))ᶜ

/-- **Membership is exactly the missing-string output condition.** A word belongs to the
finite set of missing words exactly when it differs from every cross-pair XOR.

Source: Chen, Hu and Ren, [Problem 1.2, p. 3](https://arxiv.org/pdf/2511.14038v1#page=5). -/
theorem mem_missingWords_iff (x y : Fin m → Fin n → Bool) (s : Fin n → Bool) :
    s ∈ missingWords x y ↔ ValidAnswer x y s := by
  classical
  simp only [missingWords, Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and,
    not_exists, Prod.forall, ValidAnswer, ne_eq, eq_comm]

private theorem card_missing (x y : Fin m → Fin n → Bool) :
    (missingWords x y).card = 2 ^ n - (Finset.univ.image (cross x y)).card := by
  change ((Finset.univ.image (cross x y))ᶜ).card = _
  rw [Finset.card_compl]; simp

/-- **A lower bound on the number of missing XOR words.** Two lists of
`m` binary words of length `n` leave at least $\max(0,2^n-m^2)$ distinct words that are
not a cross-pair XOR. In particular the strict numerical promise
ensures that a missing word exists, even when `m = 0`.

Source: Chen, Hu and Ren, [Problem 1.2, p. 3](https://arxiv.org/pdf/2511.14038v1#page=5),
and the paragraph following Theorem 1.4, for the strict promise and the random-guess error
bound $m^2/2^n$. Counting distinct cross-pair outputs gives the bound on missing words. -/
theorem missingWords_lower_bound (x y : Fin m → Fin n → Bool) :
    2 ^ n - m ^ 2 ≤ (missingWords x y).card ∧
      (m ^ 2 < 2 ^ n → ∃ s, (xorMissingString n m).val x y s) := by
  have size : (Finset.univ.image (cross x y)).card ≤ m ^ 2 := by
    simpa [pow_two] using (Finset.card_image_le (s := Finset.univ) (f := cross x y))
  have lower : 2 ^ n - m ^ 2 ≤ (missingWords x y).card := by
    rw [card_missing]; omega
  refine ⟨lower, fun h => ?_⟩
  obtain ⟨s, hs⟩ := Finset.card_pos.mp (lt_of_lt_of_le (Nat.sub_pos_of_lt h) lower)
  exact ⟨s, ((xorMissingString n m).property x y s).mpr ⟨h, (mem_missingWords_iff ..).mp hs⟩⟩

/-- **The counting bound is attained precisely when the indexed cross-pairs do not collide.**
Suppose $m^2\le 2^n$. For these particular input lists, the number of missing words equals
$2^n-m^2$ if and only if different ordered index pairs give different XOR words. Distinct
words within each individual list do not by themselves guarantee this condition.

Source: Chen, Hu and Ren, [Problem 1.2, p. 3](https://arxiv.org/pdf/2511.14038v1#page=5),
for the indexed inputs and bitwise XOR. The equality criterion is derived here. -/
theorem missingWords_eq_iff (x y : Fin m → Fin n → Bool) (h : m ^ 2 ≤ 2 ^ n) :
    (missingWords x y).card = 2 ^ n - m ^ 2 ↔ Function.Injective
      (fun p : Fin m × Fin m => fun k => Bool.xor (x p.1 k) (y p.2 k)) := by
  change (missingWords x y).card = 2 ^ n - m ^ 2 ↔ Function.Injective (cross x y)
  rw [card_missing]
  have size : (Finset.univ : Finset (Fin m × Fin m)).card = m ^ 2 := by simp [pow_two]
  have upper : (Finset.univ.image (cross x y)).card ≤ m ^ 2 := Finset.card_image_le.trans_eq size
  constructor
  · intro eq
    have eq' : (Finset.univ.image (cross x y)).card =
        (Finset.univ : Finset (Fin m × Fin m)).card := by omega
    exact fun _ _ same => Finset.card_image_iff.mp eq' (Finset.mem_univ _) (Finset.mem_univ _) same
  · intro inj; rw [Finset.card_image_of_injective _ inj, size]

private def leftBlock (a : Fin n → Bool) : Fin (n + n) → Bool := Fin.append a (fun _ => false)
private def rightBlock (a : Fin n → Bool) : Fin (n + n) → Bool := Fin.append (fun _ => false) a

private theorem cross_blocks {d m : ℕ} (w : Fin m → Fin d → Bool) (p : Fin m × Fin m) :
    cross (fun i => leftBlock (w i)) (fun i => rightBlock (w i)) p =
      Fin.append (w p.1) (w p.2) := by
  funext k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;>
    simp only [cross, leftBlock, rightBlock, Fin.append_left, Fin.append_right, Bool.false_xor,
      Bool.xor_false]

/-- **Complementary coordinate blocks attain the missing-word bound at every even length.**
For `n = d + d` and any list size `m`, one can choose two length-`m` input lists for which
exactly $\max(0,2^{2d}-m^2)$ words are missing. At and above $m=2^d$ the constructed lists
cover every word; when $d>0$, repeating only the zero word in both lists still leaves words
missing. Below the boundary all cross-pair XORs can be distinct. The bound includes zero-length
words and empty lists; it does not assert an odd-length optimum.

Source: Chen, Hu and Ren, [Problem 1.2, p. 3](https://arxiv.org/pdf/2511.14038v1#page=5),
for the cross-pair model. The sharp even-length count by complementary blocks is derived here. -/
theorem exists_even_sharp (d m : ℕ) :
    ∃ x y : Fin m → Fin (d + d) → Bool, (missingWords x y).card = 2 ^ (d + d) - m ^ 2 := by
  classical
  let blocks (w : Fin m → Fin d → Bool) := (Fin.appendEquiv d d) ∘ Prod.map w w
  have hx (w : Fin m → Fin d → Bool) :
      cross (leftBlock ∘ w) (rightBlock ∘ w) = blocks w := funext (cross_blocks w)
  by_cases h : m ≤ 2 ^ d
  · obtain ⟨w⟩ := Function.Embedding.nonempty_of_card_le (α := Fin m) (β := Fin d → Bool)
      (by simpa using h)
    refine ⟨leftBlock ∘ w, rightBlock ∘ w, ?_⟩
    rw [card_missing, hx, Finset.card_image_of_injective _
      ((Fin.appendEquiv d d).injective.comp (w.injective.prodMap w.injective))]
    simp [pow_two]
  · obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin d → Bool) (β := Fin m)
      (by simpa using (Nat.le_of_not_ge h))
    let w := Function.invFun e
    have onto : Function.Surjective w := (Function.leftInverse_invFun e.injective).surjective
    refine ⟨leftBlock ∘ w, rightBlock ∘ w, ?_⟩
    rw [card_missing, hx, Finset.image_univ_of_surjective
      ((Fin.appendEquiv d d).surjective.comp (onto.prodMap onto))]
    have enough : 2 ^ (d + d) ≤ m ^ 2 := by
      rw [pow_add, pow_two]; exact Nat.mul_le_mul (Nat.le_of_not_ge h) (Nat.le_of_not_ge h)
    simp [Nat.sub_eq_zero_of_le enough]

end Cslib.Complexity.XorMissingString
