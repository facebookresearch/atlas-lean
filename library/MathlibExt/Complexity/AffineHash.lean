/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.Field.Rat
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-!
# Pairwise-independent affine hashing over GF(2)

An affine hash sends an input `x` to `A *ᵥ x + b`, where the matrix `A` and the vector `b`
are chosen uniformly. At distinct inputs, the ordered pair of output vectors is uniform.
We express uniform probabilities as rational ratios of finite cardinalities.

## References

* S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, January 2007 web draft,
  Definition 8.10, <https://theory.cs.princeton.edu/complexity/book.pdf#page=169>.
  We use its uniform-pair formulation; the exponent is determined by the output length.
-/

@[expose] public section

namespace MathlibExt.Complexity.AffineHash

/-- A vector of `n` bits, interpreted as elements of the field with two elements. -/
abbrev Bits (n : ℕ) := Fin n → ZMod 2

/-- A seed consists of an `m`-by-`n` matrix and an `m`-bit shift. -/
abbrev Seed (n m : ℕ) := Matrix (Fin m) (Fin n) (ZMod 2) × Bits m

open Matrix

/-- The affine hash with matrix and shift given by the seed. -/
def eval {n m : ℕ} (s : Seed n m) (x : Bits n) : Bits m := s.1 *ᵥ x + s.2

/-- The number of seeds producing the specified ordered pair of outputs. -/
def jointCount {K X Y : Type*} [Fintype K] [DecidableEq Y] (f : K → X → Y)
    (x x' : X) (y y' : Y) : ℕ :=
  (Finset.univ.filter fun s => (f s x, f s x') = (y, y')).card

/-- The probability of the specified output pair under a uniform choice from the seed type. -/
def jointProbability {K X Y : Type*} [Fintype K] [Nonempty K] [DecidableEq Y]
    (f : K → X → Y) (x x' : X) (y y' : Y) : ℚ :=
  (jointCount f x x' y y' : ℚ) / Fintype.card K

/-- A uniformly indexed family is pairwise independent if the output pair at every two
 distinct inputs is uniform on the full output product. -/
def IsPairwiseIndependent {K X Y : Type*} [Fintype K] [Nonempty K] [Fintype Y] [DecidableEq Y]
    (f : K → X → Y) : Prop :=
  ∀ ⦃x x'⦄, x ≠ x' → ∀ y y', jointProbability f x x' y y' = (Fintype.card (Y × Y) : ℚ)⁻¹

private def pairMap {n m : ℕ} (x x' : Bits n) : Seed n m →+ Bits m × Bits m where
  toFun s := (eval s x, eval s x')
  map_zero' := by simp [eval]
  map_add' s t := by
    rcases s with ⟨A, b⟩
    rcases t with ⟨C, d⟩
    simp [eval, Matrix.add_mulVec, add_add_add_comm]

private theorem pairMap_surjective {n m : ℕ} {x x' : Bits n} (hxx' : x ≠ x') :
    Function.Surjective (pairMap (m := m) x x') := by
  rintro ⟨y, y'⟩
  have hn : ∃ j, x' j ≠ x j := by
    by_contra! h
    exact hxx' (funext h).symm
  obtain ⟨j, hj⟩ := hn
  have hbit : x' j - x j = 1 :=
    (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ (sub_ne_zero.mpr hj)
  let A : Matrix (Fin m) (Fin n) (ZMod 2) := Matrix.of fun i => Pi.single j (y' i - y i)
  have hA : A *ᵥ (x' - x) = y' - y := by
    funext i
    change Pi.single j (y' i - y i) ⬝ᵥ (x' - x) = y' i - y i
    rw [single_dotProduct]
    change (y' i - y i) * (x' j - x j) = y' i - y i
    rw [hbit, mul_one]
  rw [Matrix.mulVec_sub] at hA
  refine ⟨(A, y - A *ᵥ x), Prod.ext ?_ ?_⟩
  · change A *ᵥ x + (y - A *ᵥ x) = y
    abel
  · change A *ᵥ x' + (y - A *ᵥ x) = y'
    calc
      _ = y + (A *ᵥ x' - A *ᵥ x) := by abel
      _ = y' := by rw [hA]; abel

private theorem card_fiber_mul {K V : Type*} [AddCommGroup K] [AddCommGroup V]
    [Fintype K] [Fintype V] [DecidableEq V]
    (g : K →+ V) (hg : Function.Surjective g) (v : V) :
    Fintype.card {s : K // g s = v} * Fintype.card V = Fintype.card K := by
  have hf (w : V) : Fintype.card {s : K // g s = w} = Fintype.card {s : K // g s = v} := by
    obtain ⟨t, ht⟩ := hg (w - v)
    refine Fintype.card_congr ?_
    exact
      { toFun := fun s => ⟨s.val - t, by rw [map_sub, s.property, ht]; abel⟩
        invFun := fun s => ⟨s.val + t, by rw [map_add, s.property, ht]; abel⟩
        left_inv := fun s => Subtype.ext (sub_add_cancel s.val t)
        right_inv := fun s => Subtype.ext (add_sub_cancel_right s.val t) }
  calc
    _ = ∑ w : V, Fintype.card {s : K // g s = w} := by
      simp [hf, Nat.mul_comm]
    _ = Fintype.card K := by
      rw [← Fintype.card_sigma]
      exact Fintype.card_congr (Equiv.sigmaFiberEquiv g)

/-- Uniformly chosen affine hash seeds give a uniform output pair at distinct inputs. -/
theorem isPairwiseIndependent_eval (n m : ℕ) : IsPairwiseIndependent (eval (n := n) (m := m)) := by
  intro x x' hxx' y y'
  have h := card_fiber_mul (pairMap x x') (pairMap_surjective hxx') (y, y')
  rw [Fintype.card_subtype] at h
  change jointCount eval x x' y y' * Fintype.card (Bits m × Bits m) =
    Fintype.card (Seed n m) at h
  unfold jointProbability
  apply (div_eq_iff (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)).2
  rw [← h, Nat.cast_mul]
  have hb : (Fintype.card (Bits m × Bits m) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

/-- For any targets, the joint probability at distinct inputs is `1 / 2^(2*m)`, where `m`
is the output length. -/
theorem jointProbability_eval {n m : ℕ} {x x' : Bits n} (hxx' : x ≠ x') (y y' : Bits m) :
    jointProbability eval x x' y y' = ((2 : ℚ) ^ (2 * m))⁻¹ := by
  have hc : Fintype.card (Bits m) = 2 ^ m := by
    simp [Bits, ZMod.card]
  simpa [Fintype.card_prod, hc, Nat.cast_mul, Nat.cast_pow, two_mul, pow_add] using
    (isPairwiseIndependent_eval n m hxx' y y')

end MathlibExt.Complexity.AffineHash
