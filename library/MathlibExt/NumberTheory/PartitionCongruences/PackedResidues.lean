/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PartitionCongruences.PackedDigits
public import MathlibExt.NumberTheory.PartitionCongruences.LocalCoefficients
import Mathlib.Tactic

/-!
# Residues of local coefficients

Use a natural number to represent a complex coefficient modulo the
square of a prime in the local coefficient ring. Keeping the relation
separate from the bound on the representative allows intermediate
sums and products to be reduced only once.
-/

open Finset

namespace MathlibExt.PartitionCongruences.Packed

/-- A natural representative modulo `p²` over the coefficient ring
at the prime `p`. -/
@[expose] public def Residue (p : ℕ) [Fact p.Prime] (n : ℕ) (x : ℂ) : Prop :=
  Multiple p 2 (x - n)

namespace Residue

variable {p : ℕ} [Fact p.Prime] {m n k : ℕ} {x y : ℂ}

/-- A natural number represents its own image. -/
public theorem cast (n : ℕ) : Residue p n n := by
  rw [Residue, sub_self]
  exact Multiple.zero

/-- A coefficient having a representative is integral at the prime. -/
public theorem mem (h : Residue p n x) : x ∈ integral p :=
  by simpa using add_mem (Multiple.mem h) (natCast_mem (integral p) n)

/-- Representatives add. -/
public theorem add (h : Residue p m x) (g : Residue p n y) :
    Residue p (m + n) (x + y) := by
  obtain ⟨u, hu, he⟩ := h
  obtain ⟨v, hv, hf⟩ := g
  refine ⟨u + v, add_mem hu hv, ?_⟩
  push_cast
  linear_combination he + hf

/-- Representatives multiply. -/
public theorem mul (h : Residue p m x) (g : Residue p n y) :
    Residue p (m * n) (x * y) := by
  have hy := g.mem
  obtain ⟨u, hu, he⟩ := h
  obtain ⟨v, hv, hf⟩ := g
  refine ⟨u * y + m * v, add_mem (mul_mem hu hy) (mul_mem (natCast_mem _ _) hv), ?_⟩
  push_cast
  linear_combination y * he + (m : ℂ) * hf

/-- The natural representative can be reduced modulo the prime square. -/
public theorem reduce (h : Residue p m x) : Residue p (m % (p ^ 2)) x := by
  obtain ⟨u, hu, he⟩ := h
  refine ⟨u + ↑(m / (p ^ 2)), add_mem hu (natCast_mem _ _), ?_⟩
  have hd := congrArg (Nat.cast : ℕ → ℂ) (Nat.mod_add_div m (p ^ 2))
  push_cast at hd
  linear_combination he - hd

/-- The number `p²-1` represents minus one. -/
public theorem minus_one : Residue p (p ^ 2 - 1) (-1) := by
  refine ⟨-1, neg_mem (one_mem _), ?_⟩
  rw [Nat.cast_sub (show 1 ≤ p ^ 2 by have := NeZero.pos p; exact Nat.one_le_pow _ _ this)]
  push_cast
  ring

/-- Finite sums of representatives represent the sums of coefficients. -/
public theorem sum {ι : Type*} {s : Finset ι} {u : ι → ℕ} {f : ι → ℂ}
    (h : ∀ i ∈ s, Residue p (u i) (f i)) :
    Residue p (∑ i ∈ s, u i) (∑ i ∈ s, f i) := by
  rw [Residue, Nat.cast_sum, ← sum_sub_distrib]
  exact Multiple.sum h

/-- Multiplying a representative by the natural number `p²-1` gives
a representative of the negative coefficient. -/
public theorem neg (h : Residue p m x) : Residue p ((p ^ 2 - 1) * m) (-x) := by
  simpa only [neg_one_mul] using minus_one.mul h

/-- Equal representatives give coefficients whose difference is
divisible by the prime square. -/
public theorem difference (h : Residue p n x) (g : Residue p n y) : Multiple p 2 (x - y) := by
  simpa only [sub_sub_sub_cancel_right] using Multiple.sub h g

/-- Divisibility of the representative by a power through exponent
two implies the corresponding divisibility of the coefficient. -/
public theorem multiple (h : Residue p n x) (hk : k ≤ 2) (hn : p ^ k ∣ n) : Multiple p k x := by
  obtain ⟨v, rfl⟩ := hn
  obtain ⟨u, hu, he⟩ := Multiple.mono h hk
  refine ⟨u + v, add_mem hu (natCast_mem _ _), ?_⟩
  push_cast at he
  linear_combination he

end Residue

end MathlibExt.PartitionCongruences.Packed
