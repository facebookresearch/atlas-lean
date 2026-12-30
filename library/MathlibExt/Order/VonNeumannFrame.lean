/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Fold
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Order.ModularLattice

/-!
# Von Neumann frames in modular lattices
-/

public section

/-- A von Neumann $n$-frame in a modular lattice $L$ consists of $n \ge 2$ and elements
$a_\bot,a_1,\ldots,a_n,c_{12},\ldots,c_{1n}$ of $L$. For each $2 \le j \le n$:

* $a_j \wedge (a_1 \vee \cdots \vee a_{j-1}) = a_\bot$;
* $a_1 \wedge c_{1j} = a_j \wedge c_{1j} = a_\bot$;
* $a_1 \vee a_j = a_1 \vee c_{1j} = a_j \vee c_{1j}$.

The data fields are `aBot` for $a_\bot$, `a₁` for $a_1$, and `a` and `c` for the two
families indexed from zero: `a i` is $a_{i+2}$ and `c i` is $c_{1,i+2}$.
The entries may coincide, and $a_\bot$ need not be the least element of $L$.

Source: [C. Herrmann, *On the equational theory of finite modular lattices*
(§3.4, equations (1)–(3), p. 10)][herrmann2025equationalArxiv5] (not read; unverified). -/
structure VonNeumannFrame (L : Type*) [Lattice L] [IsModularLattice L] (n : ℕ) where
  two_le : 2 ≤ n
  aBot : L
  a₁ : L
  a : Fin (n - 1) → L
  c : Fin (n - 1) → L
  inf_prefix_eq : ∀ j, a j ⊓ (Finset.Iio j).fold (· ⊔ ·) a₁ a = aBot
  inf_first_c_eq : ∀ j, a₁ ⊓ c j = aBot
  inf_a_c_eq : ∀ j, a j ⊓ c j = aBot
  sup_first_c_eq : ∀ j, a₁ ⊔ a j = a₁ ⊔ c j
  sup_a_c_eq : ∀ j, a₁ ⊔ a j = a j ⊔ c j
