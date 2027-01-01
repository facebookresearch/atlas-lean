/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Order.BoundedOrder.Basic
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Defs.Lattice

@[expose] public section

namespace WantedExt.Logic.CommutativeActionLatticeWanted

/-- **Commutative action lattice.** The proposition $P$ holds exactly when $A$, with its
partial order $\preceq$ (with binary meets $\wedge$ and joins $\vee$), its monoid product
$\cdot$ with unit $\mathbf{1}$, its least element $\mathbf{0}$, the two residual operations
$\multimap$ and $/$, and the Kleene star ${}^*$, is a commutative action lattice: the residuals
satisfy $b \preceq a \multimap c \iff a \cdot b \preceq c \iff a \preceq c / b$ for all $a, b, c$;
each $a^*$ is the least element, with respect to $\preceq$, of the set of all $b$ with
$\mathbf{1} \preceq b$ and $a \cdot b \preceq b$; and the product is commutative,
$a \cdot b = b \cdot a$ for all $a, b$.

Source: S. L. Kuznetsov, "Commutative action logic", Journal of Logic and Computation
33(6):1437–1462, 2023, doi:10.1093/logcom/exac008; read as arXiv:2102.11639v1, Section 1,
https://arxiv.org/abs/2102.11639v1. -/
public def_wanted commutativeActionLattice (A : Type*) [Lattice A] [Monoid A] [OrderBot A]
    (lres rres : A → A → A) (star : A → A) :
    { P : Prop //
      P ↔
        (∀ a b c : A, (b ≤ lres a c ↔ a * b ≤ c) ∧ (a * b ≤ c ↔ a ≤ rres c b)) ∧
        (∀ a : A, IsLeast {b | 1 ≤ b ∧ a * b ≤ b} (star a)) ∧
        ∀ a b : A, a * b = b * a }

end WantedExt.Logic.CommutativeActionLatticeWanted
