/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup

/-!
# Order of the projective special linear group

The central scalar matrices are parametrized by the roots of unity in the field. Their number is
the size of the kernel of the power map on the cyclic group of units.
-/

open scoped MatrixGroups

namespace Matrix.ProjectiveSpecialLinearGroup

/-- **Order of the projective special linear group over a finite field.** For $n \ge 2$ and a
field $F$ with $q$ elements, the quotient by the center has order
$|\mathrm{PSL}_n(F)| = |\mathrm{SL}_n(F)| / \gcd(n,q-1)$.

Source: [P. J. Cameron, *Notes on finite group theory* (2013, §2.3.2, p. 59)][cameron2013finite]. -/
public theorem natCard {n : ℕ} (hn : 2 ≤ n) (F : Type*) [Field F] [Finite F] :
    Nat.card PSL(n, F) = Nat.card SL(n, F) / n.gcd (Nat.card F - 1) := by
  have hcenter : Nat.card (Subgroup.center SL(n, F)) = n.gcd (Nat.card F - 1) := by
    rw [Nat.card_congr (SpecialLinearGroup.center_equiv_rootsOfUnity' (R := F)
      (⟨0, by omega⟩ : Fin n)).toEquiv, Fintype.card_fin, rootsOfUnity_eq_ker,
      IsCyclic.card_powMonoidHom_ker, Nat.card_units, Nat.gcd_comm]
  calc
    Nat.card PSL(n, F) = (Subgroup.center SL(n, F)).index := rfl
    _ = Nat.card SL(n, F) / n.gcd (Nat.card F - 1) := by
      rw [Subgroup.index_eq_card_div, hcenter]

end Matrix.ProjectiveSpecialLinearGroup
