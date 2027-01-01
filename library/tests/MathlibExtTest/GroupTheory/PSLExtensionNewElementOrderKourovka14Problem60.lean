/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.PSLExtensionNewElementOrderKourovka14Problem60
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup

namespace MathlibExtTest.GroupTheory.PSLExtensionNewElementOrder

open MathlibExt.GroupTheory.PSLExtensionNewElementOrderKourovka14Problem60Wanted

-- The smallest allowed dimension and field, with an arbitrary nontrivial direct factor.
example (A : Type) [Group A] [Finite A] [Nontrivial A] :
    ∃ g : PSL 3 (GaloisField 2 1) × A, ∀ y : PSL 3 (GaloisField 2 1), orderOf y ≠ orderOf g := by
  let Q := PSL 3 (GaloisField 2 1)
  let π := MonoidHom.fst Q A
  have hπ : Function.Surjective π := fun x ↦ ⟨(x, 1), rfl⟩
  have hn : π.ker ≠ ⊥ := by
    obtain ⟨a, ha⟩ := exists_ne (1 : A)
    intro h
    have hv : ((1, a) : Q × A) ∈ π.ker := rfl
    rw [h, Subgroup.mem_bot] at hv
    exact ha (congrArg Prod.snd hv)
  let e := QuotientGroup.quotientKerEquivOfSurjective π hπ
  obtain ⟨g, hg⟩ := extensionOfPSLHasNewElementOrder_holds 3 2 1 (by decide) (by decide)
    (Q × A) π.ker hn ⟨e⟩
  exact ⟨g, fun y hy ↦ hg (e.symm y)
    ((orderOf_injective e.symm.toMonoidHom e.symm.injective y).trans hy)⟩

local instance primeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

-- The exceptional dimension over a proper extension field, with no splitting assumption.
example {G : Type} [Group G] [Finite G] (H : Subgroup G) [H.Normal] (hH : H ≠ ⊥)
    (e : G ⧸ H ≃* Matrix.ProjectiveSpecialLinearGroup (Fin 4) (GaloisField 5 2)) :
    ∃ g : G, ∀ y : G ⧸ H, orderOf y ≠ orderOf g :=
  extensionOfPSLHasNewElementOrder_holds 4 5 2 (by decide) (by decide) G H hH ⟨e⟩

-- With a trivial kernel every order is retained.
example {G : Type} [Group G] : ¬ ∃ g : G, ∀ y : G ⧸ (⊥ : Subgroup G), orderOf y ≠ orderOf g := by
  rintro ⟨g, hg⟩
  let e := QuotientGroup.quotientBot (G := G)
  exact hg (e.symm g) (orderOf_injective e.symm.toMonoidHom e.symm.injective g)

end MathlibExtTest.GroupTheory.PSLExtensionNewElementOrder
