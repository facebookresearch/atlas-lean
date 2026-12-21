/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.ClosureCertificates
public import CSLibExtTest.Databases.FunctionalDependenciesTests

/-!
# Tests for attribute-closure certificates

The schema `R(A, B, C, D)` (attributes `0, 1, 2, 3`) with `F = {AB → C, C → D, D → A}`, the
dependencies `Cslib.Databases.FunctionalDependenciesTests.F` of the tests of
`CSLibExt.Databases.FunctionalDependencies`, where `C⁺ = ACD` and `AB⁺ = ABCD`.
* `ACD` is closed under `F`, so it bounds `C⁺`, and `B ∉ C⁺`; the derivable `C → A` keeps `ACD`.
* `C` with rank `0` and `D` with rank `1` form a ranked derivation from `AB`, so `D ∈ AB⁺`.
* A ranking of `C⁺` puts `A` on the right side of a dependency of `F`.
-/

@[expose] public section

namespace Cslib.Databases.ClosureCertificatesTests

open Cslib.Databases Cslib.Databases.FunctionalDependenciesTests

/-- `ACD` is closed under `F`. -/
theorem closed_ACD : ∀ g ∈ F, g.lhs ⊆ {0, 2, 3} → g.rhs ⊆ {0, 2, 3} := by decide

example : attrClosure F {2} ⊆ {0, 2, 3} :=
  attrClosure_subset_of_closed (by decide) closed_ACD

example : (1 : Fin 4) ∉ attrClosure F {2} := fun h =>
  absurd (mem_attrClosure_iff_forall_closed.mp h {0, 2, 3} (by decide) closed_ACD) (by decide)

/-- `C → A` is derivable from `F`. -/
theorem derives_C_A : Derives F ⟨{2}, {0}⟩ := by decide

example : ({0} : Finset (Fin 4)) ⊆ {0, 2, 3} :=
  Derives.rhs_subset_of_closed closed_ACD derives_C_A (by decide)

/-- `AB → C` is a dependency of `F`. -/
theorem mem_F_AB_C : (⟨{0, 1}, {2}⟩ : FD (Fin 4)) ∈ F := by decide

/-- `C → D` is a dependency of `F`. -/
theorem mem_F_C_D : (⟨{2}, {3}⟩ : FD (Fin 4)) ∈ F := by decide

/-- `C` with rank `0` and `D` with rank `1` form a ranked derivation from `AB`. -/
theorem ranked_AB : ∀ (a : Fin 4) (k : ℕ), ((a = 2 ∧ k = 0) ∨ (a = 3 ∧ k = 1)) →
    ∃ g ∈ F, a ∈ g.rhs ∧ ∀ b ∈ g.lhs, b ∈ ({0, 1} : Finset (Fin 4)) ∨
      ∃ k' < k, ((b = 2 ∧ k' = 0) ∨ (b = 3 ∧ k' = 1)) := by
  rintro a k (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact ⟨_, mem_F_AB_C, Finset.mem_singleton_self _, fun b hb => Or.inl hb⟩
  · exact ⟨_, mem_F_C_D, Finset.mem_singleton_self _, fun b hb =>
      Or.inr ⟨0, Nat.zero_lt_one, Or.inl ⟨Finset.mem_singleton.mp hb, rfl⟩⟩⟩

example : (3 : Fin 4) ∈ attrClosure F {0, 1} :=
  mem_attrClosure_of_ranked ranked_AB (Or.inr ⟨rfl, rfl⟩)

example : ∃ g ∈ F, (0 : Fin 4) ∈ g.rhs := by
  obtain ⟨r, -, hr⟩ := exists_attrClosure_rank F {2}
  obtain ⟨g, hg, h0, -⟩ := hr 0 (by decide) (by decide)
  exact ⟨g, hg, h0⟩

end Cslib.Databases.ClosureCertificatesTests
