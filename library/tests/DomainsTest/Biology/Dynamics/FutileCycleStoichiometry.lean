/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.FutileCycleStoichiometry

/-! # Tests for the stoichiometry of mass-action futile cycles -/

namespace DomainsTest.Biology.Dynamics.FutileCycleStoichiometry

open Domains.Biology.Dynamics.FutileCycle
open Domains.Biology.Biophysics.IrreducibleStateSpaces (stoichMatrix)
open Domains.Biology.Dynamics.ReversibleMassAction (netRate)
open scoped Matrix

-- Two chains: chain `0` with one intermediate complex and chain `1` with two.

-- The first step of chain `0` is `P_0 + E_0 → C_{0,0}`.
example : (network 2 ![1, 2]).src ⟨0, 0⟩ =
    Pi.single (Sum.inl 0) 1 + Pi.single (Sum.inr (Sum.inl 0)) 1 := by
  decide

example : (network 2 ![1, 2]).prod ⟨0, 0⟩ =
    Pi.single (Sum.inr (Sum.inr ⟨0, ⟨0, by decide⟩⟩)) 1 := by
  decide

-- The middle step of chain `1` is `C_{1,0} → C_{1,1}`.
example : (network 2 ![1, 2]).src ⟨1, 1⟩ =
    Pi.single (Sum.inr (Sum.inr ⟨1, ⟨0, by decide⟩⟩)) 1 := by
  decide

example : (network 2 ![1, 2]).prod ⟨1, 1⟩ =
    Pi.single (Sum.inr (Sum.inr ⟨1, ⟨1, by decide⟩⟩)) 1 := by
  decide

-- The last step of chain `1` is `C_{1,1} → P_0 + E_1`, so the chains close a cycle of
-- substrates.
example : (network 2 ![1, 2]).src ⟨1, 2⟩ =
    Pi.single (Sum.inr (Sum.inr ⟨1, ⟨1, by decide⟩⟩)) 1 := by
  decide

example : (network 2 ![1, 2]).prod ⟨1, 2⟩ =
    Pi.single (Sum.inl 0) 1 + Pi.single (Sum.inr (Sum.inl 1)) 1 := by
  decide +kernel

-- The vector with every entry `1` lies in the kernel of the stoichiometric matrix.
example : stoichMatrix (network 2 ![1, 2]) *ᵥ (1 : (Σ i : Fin 2, Fin (![1, 2] i + 1)) → ℝ) = 0 := by
  have h : (1 : (Σ i : Fin 2, Fin (![1, 2] i + 1)) → ℝ) ∈
      LinearMap.ker (stoichMatrix (network 2 ![1, 2])).mulVecLin := by
    rw [(ker_stoichMatrix (by decide) (by decide)).1]
    exact Submodule.mem_span_singleton_self _
  simpa using h

-- A rate vector that is `1` on one step and `0` on the others is not in the kernel: it is not a
-- multiple of the vector with every entry `1`.
example : stoichMatrix (network 2 ![1, 2]) *ᵥ
    (Pi.single ⟨0, 0⟩ 1 : (Σ i : Fin 2, Fin (![1, 2] i + 1)) → ℝ) ≠ 0 := by
  intro h
  have hk : (Pi.single ⟨0, 0⟩ 1 : (Σ i : Fin 2, Fin (![1, 2] i + 1)) → ℝ) ∈
      LinearMap.ker (stoichMatrix (network 2 ![1, 2])).mulVecLin := by
    simpa using h
  rw [(ker_stoichMatrix (by decide) (by decide)).1, Submodule.mem_span_singleton] at hk
  obtain ⟨c, hc⟩ := hk
  have h₀ := congrFun hc ⟨0, 0⟩
  have h₁ := congrFun hc ⟨1, 0⟩
  simp at h₀ h₁
  simp [h₁] at h₀

-- At an equilibrium all net reaction rates are equal.
example (kf kr : (Σ i : Fin 2, Fin (![1, 2] i + 1)) → ℝ)
    (x : Fin 2 ⊕ Fin 2 ⊕ (Σ i, Fin (![1, 2] i)) → ℝ) (hkf : ∀ ρ, 0 < kf ρ)
    (hkr : ∀ ρ : Σ i : Fin 2, Fin (![1, 2] i + 1), (ρ.2 : ℕ) < ![1, 2] ρ.1 → 0 < kr ρ)
    (hlast : ∀ i, kr ⟨i, Fin.last (![1, 2] i)⟩ = 0)
    (hx : stoichMatrix (network 2 ![1, 2]) *ᵥ netRate (network 2 ![1, 2]) kf kr x = 0) :
    netRate (network 2 ![1, 2]) kf kr x ⟨0, 1⟩ = netRate (network 2 ![1, 2]) kf kr x ⟨1, 2⟩ :=
  (ker_stoichMatrix (by decide) (by decide)).2 kf kr x hkf hkr hlast hx _ _

end DomainsTest.Biology.Dynamics.FutileCycleStoichiometry
