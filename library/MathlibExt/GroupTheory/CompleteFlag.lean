/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.Submodule.Invariant
public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.Data.Fin.FlagRange
public import Mathlib.GroupTheory.GroupAction.FixingSubgroup
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Complete flags and their linear stabilizers

`Flag.ofFinrank` presents a complete flag by its subspaces indexed by dimension.
For such a flag `F`, `F.linearStabilizer` is a subgroup of linear automorphisms, whereas
`F.unipotentEnd` is a set of endomorphisms, with no invertibility condition imposed.

## References

The definitions follow the ATLAS page *Automorphisms preserving a complete flag and acting on
its quotients*. That page cites [J. S. Milne, *Group Theory* (v4.01, Ch. 5, Example 5.10, p. 81;
Ch. 6, Example 6.8, p. 91)][milne2025groups] (not read; unverified).
-/

@[expose] public section

namespace Flag

open Module
open scoped Pointwise

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- The subgroup $B(F)$ of linear automorphisms of a vector space over a field $k$ that
carry each subspace of the flag $F$ onto itself. -/
def linearStabilizer (F : Flag (Submodule k V)) : Subgroup (V ≃ₗ[k] V) :=
  fixingSubgroup (V ≃ₗ[k] V) (F : Set (Submodule k V))

theorem mem_linearStabilizer_iff {F : Flag (Submodule k V)} {g : V ≃ₗ[k] V} :
    g ∈ F.linearStabilizer ↔ ∀ P ∈ F, P.map g.toLinearMap = P :=
  mem_fixingSubgroup_iff _

/-- For a flag $F$ of subspaces of a vector space over a field $k$, $U(F)$ consists of the
linear endomorphisms carrying each member into itself and inducing the identity on $Q/P$
for every pair of successive members $P \lessdot Q$ of $F$. -/
def unipotentEnd (F : Flag (Submodule k V)) : Set (Module.End k V) :=
  {u | ∃ h : ∀ P ∈ F, P ∈ u.invtSubmodule,
    ∀ (P : Submodule k V) (hP : P ∈ F) (Q : Submodule k V) (hQ : Q ∈ F), P ⋖ Q →
      let S := P.submoduleOf Q
      S.mapQ S (u.restrict (h Q hQ)) (fun _ hx ↦ h P hP hx) = LinearMap.id}

variable [FiniteDimensional k V] {n : ℕ} (W : Fin (n + 1) → Submodule k V)
  (hW : Monotone W) (hdim : ∀ i, finrank k (W i) = i.val)

include hW hdim in
theorem covBy_of_finrank (i : Fin n) : W i.castSucc ⋖ W i.succ := by
  refine ⟨Submodule.lt_of_le_of_finrank_lt_finrank (hW i.castSucc_le_succ) ?_, ?_⟩
  · rw [hdim, hdim]; exact Nat.lt_succ_self _
  · intro P h₁ h₂
    have hlt := Submodule.finrank_lt_finrank_of_lt h₁
    have hgt := Submodule.finrank_lt_finrank_of_lt h₂
    rw [hdim] at hlt hgt
    exact Nat.not_lt_of_ge hlt hgt

/-- In an $n$-dimensional vector space $V$ over a field $k$, a monotone family of subspaces
$(W_i)_{i=0}^n$ with $\dim_k W_i=i$ gives the complete flag
$0=W_0\subsetneq\cdots\subsetneq W_n=V$. -/
def ofFinrank (hn : finrank k V = n) : Flag (Submodule k V) :=
  .rangeFin W (Submodule.finrank_eq_zero.mp (hdim 0))
    (Submodule.eq_top_of_finrank_eq ((hdim (.last n)).trans hn.symm))
    (fun i ↦ (covBy_of_finrank W hW hdim i).wcovBy)

theorem mem_unipotentEnd_ofFinrank_iff (hn : finrank k V = n) {u : Module.End k V} :
    u ∈ (ofFinrank W hW hdim hn).unipotentEnd ↔
      (∀ i, ∀ x ∈ W i, u x ∈ W i) ∧
      ∀ i : Fin n, ∀ x ∈ W i.succ, u x - x ∈ W i.castSucc := by
  constructor
  · rintro ⟨h, hq⟩
    refine ⟨fun i ↦ h _ ⟨i, rfl⟩, fun i x hx ↦ ?_⟩
    have e := hq _ ⟨i.castSucc, rfl⟩ _ ⟨i.succ, rfl⟩ (covBy_of_finrank W hW hdim i)
    have he := LinearMap.congr_fun e (Submodule.Quotient.mk (⟨x, hx⟩ : W i.succ))
    erw [Submodule.mapQ_apply, LinearMap.id_apply (R := k), Submodule.Quotient.eq] at he
    exact he
  · rintro ⟨h, hq⟩
    refine ⟨by rintro _ ⟨i, rfl⟩; exact h i, ?_⟩
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    have lt := hW.reflect_lt hij.lt
    obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr (Fin.ne_last_of_lt lt)
    have le : i.succ ≤ j := lt
    have eq := (hW le).eq_of_not_lt (hij.2 (covBy_of_finrank W hW hdim i).lt)
    obtain rfl : i.succ = j := Fin.ext (by rw [← hdim, ← hdim, eq])
    refine Submodule.quot_hom_ext _ _ _ fun x ↦ ?_
    erw [Submodule.mapQ_apply, LinearMap.id_apply (R := k), Submodule.Quotient.eq]
    exact hq i x x.property

end Flag
