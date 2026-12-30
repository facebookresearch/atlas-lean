/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Sylow
public import MathlibExt.GroupTheory.BaerSuzukiBinaryFinite
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Order.Preorder.Finite

/-!
# Brodkey's theorem on abelian Sylow subgroups

Let $p$ be prime. If the Sylow $p$-subgroups of a finite group are abelian, its $p$-core
is the intersection of two of them, not necessarily distinct.
-/

open Subgroup
open scoped Pointwise
open MathlibExt.GroupTheory.BaerSuzukiWanted.GroupTheory.Defs (pCore)

namespace Sylow

variable {G : Type*} [Group G] {p : ℕ} [Fact p.Prime]

-- We can replace P by any R at the cost of conjugating Q, without enlarging the intersection.
private theorem exists_inf_le_inf [Finite (Sylow p G)] (P Q R : Sylow p G)
    (hP : IsMulCommutative (P : Subgroup G)) (hQ : IsMulCommutative (Q : Subgroup G)) :
    ∃ S : Sylow p G, (R : Subgroup G) ⊓ S ≤ (P : Subgroup G) ⊓ Q := by
  let D := (P : Subgroup G) ⊓ Q
  let C := centralizer (D : Set G)
  have hPC : P ≤ C := le_centralizer_iff.mpr
    (inf_le_left.trans (le_centralizer_iff_isMulCommutative.mpr hP))
  have hQC : Q ≤ C := le_centralizer_iff.mpr
    (inf_le_right.trans (le_centralizer_iff_isMulCommutative.mpr hQ))
  -- Choose c in C so that the conjugate of P contains R ∩ C.
  obtain ⟨T, hT⟩ := (R.isPGroup.comap_subtype (K := C)).exists_le_sylow
  obtain ⟨c, hc⟩ := MulAction.exists_smul_eq C (P.subtype hPC) T
  rw [Sylow.smul_subtype] at hc
  rw [← hc] at hT
  have hle : (R : Subgroup G) ⊓ (c • Q : Sylow p G) ≤ (c • P : Sylow p G).toSubgroup := by
    intro x hx
    exact @hT ⟨x, Sylow.smul_le hQC c hx.2⟩ hx.1
  refine ⟨c • Q, ?_⟩
  calc
    _ ≤ (c • P : Sylow p G).toSubgroup ⊓ (c • Q : Sylow p G).toSubgroup :=
      le_inf hle inf_le_right
    _ = MulAut.conj (c : G) • D := (Subgroup.smul_inf _ _ _).symm
    _ = D := conjAct_pointwise_smul_eq_self (centralizer_le_normalizer _ c.property)

/-- **Brodkey's theorem.** Let $p$ be prime and $G$ a finite group whose Sylow $p$-subgroups
are abelian. There are Sylow $p$-subgroups $P$ and $Q$ of $G$, possibly equal, such that
$P \cap Q = O_p(G)$, the largest normal $p$-subgroup of $G$.

Source: I. Martin Isaacs, *Finite Group Theory*, Graduate Studies in Mathematics 92,
American Mathematical Society, 2008, Brodkey's theorem. -/
public theorem exists_inf_eq_pCore_of_isMulCommutative [Finite G]
    (h : ∀ P : Sylow p G, IsMulCommutative (P : Subgroup G)) :
    ∃ P Q : Sylow p G, (P : Subgroup G) ⊓ Q = pCore p G := by
  obtain ⟨⟨P, Q⟩, -, hmin⟩ := Set.Finite.exists_minimalFor
    (fun A : Sylow p G × Sylow p G ↦ A.1.toSubgroup ⊓ A.2.toSubgroup)
    Set.univ Set.finite_univ Set.univ_nonempty
  refine ⟨P, Q, le_antisymm ?_ ?_⟩
  · -- Minimality puts the intersection in every conjugate of P.
    refine le_trans (b := P.normalCore) ?_ (le_sSup ⟨inferInstance,
      P.isPGroup.to_le P.normalCore_le⟩)
    rw [normalCore_eq_iInf_map_conj]
    refine le_iInf fun g ↦ ?_
    obtain ⟨S, hS⟩ := exists_inf_le_inf P Q (g • P) (h P) (h Q)
    exact (hmin (Set.mem_univ (g • P, S)) hS).trans inf_le_left
  · refine sSup_le ?_
    rintro N ⟨hN, hpN⟩
    exact le_inf (hpN.le_sylow_of_normal P) (hpN.le_sylow_of_normal Q)

end Sylow
