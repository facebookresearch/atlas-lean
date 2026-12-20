/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.CWComplex.GraphFundamentalGroup
import Mathlib.GroupTheory.FreeGroup.Reduce

open Set Topology Topology.CWComplex FundamentalGroup unitInterval

variable {X : Type*} [TopologicalSpace X] [T2Space X] {C : Set X} [CWComplex C]
  (T : Subcomplex C) [SimplyConnectedSpace T] (hd : ∀ n, IsEmpty (cell C (n + 2)))
  (hv : T.I 0 = univ) (root : T)

-- Assign arbitrary values in any group to the actual oriented edge loops. The same
-- homomorphism works for every choice of the connecting paths in the spanning subcomplex.
example {G : Type*} [Group G] (w : {e : cell C 1 // e ∉ T.I 1} → G) :
    let j : C(T, C) := ⟨Set.inclusion T.subset_complex, continuous_inclusion _⟩
    ∃ (a b : {e : cell C 1 // e ∉ T.I 1} → T)
      (edge : ∀ i, Path (j (a i)) (j (b i))) (φ : FundamentalGroup C (j root) →* G),
      (∀ i (s : I), (edge i s).val = RelCWComplex.map 1 i.val (fun _ ↦ 2 * s.val - 1)) ∧
      ∀ i (p : Path root (a i)) (q : Path (b i) root),
        φ (fromPath (.mk ((p.map j.continuous).trans ((edge i).trans (q.map j.continuous))))) =
          w i := by
  obtain ⟨a, b, edge, Φ, hc, hgen⟩ := GraphBasis.fundamentalGroup_free_on_complement T hd hv root
  refine ⟨a, b, edge, (FreeGroup.lift w).comp Φ.symm.toMonoidHom, hc, fun i p q ↦ ?_⟩
  rw [← hgen i p q, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Φ.symm_apply_apply,
    FreeGroup.lift_apply_of]

-- If the spanning subcomplex also contains every edge, no nontrivial based loops remain.
example (h₁ : T.I 1 = univ) :
    Subsingleton (FundamentalGroup C (Set.inclusion T.subset_complex root)) := by
  obtain ⟨_, _, _, Φ, _, _⟩ := GraphBasis.fundamentalGroup_free_on_complement T hd hv root
  have : IsEmpty {e : cell C 1 // e ∉ T.I 1} := ⟨fun e ↦ e.2 (h₁.ge (mem_univ e.val))⟩
  exact Φ.symm.injective.subsingleton

-- Two different omitted cells give noncommuting elements, not just independent homology classes.
example (i k : {e : cell C 1 // e ∉ T.I 1}) (hik : i ≠ k) :
    ∃ a b : FundamentalGroup C (Set.inclusion T.subset_complex root), ¬Commute a b := by
  obtain ⟨_, _, _, Φ, _, _⟩ := GraphBasis.fundamentalGroup_free_on_complement T hd hv root
  refine ⟨Φ (FreeGroup.of i), Φ (FreeGroup.of k), fun h ↦ hik ?_⟩
  apply FreeGroup.eq_of_commute_of_of
  simpa using h.map Φ.symm.toMonoidHom
