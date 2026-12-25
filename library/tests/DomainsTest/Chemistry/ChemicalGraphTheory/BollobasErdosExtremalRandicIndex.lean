/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Chemistry.ChemicalGraphTheory.BollobasErdosExtremalRandicIndex
import Mathlib.Tactic.NormNum

/-!
# Bollobás–Erdős extremal Randić connectivity index tests

Checks equality for stars $K_2$ and $K_{1,3}$, exact evaluation for $K_3$, and strict inequality
for the $4$-vertex path $P_4$.
-/

@[expose] public section

namespace Domains.Chemistry.ChemicalGraphTheory

open WantedExt.Chemistry.ChemicalGraphTheory

private theorem iso_degree_eq' {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (v : V) : G.degree v = H.degree (e v) := by
  rw [← G.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun u _ => e u) ?_ ?_ ?_
  · intro u hu
    rw [SimpleGraph.mem_neighborFinset] at hu ⊢
    exact e.map_rel_iff.mpr hu
  · intro u₁ _ u₂ _ h
    exact e.injective h
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    refine ⟨e.symm w, (SimpleGraph.mem_neighborFinset _ _ _).mpr ?_, e.apply_symm_apply w⟩
    rwa [← e.map_rel_iff, e.apply_symm_apply]

private def path4 : SimpleGraph (Fin 4) where
  Adj u v := u.1 + 1 = v.1 ∨ v.1 + 1 = u.1
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun _ h => by omega⟩

private instance : DecidableRel path4.Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

/- The $2$-vertex star $K_{1,1}$ attains the $\sqrt{2 - 1} = 1$ minimum. -/
example : randicConnectivityIndex (SimpleGraph.starGraph (0 : Fin 2)) = 1 := by
  have hdeg : ∀ v : Fin 2, 1 ≤ (SimpleGraph.starGraph (0 : Fin 2)).degree v := by decide
  have h := (sqrt_sub_one_le_randicConnectivityIndex 2 (SimpleGraph.starGraph (0 : Fin 2))
    (by decide) hdeg).2.mpr ⟨0, ⟨SimpleGraph.Iso.refl⟩⟩
  norm_num at h
  exact h

/- The $4$-vertex star $K_{1,3}$ attains the $\sqrt{4 - 1} = \sqrt{3}$ minimum. -/
example : randicConnectivityIndex (SimpleGraph.starGraph (0 : Fin 4)) = Real.sqrt 3 := by
  have hdeg : ∀ v : Fin 4, 1 ≤ (SimpleGraph.starGraph (0 : Fin 4)).degree v := by decide
  have h := (sqrt_sub_one_le_randicConnectivityIndex 4 (SimpleGraph.starGraph (0 : Fin 4))
    (by decide) hdeg).2.mpr ⟨0, ⟨SimpleGraph.Iso.refl⟩⟩
  norm_num at h
  exact h

/- The triangle $K_3$ has Randić index $3 / 2$, strictly greater than $\sqrt{2}$. -/
example : randicConnectivityIndex (⊤ : SimpleGraph (Fin 3)) = 3 / 2 ∧
    Real.sqrt 2 < randicConnectivityIndex (⊤ : SimpleGraph (Fin 3)) := by
  have hd : ∀ v : Fin 3, (⊤ : SimpleGraph (Fin 3)).degree v = 2 := by decide
  have ha01 : (⊤ : SimpleGraph (Fin 3)).Adj 0 1 := by decide
  have ha02 : (⊤ : SimpleGraph (Fin 3)).Adj 0 2 := by decide
  have ha12 : (⊤ : SimpleGraph (Fin 3)).Adj 1 2 := by decide
  have hval : randicConnectivityIndex (⊤ : SimpleGraph (Fin 3)) = 3 / 2 := by
    simp only [randicConnectivityIndex, Fin.sum_univ_three]
    simp only [hd, ha01, ha02, ha12, Fin.reduceLT, and_self, ↓reduceIte, not_lt_of_gt,
      false_and, add_zero, zero_add]
    rw [show ((2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  refine ⟨hval, ?_⟩
  rw [hval, Real.sqrt_lt' (by norm_num)]
  norm_num

/- The $4$-vertex path $P_4$ strictly exceeds $\sqrt{3}$ since it is not isomorphic to a star. -/
example : Real.sqrt 3 < randicConnectivityIndex path4 := by
  have hdeg : ∀ v : Fin 4, 1 ≤ path4.degree v := by decide
  have h := (sqrt_sub_one_le_randicConnectivityIndex 4 path4 (by decide) hdeg).1
  norm_num at h
  have hne : randicConnectivityIndex path4 ≠ Real.sqrt 3 := by
    intro heq
    have hstar := (sqrt_sub_one_le_randicConnectivityIndex 4 path4 (by decide) hdeg).2.mp
      (by norm_num [heq])
    rcases hstar with ⟨c, ⟨e⟩⟩
    have hc : (SimpleGraph.starGraph c).degree c = 3 := by
      rw [← (SimpleGraph.starGraph c).card_neighborFinset_eq_degree]
      have hs : (SimpleGraph.starGraph c).neighborFinset c = Finset.univ.erase c := by
        ext v
        simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.starGraph_adj, Finset.mem_erase,
          Finset.mem_univ, and_true, true_or]
        exact ne_comm
      rw [hs, Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, Fintype.card_fin]
    have hp : path4.degree (e.symm c) ≤ 2 := by
      have hall : ∀ v : Fin 4, path4.degree v ≤ 2 := by decide
      exact hall (e.symm c)
    have heq_deg := iso_degree_eq' e (e.symm c)
    rw [e.apply_symm_apply, hc] at heq_deg
    omega
  exact lt_of_le_of_ne h hne.symm

end Domains.Chemistry.ChemicalGraphTheory
