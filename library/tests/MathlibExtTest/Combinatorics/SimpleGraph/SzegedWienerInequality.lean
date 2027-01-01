/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Tactic.FinCases
import MathlibExt.Combinatorics.SimpleGraph.SzegedWienerInequality

/-!
# Klavžar–Rajapakse–Gutman Szeged–Wiener theorem tests

Checks equality on trees ($K_2$ and $K_{1,3}$), complete graphs ($K_3$), non-complete graphs whose
blocks are cliques (two triangles sharing a cut vertex), and strict inequality on $C_4$ using
`SimpleGraph.cycleGraph 4` and `SimpleGraph.connected_cycleGraph_add_one`.
-/

@[expose] public section

namespace SimpleGraph.SzegedWienerTest

private def bowtie : SimpleGraph (Fin 5) where
  Adj u v :=
    u ≠ v ∧ ((u ∈ ({0, 1, 2} : Set (Fin 5)) ∧ v ∈ ({0, 1, 2} : Set (Fin 5))) ∨
      (u ∈ ({0, 3, 4} : Set (Fin 5)) ∧ v ∈ ({0, 3, 4} : Set (Fin 5))))
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, h.elim (fun h1 => Or.inl ⟨h1.2, h1.1⟩)
    (fun h2 => Or.inr ⟨h2.2, h2.1⟩)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private instance instBowtieAdjDecidableRel : DecidableRel bowtie.Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

private theorem bowtie_connected : bowtie.Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨0, fun v => ?_⟩
  fin_cases v
  · exact Reachable.refl 0
  · exact (by decide : bowtie.Adj 0 1).reachable
  · exact (by decide : bowtie.Adj 0 2).reachable
  · exact (by decide : bowtie.Adj 0 3).reachable
  · exact (by decide : bowtie.Adj 0 4).reachable

private theorem bowtie_cliqueBlocks : BlockMetric.CliqueBlocks bowtie := by
  intro B hB
  have hno : ¬ (∃ u ∈ B, ∃ v ∈ B, (u = 1 ∨ u = 2) ∧ (v = 3 ∨ v = 4)) := by
    rintro ⟨u, hu, v, hv, hu12, hv34⟩
    have hu0 : u ≠ 0 := by rcases hu12 with rfl | rfl <;> decide
    have hv0 : v ≠ 0 := by rcases hv34 with rfl | rfl <;> decide
    obtain ⟨w⟩ := hB.1.2.2 0 ⟨u, hu, hu0⟩ ⟨v, hv, hv0⟩
    have inv : ∀ {a b : ↥(B \ {0})},
        (bowtie.induce (B \ {0})).Walk a b →
        (a.1 = 1 ∨ a.1 = 2) → (b.1 = 1 ∨ b.1 = 2) := by
      intro a b p ha
      induction p with
      | nil => exact ha
      | @cons a b _ hadj _ ih =>
        refine ih ?_
        have hb0 : b.1 ≠ 0 := b.2.2
        rcases hadj.2 with ⟨_, hb⟩ | ⟨ha34, _⟩
        · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
          exact hb.resolve_left hb0
        · exfalso
          have ha' : a.1 ∈ ({0, 3, 4} : Set (Fin 5)) := ha34
          rcases ha with h1 | h2 <;> simp_all
    rcases inv w hu12 with h | h <;> rcases hv34 with h3 | h4 <;> simp_all
  by_cases h12 : ∃ u ∈ B, u = 1 ∨ u = 2
  · obtain ⟨u, hu, hu12⟩ := h12
    intro a ha b hb hab
    have ha' : a = 0 ∨ a = 1 ∨ a = 2 := by
      fin_cases a <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
        exact Or.inr (Or.inr rfl) | exact absurd ⟨u, hu, _, ha, hu12, Or.inl rfl⟩ hno |
        exact absurd ⟨u, hu, _, ha, hu12, Or.inr rfl⟩ hno
    have hb' : b = 0 ∨ b = 1 ∨ b = 2 := by
      fin_cases b <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
        exact Or.inr (Or.inr rfl) | exact absurd ⟨u, hu, _, hb, hu12, Or.inl rfl⟩ hno |
        exact absurd ⟨u, hu, _, hb, hu12, Or.inr rfl⟩ hno
    exact ⟨hab, Or.inl ⟨by simpa using ha', by simpa using hb'⟩⟩
  · push Not at h12
    intro a ha b hb hab
    have ha' : a = 0 ∨ a = 3 ∨ a = 4 := by
      have hna := h12 a ha
      fin_cases a <;> simp_all
    have hb' : b = 0 ∨ b = 3 ∨ b = 4 := by
      have hnb := h12 b hb
      fin_cases b <;> simp_all
    exact ⟨hab, Or.inr ⟨by simpa using ha', by simpa using hb'⟩⟩

/- On the $2$-vertex star $K_{1,1}$, the Szeged and Wiener indices agree. -/
example : szegedIndex (starGraph (0 : Fin 2)) = wienerIndex (starGraph (0 : Fin 2)) :=
  szegedIndex_eq_wienerIndex_of_isTree _ (isTree_starGraph 0)

/- On the $4$-vertex star $K_{1,3}$, the Szeged and Wiener indices agree. -/
example : szegedIndex (starGraph (0 : Fin 4)) = wienerIndex (starGraph (0 : Fin 4)) :=
  szegedIndex_eq_wienerIndex_of_isTree _ (isTree_starGraph 0)

/- On the triangle $K_3$, every block is complete so $\operatorname{Sz}(K_3) = W(K_3)$. -/
example : szegedIndex (⊤ : SimpleGraph (Fin 3)) = wienerIndex (⊤ : SimpleGraph (Fin 3)) := by
  have hconn : (⊤ : SimpleGraph (Fin 3)).Connected := by
    rw [connected_iff_exists_forall_reachable]
    refine ⟨0, fun v => ?_⟩
    fin_cases v
    · exact Reachable.refl 0
    · exact (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 1).reachable
    · exact (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 2).reachable
  exact (wienerIndex_le_szegedIndex (⊤ : SimpleGraph (Fin 3)) hconn).2.mpr
    fun _ _ _ _ _ _ hne => hne

/- On two triangles sharing a cut vertex, each block is a clique while the whole graph is not
complete, and still $\operatorname{Sz}(G) = W(G)$. -/
example : ¬ bowtie.IsClique Set.univ ∧ szegedIndex bowtie = wienerIndex bowtie := by
  refine ⟨fun h => (by decide : ¬ bowtie.Adj 1 3) (h (Set.mem_univ 1) (Set.mem_univ 3)
    (by decide)), ?_⟩
  exact (wienerIndex_le_szegedIndex bowtie bowtie_connected).2.mpr bowtie_cliqueBlocks

/- On $C_4$, `Set.univ` is a non-complete block (`IsBlockSet`), so
$W(C_4) < \operatorname{Sz}(C_4)$. -/
example : wienerIndex (cycleGraph 4) < szegedIndex (cycleGraph 4) := by
  have hconn : (cycleGraph 4).Connected := connected_cycleGraph_add_one (n := 3)
  have hnoCut : BlockMetric.NoCut (cycleGraph 4) Set.univ := by
    refine ⟨Set.univ_nonempty, ?_, ?_⟩
    · intro a b
      obtain ⟨p⟩ := hconn a.1 b.1
      exact ⟨p.induce Set.univ fun _ _ => Set.mem_univ _⟩
    · intro x ⟨a, ha⟩ ⟨b, hb⟩
      have hadj : ∀ v : Fin 4, (cycleGraph 4).Adj v (v + 1) := fun v => by
        rw [cycleGraph_adj]
        exact Or.inr (add_sub_cancel_left v 1)
      have hx1 : (x + 1 : Fin 4) ≠ x := by fin_cases x <;> decide
      have hx2 : (x + 2 : Fin 4) ≠ x := by fin_cases x <;> decide
      have hx3 : (x + 3 : Fin 4) ≠ x := by fin_cases x <;> decide
      have h12 : ((cycleGraph 4).induce (Set.univ \ {x})).Adj
          ⟨x + 1, Set.mem_univ _, hx1⟩ ⟨x + 2, Set.mem_univ _, hx2⟩ := by
        simpa [add_assoc] using hadj (x + 1)
      have h23 : ((cycleGraph 4).induce (Set.univ \ {x})).Adj
          ⟨x + 2, Set.mem_univ _, hx2⟩ ⟨x + 3, Set.mem_univ _, hx3⟩ := by
        simpa [add_assoc] using hadj (x + 2)
      have reach_root : ∀ w : ↥(Set.univ \ {x}),
          ((cycleGraph 4).induce (Set.univ \ {x})).Reachable
            ⟨x + 1, Set.mem_univ _, hx1⟩ w := by
        rintro ⟨w, _, hwx⟩
        have hor : w = x + 1 ∨ w = x + 2 ∨ w = x + 3 := by
          fin_cases x <;> fin_cases w <;> simp_all
        rcases hor with rfl | rfl | rfl
        · exact Reachable.refl _
        · exact h12.reachable
        · exact h12.reachable.trans h23.reachable
      exact (reach_root ⟨a, ha⟩).symm.trans (reach_root ⟨b, hb⟩)
  have hblock : (cycleGraph 4).IsBlockSet Set.univ :=
    isBlockSet_iff_maximal_noCut.mpr ⟨hnoCut, fun _ _ _ => Set.subset_univ _⟩
  have hres := wienerIndex_le_szegedIndex (cycleGraph 4) hconn
  have hne : szegedIndex (cycleGraph 4) ≠ wienerIndex (cycleGraph 4) := by
    intro heq
    have hclique := cliqueBlocks_iff_forall_isBlockSet_isClique.mp (hres.2.mp heq) Set.univ hblock
    exact (by decide : ¬ (cycleGraph 4).Adj 0 2)
      (hclique (Set.mem_univ 0) (Set.mem_univ 2) (by decide))
  exact lt_of_le_of_ne hres.1 hne.symm

end SimpleGraph.SzegedWienerTest
