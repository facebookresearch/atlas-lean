/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.HamiltonianCircuitStronglyChordalSplitMemNP

/-!
# Certificate tests for HAMILTONIAN CIRCUIT on strongly chordal split graphs

Checks the NP verifier on:
* yes-instances: the triangle $K_3$ and a 6-vertex strongly chordal split graph with clique
  $\{0, 1, 2\}$, independent set $\{3, 4, 5\}$ and Hamiltonian cycle $3 - 0 - 5 - 2 - 4 - 1 - 3$;
* the 3-sun $S_3$, which is both a split graph and Hamiltonian yet fails strong chordality via the
  odd-chordless 6-cycle $0 - 3 - 1 - 4 - 2 - 5 - 0$;
* the 4-cycle $C_4$ (Hamiltonian, not chordal/split);
* degenerate and malformed instances (0 vertices, 2 vertices, reversed duplicate edge, isolated
  vertex, truncated bit string).
-/

namespace CSLibExtTest.Complexity.NPComplete.HamiltonianCircuitStronglyChordalSplitMemNP

open SimpleGraph MetaMathlibExt BitstringEncoding Complexity.NPComplete
open HamiltonianCircuitStronglyChordalSplit
open HamiltonianCycleUndirected (HamiltonianCycleUndirectedInstance Graph
  HamiltonianCycleUndirectedFeasible)
open StronglyChordalSplitHamiltonianPath (HasOddChord IsStronglyChordal)

private abbrev k3Inst : HamiltonianCycleUndirectedInstance :=
  (3, [(0, 1), (1, 2), (2, 0)])

/-- A 6-vertex strongly chordal split graph: clique `{0, 1, 2}`, independent set `{3, 4, 5}` with
`N(3) = {0, 1, 2}`, `N(4) = {1, 2}`, `N(5) = {0, 2}`, and Hamiltonian cycle `3-0-5-2-4-1-3`. -/
private abbrev scSplit6 : HamiltonianCycleUndirectedInstance :=
  (6, [(0, 1), (1, 2), (0, 2), (3, 0), (3, 1), (3, 2), (4, 1), (4, 2), (5, 0), (5, 2)])

/-- The 3-sun `S_3`: clique `{0, 1, 2}`, independent set `{3, 4, 5}` with `N(3) = {0, 1}`,
`N(4) = {1, 2}`, `N(5) = {2, 0}`. It is a Hamiltonian split graph but not strongly chordal. -/
private abbrev sun3 : HamiltonianCycleUndirectedInstance :=
  (6, [(0, 1), (1, 2), (2, 0), (3, 0), (3, 1), (4, 1), (4, 2), (5, 2), (5, 0)])

private abbrev c4Inst : HamiltonianCycleUndirectedInstance :=
  (4, [(0, 1), (1, 2), (2, 3), (3, 0)])

private abbrev emptyInst : HamiltonianCycleUndirectedInstance := (0, [])
private abbrev twoVertInst : HamiltonianCycleUndirectedInstance := (2, [(0, 1)])
private abbrev dupEdgeInst : HamiltonianCycleUndirectedInstance :=
  (3, [(0, 1), (1, 2), (2, 0), (1, 0)])
private abbrev isolatedInst : HamiltonianCycleUndirectedInstance := (3, [(0, 1)])

private theorem k3_wellFormed : WellFormed k3Inst := by
  refine ⟨⟨by unfold HamiltonianCycleUndirected.WellFormed; decide,
    ⟨Finset.univ, fun u _ v _ huv => ?_, fun u hu => by simp at hu⟩⟩, ?_, ?_⟩
  · fin_cases u <;> fin_cases v <;> simp_all [Graph, Cslib.Complexity.Karp.edgeGraph, k3Inst]
  · intro k hk ⟨f⟩
    have := Fintype.card_le_of_injective f f.injective
    simp at this; omega
  · intro v c hc _ h6
    have hle := hc.isPath_tail.length_lt
    have hlen : c.tail.length + 1 = c.length := Walk.length_tail_add_one hc.not_nil
    simp at hle; omega

private theorem k3_feasible : HamiltonianCycleUndirectedFeasible k3Inst := by
  have h01 : (Graph k3Inst).Adj 0 1 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph, k3Inst]
  have h12 : (Graph k3Inst).Adj 1 2 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph, k3Inst]
  have h20 : (Graph k3Inst).Adj 2 0 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph, k3Inst]
  refine ⟨le_rfl, fun _ => ⟨0, .cons h01 (.cons h12 (.cons h20 .nil)), ?_⟩⟩
  refine Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨?_, by simp⟩
  simp [Walk.cons_isCycle_iff, Walk.cons_isPath_iff]

private theorem scSplit6_wellFormed : WellFormed scSplit6 := by
  let C : Finset (Fin 6) := {0, 1, 2}
  have hK : (Graph scSplit6).IsClique (C : Set (Fin 6)) := by
    intro u hu v hv huv
    fin_cases u <;> fin_cases v <;>
      simp_all [C, Graph, Cslib.Complexity.Karp.edgeGraph, scSplit6]
  have hI : (Graph scSplit6).IsIndepSet ((Cᶜ : Finset (Fin 6)) : Set (Fin 6)) := by
    intro u hu v hv _
    fin_cases u <;> fin_cases v <;>
      simp_all [C, Graph, Cslib.Complexity.Karp.edgeGraph, scSplit6]
  refine ⟨⟨by unfold HamiltonianCycleUndirected.WellFormed; decide, ⟨C, hK, hI⟩⟩, ?_, ?_⟩
  · intro k hk ⟨f⟩
    have hle : k ≤ 6 := by simpa using Fintype.card_le_of_injective f f.injective
    have hadj : ∀ a b : Fin k, (cycleGraph k).Adj a b ↔ (Graph scSplit6).Adj (f a) (f b) :=
      fun a b => f.map_rel_iff.symm
    have hno : ∀ m : ℕ, 4 ≤ m → m ≤ 6 →
        ∀ g : Fin m ↪ Fin 6, ¬ ∀ a b, (cycleGraph m).Adj a b ↔ (Graph scSplit6).Adj (g a) (g b) := by
      intro m hm4 hm6 g hg
      have notI : ∀ a b, (cycleGraph m).Adj a b → g a ∉ C → g b ∈ C := by
        intro a b hab ha
        by_contra hb
        have := (hg a b).mp hab
        exact hI (Finset.mem_compl.mpr ha) (Finset.mem_compl.mpr hb) this.ne this
      have notK : ∀ a b, a ≠ b → ¬ (cycleGraph m).Adj a b → g a ∈ C → g b ∉ C := by
        intro a b hab hna ha hb
        exact hna ((hg a b).mpr (hK ha hb (g.injective.ne hab)))
      have h01 : (cycleGraph m).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ :=
        cycleGraph_adj'.mpr (Or.inr (by rw [Fin.sub_val_of_le] <;> simp [Fin.le_def]))
      have h12 : (cycleGraph m).Adj ⟨1, by omega⟩ ⟨2, by omega⟩ :=
        cycleGraph_adj'.mpr (Or.inr (by rw [Fin.sub_val_of_le] <;> simp [Fin.le_def]))
      have h23 : (cycleGraph m).Adj ⟨2, by omega⟩ ⟨3, by omega⟩ :=
        cycleGraph_adj'.mpr (Or.inr (by rw [Fin.sub_val_of_le] <;> simp [Fin.le_def]))
      have h02 : ¬ (cycleGraph m).Adj ⟨0, by omega⟩ ⟨2, by omega⟩ := by
        rw [cycleGraph_adj']
        rintro (h | h)
        · rw [Fin.coe_sub_iff_lt.mpr (by simp [Fin.lt_def])] at h; simp at h; omega
        · rw [Fin.sub_val_of_le (by simp [Fin.le_def])] at h; simp at h
      have h13 : ¬ (cycleGraph m).Adj ⟨1, by omega⟩ ⟨3, by omega⟩ := by
        rw [cycleGraph_adj']
        rintro (h | h)
        · rw [Fin.coe_sub_iff_lt.mpr (by simp [Fin.lt_def])] at h; simp at h; omega
        · rw [Fin.sub_val_of_le (by simp [Fin.le_def])] at h; simp at h
      by_cases h0 : g ⟨0, by omega⟩ ∈ C
      · have h2 := notK _ _ (by simp [Fin.ext_iff]) h02 h0
        exact notK _ _ (by simp [Fin.ext_iff]) h13 (notI _ _ h12.symm h2) (notI _ _ h23 h2)
      · have h1 := notI _ _ h01 h0
        have h3 := notK _ _ (by simp [Fin.ext_iff]) h13 h1
        by_cases hm4' : m = 4
        · subst hm4'
          have h30 : (cycleGraph 4).Adj ⟨3, by omega⟩ ⟨0, by omega⟩ := by
            change (cycleGraph 4).Adj 3 0
            decide
          exact h0 (notI _ _ h30 h3)
        · have h34 : (cycleGraph m).Adj ⟨3, by omega⟩ ⟨4, by omega⟩ :=
            cycleGraph_adj'.mpr (Or.inr (by rw [Fin.sub_val_of_le] <;> simp [Fin.le_def]))
          have h4 := notI _ _ h34 h3
          have h14 : ¬ (cycleGraph m).Adj ⟨1, by omega⟩ ⟨4, by omega⟩ := by
            rw [cycleGraph_adj']
            rintro (h | h)
            · rw [Fin.coe_sub_iff_lt.mpr (by simp [Fin.lt_def])] at h; simp at h; omega
            · rw [Fin.sub_val_of_le (by simp [Fin.le_def])] at h; simp at h
          exact notK _ _ (by simp [Fin.ext_iff]) h14 h1 h4
    exact hno k hk hle f.toEmbedding hadj
  · intro v c hc _ h6
    have hle : c.length ≤ 6 := by
      have h1 := hc.isPath_tail.length_lt
      have h2 : c.tail.length + 1 = c.length := Walk.length_tail_add_one hc.not_nil
      simp at h1; omega
    have hlen6 : c.length = 6 := by omega
    have hbij : Function.Bijective (fun i : Fin 6 => c.getVert i.val) := by
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b hab => Fin.ext ?_, by simp⟩
      exact hc.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; omega)
        (by simp only [Set.mem_ofPred_eq]; omega) hab
    obtain ⟨p, hp⟩ := hbij.surjective (3 : Fin 6)
    dsimp only at hp
    let opp : Fin 6 := ⟨(p.val + 3) % 6, Nat.mod_lt _ (by omega)⟩
    have hC_opp : c.getVert opp.val ∈ C := by
      by_contra hnotC
      -- At least 4 of the 6 vertices cannot lie in the independent set of size 3, and consecutive
      -- vertices on the cycle cannot both lie in Cᶜ; so an independent set of size 3 on C_6 must
      -- occupy positions of the same parity, contradicting p and (p+3)%6 having opposite parity.
      have hstep : ∀ i : Fin 6, (Graph scSplit6).Adj (c.getVert i.val)
          (c.getVert ((i.val + 1) % 6)) := by
        intro i
        by_cases h5 : i.val < 5
        · rw [Nat.mod_eq_of_lt (by omega)]; exact c.adj_getVert_succ (by omega)
        · have hi5 : i.val = 5 := by omega
          have h0 : c.getVert 0 = c.getVert c.length := by
            rw [Walk.getVert_zero, Walk.getVert_length]
          rw [hi5, show (5 + 1) % 6 = 0 by rfl, h0, hlen6]
          exact c.adj_getVert_succ (by omega)
      have hnotBoth : ∀ i : Fin 6, c.getVert i.val ∉ C → c.getVert ((i.val + 1) % 6) ∈ C := by
        intro i hi
        by_contra hi1
        have ha := hstep i
        exact hI (Finset.mem_compl.mpr hi) (Finset.mem_compl.mpr hi1) ha.ne ha
      have hcount : (Finset.univ.filter fun i : Fin 6 => c.getVert i.val ∉ C).card = 3 := by
        have hmap : (Finset.univ.filter fun i : Fin 6 => c.getVert i.val ∉ C).image
            (fun i : Fin 6 => c.getVert i.val) = Cᶜ := by
          ext w
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_compl]
          constructor
          · rintro ⟨i, hi, rfl⟩; exact hi
          · intro hw; obtain ⟨i, rfl⟩ := hbij.surjective w; exact ⟨i, hw, rfl⟩
        rw [← Finset.card_image_of_injective _ hbij.injective, hmap]
        decide
      have hpI : c.getVert p.val ∉ C := by rw [hp]; decide
      have hp1 := hnotBoth p hpI
      have hopp1 := hnotBoth opp hnotC
      -- Positions p, opp are in I; p+1, opp+1 are in C; only 2 positions remain (p+2, p+5) so at
      -- most 1 more can be in I unless both p+2 and p+5 are in I, but p+2 is adjacent to opp=p+3.
      have hstep_back : ∀ i : Fin 6, c.getVert ((i.val + 1) % 6) ∉ C → c.getVert i.val ∈ C := by
        intro i hi1
        by_contra hi
        exact hnotBoth i hi |> fun h => hi1 h
      have hp2C : c.getVert ((p.val + 2) % 6) ∈ C := by
        have h1 : ((p.val + 2) % 6 + 1) % 6 = opp.val := by dsimp only [opp]; omega
        exact hstep_back ⟨(p.val + 2) % 6, Nat.mod_lt _ (by omega)⟩ (by simpa [h1] using hnotC)
      have hp5C : c.getVert ((p.val + 5) % 6) ∈ C := by
        have h1 : ((p.val + 5) % 6 + 1) % 6 = p.val := by omega
        exact hstep_back ⟨(p.val + 5) % 6, Nat.mod_lt _ (by omega)⟩ (by simpa [h1] using hpI)
      have hsub : (Finset.univ.filter fun i : Fin 6 => c.getVert i.val ∉ C) ⊆ {p, opp} := by
        intro i hi
        have hni : c.getVert i.val ∉ C := (Finset.mem_filter.mp hi).2
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra hne
        push Not at hne
        have hcases : i.val = (p.val + 1) % 6 ∨ i.val = (p.val + 2) % 6 ∨
            i.val = (opp.val + 1) % 6 ∨ i.val = (p.val + 5) % 6 := by
          have : i.val ≠ p.val := fun h => hne.1 (Fin.ext h)
          have : i.val ≠ opp.val := fun h => hne.2 (Fin.ext h)
          simp only [opp] at this ⊢; omega
        rcases hcases with h | h | h | h
        · exact hni (h ▸ hp1)
        · exact hni (h ▸ hp2C)
        · exact hni (h ▸ hopp1)
        · exact hni (h ▸ hp5C)
      have := Finset.card_le_card hsub
      have hpair : ({p, opp} : Finset (Fin 6)).card ≤ 2 := Finset.card_le_two
      omega
    have hadj_3 : (Graph scSplit6).Adj (c.getVert p.val) (c.getVert opp.val) := by
      rw [hp]
      generalize hw : c.getVert opp.val = w at hC_opp ⊢
      fin_cases w <;> simp_all [C, Graph, Cslib.Complexity.Karp.edgeGraph, scSplit6]
    rcases lt_or_gt_of_ne (show p.val ≠ opp.val by simp [opp]; omega) with hlt | hgt
    · refine ⟨p.val, opp.val, hlt, by omega, ⟨1, ?_⟩, ?_, ?_, hadj_3⟩ <;> simp [opp] at hlt ⊢ <;> omega
    · refine ⟨opp.val, p.val, hgt, by omega, ⟨1, ?_⟩, ?_, ?_, hadj_3.symm⟩ <;>
        simp [opp] at hgt ⊢ <;> omega

private theorem scSplit6_feasible : HamiltonianCycleUndirectedFeasible scSplit6 := by
  have h30 : (Graph scSplit6).Adj 3 0 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph, scSplit6]
  have h05 : (Graph scSplit6).Adj 0 5 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph, scSplit6]
  have h52 : (Graph scSplit6).Adj 5 2 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph, scSplit6]
  have h24 : (Graph scSplit6).Adj 2 4 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph, scSplit6]
  have h41 : (Graph scSplit6).Adj 4 1 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph, scSplit6]
  have h13 : (Graph scSplit6).Adj 1 3 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph, scSplit6]
  refine ⟨by decide, fun _ =>
    ⟨3, .cons h30 (.cons h05 (.cons h52 (.cons h24 (.cons h41 (.cons h13 .nil))))), ?_⟩⟩
  refine Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨?_, by simp⟩
  simp [Walk.cons_isCycle_iff, Walk.cons_isPath_iff]

private theorem sun3_split_and_hamiltonian :
    HamiltonianCircuitSplitGraphs.WellFormed sun3 ∧ HamiltonianCycleUndirectedFeasible sun3 := by
  let C : Finset (Fin 6) := {0, 1, 2}
  have hK : (Graph sun3).IsClique (C : Set (Fin 6)) := by
    intro u hu v hv huv
    fin_cases u <;> fin_cases v <;> simp_all [C, Graph, Cslib.Complexity.Karp.edgeGraph, sun3]
  have hI : (Graph sun3).IsIndepSet ((Cᶜ : Finset (Fin 6)) : Set (Fin 6)) := by
    intro u hu v hv _
    fin_cases u <;> fin_cases v <;> simp_all [C, Graph, Cslib.Complexity.Karp.edgeGraph, sun3]
  have h03 : (Graph sun3).Adj 0 3 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph, sun3]
  have h31 : (Graph sun3).Adj 3 1 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph, sun3]
  have h14 : (Graph sun3).Adj 1 4 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph, sun3]
  have h42 : (Graph sun3).Adj 4 2 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph, sun3]
  have h25 : (Graph sun3).Adj 2 5 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph, sun3]
  have h50 : (Graph sun3).Adj 5 0 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph, sun3]
  refine ⟨⟨by unfold HamiltonianCycleUndirected.WellFormed; decide, ⟨C, hK, hI⟩⟩, by decide,
    fun _ => ⟨0, .cons h03 (.cons h31 (.cons h14 (.cons h42 (.cons h25 (.cons h50 .nil))))), ?_⟩⟩
  refine Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨?_, by simp⟩
  simp [Walk.cons_isCycle_iff, Walk.cons_isPath_iff]

private theorem sun3_not_stronglyChordal : ¬ IsStronglyChordal (Graph sun3) := by
  intro hsc
  have h03 : (Graph sun3).Adj 0 3 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph, sun3]
  have h31 : (Graph sun3).Adj 3 1 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph, sun3]
  have h14 : (Graph sun3).Adj 1 4 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph, sun3]
  have h42 : (Graph sun3).Adj 4 2 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph, sun3]
  have h25 : (Graph sun3).Adj 2 5 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph, sun3]
  have h50 : (Graph sun3).Adj 5 0 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph, sun3]
  let c : (Graph sun3).Walk 0 0 :=
    .cons h03 (.cons h31 (.cons h14 (.cons h42 (.cons h25 (.cons h50 .nil)))))
  have hc : c.IsCycle := by simp [c, Walk.cons_isCycle_iff, Walk.cons_isPath_iff]
  have hlen : c.length = 6 := rfl
  obtain ⟨i, j, hij, hj, hodd, h3, hclose, hadj⟩ := hsc.2 0 c hc ⟨3, rfl⟩ (by rw [hlen])
  rw [hlen] at hj hclose
  have hv0 : c.getVert 0 = 0 := rfl
  have hv1 : c.getVert 1 = 3 := rfl
  have hv2 : c.getVert 2 = 1 := rfl
  have hv3 : c.getVert 3 = 4 := rfl
  have hv4 : c.getVert 4 = 2 := rfl
  have hv5 : c.getVert 5 = 5 := rfl
  have hcases : (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 4) ∨ (i = 2 ∧ j = 5) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [hv0, hv3] at hadj; simp [Graph, Cslib.Complexity.Karp.edgeGraph, sun3] at hadj
  · rw [hv1, hv4] at hadj; simp [Graph, Cslib.Complexity.Karp.edgeGraph, sun3] at hadj
  · rw [hv2, hv5] at hadj; simp [Graph, Cslib.Complexity.Karp.edgeGraph, sun3] at hadj

private theorem c4_not_wellFormed : ¬ WellFormed c4Inst := by
  intro hw
  apply hw.2.1 4 le_rfl
  refine ⟨⟨⟨id, Function.injective_id⟩, ?_⟩⟩
  intro a b
  fin_cases a <;> fin_cases b <;>
    simp [Graph, Cslib.Complexity.Karp.edgeGraph, c4Inst, cycleGraph_adj] <;> decide

private theorem isolated_not_feasible : ¬ HamiltonianCycleUndirectedFeasible isolatedInst := by
  rintro ⟨-, hham⟩
  have hstay : ∀ {u v : Fin 3}, (Graph isolatedInst).Walk u v → u = 2 → v = 2 := by
    intro u v p
    induction p with
    | nil => exact id
    | cons h _ _ =>
      rintro rfl
      revert h
      simp [Graph, Cslib.Complexity.Karp.edgeGraph, isolatedInst]
  obtain ⟨p⟩ :=
    (hham (by simp)).choose_spec.choose_spec.isHamiltonian.connected.preconnected 2 0
  exact absurd (hstay p rfl) (by decide)

/-- The NP verifier accepts polynomially bounded witnesses for `K_3` and `scSplit6`, and rejects all
bounded witnesses for the 3-sun `S_3` (Hamiltonian split graph failing strong chordality), `C_4`,
isolated-vertex graphs, malformed instances, and truncated encodings. -/
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    ComplexityTheory.IsPolyTime R ∧
    (∀ i ∈ [k3Inst, scSplit6], ∃ w, w.length ≤ p.eval (bitEncode i).length ∧
      R (bitEncode i, w) = true) ∧
    (∀ i ∈ [sun3, c4Inst, emptyInst, twoVertInst, dupEdgeInst, isolatedInst],
      ∀ w : List Bool, w.length ≤ p.eval (bitEncode i).length → R (bitEncode i, w) = false) ∧
    (∀ w : List Bool, w.length ≤ p.eval ([true] : List Bool).length → R ([true], w) = false) := by
  obtain ⟨p, R, hR, h⟩ := hamiltonianCircuitStronglyChordalSplit_mem_NP
  refine ⟨p, R, hR, ?_, ?_, ?_⟩
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    apply (h (bitEncode i)).mp
    simp only [hamiltonianCircuitStronglyChordalSplitDec, bitDecode_bitEncode, decide_eq_true_eq]
    rcases hi with rfl | rfl
    · exact ⟨k3_wellFormed, k3_feasible⟩
    · exact ⟨scSplit6_wellFormed, scSplit6_feasible⟩
  · intro i hi w hw
    rw [← Bool.not_eq_true]
    intro hacc
    have ha := (h (bitEncode i)).mpr ⟨w, hw, hacc⟩
    simp only [hamiltonianCircuitStronglyChordalSplitDec, bitDecode_bitEncode,
      decide_eq_true_eq] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
    · exact sun3_not_stronglyChordal ha.1.2
    · exact c4_not_wellFormed ha.1
    · exact absurd ha.1.1.1.1 (by decide)
    · exact absurd ha.2.1 (by decide)
    · exact (ha.1.1.1.2.2 (0, 1) (by decide)).2.2.2 (by decide)
    · exact isolated_not_feasible ha.2
  · intro w hw
    rw [← Bool.not_eq_true]
    intro hacc
    have ha := (h [true]).mpr ⟨w, hw, hacc⟩
    have hnone : bitDecode (α := HamiltonianCycleUndirectedInstance) [true] = none := rfl
    simp [hamiltonianCircuitStronglyChordalSplitDec, hnone] at ha

/-- The 3-sun `S_3` witnesses that strong chordality is a genuine restriction beyond split
Hamiltonian graphs. -/
example : HamiltonianCircuitSplitGraphs.WellFormed sun3 ∧
    HamiltonianCycleUndirectedFeasible sun3 ∧
    hamiltonianCircuitStronglyChordalSplitDec (bitEncode sun3) = false := by
  refine ⟨sun3_split_and_hamiltonian.1, sun3_split_and_hamiltonian.2, ?_⟩
  simp [hamiltonianCircuitStronglyChordalSplitDec, bitDecode_bitEncode,
    show ¬ WellFormed sun3 from fun h => sun3_not_stronglyChordal h.2]

end CSLibExtTest.Complexity.NPComplete.HamiltonianCircuitStronglyChordalSplitMemNP
